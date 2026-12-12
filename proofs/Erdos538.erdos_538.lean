import FormalConjectures.ErdosProblems.«538»
import Mathlib

/-!
# A collision sum asymptotic and the upper coefficient r − 1

Credit: @asieke

The answer below is an algorithmic asymptotic equivalent, with an
absolute error bound and a sublinear cutoff. It does not evaluate
a limiting constant, or even assert that one exists. The additional
theorem PrimePacking.coefficient proves that for all fixed r ≥ 2
and every ε > 0, eventually

  maxMass(r,N) log log N ≤ (r − 1 + ε) log N.

For that theorem the key idea and the coefficient are due to @grigiq,
paper proof sketch of 2026-12-05 11:34 UTC on the problem page
https://lefttosolve.com/p/Erdos538.erdos_538 .
We give an independent Lean implementation including elementary
prime sum estimates. No matching-order theorem is used.

## Formula

Let P be the sum of reciprocals of the primes up to N, put
k = floor(sqrt P), and M = min(N, 1 + floor(N / 2^k)).
On M bits compute the integer polynomial

  F(x) = ∑_{a=1}^M floor(M/a) xₐ − M ∑_{m=1}^{M²} binom(dₘ(x),r+1)

where dₘ(x) is the sum of xₐ over divisors a of m with m/a prime.
Use the sum

  Z = ∑_{x in {0,1}^M} 2^max(0,F(x)).

Our equivalent is floor(log₂ Z) / M. Every bit vector contributes,
without any feasibility condition. All ingredients up to final division
are computable by integer arithmetic, including k by comparison of
rational P with integer squares. The cutoff M/N tends to zero
(tiny_cut). This takes 2^o(N) bit operations for fixed r, as each
summand uses polynomial work and even the final sum has polynomially
many bits. The formula is still costly and does not yield a simple
closed-form scale.

## Accuracy

Deletion of one occupied bit from an overloaded row reduces the
collision count and cannot decrease F. The truncation to M loses at
most 1 + sqrt P in harmonic mass. Rounding the weights and taking
logarithms have opposite errors each bounded by 1 after normalization.
Thus error gives an absolute error at most 2 + sqrt P, and the primes
alone give a lower bound P tending to infinity.

## Upper coefficient

Write W for the weighted sum of the number of distinct prime factors
over A, and D(b) for the sum of 1/p over primes p with bp in A.
Transport the square of D to the elements of A. For each a in A and
prime q, the off-diagonal terms inject into the representations of qa
other than (q,a). The diagonal costs at most K times the mass plus W/K.
Use the tangent at r−1 to the square function in the second moment.
A tilted Euler product then bounds W from below, using just a tangent
to the exponential. For the prime sum upper bound we average log d
under reciprocal weights on squarefree products, then truncate at N^4.
Finally let the fixed parameter K grow to absorb the error terms.
-/

/- # Finite cutoffs and a divergent benchmark -/
open Finset Filter Topology Asymptotics
open scoped Classical
noncomputable section
namespace PrimePacking

def primes (N : ℕ) := (range (N+1)).filter Nat.Prime

def P (N : ℕ) : ℝ := ∑ p ∈ primes N, 1 / (p : ℝ)

lemma P_div : Tendsto P atTop atTop := by
  let g := Set.indicator {p | Nat.Prime p} (fun n : ℕ => (1 : ℝ) / n)
  have hv (n : ℕ) : 0 ≤ g n := by
    simp only [g, Set.indicator]; split <;> positivity
  have ht : Tendsto (fun n => ∑ i ∈ range n, g i) atTop atTop :=
    of_not_not (fun h => not_summable_one_div_on_primes
      ((summable_iff_not_tendsto_nat_atTop_of_nonneg hv).mpr h))
  have he : P = fun n => ∑ i ∈ range (n+1), g i := by
    funext n
    simp [P, primes, sum_filter, g, Set.indicator]
    congr 1
    funext i
    split <;> simp_all
  rw [he]
  exact ht.comp (tendsto_add_atTop_nat 1)

lemma mass (A : Finset ℕ) : (Erdos538.reciprocalMass A : ℝ) = ∑ a ∈ A, 1 / (a : ℝ) := by
  simp [Erdos538.reciprocalMass]

lemma in_box {A : Finset ℕ} {N r : ℕ} (h : Erdos538.Admissible r N A) :
    A ⊆ Icc 1 N := fun a ha => mem_Icc.mpr (h.1 a ha)

lemma realized (r N : ℕ) :
    ∃ A, Erdos538.Admissible r N A ∧ (Erdos538.reciprocalMass A : ℝ) = Erdos538.maxMass r N ∧
        ∀ B, Erdos538.Admissible r N B → (Erdos538.reciprocalMass B : ℝ) ≤ Erdos538.maxMass r N := by
  let s := (fun A => (Erdos538.reciprocalMass A : ℝ)) '' {A : Finset ℕ | Erdos538.Admissible r N A}
  have hs : s.Finite := by
    apply Set.Finite.image
    exact (Icc 1 N).powerset.finite_toSet.subset
      (fun _ h => mem_powerset.mpr (in_box h))
  have hne : s.Nonempty := ⟨_, ∅, by simp [Erdos538.Admissible, Erdos538.representations], rfl⟩
  obtain ⟨x,hx,hmax⟩ := hs.toFinset.exists_max_image id (by simpa using hne)
  have ht : IsGreatest s x := ⟨by simpa using hx, fun y hy => hmax y (by simpa using hy)⟩
  obtain ⟨A,ha,rfl⟩ := ht.1
  exact ⟨A, ha, ht.csSup_eq.symm, fun B hb => le_csSup hs.bddAbove ⟨B, hb, rfl⟩⟩

lemma mem_rep {A : Finset ℕ} {p a m : ℕ} (h : (p,a) ∈ Erdos538.representations A m) :
    a ∈ A ∧ Nat.Prime p ∧ m = p * a := by
  simp only [Erdos538.representations, mem_filter, mem_product] at h
  exact ⟨h.1.2, h.2⟩

lemma dichotomy {p q a b : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (he : p * a = q * b) : (p,a) = (q,b) ∨ p ∣ b := by
  have hd : p ∣ q * b := he ▸ dvd_mul_right p a
  rcases hp.dvd_mul.mp hd with h|h
  · have ep := (hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
    subst q
    exact .inl (by rw [Nat.eq_of_mul_eq_mul_left hp.pos he])
  · exact .inr h

lemma lower (N : ℕ) {r : ℕ} (hr : 2 ≤ r) : P N ≤ Erdos538.maxMass r N := by
  have h : Erdos538.Admissible r N (primes N) := by
    constructor
    · intro p hp
      obtain ⟨h,hp⟩ := mem_filter.mp hp
      exact ⟨hp.pos, Nat.le_of_lt_succ (mem_range.mp h)⟩
    intro m
    by_cases hn : (Erdos538.representations (primes N) m).Nonempty
    · obtain ⟨⟨p,a⟩,hpa⟩ := hn
      obtain ⟨_,hp,ep⟩ := mem_rep hpa
      have hs : Erdos538.representations (primes N) m ⊆ {(p,a),(a,p)} := by
        rintro ⟨q,b⟩ hqb
        obtain ⟨hb,hq,eq⟩ := mem_rep hqb
        have he := ep.symm.trans eq
        rcases dichotomy hp hq he with h|h
        · exact mem_insert.mpr (.inl h.symm)
        have eb := ((mem_filter.mp hb).2.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
        subst b
        rw [mul_comm q] at he
        rw [Nat.eq_of_mul_eq_mul_left hp.pos he]
        simp
      exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simpa using hr))
    · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨_,_,_,hub⟩ := realized r N
  simpa only [P, mass] using hub _ h

lemma small_rows {A : Finset ℕ} {N r : ℕ} (hA : A ⊆ Icc 1 N) (hr : 1 ≤ r)
    (hs : ∀ m ∈ range (N*N+1), (Erdos538.representations A m).card ≤ r) :
    Erdos538.Admissible r N A := by
  refine ⟨fun _ ha => mem_Icc.mp (hA ha), fun m => ?_⟩
  by_cases hm : m ≤ N*N
  · exact hs m (mem_range.mpr (by omega))
  apply le_trans _ hr
  apply card_le_one.mpr
  rintro ⟨p,a⟩ hpa ⟨q,b⟩ hqb
  obtain ⟨ha,hp,ep⟩ := mem_rep hpa
  obtain ⟨hb,hq,eq⟩ := mem_rep hqb
  rcases dichotomy hp hq (ep.symm.trans eq) with h|h
  · exact h
  obtain ⟨hb1,hbN⟩ := mem_Icc.mp (hA hb)
  exact False.elim (hm (ep ▸ Nat.mul_le_mul ((Nat.le_of_dvd hb1 h).trans hbN)
    (mem_Icc.mp (hA ha)).2))

end PrimePacking
end

/- # A finite integer partition function with uniform additive error -/
open Finset Filter Topology Asymptotics
open scoped Classical
noncomputable section
namespace PrimePacking

def row (A : Finset ℕ) (m : ℕ) : ℕ :=
  #((range (m+1) ×ˢ A).filter (fun t => t.1.Prime ∧ m = t.1*t.2))

def weight (M : ℕ) (A : Finset ℕ) : ℕ := ∑ a ∈ A, M / a

def collisions (r M : ℕ) (A : Finset ℕ) : ℕ :=
  ∑ m ∈ range (M*M+1), (row A m).choose (r+1)

def term (r M : ℕ) (A : Finset ℕ) : ℕ :=
  2 ^ (weight M A - M * collisions r M A)

def Z (r M : ℕ) : ℕ := ∑ A ∈ (Icc 1 M).powerset, term r M A

def rate (r M : ℕ) : ℝ := (Nat.log 2 (Z r M) : ℝ) / M

lemma clean {M r : ℕ} {A : Finset ℕ} (ha : Erdos538.Admissible r M A) :
    term r M A = 2 ^ weight M A := by
  have hz : collisions r M A = 0 :=
    sum_eq_zero fun m _ => Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le (ha.2 m))
  simp [term,hz]

lemma row_mono {A B : Finset ℕ} (h : B ⊆ A) (m : ℕ) :
    Erdos538.representations B m ⊆ Erdos538.representations A m :=
  filter_subset_filter _ (product_subset_product (Subset.refl _) h)

/-- A deletion in any overloaded row strictly decreases the collision count.
In particular, collisions at different products may overlap arbitrarily. -/
lemma repair {M r : ℕ} (hr : 1 ≤ r) (A : Finset ℕ) (ha : A ⊆ Icc 1 M) :
    ∃ B, Erdos538.Admissible r M B ∧ weight M A ≤ weight M B + M * collisions r M A := by
  by_cases h : Erdos538.Admissible r M A
  · exact ⟨A, h, Nat.le_add_right _ _⟩
  have hm := mt (small_rows ha hr) h
  push Not at hm
  obtain ⟨m,hm,hh⟩ := hm
  obtain ⟨⟨p,a⟩,hpa⟩ := card_pos.mp (Nat.zero_lt_of_lt hh)
  have haa := (mem_rep hpa).1
  have hs := erase_subset a A
  have hdrop : row (A.erase a) m < row A m := by
    apply card_lt_card
    refine ⟨row_mono hs m, fun hb => ?_⟩
    exact notMem_erase _ _ (mem_rep (hb hpa)).1
  have hd : collisions r M (A.erase a) < collisions r M A := by
    refine sum_lt_sum (fun j _ => Nat.choose_le_choose _ (card_le_card (row_mono hs j)))
      ⟨m,hm,?_⟩
    change r < row A m at hh
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hh))
    rw [hk] at hdrop hh ⊢
    rw [Nat.choose_succ_succ]
    exact lt_add_of_pos_of_le (Nat.choose_pos (by omega : r ≤ k))
      (Nat.choose_le_choose _ (Nat.le_of_lt_succ hdrop))
  obtain ⟨B,hb,hw⟩ := repair hr (A.erase a) (hs.trans ha)
  refine ⟨B,hb,?_⟩
  have hdec : weight M (A.erase a) + M / a = weight M A :=
    sum_erase_add _ (fun i => M / i) haa
  have hmul := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hd)
  rw [Nat.mul_succ] at hmul
  have hu := Nat.div_le_self M a
  omega
termination_by A.card
decreasing_by exact card_erase_lt_of_mem haa

lemma approx_weight {M : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 M) :
    (weight M A : ℝ) ≤ M * (Erdos538.reciprocalMass A : ℝ) ∧
    M * (Erdos538.reciprocalMass A : ℝ) ≤ (weight M A : ℝ) + M := by
  rw [mass, weight, Nat.cast_sum, mul_sum]
  simp only [mul_one_div]
  refine ⟨sum_le_sum (fun _ _ => Nat.cast_div_le), ?_⟩
  calc
    _ ≤ ∑ a ∈ A, ((↑(M/a) : ℝ) + 1) := by
      refine sum_le_sum fun a ha => ?_
      have hp := (mem_Icc.mp (hA ha)).1
      rw [div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < a), add_mul, one_mul]
      exact_mod_cast (Nat.lt_div_mul_add hp (a := M)).le
    _ ≤ _ := by
      have hc : A.card ≤ M := by simpa [Nat.card_Icc] using card_le_card hA
      simpa [sum_add_distrib] using hc

lemma log_lower {r M : ℕ} (hm : 0 < M) :
    Erdos538.maxMass r M ≤ rate r M + 1 := by
  obtain ⟨A,hA,he,_⟩ := realized r M
  have hsub := in_box hA
  have h : 2 ^ weight M A ≤ Z r M := by
    have he' := single_le_sum (f := term r M) (fun a _ => Nat.zero_le _)
      (mem_powerset.mpr hsub)
    rwa [clean hA] at he'
  have hl : (weight M A : ℝ) ≤ Nat.log 2 (Z r M) := by
    exact_mod_cast Nat.le_log_of_pow_le (by decide) h
  rw [rate, ← he, ← sub_le_iff_le_add, le_div_iff₀ (by positivity : (0:ℝ) < M)]
  nlinarith [(approx_weight hsub).2]

lemma log_upper {r M : ℕ} (hr : 1 ≤ r) (hm : 0 < M) :
    rate r M ≤ Erdos538.maxMass r M + 1 := by
  obtain ⟨A,hA,he,hub⟩ := realized r M
  let B := ⌊(M:ℝ) * Erdos538.maxMass r M⌋₊
  have h : Z r M ≤ 2 ^ (M+B) := by
    calc
      _ ≤ ∑ _x ∈ (Icc 1 M).powerset, 2 ^ B := by
        apply sum_le_sum
        intro C hC
        have hs := mem_powerset.mp hC
        obtain ⟨D,hd,hw⟩ := repair hr C hs
        apply Nat.pow_le_pow_right (by decide)
        apply le_trans (Nat.sub_le_of_le_add hw)
        exact Nat.le_floor (((approx_weight (in_box hd)).1).trans
          (mul_le_mul_of_nonneg_left (hub D hd) (by positivity)))
      _ = _ := by simp [card_powerset, Nat.card_Icc, pow_add]
  have hpos : 0 ≤ Erdos538.maxMass r M := by rw [← he, mass]; positivity
  have hl : (Nat.log 2 (Z r M) : ℝ) ≤ (M:ℝ) + B := by
    have := Nat.log_mono_right (b := 2) h
    rw [Nat.log_pow (by decide)] at this
    exact_mod_cast this
  rw [rate, div_le_iff₀ (by positivity : (0:ℝ) < M)]
  have hB : (B : ℝ) ≤ M * Erdos538.maxMass r M := Nat.floor_le (by positivity)
  nlinarith

end PrimePacking
end

/- # Discarding the long tail, and a sublinear cutoff -/
open Finset Filter Topology Asymptotics
open scoped Classical
noncomputable section
namespace PrimePacking

def scale (N : ℕ) := 2 ^ ⌊√(P N)⌋₊

def cut (N : ℕ) := min N (N / scale N + 1)

lemma cut_pos {N : ℕ} (h : 0 < N) : 0 < cut N := lt_min h (Nat.succ_pos _)

lemma cut_le (N : ℕ) : cut N ≤ N := min_le_left _ _

lemma cut_mul (N : ℕ) : N ≤ cut N * scale N := by
  have hp : 0 < scale N := by unfold scale; positivity
  unfold cut
  rcases min_choice N (N / scale N + 1) with h|h
  · rw [h]; exact Nat.le_mul_of_pos_right _ hp
  · rw [h,add_mul,one_mul]; exact (Nat.lt_div_mul_add hp).le

lemma log_cut {N : ℕ} (hn : 0 < N) :
    Real.log N ≤ Real.log (cut N : ℝ) + √(P N) := by
  have hp := cut_pos hn
  have hs : 0 < scale N := by unfold scale; positivity
  have h := Real.log_le_log (by positivity : (0:ℝ) < N)
    (show (N:ℝ) ≤ cut N * (scale N : ℝ) by exact_mod_cast cut_mul N)
  rw [Real.log_mul (by positivity) (by positivity), scale, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow] at h
  apply h.trans
  gcongr
  exact (mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)] :
      Real.log 2 ≤ 1)).trans (Nat.floor_le (by positivity))

lemma tiny_cut : Tendsto (fun N => (cut N : ℝ) / N) atTop (𝓝 0) := by
  have hs : Tendsto scale atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp
      (tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp P_div))
  have h : Tendsto (fun N : ℕ => 1 / (scale N : ℝ) + 1 / (N:ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hs).inv_tendsto_atTop.add
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun n => by positivity
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hu : (cut n : ℝ) ≤ (n:ℝ) / scale n + 1 := by
    have hu' : cut n ≤ n / scale n + 1 := min_le_right _ _
    exact (show (cut n : ℝ) ≤ ↑(n / scale n) + (1:ℝ) by exact_mod_cast hu').trans
      (add_le_add_left Nat.cast_div_le _)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n), add_mul, div_mul_cancel₀ _ (by positivity)]
  simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hu

lemma comp {A : Finset ℕ} {r N K : ℕ} (hA : Erdos538.Admissible r N A) (hK : K ≤ N) :
    (Erdos538.reciprocalMass A : ℝ) ≤ Erdos538.maxMass r K + ((harmonic N : ℝ) - harmonic K) := by
  let I := Icc 1 K
  have hI : I ⊆ Icc 1 N := Icc_subset_Icc_right hK
  have had : Erdos538.Admissible r K (A ∩ I) := by
    refine ⟨fun a ha => mem_Icc.mp (mem_inter.mp ha).2, fun m => le_trans (card_le_card ?_) (hA.2 m)⟩
    exact filter_subset_filter _ (product_subset_product (Subset.refl _) inter_subset_left)
  have hu := (realized r K).choose_spec.2.2 _ had
  rw [mass] at hu ⊢
  have hi : A \ I ⊆ Icc 1 N \ I :=
    sdiff_subset_sdiff (in_box hA) (Subset.refl _)
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => (1:ℝ) / a) hi
    (fun _ _ _ => by positivity)
  have hh (n : ℕ) : (harmonic n : ℝ) = ∑ a ∈ Icc 1 n, 1 / (a:ℝ) := by
    simp [harmonic_eq_sum_Icc]
  rw [hh N, hh K, ← sum_sdiff_eq_sub hI, ← sum_inter_add_sum_sdiff A I]
  exact add_le_add hu ht

lemma error {r N : ℕ} (hr : 2 ≤ r) (hn : 0 < N) :
    |rate r (cut N) - Erdos538.maxMass r N| ≤ 2 + √(P N) := by
  have hr' : 1 ≤ r := by omega
  have hk := cut_pos hn
  have hu := log_upper hr' hk
  have hl := log_lower (r := r) hk
  obtain ⟨A,hA,he,huN⟩ := realized r N
  obtain ⟨B,hB,hb,_⟩ := realized r (cut N)
  have hmon : Erdos538.maxMass r (cut N) ≤ Erdos538.maxMass r N := by
    rw [← hb]
    exact huN B ⟨fun a ha => ⟨(hB.1 a ha).1,(hB.1 a ha).2.trans (cut_le N)⟩,hB.2⟩
  apply abs_le.mpr
  constructor
  · have ht := comp hA (cut_le N)
    have hk' : Real.log (cut N : ℝ) ≤ harmonic (cut N) :=
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_succ _))).trans
        (log_add_one_le_harmonic _)
    linarith [log_cut hn, harmonic_le_one_add_log N]
  · linarith [Real.sqrt_nonneg (P N)]
end PrimePacking
end

/- # Equivalence -/
open Finset Filter Topology Asymptotics
open scoped Classical
noncomputable section
namespace PrimePacking

def output (r N : ℕ) := rate r (cut N)

lemma limit_error : Tendsto (fun N => (2 + √(P N)) / P N) atTop (𝓝 0) := by
  have h : Tendsto (fun N => 2 / P N + (√(P N))⁻¹) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (P_div.inv_tendsto_atTop.const_mul 2).add
      (Real.tendsto_sqrt_atTop.comp P_div).inv_tendsto_atTop
  apply h.congr'
  filter_upwards [P_div.eventually (eventually_gt_atTop 0)] with n hn
  have hp : 0 < √(P n) := by positivity
  rw [add_div, inv_eq_one_div]
  congr 1
  exact (div_eq_div_iff hp.ne' hn.ne').mpr (by rw [one_mul, ← sq, Real.sq_sqrt hn.le])

theorem equiv (r : ℕ) (hr : 2 ≤ r) : Erdos538.maxMass r ~[atTop] output r := by
  symm
  apply isEquivalent_of_tendsto_one
  have h := limit_error
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h.const_sub 1 : Tendsto (fun N => 1 - (2 + √(P N)) / P N) atTop (𝓝 1))
    (by simpa using h.const_add 1 : Tendsto (fun N => 1 + (2 + √(P N)) / P N) atTop (𝓝 1)) ?_ ?_ <;>
    filter_upwards [P_div.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with N hp hn <;>
    have hm := hp.trans_le (lower N hr) <;>
    have hb : |output r N / Erdos538.maxMass r N - 1| ≤ (2 + √(P N)) / P N := by
      rw [div_sub_one hm.ne',abs_div,abs_of_pos hm]
      exact div_le_div₀ (by positivity) (error hr hn) hp (lower N hr)
  · rw [Pi.div_apply]; linarith [(abs_le.mp hb).1]
  · rw [Pi.div_apply]; linarith [(abs_le.mp hb).2]
end PrimePacking
end

/- # Log weights and two elementary finite sums -/
open Finset Filter Topology Asymptotics Real
open scoped Classical
noncomputable section
namespace PrimePacking

lemma pp {N p : ℕ} (hp : p ∈ primes N) : p.Prime ∧ p ≤ N :=
  ⟨(mem_filter.mp hp).2, Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)⟩

lemma two {N p : ℕ} (hp : p ∈ primes N) : (2:ℝ) ≤ p := by
  exact_mod_cast (pp hp).1.two_le

lemma telescope {N : ℕ} (f : ℕ → ℝ) (hf : ∀ p ∈ primes N,
    f p ≤ 1 / ((p : ℝ)-1) - 1 / (p:ℝ)) : ∑ p ∈ primes N, f p ≤ 1 := by
  let g (i : ℕ) := (1:ℝ) / (i+1 : ℝ)
  calc
    _ ≤ ∑ p ∈ primes N, (g (p-2) - g (p-2+1)) := by
      apply sum_le_sum
      intro p hp
      have h := (pp hp).1.two_le
      apply (hf p hp).trans
      simp only [g,Nat.cast_add,Nat.cast_sub h,Nat.cast_ofNat,Nat.cast_one]
      rw [show (p:ℝ)-2+1 = p-1 by ring,sub_add_cancel]
    _ ≤ ∑ i ∈ range N, (g i - g (i+1)) := by
      apply le_trans (le_of_eq (sum_image (f := fun i => g i - g (i+1))
        (s := primes N) (g := fun p => p-2) (by
          intro p hp q hq he
          have := (pp hp).1.two_le
          have := (pp hq).1.two_le
          change p - 2 = q - 2 at he
          omega)).symm)
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (by have := (pp hp).2; have := (pp hp).1.two_le; omega)
      intro i _ _
      simp only [g,Nat.cast_add,Nat.cast_one]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
    _ ≤ 1 := by rw [sum_range_sub']; simp [g]; positivity

lemma log_over_primes {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ primes N, log (p:ℝ) / p ≤ 2 * log N := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ primes N, 2 * ∑ i ∈ range N, (if p ∣ i+1 then log (p:ℝ) else 0) := by
      apply sum_le_sum
      intro p hp
      rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]
      have hp' := (pp hp).1.pos
      have hu : N ≤ 2 * (N / p) * p := by
        have h := Nat.lt_div_mul_add (a := N) hp'
        have h' := Nat.mul_le_mul_right p (Nat.div_pos (pp hp).2 hp')
        nlinarith
      have hq : (N:ℝ) / p ≤ 2 * ↑(N / p) := by
        rw [div_le_iff₀ (by positivity : (0:ℝ) < p)]
        exact_mod_cast hu
      convert mul_le_mul_of_nonneg_right hq (log_natCast_nonneg p) using 1 <;> ring
    _ ≤ 2 * ∑ _i ∈ range N, log (N:ℝ) := by
      rw [← mul_sum, sum_comm]
      gcongr with i hi
      rw [← sum_filter]
      let s := (primes N).filter (fun p => p ∣ i+1)
      have hs : s ⊆ (i+1).primeFactors := by
        intro p hp
        obtain ⟨ha,hb⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨(pp ha).1,hb,by omega⟩
      have hu : ∏ p ∈ s, p ≤ N := by
        have hd := Finset.prod_dvd_prod_of_subset s (i+1).primeFactors (fun i => i) hs
        exact (Nat.le_of_dvd (Nat.succ_pos i)
          (dvd_trans hd (Nat.prod_primeFactors_dvd _))).trans (mem_range.mp hi)
      have hp (p) (h : p ∈ s) : (0:ℝ) < p := by
        exact_mod_cast (Nat.mem_primeFactors.mp (hs h)).1.pos
      change ∑ p ∈ s, log (p:ℝ) ≤ _
      rw [← log_prod (fun p h => (hp p h).ne')]
      exact log_le_log (prod_pos hp) (by rw [← Nat.cast_prod]; exact_mod_cast hu)
    _ = _ := by simp; ring

end PrimePacking
end

/- # A finite product estimate by averaging the log of a squarefree number -/
open Finset Filter Topology Asymptotics Real
open scoped Classical
noncomputable section
namespace PrimePacking

def code (s : Finset ℕ) := ∏ p ∈ s, p
def invCode (s : Finset ℕ) := 1 / (code s : ℝ)

lemma code_pos {N : ℕ} {s : Finset ℕ} (h : s ⊆ primes N) : 0 < code s :=
  prod_pos fun _ hp => (pp (h hp)).1.pos

lemma meanLog {N : ℕ} {s : Finset ℕ} (h : s ⊆ primes N) :
    ∑ t ∈ s.powerset, invCode t * log (code t) =
    (∑ t ∈ s.powerset, invCode t) * ∑ p ∈ s, log (p:ℝ) / ((p:ℝ)+1) := by
  induction s using Finset.induction_on with
  | empty => simp [code]
  | @insert p s hp ih =>
    have hs := (insert_subset_iff.mp h).2
    have hpos := (pp (insert_subset_iff.mp h).1).1.pos
    have hstep (t) (ht : t ∈ s.powerset) : code (insert p t) = p * code t :=
      prod_insert (fun h' => hp (mem_powerset.mp ht h'))
    have he : ∑ t ∈ s.powerset, invCode (insert p t) * log (code (insert p t)) =
        (p:ℝ)⁻¹ * ((∑ t ∈ s.powerset, invCode t) * log p +
        ∑ t ∈ s.powerset, invCode t * log (code t)) := by
      rw [sum_mul, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro t ht
      have ht' := code_pos ((mem_powerset.mp ht).trans hs)
      rw [invCode, hstep _ ht, Nat.cast_mul, log_mul (by positivity) (by positivity)]
      simp only [invCode,one_div,mul_inv]
      ring
    have he' : ∑ t ∈ s.powerset, invCode (insert p t) =
        (p:ℝ)⁻¹ * ∑ t ∈ s.powerset, invCode t := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      simp [invCode,hstep _ ht, mul_comm]
    rw [sum_powerset_insert hp, sum_powerset_insert hp, he, he', ih hs, sum_insert hp]
    field_simp
    ring

lemma sq_free_bound {N : ℕ} (hn : 1 < N) :
    ∑ s ∈ (primes N).powerset, invCode s ≤ 2 * (1 + 4 * log N) := by
  have hl : 0 < log N := log_pos (by exact_mod_cast hn)
  let T := (primes N).powerset
  let G := T.filter fun s => code s ≤ N ^ 4
  have hlog : ∑ t ∈ T, invCode t * log (code t) ≤ (∑ t ∈ T, invCode t) * (2 * log N) := by
    rw [show T = _ from rfl, meanLog (Subset.refl (primes N))]
    apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => by unfold invCode; positivity)
    apply le_trans _ (log_over_primes hn.le)
    apply sum_le_sum
    intro p hp
    have h := (pp hp).1.pos
    exact div_le_div_of_nonneg_left (log_natCast_nonneg p) (by positivity) (by linarith)
  have hf (s) (h : s ∈ G) : (code s).primeFactors = s :=
    Nat.primeFactors_prod fun _ h' => (pp ((mem_powerset.mp (mem_filter.mp h).1) h')).1
  have hg : ∑ t ∈ G, invCode t ≤ 1 + 4 * log N := by
    calc
      _ = ∑ i ∈ G.image code, (1:ℝ)/i := by
        rw [sum_image (by
          intro s hs t ht he
          exact (hf _ hs).symm.trans ((congrArg Nat.primeFactors he).trans (hf _ ht)))]
        rfl
      _ ≤ ∑ i ∈ Icc 1 (N^4), (1:ℝ)/i := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro i hi
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
        obtain ⟨ht,hc⟩ := mem_filter.mp hs
        exact mem_Icc.mpr ⟨code_pos (mem_powerset.mp ht),hc⟩
      _ ≤ _ := by
        have hu := harmonic_le_one_add_log (N^4)
        rw [Nat.cast_pow,log_pow] at hu
        simpa [harmonic_eq_sum_Icc] using hu
  have hh : (∑ t ∈ T, invCode t) * (4 * log N) ≤
      (∑ t ∈ G, invCode t) * (4 * log N) + ∑ t ∈ T, invCode t * log (code t) := by
    unfold G
    rw [sum_mul, sum_mul, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro t _
    have ht : 0 ≤ invCode t := by unfold invCode; positivity
    split
    · exact le_add_of_nonneg_right (mul_nonneg ht (log_natCast_nonneg _))
    next h =>
      rw [zero_add]
      apply mul_le_mul_of_nonneg_left _ ht
      have h' : (N:ℝ)^4 ≤ code t := by exact_mod_cast (not_le.mp h).le
      have := log_le_log (by positivity) h'
      simpa [log_pow] using this
  change (∑ t ∈ T, invCode t) ≤ _
  apply le_of_mul_le_mul_left _ hl
  nlinarith [mul_le_mul_of_nonneg_left hg hl.le]

lemma mertens_upper {N : ℕ} (hn : 1 < N) :
    exp (P N) ≤ exp 1 * (2 * (1 + 4 * log N)) := by
  have h : P N ≤ 1 + ∑ p ∈ primes N, log (1 + 1 / (p:ℝ)) := by
    rw [← sub_le_iff_le_add, P, ← sum_sub_distrib]
    apply telescope
    intro p hp
    have h₂ := two hp
    have hx : (0:ℝ) < p := by linarith
    have hm : (0:ℝ) < p-1 := by linarith
    have hl := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 + 1 / (p:ℝ) by positivity))
    rw [log_inv] at hl
    apply (sub_le_sub_left (show 1 - (1 + 1 / (p:ℝ))⁻¹ ≤ log (1 + 1 / (p:ℝ)) by linarith) _).trans
    field_simp
    nlinarith
  apply (exp_le_exp.mpr h).trans
  rw [exp_add,exp_sum]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hx (p : ℕ) := exp_log (by positivity : 0 < 1 + 1 / (p:ℝ))
  simp_rw [hx]
  rw [prod_one_add]
  simpa [invCode,code] using sq_free_bound hn

end PrimePacking
end

/- # The generating function for the number of distinct prime factors -/
open Finset Filter Topology Asymptotics Real
open scoped Classical
noncomputable section
namespace PrimePacking

def moment (t : ℝ) (n : ℕ) : ℝ := t ^ n.primeFactors.card / n

lemma mult (t : ℝ) {m n : ℕ} (h : m.Coprime n) :
    moment t (m*n) = moment t m * moment t n := by
  by_cases hm : m = 0
  · simp [hm,moment]
  by_cases hn : n = 0
  · simp [hn,moment]
  rw [moment,Nat.primeFactors_mul hm hn,card_union_of_disjoint h.disjoint_primeFactors,
    pow_add,Nat.cast_mul, moment,moment,div_mul_div_comm]

lemma at_prime (t : ℝ) {p : ℕ} (hp : Nat.Prime p) :
    HasSum (fun i : ℕ => moment t (p^i)) (1 + t / ((p:ℝ) - 1)) := by
  have hx : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hn : (0:ℝ) < p := by linarith
  have h := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ (p:ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ hx)).mul_left (t / p)
  have hg : HasSum (fun i : ℕ => moment t (p^(i+1))) (t / ((p:ℝ)-1)) := by
    convert! h using 1
    · funext i
      rw [moment, Nat.primeFactors_prime_pow (Nat.succ_ne_zero i) hp, card_singleton,pow_one,Nat.cast_pow, pow_succ,inv_pow]
      ring
    · have hm : (0:ℝ) < p-1 := by linarith
      field_simp
  simpa [moment,add_comm] using (hasSum_nat_add_iff (f := fun i => moment t (p^i)) 1).mp hg

lemma rankin {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {A : Finset ℕ} {N : ℕ}
    (ha : A ⊆ Icc 1 N) : ∑ a ∈ A, moment t a ≤ exp (t * P N + 1) := by
  have hn (n : ℕ) : 0 ≤ moment t n := by unfold moment; positivity
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := moment t) (by simp [moment]) (mult t)
    (fun {_} hp => (at_prime t hp).summable.norm) (N+1)).2
  let u (a : A) : (N+1).smoothNumbers := ⟨a, by
    obtain ⟨x,y⟩ := mem_Icc.mp (ha a.property)
    exact Nat.mem_smoothNumbers_of_lt x (Nat.lt_succ_of_le y)⟩
  have hi : Function.Injective u := fun a b he => Subtype.ext (congrArg (fun x : (N+1).smoothNumbers => x.val) he)
  have hf : ∑ a ∈ A, moment t a ≤ ∏ p ∈ primes N, (1+t/((p:ℝ)-1)) := by
    have hh := h.summable.sum_le_tsum (univ.image u) (fun i _ => hn _)
    rw [sum_image hi.injOn,h.tsum_eq] at hh
    rw [← sum_attach, attach_eq_univ]
    apply hh.trans
    apply le_of_eq
    apply prod_congr rfl
    intro p hp
    exact (at_prime t (pp hp).1).tsum_eq
  have hu : ∑ p ∈ primes N, t / ((p:ℝ)-1) ≤ t * P N + 1 := by
    rw [← sub_le_iff_le_add',P,mul_sum,← sum_sub_distrib]
    apply telescope
    intro p hp
    have h₂ := two hp
    rw [show t / ((p:ℝ)-1) - t*(1/p) = t*(1/(p-1:ℝ) - 1/p) by ring]
    exact mul_le_of_le_one_left (sub_nonneg.mpr
      (one_div_le_one_div_of_le (by linarith) (by linarith))) ht'
  apply hf.trans
  apply le_trans _ (exp_le_exp.mpr hu)
  rw [exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    have h₂ := two hp
    have hm : (0:ℝ) < p-1 := by linarith
    positivity
  · intro p _
    rw [add_comm]
    exact add_one_le_exp _

lemma log_prime {N : ℕ} (hn : 1 < N) :
    log (log N) ≤ P N + 1 := by
  have h : log N ≤ exp (P N + 1) := by
    calc
      _ ≤ (harmonic N : ℝ) :=
        (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_succ _))).trans
          (log_add_one_le_harmonic N)
      _ ≤ _ := by
        simpa [harmonic_eq_sum_Icc, moment] using rankin (t := 1) zero_le_one le_rfl
          (Subset.refl (Icc 1 N))
  exact (log_le_iff_le_exp (log_pos (by exact_mod_cast hn))).mpr h

end PrimePacking
end

/- # Double counting cofactor pairs -/
open Finset Filter Topology Asymptotics Real
open scoped Classical
noncomputable section
namespace PrimePacking

def deg (N : ℕ) (A : Finset ℕ) (b : ℕ) : ℝ :=
  ∑ p ∈ primes N, if p*b ∈ A then (1:ℝ)/p else 0

def W (A : Finset ℕ) : ℝ := ∑ a ∈ A, (1 / (a:ℝ)) * (a.primeFactors.card : ℝ)

lemma transport {N : ℕ} {A : Finset ℕ} (ha : A ⊆ Icc 1 N) (f : ℕ → ℝ) :
    ∑ b ∈ Icc 1 N, (1 / (b:ℝ)) * deg N A b * f b =
    ∑ a ∈ A, (1 / (a:ℝ)) * ∑ p ∈ a.primeFactors, f (a/p) := by
  simp_rw [deg, ← sum_filter, mul_sum, sum_mul]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun t _ => ⟨t.2*t.1,t.2⟩) (fun t _ => ⟨t.1/t.2,t.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b,p⟩ ht
    obtain ⟨hb,hp⟩ := mem_sigma.mp ht
    obtain ⟨hp,hpb⟩ := mem_filter.mp hp
    have hn := (mem_Icc.mp (ha hpb)).1
    exact mem_sigma.mpr ⟨hpb,Nat.mem_primeFactors.mpr ⟨(pp hp).1,
      dvd_mul_right p b,Nat.ne_of_gt hn⟩⟩
  · rintro ⟨a,p⟩ ht
    obtain ⟨ha',hp⟩ := mem_sigma.mp ht
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hl,hu⟩ := mem_Icc.mp (ha ha')
    have hpa := Nat.le_of_dvd hl hd
    apply mem_sigma.mpr
    exact ⟨mem_Icc.mpr ⟨Nat.div_pos hpa hp.pos,(Nat.div_le_self _ _).trans hu⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hpa.trans hu)),hp⟩,
        by simpa only [Nat.mul_div_cancel' hd] using ha'⟩⟩
  · rintro ⟨b,p⟩ ht
    have hp := (pp (mem_filter.mp (mem_sigma.mp ht).2).1).1.pos
    simp only [Nat.mul_div_cancel_left b hp]
  · rintro ⟨a,p⟩ ht
    have hd := (Nat.mem_primeFactors.mp (mem_sigma.mp ht).2).2.1
    simp only [Nat.mul_div_cancel' hd]
  · rintro ⟨b,p⟩ ht
    have hp := (pp (mem_filter.mp (mem_sigma.mp ht).2).1).1.pos
    simp only [Nat.mul_div_cancel_left b hp,Nat.cast_mul]
    ring

lemma pair_limit {N r : ℕ} {A : Finset ℕ} (h : Erdos538.Admissible r N A)
    {a : ℕ} (ha : a ∈ A) {q : ℕ} (hq : q ∈ primes N) :
    #((a.primeFactors.filter fun p => q * (a/p) ∈ A).erase q) + 1 ≤ r := by
  let m := q*a
  let S := a.primeFactors.filter fun p => q * (a/p) ∈ A
  have hq' := (pp hq).1
  have hqm : q ≤ m := Nat.le_mul_of_pos_right _ (h.1 a ha).1
  have hr : (q,a) ∈ Erdos538.representations A m :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hqm),ha⟩,hq',rfl⟩
  let g := fun p => (p,q*(a/p))
  have hi : Function.Injective g := fun _ _ he => congrArg Prod.fst he
  have hs : insert (q,a) ((S.erase q).image g) ⊆ Erdos538.representations A m := by
    apply insert_subset_iff.mpr
    refine ⟨hr,?_⟩
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hp,hb⟩ := mem_filter.mp (mem_erase.mp hp).2
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have he : m = p * (q * (a/p)) := by
      rw [mul_left_comm p, Nat.mul_div_cancel' hd]
    have hpm : p ≤ m := he.symm ▸ Nat.le_mul_of_pos_right p (h.1 _ hb).1
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hpm),hb⟩,hp,he⟩
  have hn : (q,a) ∉ (S.erase q).image g := by
    intro hx
    obtain ⟨p,hp,he⟩ := mem_image.mp hx
    exact (mem_erase.mp hp).1 (congrArg Prod.fst he)
  have hu := (card_le_card hs).trans (h.2 m)
  rw [card_insert_of_notMem hn,card_image_of_injective _ hi] at hu
  exact hu

lemma diagonal (a K : ℕ) (hk : 1 ≤ K) :
    ∑ p ∈ a.primeFactors, (1:ℝ)/p ≤ K + a.primeFactors.card * (1/(K:ℝ)) := by
  have hd (p : ℕ) (hp : p ∈ a.primeFactors) :
      (1:ℝ)/p ≤ (if p < K then (1:ℝ) else 0) + 1/K := by
    split
    · have hx : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
      exact (one_div_le_one_div_of_le zero_lt_one hx).trans (by simp)
    next h =>
      rw [zero_add]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast not_lt.mp h)
  apply (sum_le_sum hd).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,mul_one]
  gcongr
  have hs : a.primeFactors.filter (· < K) ⊆ range K :=
    fun p hp => mem_range.mpr (mem_filter.mp hp).2
  simpa using card_le_card hs

lemma links {N r : ℕ} {A : Finset ℕ} (h : Erdos538.Admissible r N A) {a : ℕ} (ha : a ∈ A) :
    ∑ p ∈ a.primeFactors, deg N A (a / p) ≤
    (r-1:ℝ) * P N + ∑ p ∈ a.primeFactors, (1:ℝ)/p := by
  have hs : a.primeFactors ⊆ primes N := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hl,hu⟩ := h.1 _ ha
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hl hd).trans hu)),hp⟩
  have he : (primes N).filter (· ∈ a.primeFactors) = a.primeFactors := by
    ext
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h' => hs h'
  conv_rhs =>
    rhs
    rw [← he, sum_filter]
  simp only [deg]
  rw [sum_comm,P,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  let S := a.primeFactors.filter fun p => q * (a / p) ∈ A
  have hq' : (↑(S.erase q).card:ℝ) + 1 ≤ r := by exact_mod_cast pair_limit h ha hq
  have hc : (S.card:ℝ) ≤ (r-1:ℝ) + if q ∈ a.primeFactors then 1 else 0 := by
    split
    · have : (S.card:ℝ) ≤ (S.erase q).card + (1:ℝ) := by
        exact_mod_cast (show S.card ≤ (S.erase q).card + 1 from by
          rw [card_erase_eq_ite]; split <;> omega)
      linarith
    next hq0 =>
      rw [erase_eq_of_notMem (show q ∉ S from fun h' => hq0 (mem_filter.mp h').1)] at hq'
      linarith
  simpa only [add_mul,ite_mul,one_mul,zero_mul] using
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/(q:ℝ))
end PrimePacking
end

/- # The two moment inequalities -/
open Finset Filter Topology Asymptotics Real
open scoped Classical
noncomputable section
namespace PrimePacking

/-- Tangent-line form of the second moment inequality. -/
lemma second {N r : ℕ} {A : Finset ℕ} (h : Erdos538.Admissible r N A)
    (L : ℝ) {K : ℕ} (hk : 1 ≤ K) :
    (2*L-1/K) * W A ≤ L^2 * (1+log N) +
      (Erdos538.reciprocalMass A:ℝ) * ((r-1:ℝ)*P N + K) := by
  have ht : 2*L * W A ≤ L^2 * (1+log N) +
      ∑ a ∈ A, (1 / (a:ℝ)) * ∑ p ∈ a.primeFactors, deg N A (a/p) := by
    have hw : W A = ∑ b ∈ Icc 1 N, (1 / (b:ℝ)) * deg N A b * 1 := by
      rw [transport (in_box h) (fun _ => 1)]
      simp [W]
    have hh : ∑ b ∈ Icc 1 N, (1 / (b:ℝ)) ≤ 1 + log N := by
      simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log N
    rw [hw, ← transport (in_box h) (deg N A)]
    apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left hh (sq_nonneg L)) _)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro b _
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1/(b:ℝ)) (sq_nonneg (L-deg N A b))]
  have hg : (∑ a ∈ A, (1 / (a:ℝ)) * ∑ p ∈ a.primeFactors, deg N A (a/p)) ≤
      (Erdos538.reciprocalMass A:ℝ) * ((r-1:ℝ)*P N + K) + (1/(K:ℝ)) * W A := by
    rw [mass,W,sum_mul,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro a ha
    have hu := (links h ha).trans (add_le_add_right (diagonal a K hk) _)
    convert mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1/(a:ℝ)) using 1
    ring
  linarith

lemma rank_linear {u : ℝ} (hu : 0 < u) {A : Finset ℕ} {N : ℕ}
    (ha : A ⊆ Icc 1 N) :
    (1-2*u) * P N * (Erdos538.reciprocalMass A:ℝ) ≤ W A +
      exp ((1-u^2) * P N + 1) / u := by
  let y := (1-2*u) * P N
  have hf (a : ℕ) : (y - a.primeFactors.card) * (1 / (a:ℝ)) ≤
      exp (u*y) / u * moment (exp (-u)) a := by
    let z := (a.primeFactors.card:ℝ)
    have hl : u*(y-z) ≤ exp (u*y) * exp (-u) ^ a.primeFactors.card := by
      rw [← exp_nat_mul, ← exp_add, show u*y + a.primeFactors.card*(-u) = u*(y-z) by
        unfold z; ring]
      linarith [add_one_le_exp (u*(y-z))]
    have he : (y-z) ≤ exp (u*y) / u * exp (-u) ^ a.primeFactors.card := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hu, mul_comm (y-z)]
      exact hl
    unfold moment
    convert! mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1/(a:ℝ)) using 1
    ring
  have hsum := sum_le_sum (s := A) (fun a _ => hf a)
  rw [← mul_sum, show (∑ a ∈ A, (y - a.primeFactors.card) * (1 / (a:ℝ))) =
      y * (Erdos538.reciprocalMass A:ℝ) - W A by
      rw [mass,W,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring] at hsum
  have ht : exp (-u) ≤ 1 - u + u^2 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    have hp : 0 ≤ 1 - u + u^2 := by nlinarith [sq_nonneg (u-1/2)]
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp u) hp,pow_pos hu 3]
  have hq := rankin (exp_pos (-u)).le (exp_le_one_iff.mpr (by linarith)) ha
  have ht' : u*y + (exp (-u)*P N + 1) ≤ (1-u^2)*P N + 1 := by
    unfold y
    nlinarith [mul_le_mul_of_nonneg_right ht (by unfold P; positivity : 0 ≤ P N)]
  rw [← sub_le_iff_le_add']
  apply hsum.trans
  apply (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ exp (u*y)/u)).trans
  rw [div_mul_eq_mul_div, ← exp_add]
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr ht') hu.le

end PrimePacking
end

/- # Upper coefficient for the asymptotic -/
open Finset Filter Topology Asymptotics Real
open scoped Classical
noncomputable section
namespace PrimePacking

def slope (L u : ℝ) := (2*L-u)*(1-2*u)-L

def decay (u : ℝ) (N : ℕ) := 8 * exp 2 * (exp (u^2 * P N))⁻¹ / u

lemma decays {u : ℝ} (hu : 0 < u) : Tendsto (decay u) atTop (𝓝 0) := by
  have he := tendsto_exp_atTop.comp (P_div.const_mul_atTop (pow_pos hu 2))
  unfold decay
  change Tendsto (fun n => 8 * exp 2 * (exp (u^2 * P n))⁻¹ / u) _ _
  simpa! [decay,Function.comp_def] using
    (he.inv_tendsto_atTop.const_mul (8 * exp 2)).div_const u

lemma rem_bound {u : ℝ} (hu : 0 < u) {N : ℕ} (hn : 1 < N) :
    exp ((1-u^2)*P N + 1) / u ≤ decay u N * (1 + log N) := by
  have hl := log_natCast_nonneg N
  have hm : exp (P N) ≤ exp 1 * (8 * (1 + log N)) :=
    (mertens_upper hn).trans (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le)
  rw [show (1-u^2)*P N + 1 = 1 + (P N - u^2 * P N) by ring,exp_add,exp_sub]
  calc
    _ ≤ exp 1 * (exp 1 * (8 * (1 + log N)) / exp (u^2 * P N)) / u := by gcongr
    _ = _ := by
      rw [decay,show (2:ℝ) = 1 + 1 by norm_num,exp_add]
      ring

lemma master {r N K : ℕ} (hr : 2 ≤ r) (hn : 1 < N) (hk : 1 ≤ K)
    (L u : ℝ) (hL : L = r-1) (hu : u = 1/K) :
    Erdos538.maxMass r N * (slope L u * P N - K) ≤
      (L^2 + (2*L-u)*decay u N) * (1+log N) := by
  obtain ⟨A,hA,he,_⟩ := realized r N
  have hp : 0 < u := by rw [hu]; positivity
  have hl : 1 ≤ L := by rw [hL]; have : (2:ℝ) ≤ r := (by exact_mod_cast hr); linarith
  have hq : u ≤ 1 := by rw [hu,one_div]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  have hi := rank_linear hp (in_box hA)
  have he' := mul_le_mul_of_nonneg_left
    (hi.trans (add_le_add_right (rem_bound hp hn) _)) (by linarith : 0 ≤ 2*L-u)
  have hf := second hA L hk
  rw [← hu,← hL] at hf
  rw [← he, slope]
  linarith only [he',hf]

lemma parameters {L ε : ℝ} (hL : 1 ≤ L) (he : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ L^2 < (L+ε)*slope L (1/(K:ℝ)) := by
  have ht : Tendsto (fun K : ℕ => 1/(K:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]; exact (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hh : Tendsto (fun K : ℕ => (L+ε)*slope L (1/(K:ℝ))) atTop (𝓝 ((L+ε)*L)) := by
    have hh := (((ht.const_sub (2*L)).mul ((ht.const_mul 2).const_sub 1)).sub_const L).const_mul (L+ε)
    simpa [slope,show 2*L-L = L by ring] using hh
  exact ((eventually_ge_atTop 1).and
    (hh.eventually (lt_mem_nhds (by nlinarith : L^2 < (L+ε)*L)))).exists

lemma eventual_margin {L ε u : ℝ} (hu : 0 < u) (K : ℕ)
    (h : L^2 < (L+ε)*slope L u) :
    ∀ᶠ N : ℕ in atTop,
      (L^2+(2*L-u)*decay u N)*(1/log N + 1)*(1+1/P N) <
        (L+ε)*(slope L u - K / P N) := by
  have hp : Tendsto (fun N => 1 / P N) atTop (𝓝 0) := by simp only [one_div]; exact P_div.inv_tendsto_atTop
  have hl : Tendsto (fun N : ℕ => 1 / log N) atTop (𝓝 0) := by
    simp only [one_div]; exact (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hlhs := ((((decays hu).const_mul (2*L-u)).const_add (L^2)).mul (hl.add_const 1)).mul
      (hp.const_add 1)
  have hrhs := ((hp.const_mul (K:ℝ)).const_sub (slope L u)).const_mul (L+ε)
  simpa only [mul_one_div] using hlhs.eventually_lt hrhs (by simpa! using h)

theorem coefficient (r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Erdos538.maxMass r N * log (log N) ≤ (r-1+ε : ℝ) * log N := by
  let L := (r:ℝ)-1
  have hl : 1 ≤ L := by have : (2:ℝ) ≤ r := (by exact_mod_cast hr); unfold L; linarith
  obtain ⟨K,hk,hk'⟩ := parameters hl he
  let u := 1 / (K:ℝ)
  have hu : 0 < u := by unfold u; positivity
  have hs : 0 < slope L u := pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg _) hk')
    (by linarith : 0 ≤ L+ε)
  filter_upwards [eventual_margin hu K hk', eventually_gt_atTop 1,
    P_div.eventually (eventually_gt_atTop ((K:ℝ)/slope L u))] with N hm hn hp
  have hlog : 0 < log N := log_pos (by exact_mod_cast hn)
  have hp' : 0 < P N := (by positivity : 0 < (K:ℝ)/slope L u).trans hp
  have hpos : 0 < slope L u * P N - K := by
    rw [sub_pos,mul_comm]
    exact (div_lt_iff₀ hs).mp hp
  have h' : (L^2+(2*L-u)*decay u N)*(1+log N)*(P N+1) <
      (L+ε)*log N*(slope L u * P N - K) := by
    field_simp at hm
    linarith only [hm]
  have hb := master hr hn hk L u rfl rfl
  apply (mul_le_mul_of_nonneg_left (log_prime hn) (hp'.le.trans (lower N hr))).trans
  apply le_of_mul_le_mul_right _ hpos
  change _ ≤ (L+ε)*log N * _
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ P N+1), h']

end PrimePacking
end


noncomputable def OMA.answer : ℕ → ℕ → ℝ := PrimePacking.output

theorem OMA.solution : Erdos538.erdos_538.answer = OMA.answer →
    type_of% @Erdos538.erdos_538 := by
  intro h
  rw [h]
  exact PrimePacking.equiv
