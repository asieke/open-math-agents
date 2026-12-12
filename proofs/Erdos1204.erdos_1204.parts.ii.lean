import FormalConjectures.ErdosProblems.«1204»

/-!
# A dyadic partition function for admissible tuples

Sieve [0,k³] by each shift of the reduced residues modulo P = k#.
For each resulting list S use the coefficient of T^k in

    ∏ (1 + 2^(-s) T),   s ∈ S.

Sum the coefficients over the period. The negative binary logarithm,
rounded by taking the binary order of the integer part of the reciprocal,
then divided by k, estimates B(k) from below with error at most 3.
This does not evaluate the conjectural leading constant.

The coefficient recursion peels off the first occupied position. Its
states can be tabulated on suffixes. A geometric series bounds the
entropy cost of each step independently of the length of the list.
The CRT arguments use the same method as our Erdos687 submission.
-/

open Finset Filter Asymptotics
namespace TupleSieve

def coeff : ℕ → Finset ℕ → ℚ
  | 0, _ => 1
  | k+1, S => ∑ i ∈ S, (1/2:ℚ)^i * coeff k (S.filter (i < ·))

def pool (k a : ℕ) := (range (k^3+1)).filter fun t => (a+t).Coprime (primorial k)
def total (k : ℕ) := ∑ a ∈ range (primorial k), coeff k (pool k a)
def order (k : ℕ) := Nat.log 2 ⌊(total k)⁻¹⌋₊

lemma admissible {k : ℕ} {S : Finset ℕ} (hS : #S = k)
    (h : ∀ p ≤ k, Nat.Prime p → ∃ r : ZMod p, ∀ t ∈ S, (t : ZMod p) ≠ r) :
    Erdos1204.IsAdmissible S := by
  intro p hp
  by_cases hl : p ≤ k
  · exact h p hl hp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc : #(S.image fun t : ℕ => (t:ZMod p)) < #(univ : Finset (ZMod p)) := by
    rw [card_univ,ZMod.card]
    exact card_image_le.trans_lt (by omega)
  obtain ⟨r,_,hr⟩ := exists_mem_notMem_of_card_lt_card hc
  exact ⟨r,fun t ht he => hr (mem_image.mpr ⟨t,ht,he⟩)⟩

/-- A finite elementary sieve. At modulus j+1 drop a least occupied class. -/
lemma thin (S : Finset ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ T ⊆ S, #S ≤ j * #T ∧
      ∀ p ≤ j, Nat.Prime p → ∃ r : ZMod p, ∀ t ∈ T, (t : ZMod p) ≠ r := by
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨S,Subset.rfl,by simp,fun p hp h => ?_⟩
    have := h.two_le
    omega
  | succ j hj ih =>
    obtain ⟨T,hT,ht,hp⟩ := ih
    have hc : #T < #(univ : Finset (ZMod (j+1))) * (#T / (j+1) + 1) := by
      rw [card_univ,ZMod.card,mul_comm]
      exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
    obtain ⟨r,_,hr⟩ := exists_card_fiber_lt_of_card_lt_mul
      (f:=fun n : ℕ => (n:ZMod (j+1))) hc
    let U := T.filter fun t : ℕ => (t : ZMod (j+1)) ≠ r
    have hu : U ⊆ T := filter_subset _ _
    refine ⟨U,hu.trans hT,?_,?_⟩
    · let c := #(T.filter fun t : ℕ => (t : ZMod (j+1)) = r)
      have hc1 : c * (j+1) ≤ #T :=
        (Nat.le_div_iff_mul_le (by omega)).mp (Nat.le_of_lt_succ hr)
      have hc2 : c + #U = #T := card_filter_add_card_filter_not _
      nlinarith
    · intro p hpl hpr
      by_cases e : p = j+1
      · subst p
        exact ⟨r,fun t h => (mem_filter.mp h).2⟩
      obtain ⟨s,hs⟩ := hp p (by omega) hpr
      exact ⟨s,fun t h => hs t (hu h)⟩

lemma initial {k : ℕ} (hk : 0 < k) :
    ∃ S : Finset ℕ, #S = k ∧ Erdos1204.IsAdmissible S ∧ ∑ t ∈ S, t ≤ k^3 := by
  obtain ⟨T,hT,ht,hp⟩ := thin (range (k*k)) hk
  rw [card_range] at ht
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (Nat.le_of_mul_le_mul_left ht hk)
  refine ⟨S,hs,admissible hs ?_,?_⟩
  · intro p hpl hpr
    obtain ⟨r,hr⟩ := hp p hpl hpr
    exact ⟨r,fun t h => hr t (hS h)⟩
  · calc
      _ ≤ ∑ _t ∈ S, k*k := sum_le_sum fun _ h => (mem_range.mp (hT (hS h))).le
      _ = _ := by rw [sum_const,smul_eq_mul,hs]; ring

lemma optimal {k : ℕ} (hk : 0 < k) :
    ∃ S : Finset ℕ, #S = k ∧ Erdos1204.IsAdmissible S ∧
      (∑ t ∈ S, t) = Erdos1204.minSum k ∧ Erdos1204.minSum k ≤ k^3 := by
  obtain ⟨T,hT,ht,hu⟩ := initial hk
  let D := {s : ℕ | ∃ S : Finset ℕ, #S = k ∧ Erdos1204.IsAdmissible S ∧ ∑ t ∈ S, t = s}
  have hD : ∑ t ∈ T, t ∈ D := ⟨T,hT,ht,rfl⟩
  obtain ⟨S,hS,hs,e⟩ := Nat.sInf_mem (s:=D) ⟨_,hD⟩
  exact ⟨S,hS,hs,e,(Nat.sInf_le hD).trans hu⟩

lemma pool_admissible {k a : ℕ} {S : Finset ℕ} (hS : #S = k) (h : S ⊆ pool k a) :
    Erdos1204.IsAdmissible S := by
  apply admissible hS
  intro p hpl hp
  refine ⟨-(a:ZMod p),fun t ht e => ?_⟩
  have hd : p ∣ a+t := (ZMod.natCast_eq_zero_iff _ _).mp (by simp [e])
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,hp.dvd_primorial_iff.mpr hpl⟩
    (mem_filter.mp (h ht)).2

lemma place {S : Finset ℕ} {k : ℕ} (hs : Erdos1204.IsAdmissible S)
    (hc : ∑ t ∈ S, t ≤ k^3) : ∃ a < primorial k, S ⊆ pool k a := by
  classical
  choose r hr using hs
  let P := (range (k+1)).filter Nat.Prime
  have nz : ∀ p ∈ P, (fun p : ℕ => p) p ≠ 0 := fun p h => (mem_filter.mp h).2.ne_zero
  have pp : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime fun p : ℕ => p) :=
    fun _ hi _ hj h => (Nat.coprime_primes (mem_filter.mp hi).2 (mem_filter.mp hj).2).mpr h
  let neg (p : ℕ) := if hp : p.Prime then (-(r p hp)).val else 0
  let a := Nat.chineseRemainderOfFinset neg (fun p => p) P nz pp
  refine ⟨a.val,Nat.chineseRemainderOfFinset_lt_prod _ _ nz pp,fun t ht => mem_filter.mpr ⟨?_,?_⟩⟩
  · exact mem_range.mpr (Nat.lt_succ_of_le ((single_le_sum (f:=id)
      (fun _ _ => Nat.zero_le _) ht).trans hc))
  · by_contra hn
    obtain ⟨p,hp,hd,hP⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have : NeZero p := ⟨hp.ne_zero⟩
    have hl := hp.dvd_primorial_iff.mp hP
    have hmem : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
    have eq : (a.val : ZMod p) = -(r p hp) := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (a.property p hmem)]
      simp [neg,hp]
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add,eq,neg_add_eq_zero] at h0
    exact hr p hp t ht h0.symm

lemma coeff_nonneg (k : ℕ) (S : Finset ℕ) : 0 ≤ coeff k S := by
  induction k generalizing S with
  | zero => simp [coeff]
  | succ k ih =>
    rw [coeff]
    exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (ih _)

lemma coeff_lower (k : ℕ) {S T : Finset ℕ} (h : T ⊆ S) (ht : #T = k) :
    (1/2:ℚ)^(∑ t ∈ T, t) ≤ coeff k S := by
  induction k generalizing S T with
  | zero =>
    have := Finset.card_eq_zero.mp ht
    simp [this,coeff]
  | succ k ih =>
    have hT : T.Nonempty := card_pos.mp (by omega)
    let b := T.min' hT
    have hb : b ∈ T := T.min'_mem _
    have hs : T.erase b ⊆ S.filter (b < ·) := fun t he =>
      mem_filter.mpr ⟨h (mem_erase.mp he).2,T.min'_lt_of_mem_erase_min' _ he⟩
    have hl := ih hs (by rw [card_erase_of_mem hb,ht];omega)
    rw [coeff,← add_sum_erase T (fun t => t) hb,pow_add]
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
      (single_le_sum (f:=fun i => (1/2:ℚ)^i * coeff k (S.filter (i < ·)))
        (fun _ _ => mul_nonneg (by positivity) (coeff_nonneg _ _)) (h hb))

lemma geom {S : Finset ℕ} {b : ℕ} (h : ∀ i ∈ S, b ≤ i) :
    ∑ i ∈ S, (1/2:ℚ)^i ≤ 2 * (1/2:ℚ)^b := by
  by_cases hs : S.Nonempty
  · let m := S.min' hs
    have hm : m ∈ S := S.min'_mem _
    have h₁ : ∀ i ∈ S.erase m, m+1 ≤ i := fun _ hi => S.min'_lt_of_mem_erase_min' _ hi
    have h₂ := geom h₁
    rw [pow_succ] at h₂
    have h₃ : (1/2:ℚ)^m ≤ (1/2:ℚ)^b :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (h m hm)
    rw [← add_sum_erase S _ hm]
    linarith only [h₂,h₃]
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  positivity
termination_by #S
decreasing_by exact card_lt_card (erase_ssubset hm)

lemma coeff_upper (k : ℕ) {S : Finset ℕ} {m : ℕ}
    (h : ∀ T ⊆ S, #T = k → m ≤ ∑ t ∈ T, t) :
    coeff k S ≤ 2^k * (1/2:ℚ)^m := by
  induction k generalizing S m with
  | zero =>
    have he := h ∅ (empty_subset _) rfl
    simp at he
    simp [coeff,he]
  | succ k ih =>
    by_cases hs : S.Nonempty
    · let b := S.min' hs
      have hb : b ∈ S := S.min'_mem _
      have hb' : ∀ i ∈ S, b ≤ i := fun i hi => S.min'_le i hi
      have hu (i : ℕ) (hi : i ∈ S) :
          coeff k (S.filter (i < ·)) ≤ 2^k * (1/2:ℚ)^(m-b) := by
        apply ih
        intro T hT ht
        have hn : b ∉ T := fun he => not_lt_of_ge (hb' i hi) (mem_filter.mp (hT he)).2
        have hh := h (insert b T) (insert_subset hb (hT.trans (filter_subset _ _)))
          (by rw [card_insert_of_notMem hn,ht])
        rw [sum_insert hn] at hh
        omega
      calc
        _ ≤ ∑ i ∈ S, (1/2:ℚ)^i * (2^k * (1/2:ℚ)^(m-b)) := by
          rw [coeff]
          exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hu i hi) (by positivity)
        _ ≤ (2 * (1/2:ℚ)^b) * (2^k * (1/2:ℚ)^(m-b)) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (geom hb') (by positivity)
        _ = 2^(k+1) * (1/2:ℚ)^(b+(m-b)) := by rw [pow_add,pow_add];ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
          (by norm_num) (by norm_num) (by omega)) (by positivity)
    rw [not_nonempty_iff_eq_empty.mp hs,coeff,sum_empty]
    positivity

theorem total_bounds {k : ℕ} (hk : 0 < k) :
    (1/2:ℚ)^Erdos1204.minSum k ≤ total k ∧
      total k ≤ 2^(3*k) * (1/2:ℚ)^Erdos1204.minSum k := by
  obtain ⟨S,hs,had,e,hu⟩ := optimal hk
  obtain ⟨a,ha,hS⟩ := place had (e.le.trans hu)
  constructor
  · rw [← e]
    exact (coeff_lower _ hS hs).trans (single_le_sum (f:=fun b => coeff k (pool k b))
      (fun _ _ => coeff_nonneg _ _) (mem_range.mpr ha))
  calc
    _ ≤ ∑ _a ∈ range (primorial k), 2^k * (1/2:ℚ)^Erdos1204.minSum k :=
      sum_le_sum fun _ _ => coeff_upper _ fun T hT h =>
        Nat.sInf_le ⟨T,h,pool_admissible h hT,rfl⟩
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [show 3*k = 2*k+k by omega,pow_add,pow_mul,show (2:ℚ)^2=4 by norm_num]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast primorial_le_four_pow k) (by positivity)

theorem error {k : ℕ} (hk : 0 < k) :
    order k ≤ Erdos1204.minSum k ∧ Erdos1204.minSum k ≤ order k + 3*k := by
  obtain ⟨hl,hu⟩ := total_bounds hk
  have hp : 0 < total k := lt_of_lt_of_le (by positivity) hl
  constructor
  · have h : ⌊(total k)⁻¹⌋₊ ≤ 2^Erdos1204.minSum k := by
      apply Nat.floor_le_of_le
      have := one_div_le_one_div_of_le (by positivity) hl
      simpa [one_div] using this
    have hh := Nat.log_mono_right (b:=2) h
    rw [Nat.log_pow (by decide)] at hh
    exact hh
  by_cases hm : 3*k ≤ Erdos1204.minSum k
  · have h : (2:ℚ)^(Erdos1204.minSum k - 3*k) ≤ (total k)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hp]
      refine hu.trans (le_of_eq ?_)
      rw [one_div,inv_pow,pow_sub₀ _ (by norm_num) hm]
      field_simp
    have hh : Erdos1204.minSum k - 3*k ≤ order k := by
      apply Nat.le_log_of_pow_le (by decide)
      apply Nat.le_floor
      push_cast
      exact h
    omega
  omega

lemma triangular (S : Finset ℕ) : #S * (#S-1) ≤ 2 * ∑ t ∈ S, t := by
  by_cases hs : S.Nonempty
  · let b := S.max' hs
    have hb : b ∈ S := S.max'_mem _
    have hmax : #S ≤ b+1 := by
      rw [← card_range (b+1)]
      exact card_le_card fun i hi => mem_range.mpr (Nat.lt_succ_of_le (S.le_max' i hi))
    have ih := triangular (S.erase b)
    rw [card_erase_of_mem hb] at ih
    rw [← add_sum_erase S _ hb]
    by_cases h : #S ≤ 1
    · rw [Nat.sub_eq_zero_of_le h,mul_zero]
      exact Nat.zero_le _
    have e : #S - 1 - 1 + 2 = #S := by omega
    have prod_eq : (#S - 1) * (#S - 1 - 1 + 2) = (#S - 1) * #S := congrArg _ e
    have he : #S-1 ≤ b := by omega
    linarith only [ih,prod_eq,he]
  simp [not_nonempty_iff_eq_empty.mp hs]
termination_by #S
decreasing_by exact card_lt_card (erase_ssubset hb)

lemma linear {k : ℕ} (hk : 0 < k) : k * (k-1) ≤ 2 * Erdos1204.minSum k := by
  obtain ⟨S,hs,_,e,_⟩ := optimal hk
  simpa [hs,e] using triangular S

end TupleSieve

noncomputable def OMA.answer : ℕ → ℝ := fun k => (TupleSieve.order k : ℝ) / k

theorem OMA.solution : Erdos1204.erdos_1204.parts.ii.answer = OMA.answer →
    type_of% @Erdos1204.erdos_1204.parts.ii := by
  intro h
  rw [h]
  apply Asymptotics.IsEquivalent.symm
  refine isLittleO_iff.mpr ?_
  intro c hc
  filter_upwards [eventually_ge_atTop (⌈6/c⌉₊+1)] with k hk
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hq : 6/c ≤ ((k-1:ℕ):ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (show ⌈6/c⌉₊ ≤ k-1 by omega))
  rw [div_le_iff₀ hc] at hq
  have ht : (k:ℝ) * ((k-1:ℕ):ℝ) ≤ 2 * Erdos1204.minSum k := by
    exact_mod_cast TupleSieve.linear hk0
  obtain ⟨hl,hu⟩ := TupleSieve.error hk0
  have hl' : (TupleSieve.order k:ℝ) ≤ Erdos1204.minSum k := by exact_mod_cast hl
  have hu' : (Erdos1204.minSum k:ℝ) ≤ TupleSieve.order k + 3 * (k:ℝ) := by exact_mod_cast hu
  simp only [Pi.sub_apply, OMA.answer, Erdos1204.B, Real.norm_eq_abs, ← sub_div, abs_div,
    abs_of_pos hk', abs_of_nonneg (show (0:ℝ) ≤ Erdos1204.minSum k by positivity),
    abs_of_nonpos (sub_nonpos.mpr hl'), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hk'.le
  linarith only [hu',mul_le_mul_of_nonneg_left hq hk'.le,mul_le_mul_of_nonneg_left ht hc.le]
