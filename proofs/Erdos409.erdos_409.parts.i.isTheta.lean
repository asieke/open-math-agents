import FormalConjectures.ErdosProblems.«409»
import Mathlib

/-!
# The totient-plus-one map by capped changes in integer square roots

For every composite n > 6 we prove

    φ(n)+2 < floor(sqrt(n+1))².

The shift inside the square root handles the extremal product of twin
primes. The resulting hitting time bound is floor(sqrt(n+1)) - 1 for n ≥ 2.

We also prove a growth reduction. The total count outside semiprimes
p ≤ q < min(p²,K²p) is at most 4∛n + (2/K)√n for each integer K ≥ 2.
Thus sub-square-root growth is equivalent to sub-square-root counts
for these balanced semiprimes for every fixed K. We do not assume
unboundedness of the orbit lengths.

Use an arithmetic jump table on the distinct totient images, of width o(N)
for arguments up to N. At each doubling scale take r successive differences
of an integer potential. Clip each change to the length of its interval.
There is no prime test or minimization over times in this formula. Its
multiplicative guarantee c ≤ A ≤ (1+1/r)c also holds at zeros.
The probe count assumes the table is shared and already tabulated.
It is not a runtime bound on direct recursive evaluation.
-/

open Finset Filter
open scoped Asymptotics Topology

namespace TotientMesh

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos409.erdos_409.parts.i.isBigO.lean#L15-L25 (via LTS Wiki)
lemma totient_add_quot_le (p q : ℕ) (hp : p.Prime) : (p * q).totient + q ≤ p * q := by
  induction q using Nat.strong_induction_on with | _ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    by_cases hd : p ∣ q
    · obtain ⟨r, rfl⟩ := hd
      rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p r), ← Nat.mul_add]
      exact Nat.mul_le_mul_left p (ih r (by nlinarith [hp.two_le]))
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      have := Nat.mul_le_mul_left (p - 1) (Nat.totient_le q)
      have := hp.pos; nlinarith [show (p - 1 + 1) * q = p * q by rw [Nat.sub_add_cancel this]]

def jump (n : ℕ) := n.totient + 1

lemma jump_range {n : ℕ} (hn : 2 ≤ n) : 2 ≤ jump n ∧ jump n ≤ n := by
  have hp := Nat.totient_pos.mpr (show 0 < n by omega)
  have hl := Nat.totient_lt n hn
  unfold jump
  omega

lemma jump_prime {n : ℕ} (hp : n.Prime) : jump n = n := by
  rw [jump,Nat.totient_prime hp,Nat.sub_add_cancel hp.pos]

/-- The upper two integer sum levels are essential. At the very top
the only remaining possible discriminant would be 8. -/
lemma two_factors {p q j : ℕ} (hp : 2 ≤ p) (hq : p ≤ q) (hj : 3 ≤ j)
    (hh : p*q+1 < (j+1)^2) : (p-1)*(q-1)+2 < j^2 := by
  by_contra! h
  have hlow : j^2+p+q ≤ p*q+3 := by
    have e : (p-1)*(q-1)+p+q = p*q+1 := by
      zify [show 1 ≤ p by omega,show 1 ≤ q by omega]
      ring
    omega
  have hsum : p+q ≤ 2*j+2 := by nlinarith only [hlow,hh]
  by_cases h1 : p+q ≤ 2*j
  · have h2 := Nat.pow_le_pow_left h1 2
    zify at h2 hp hq hlow
    linarith only [h2,hp,hq,hlow,sq_nonneg ((p:ℤ)-q)]
  by_cases h2 : p+q = 2*j+1
  · have h3 := congrArg (fun a : ℕ ↦ a^2) h2
    zify at h2 h3 hlow hj
    linarith only [h2,h3,hlow,hj,sq_nonneg ((p:ℤ)-q)]
  have h3 : p+q = 2*j+2 := by omega
  have h4 : p*q+2 = (j+1)^2 := by nlinarith only [h3,hlow,hh]
  have hd : ((q:ℤ)-p)^2 = 8 := by
    have h5 := congrArg (fun a : ℕ ↦ a^2) h3
    zify at h5 h4
    linarith only [h5,h4]
  rcases le_or_gt q (p+2) with h5 | h5
  · have h6 : (0:ℤ) ≤ (q:ℤ)-p := by omega
    have h7 : (q:ℤ)-p ≤ 2 := by omega
    nlinarith only [hd,h6,h7]
  · have h6 : (3:ℤ) ≤ (q:ℤ)-p := by omega
    nlinarith only [hd,h6]

lemma repeated_factor {p q j : ℕ} (hbig : 4*p ≤ q) (hj : 3 ≤ j)
    (hh : p*q+1 < (j+1)^2) (hφ : (p*q).totient + q ≤ p*q) :
    (p*q).totient+2 < j^2 := by
  by_contra! h
  have hq : q ≤ 2*j+1 := by nlinarith
  have hq2 : 4*(p*q) ≤ q^2 := by nlinarith [Nat.mul_le_mul_right q hbig]
  have hq3 : q^2 + 9 ≤ 4*j^2 + 4*q := by
    zify at hq hj ⊢
    nlinarith [show (0:ℤ) ≤ q by positivity]
  omega

lemma square_descent {n : ℕ} (hn : 8 ≤ n) (hc : ¬n.Prime) :
    (jump n+1).sqrt < (n+1).sqrt := by
  let j := (n+1).sqrt
  have hj : 3 ≤ j := Nat.le_sqrt'.mpr (by omega)
  have hh : n+1 < (j+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,hq⟩ : p ∣ n := Nat.minFac_dvd n
  have hpq : p ≤ q := by
    have hs : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
    rw [hq,pow_two] at hs
    exact Nat.le_of_mul_le_mul_left hs hp.pos
  change (n.totient+2).sqrt < j
  rw [Nat.sqrt_lt',hq]
  rw [hq] at hh
  by_cases hd : p ∣ q
  · by_cases hsame : p = q
    · subst q
      have h3 : 3 ≤ p := by nlinarith [hp.two_le]
      have hjp : p ≤ j := Nat.le_sqrt'.mpr (by rw [hq,pow_two]; omega)
      have hl := totient_add_quot_le p p hp
      nlinarith
    obtain ⟨r,hr⟩ := hd
    have hr2 : 2 ≤ r := by
      by_contra! h
      interval_cases r <;> simp_all
    have hpr : p ≤ r := Nat.minFac_le_of_dvd hr2 (hq ▸
      (show r ∣ p*q by rw [hr]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _))
    by_cases hb : 4 ≤ r
    · exact repeated_factor (by rw [hr]; nlinarith) hj hh (totient_add_quot_le p q hp)
    · have hp2 := hp.two_le
      have hc' : p*q = 8 ∨ p*q = 12 ∨ p*q = 27 := by
        rw [hr]
        interval_cases r <;> interval_cases p <;> norm_num
      have hjs : p*q+1 < (j+1)^2 := hh
      rcases hc' with h | h | h <;> rw [h] at hjs ⊢
      · exact lt_of_lt_of_le (by decide : Nat.totient 8 + 2 < 3^2) (Nat.pow_le_pow_left hj _)
      · exact lt_of_lt_of_le (by decide : Nat.totient 12 + 2 < 3^2) (Nat.pow_le_pow_left hj _)
      · have h5 : 5 ≤ j := Nat.le_sqrt'.mpr (by rw [hq,h]; decide)
        exact lt_of_lt_of_le (by decide : Nat.totient 27 + 2 < 5^2) (Nat.pow_le_pow_left h5 _)
  · have hqφ := Nat.totient_lt q (hp.two_le.trans hpq)
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega : q.totient ≤ q-1)) _)
      (two_factors hp.two_le hpq hj hh)

def level (n : ℕ) := if n = 3 then 0 else (n+1).sqrt-1

theorem falls {n : ℕ} (hn : 2 ≤ n) (hc : ¬n.Prime) :
    level (jump n) < level n := by
  by_cases h : 8 ≤ n
  · have hl := square_descent h hc
    have h3 : 3 ≤ (n+1).sqrt := Nat.le_sqrt'.mpr (by omega)
    unfold level
    split_ifs <;> omega
  · have hsmall : n = 4 ∨ n = 6 := by
      interval_cases n <;> first | exact False.elim (hc (by decide)) | omega
    have ht : jump n = 3 := by rcases hsmall with rfl | rfl <;> decide
    have hl : 2 ≤ (n+1).sqrt := Nat.le_sqrt'.mpr (by omega)
    rw [ht]
    unfold level
    split_ifs <;> omega

def Counts (c : ℕ → ℕ) : Prop :=
  ∀ n > 0, IsLeast {i | (jump^[i] n).Prime} (c n)

lemma stops {c : ℕ → ℕ} (h : Counts c) {n : ℕ} (hp : n.Prime) : c n = 0 :=
  Nat.eq_zero_of_le_zero ((h n hp.pos).2 (by simpa using hp))

lemma step_count {c : ℕ → ℕ} (h : Counts c) {n : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) :
    c n = c (jump n) + 1 := by
  have hp' : 0 < jump n := (Nat.zero_lt_two.trans_le (jump_range hn).1)
  have ha := h n (by omega)
  have hb := h (jump n) hp'
  refine le_antisymm (ha.2 ?_) ?_
  · change (jump^[c (jump n)+1] n).Prime
    rw [Function.iterate_succ_apply]
    exact hb.1
  · have hv : (jump^[c n] n).Prime := ha.1
    cases hc : c n with
    | zero => rw [hc] at hv; exact (hp hv).elim
    | succ k =>
      rw [hc,Function.iterate_succ_apply] at hv
      exact Nat.succ_le_succ (hb.2 hv)

lemma jump_count {c : ℕ → ℕ} (hc : Counts c) {n : ℕ} (hn : 2 ≤ n) :
    c (jump n) = c n - 1 := by
  by_cases hp : n.Prime
  · rw [jump_prime hp,stops hc hp]
  · rw [step_count hc hn hp,Nat.add_sub_cancel]

lemma rank_cost {c : ℕ → ℕ} (hc : Counts c) (n : ℕ) (hn : 2 ≤ n) :
    c n ≤ level n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · rw [stops hc hp]
      exact Nat.zero_le _
    · have hlt : jump n < n := by
        have hne := mt (Nat.totient_eq_iff_prime (show 0 < n by omega)).mp hp
        have hle := Nat.totient_lt n hn
        unfold jump
        omega
      rw [step_count hc hn hp]
      exact Nat.succ_le_of_lt ((ih _ hlt (jump_range hn).1).trans_lt (falls hn hp))

theorem uniform {c : ℕ → ℕ} (hc : Counts c) (n : ℕ) (hn : 2 ≤ n) :
    c n ≤ (n+1).sqrt-1 := by
  apply (rank_cost hc n hn).trans
  unfold level
  split <;> omega

lemma interval {c : ℕ → ℕ} (hc : Counts c) {x : ℕ} (hx : 2 ≤ x) (d : ℕ) :
    let y := jump^[d] x
    2 ≤ y ∧ c y = c x - d ∧ level y ≤ level x ∧ c x + level y ≤ level x + c y := by
  induction d with
  | zero => simp [hx,add_comm]
  | succ d ih =>
    let z := jump^[d] x
    obtain ⟨hz,he,hl,hh⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨(jump_range hz).1,?_,?_⟩
    · rw [jump_count hc hz,he]
      omega
    by_cases hp : z.Prime
    · rw [jump_prime hp]
      exact ⟨hl,hh⟩
    have hf := falls hz hp
    rw [jump_count hc hz]
    constructor <;> omega

/- Only products of two primes p ≤ q < p² can contribute more than
cube-root order in total. We can localize this further by arbitrary
relative cutoffs on the smaller prime. -/
noncomputable def cube (n : ℕ) := (n:ℝ) ^ (1/3:ℝ)

lemma cube_nonneg (n : ℕ) : 0 ≤ cube n := Real.rpow_nonneg (by positivity) _

lemma cube_pow (n : ℕ) : cube n ^ 3 = n := by
  unfold cube
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma cube_mono {x y : ℕ} (h : x ≤ y) : cube x ≤ cube y :=
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)

lemma cube_gap {n p q : ℕ} (hp : p.Prime) (he : n = p*q) (hq : p^2 ≤ q) :
    1 + 4*cube (jump n) ≤ 4*cube n := by
  have h4 : 4 ≤ q := (Nat.pow_le_pow_left hp.two_le 2).trans hq
  have hn : 2 ≤ n := by nlinarith [hp.two_le]
  have hd : jump n+q ≤ n+1 := by
    rw [he,jump]
    have := totient_add_quot_le p q hp
    omega
  have hs : cube n ^ 2 ≤ (q:ℝ) := by
    apply (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [← pow_mul,mul_comm, pow_mul,cube_pow]
    exact_mod_cast (show n^2 ≤ q^3 by
      rw [he,mul_pow,pow_succ' q 2]
      exact Nat.mul_le_mul_right _ hq)
  have hm := cube_mono (jump_range hn).2
  have hdiff : (n:ℝ) - jump n ≤ ((cube n) - cube (jump n)) * (3*q) := by
    have hl : cube n ^ 2 + cube n * cube (jump n) + cube (jump n)^2 ≤ 3*(q:ℝ) := by
      nlinarith only [hs,mul_le_mul_of_nonneg_left hm (cube_nonneg n),
        pow_le_pow_left₀ (cube_nonneg _) hm 2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hm))
    rw [← cube_pow n,← cube_pow (jump n)]
    exact le_of_eq (by ring)
  have hD : (jump n:ℝ)+q ≤ n+1 := by exact_mod_cast hd
  have hQ : (4:ℝ) ≤ q := by exact_mod_cast h4
  apply le_of_mul_le_mul_right _ (by linarith : 0 < (q:ℝ))
  linarith

/-- Indicator of a semiprime whose larger prime is less than the
square of its smaller prime. -/
def closePair (n : ℕ) : ℕ :=
  if (n/n.minFac).Prime ∧ n/n.minFac < n.minFac^2 then 1 else 0

lemma close_only {n : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) :
    closePair n ≤ 1 ∧ (1:ℝ) + 4*cube (jump n) ≤ closePair n + 4*cube n := by
  let p := n.minFac
  have hp' : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,he⟩ : p ∣ n := Nat.minFac_dvd n
  have hq : p ≤ q := by
    have hs : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
    rw [he,pow_two] at hs
    exact Nat.le_of_mul_le_mul_left hs hp'.pos
  have he' : n/n.minFac = q := by
    change n/p = q
    exact Nat.div_eq_of_eq_mul_right hp'.pos he
  rw [closePair,he']
  split
  · have := cube_mono (jump_range hn).2
    push_cast
    exact ⟨trivial,by linarith⟩
  · rename_i h
    have hbig : p^2 ≤ q := by
      by_cases hqp : q.Prime
      · exact le_of_not_gt (fun hlt ↦ h ⟨hqp,hlt⟩)
      have hq2 := hp'.two_le.trans hq
      have hpf : p ≤ q.minFac := Nat.minFac_le_of_dvd
        (Nat.minFac_prime (by omega)).two_le ((Nat.minFac_dvd q).trans (he ▸ dvd_mul_left q p))
      exact (Nat.pow_le_pow_left hpf 2).trans (Nat.minFac_sq_le_self (by omega) hqp)
    exact ⟨Nat.zero_le _,by simpa using cube_gap hp' he hbig⟩

def pairSum (n t : ℕ) := ∑ i ∈ range t, closePair (jump^[i] n)

lemma pair_interval {c : ℕ → ℕ} (hc : Counts c) {x : ℕ} (hx : 2 ≤ x) (d : ℕ) :
    let y := jump^[d] x
    pairSum x d + c y ≤ c x ∧
    (c x:ℝ) + 4*cube y ≤ pairSum x d + (c y:ℝ) + 4*cube x := by
  induction d with
  | zero => simp [pairSum]
  | succ d ih =>
    let z := jump^[d] x
    have hz : 2 ≤ z := (interval hc hx d).1
    obtain ⟨h₁,h₂⟩ := ih
    change pairSum x d + c z ≤ _ at h₁
    change (c x:ℝ) + 4*cube z ≤ pairSum x d + (c z:ℝ) + 4*cube x at h₂
    have h : pairSum x (d+1) = pairSum x d + closePair z := Finset.sum_range_succ _ _
    rw [Function.iterate_succ_apply',h]
    change _ + c (jump z) ≤ c x ∧ (c x:ℝ) + 4*cube (jump z) ≤ _ + (c (jump z):ℝ) + _
    by_cases hp : z.Prime
    · have h0 : closePair z = 0 := by simp [closePair,hp.minFac_eq,Nat.div_self hp.pos]
      rw [jump_prime hp,h0,add_zero]
      exact ⟨h₁,h₂⟩
    have hs := step_count hc hz hp
    obtain ⟨hl,hu⟩ := close_only hz hp
    refine ⟨by omega,?_⟩
    rw [hs] at h₂
    push_cast at h₂ ⊢
    linarith

/-- Up to a uniform error bounded by four cube roots, all the work
is concentrated on a short range of factorizations. -/
theorem concentration {c : ℕ → ℕ} (hc : Counts c) {n : ℕ} (hn : 2 ≤ n) :
    let S := pairSum n (n+1).sqrt
    S ≤ c n ∧ (c n:ℝ) ≤ S + 4*cube n := by
  obtain ⟨hl,hu⟩ := pair_interval hc hn (n+1).sqrt
  have hz : c (jump^[(n+1).sqrt] n) = 0 := by
    rw [(interval hc hn (n+1).sqrt).2.1]
    have := uniform hc n hn
    omega
  rw [hz,add_zero] at hl
  rw [hz,Nat.cast_zero,add_zero] at hu
  exact ⟨hl,(le_add_of_nonneg_right (mul_nonneg (by norm_num) (cube_nonneg _))).trans hu⟩

/- Large ratios of the two primes force an additional square-root drop. -/
lemma ratio_gap {n p q K : ℕ} (hp : p.Prime) (hq : q.Prime) (he : n = p*q)
    (hK : 2 ≤ K) (h : K^2*p ≤ q) :
    (K:ℝ) + 2*Real.sqrt (jump n) ≤ 2*Real.sqrt n := by
  have hpq : p < q := by
    have hm : 4*p ≤ q := (Nat.mul_le_mul_right p (Nat.pow_le_pow_left hK 2)).trans h
    have := hp.pos
    omega
  have hd : jump n + q ≤ n := by
    have hnd : ¬p ∣ q := fun hd ↦ hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
    rw [he,jump,Nat.totient_mul_of_prime_of_not_dvd hp hnd,Nat.totient_prime hq]
    zify [hp.pos,hq.pos]
    linarith [show (2:ℤ) ≤ p by exact_mod_cast hp.two_le]
  have hh : (K:ℝ)*Real.sqrt n ≤ q := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact_mod_cast (show K^2*n ≤ q^2 by
      rw [he,← mul_assoc,pow_two q]
      exact Nat.mul_le_mul_right _ h)
  have hl : (jump n:ℝ) + q ≤ n := by exact_mod_cast hd
  have hn : 0 < n := he.symm ▸ Nat.mul_pos hp.pos hq.pos
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.sqrt n)
  nlinarith only [hh,hl,Real.sq_sqrt (Nat.cast_nonneg n),
    Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (jump n)),
    sq_nonneg (Real.sqrt n - Real.sqrt (jump n))]

def balanced (K n : ℕ) :=
  if n/n.minFac < K^2*n.minFac then closePair n else 0

def core (K n : ℕ) :=
  ∑ i ∈ range (n+1).sqrt, balanced K (jump^[i] n)

lemma ratio_only {n K : ℕ} (hn : 2 ≤ n) (hK : 2 ≤ K) :
    balanced K n ≤ closePair n ∧
    (K:ℝ) * closePair n + 2*Real.sqrt (jump n) ≤ K * (balanced K n:ℝ) + 2*Real.sqrt n := by
  have hm := Real.sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr (jump_range hn).2)
  rw [balanced]
  split
  · exact ⟨le_rfl,by linarith⟩
  · rename_i h
    refine ⟨Nat.zero_le _,?_⟩
    rw [closePair]
    split
    · rename_i hg
      have he : n = n.minFac * (n/n.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
      simpa using ratio_gap (Nat.minFac_prime (by omega)) hg.1 he hK (le_of_not_gt h)
    · simpa using mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)

theorem balanced_bounds {c : ℕ → ℕ} (hc : Counts c) {n K : ℕ} (hn : 2 ≤ n) (hK : 2 ≤ K) :
    core K n ≤ c n ∧ (c n:ℝ) ≤ core K n + 4*cube n + (2/(K:ℝ))*Real.sqrt n := by
  let t := (n+1).sqrt
  let x := fun i ↦ jump^[i] n
  have h (i : ℕ) := ratio_only (interval hc hn i).1 hK
  obtain ⟨hl,hu⟩ := concentration hc hn
  refine ⟨(sum_le_sum (fun i _ ↦ (h i).1)).trans hl,?_⟩
  have hsum : ∑ i ∈ range t, ((K:ℝ)*closePair (x i) - K*(balanced K (x i):ℝ)) ≤
      ∑ i ∈ range t, (2*Real.sqrt (x i)-2*Real.sqrt (x (i+1))) := by
    refine sum_le_sum fun i _ ↦ ?_
    simp only [x,Function.iterate_succ_apply' jump i n]
    linarith only [(h i).2]
  rw [sum_range_sub',sum_sub_distrib,← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum] at hsum
  have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  change (K:ℝ) * pairSum n t - K*(core K n:ℝ) ≤ 2*Real.sqrt n-2*Real.sqrt (x t) at hsum
  have hs : (pairSum n t:ℝ) ≤ core K n + (2/(K:ℝ))*Real.sqrt n := by
    apply le_of_mul_le_mul_left _ hk
    rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hk.ne']
    linarith [Real.sqrt_nonneg (x t)]
  linarith

/-- An exact criterion for improvement on square-root order. The
balanced semiprime condition can be checked at each *fixed* ratio. -/
theorem subroot_iff {c : ℕ → ℕ} (hc : Counts c) :
    ((fun n ↦ (c n:ℝ)) =o[atTop] (fun n : ℕ ↦ Real.sqrt n)) ↔
    ∀ K : ℕ, 2 ≤ K →
      (fun n ↦ (core K n:ℝ)) =o[atTop] (fun n : ℕ ↦ Real.sqrt n) := by
  simp only [Asymptotics.isLittleO_iff,Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg (Real.sqrt_nonneg _)]
  constructor
  · intro h K hK ε hε
    filter_upwards [h hε,eventually_ge_atTop 2] with n hl hn
    exact (Nat.cast_le.mpr (balanced_bounds hc hn hK).1).trans hl
  intro h ε hε
  obtain ⟨K,hK⟩ := exists_nat_ge (max 2 (6/ε))
  have hk : 2 ≤ K := by exact_mod_cast (le_max_left _ _).trans hK
  have hkr : 0 < (K:ℝ) := by positivity
  have hd : 2/(K:ℝ) ≤ ε/3 := by
    apply (div_le_iff₀ hkr).mpr
    linarith [(div_le_iff₀ hε).mp ((le_max_right _ _).trans hK)]
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)^(1/6:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h K hk (by positivity : 0 < ε/3),ht.eventually_ge_atTop (12/ε),
    eventually_ge_atTop 2] with n hn ht' hn'
  have hs : Real.sqrt n = cube n * (n:ℝ)^(1/6:ℝ) := by
    have hpos : (0:ℝ) < n := by positivity
    rw [Real.sqrt_eq_rpow,cube,← Real.rpow_add hpos]
    norm_num
  have hh : 4*cube n ≤ ε/3*Real.sqrt n := by
    rw [hs]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp ht') (cube_nonneg n)]
  linarith only [hn,hh,(balanced_bounds hc hn' hk).2,
    mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg n)]

/-- Invariant for a mesh of samples. The elapsed time is t, the current
value is y and the sum of the clipped differences so far is a. -/
structure Valid (c : ℕ → ℕ) (n r t y a : ℕ) : Prop where
  two : 2 ≤ y
  rest : c y = c n - t
  potential : a + level y ≤ level n
  under : c n ≤ a + c y
  upper : r * (a + c y) ≤ (r+1) * c n
  active : 0 < c y → a = t

def charge (d x y : ℕ) := min d (level x - level y)

lemma initial {c : ℕ → ℕ} (n r : ℕ) (hn : 2 ≤ n) :
    Valid c n r 0 n 0 := by
  refine ⟨hn,by simp,by simp,by simp,?_,by simp⟩
  simpa only [zero_add] using Nat.mul_le_mul_right (c n) (Nat.le_succ r)

lemma advance {c : ℕ → ℕ} (hc : Counts c) {n r t x a d : ℕ} (v : Valid c n r t x a)
    (hd : r*(d-1) ≤ t) :
    Valid c n r (t+d) (jump^[d] x) (a + charge d x (jump^[d] x)) := by
  let y := jump^[d] x
  obtain ⟨hy,he,hl,hh⟩ := interval hc v.two d
  have hx := v.rest
  have hpot := v.potential
  have hu := v.under
  have ho := v.upper
  refine ⟨hy,by omega,?_,?_,?_,?_⟩
  · unfold charge
    omega
  · unfold charge
    omega
  · by_cases h0 : c x = 0
    · have hp : x.Prime := by
        have ht : (jump^[c x] x).Prime := (hc x (by have := v.two; omega)).1
        rw [h0] at ht
        exact ht
      rw [Function.iterate_fixed (jump_prime hp),charge,Nat.sub_self,_root_.min_zero,add_zero]
      exact ho
    have ha := v.active (by omega)
    have ht : t < c n := by omega
    have hdelta : a + charge d x y + c y ≤ c n + (d-1) := by
      change c y = c x-d at he
      unfold charge
      omega
    refine (Nat.mul_le_mul_left r hdelta).trans ?_
    rw [Nat.mul_add,Nat.succ_mul]
    omega
  · intro h
    have ha := v.active (by omega)
    unfold charge
    omega

/-- Rows of the table shared by inputs from 2 to N. -/
def pool (N : ℕ) := (Icc 2 N).image jump
abbrev Row (N : ℕ) := ↥(pool N)

lemma pool_closed {N : ℕ} (s : Row N) : jump s.val ∈ pool N := by
  obtain ⟨n,hn,h⟩ := mem_image.mp s.property
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have hmem : s.val ∈ Icc 2 N := by
    rw [← h]
    exact mem_Icc.mpr ⟨(jump_range hl).1,(jump_range hl).2.trans hu⟩
  exact mem_image.mpr ⟨_,hmem,rfl⟩

def power (N : ℕ) : ℕ → Row N → Row N
  | 0, s => ⟨jump s.val,pool_closed s⟩
  | j+1, s => power N j (power N j s)

lemma power_spec {N : ℕ} (j : ℕ) (s : Row N) :
    (power N j s).val = jump^[2^j] s.val := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [power,ih,ih,pow_succ,mul_two,Function.iterate_add_apply]

abbrev State (N : ℕ) := Row N × ℕ

def part {N : ℕ} (j : ℕ) (s : State N) : State N :=
  let y := power N j s.1
  (y,s.2 + charge (2^j) s.1.val y.val)

def phases {N : ℕ} (r : ℕ) : ℕ → State N → State N
  | 0, s => s
  | j+1, s => (part j)^[r] (phases r j s)

def start {n N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) : State N :=
  (⟨jump n,mem_image.mpr ⟨n,mem_Icc.mpr ⟨hn,hN⟩,rfl⟩⟩,charge 1 n (jump n))

def estimate {n N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (r J : ℕ) :=
  (phases r J (start hn hN)).2

lemma part_valid {c : ℕ → ℕ} (hc : Counts c) {N n r t : ℕ} {s : State N}
    (hs : Valid c n r t s.1.val s.2) (j : ℕ) (hj : r*(2^j-1) ≤ t) (i : ℕ) :
    let u := (part j)^[i] s
    Valid c n r (t+i*2^j) u.1.val u.2 := by
  induction i with
  | zero => simpa only [zero_mul,add_zero,Function.iterate_zero_apply] using hs
  | succ i ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc]
    simp only [part,power_spec]
    exact advance hc ih (hj.trans (Nat.le_add_right _ _))

lemma phases_valid {c : ℕ → ℕ} (hc : Counts c) {N n : ℕ} (hn : 2 ≤ n) (hN : n ≤ N)
    (r J : ℕ) :
    let u := phases r J (start hn hN)
    Valid c n r (1+r*(2^J-1)) u.1.val u.2 := by
  induction J with
  | zero =>
    simp only [phases,start,pow_zero,Nat.sub_self,mul_zero,add_zero]
    simpa only [zero_add,Function.iterate_one] using
      (advance (d := 1) hc (initial n r hn) (by simp))
  | succ J ih =>
    have hpos : 0 < 2^J := by positivity
    have he : 2^(J+1)-1 = (2^J-1)+2^J := by rw [pow_succ]; omega
    rw [phases,he,Nat.mul_add,← Nat.add_assoc]
    exact part_valid hc ih J (Nat.le_add_left _ _) r

/-- One table for all inputs up to N. A total of rJ probes, plus the
first step, suffices. Only the single interval which straddles the
terminal time can overestimate. Its excess is at most its length minus
one, which is at most one r-th of the work preceding it. -/
theorem comparison {c : ℕ → ℕ} (hc : Counts c) {N n r J : ℕ} (hn : 2 ≤ n) (hN : n ≤ N)
    (hr : 0 < r) (hJ : (N+1).sqrt < 2^J) :
    let A := estimate hn hN r J
    c n ≤ A ∧ r*A ≤ (r+1)*c n ∧ A ≤ (n+1).sqrt-1 := by
  let s := phases r J (start hn hN)
  have hv : Valid c n r (1+r*(2^J-1)) s.1.val s.2 := phases_valid hc hn hN r J
  have hz : c s.1.val = 0 := by
    have hh := uniform hc n hn
    have hm := Nat.sqrt_le_sqrt (Nat.add_le_add_right hN 1)
    have hmult : 2^J-1 ≤ r*(2^J-1) := Nat.le_mul_of_pos_left _ hr
    rw [hv.rest]
    omega
  have hu := hv.under
  have ho := hv.upper
  rw [hz,add_zero] at hu ho
  refine ⟨hu,ho,?_⟩
  have he : level n ≤ (n+1).sqrt-1 := by unfold level; split <;> omega
  exact ((Nat.le_add_right _ _).trans hv.potential).trans he

def stages (n : ℕ) := Nat.log 2 (n+1).sqrt + 1

def profile (n : ℕ) :=
  if hn : 2 ≤ n then estimate hn (le_refl n) (stages n) (stages n) else 0

lemma profile_bounds {c : ℕ → ℕ} (hc : Counts c) {n : ℕ} (hn : 2 ≤ n) :
    c n ≤ profile n ∧ stages n * profile n ≤ (stages n+1) * c n ∧
    profile n ≤ (n+1).sqrt-1 := by
  rw [profile,dif_pos hn]
  exact comparison hc hn (le_refl n) (Nat.succ_pos _) (Nat.lt_pow_succ_log_self (by decide) _)

lemma many_stages : Tendsto stages atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop ((2^k)^2)] with n hn
  have hr : 2^k ≤ (n+1).sqrt := Nat.le_sqrt'.mpr (by omega)
  have hl : (n+1).sqrt < 2^(stages n) := Nat.lt_pow_succ_log_self (by decide) _
  by_contra! h
  exact (not_le.mpr (hr.trans_lt hl)) (Nat.pow_le_pow_right (by decide) h.le)

theorem asymptotic {c : ℕ → ℕ} (hc : Counts c) :
    (fun n ↦ (profile n : ℝ)) ~[atTop] (fun n ↦ (c n:ℝ)) := by
  change ((fun n ↦ (profile n : ℝ)) - (fun n ↦ (c n:ℝ))) =o[atTop] (fun n ↦ (c n:ℝ))
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hlim : Tendsto (fun n ↦ (stages n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp many_stages
  filter_upwards [hlim.eventually_ge_atTop (1/ε), eventually_ge_atTop 2] with n hr hn
  obtain ⟨hl,hu,_⟩ := profile_bounds hc hn
  have hpos : 0 ≤ (profile n:ℝ) - c n := sub_nonneg.mpr (Nat.cast_le.mpr hl)
  have hk : 0 < (stages n:ℝ) := (by positivity : (0:ℝ) < 1/ε).trans_le hr
  have hεr := (div_le_iff₀ hε).mp hr
  have hu' : (stages n:ℝ) * profile n ≤ (stages n+1:ℝ) * c n := by exact_mod_cast hu
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hpos, Nat.abs_cast]
  apply le_of_mul_le_mul_left _ hk
  nlinarith only [hu',mul_le_mul_of_nonneg_right hεr (Nat.cast_nonneg (α := ℝ) (c n))]

/- For the width estimate we use the elementary sieve for sparse
totient values from the proof of the Pillai variant of problem 416. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos416.erdos_416.variants.Pillai.lean#L12-L224 (via LTS Wiki)
private theorem totientReal (n : ℕ) :
    (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact h

-- A finite set of primes outside any prescribed set can have arbitrarily small
-- product of the factors 1 - 1/p, by divergence of the prime reciprocal sum.
private theorem smallTotient (excluded : Finset ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ q : ℕ, 0 < q ∧ (∀ p ∈ q.primeFactors, p ∉ excluded) ∧
      (q.totient : ℝ) < c * q := by
  classical
  let primeRecip (p : ℕ) : ℝ := if p.Prime then (p : ℝ)⁻¹ else 0
  let remaining (p : ℕ) : ℝ := if p.Prime ∧ p ∉ excluded then (p : ℝ)⁻¹ else 0
  let discarded (p : ℕ) : ℝ := if p ∈ excluded then primeRecip p else 0
  have hdiscard : Summable discarded :=
    summable_of_ne_finset_zero (s := excluded) fun p hp => by simp [discarded, hp]
  have hnot : ¬ Summable remaining := by
    intro h
    apply not_summable_one_div_on_primes
    convert h.add hdiscard using 1
    funext p
    by_cases hpr : p.Prime <;> by_cases hp : p ∈ excluded <;>
      simp [remaining, discarded, primeRecip, Set.indicator, hpr, hp, one_div]
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, -Real.log c < ∑ p ∈ s, remaining p := by
    by_contra! h
    exact hnot (summable_of_sum_le (fun p => by
      dsimp [remaining]
      split <;> positivity) h)
  let primes := s.filter fun p => p.Prime ∧ p ∉ excluded
  have hprime (p : ℕ) (hp : p ∈ primes) : p.Prime := (mem_filter.mp hp).2.1
  have hsum : -Real.log c < ∑ p ∈ primes, (p : ℝ)⁻¹ := by
    simpa only [primes, sum_filter, remaining] using hs
  let q := ∏ p ∈ primes, p
  have hq : 0 < q := prod_pos (fun p hp => (hprime p hp).pos)
  have hqf : q.primeFactors = primes := Nat.primeFactors_prod hprime
  refine ⟨q, hq, ?_, ?_⟩
  · rw [hqf]
    exact fun p hp => (mem_filter.mp hp).2.2
  · have bound : ∏ p ∈ primes, (1 - (p : ℝ)⁻¹) < c := by
      calc
        _ ≤ ∏ p ∈ primes, Real.exp (-(p : ℝ)⁻¹) := by
          apply Finset.prod_le_prod
          · intro p hp
            have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).one_lt.le
            exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp')
          · intro p hp
            simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p : ℝ)⁻¹)
        _ = Real.exp (-(∑ p ∈ primes, (p : ℝ)⁻¹)) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
        _ < c := by
          rw [← Real.exp_log hc]
          exact Real.exp_lt_exp.mpr (by linarith)
    rw [totientReal, hqf, mul_comm c]
    exact mul_lt_mul_of_pos_left bound (by exact_mod_cast hq)

private def coprimeUpTo (q x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun n => q.Coprime n

private theorem cardCoprimeUpTo {q : ℕ} (hq : 0 < q) (x : ℕ) :
    (coprimeUpTo q x).card ≤ (x / q + 1) * q.totient := by
  let residues := (range q).filter fun r => q.Coprime r
  have hres : residues.card = q.totient := (Nat.totient_eq_card_coprime q).symm
  rw [← hres, ← card_range (x / q + 1), ← card_product]
  apply card_le_card_of_injOn (fun n => (n / q, n % q))
  · intro n hn
    have hn' := mem_filter.mp (show n ∈ coprimeUpTo q x from hn)
    have hx : n ≤ x := (mem_Icc.mp hn'.1).2
    have hr : q.Coprime (n % q) := by
      change q.gcd (n % q) = 1
      rw [Nat.gcd_comm q (n % q), ← Nat.gcd_rec q n]
      exact hn'.2
    exact mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx)),
       mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), hr⟩⟩
  · intro a ha b hb e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    change a / q = b / q at e₁
    change a % q = b % q at e₂
    simpa only [Nat.mod_add_div] using congrArg₂ (fun d r => r + q * d) e₁ e₂

private theorem eventuallyCoprime {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 < c)
    (ht : (q.totient : ℝ) ≤ (c / 2) * q) :
    ∀ᶠ x : ℕ in atTop, ((coprimeUpTo q x).card : ℝ) ≤ c * x := by
  filter_upwards [eventually_ge_atTop q] with x hx
  have hbound : (x / q + 1) * q ≤ 2 * x := by
    rw [add_mul, one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self x q) hx
  calc
    _ ≤ ((x / q + 1 : ℕ) : ℝ) * (q.totient : ℝ) := by
      exact_mod_cast cardCoprimeUpTo hq x
    _ ≤ ((x / q + 1 : ℕ) : ℝ) * ((c / 2) * q) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = (c / 2) * (((x / q + 1 : ℕ) : ℝ) * q) := by ring
    _ ≤ (c / 2) * (2 * x) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hbound) (by positivity)
    _ = c * x := by ring

private def fewPrimeFactors (k : ℕ) (excluded : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun n => (n.primeFactors \ excluded).card ≤ k

private theorem commonPrime {q n : ℕ} (hq : q ≠ 0) (hn : n ≠ 0) (h : ¬ q.Coprime n) :
    ∃ p ∈ q.primeFactors, p ∈ n.primeFactors := by
  obtain ⟨p, hp, hpq, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpq, hq⟩, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩⟩

-- In each induction step the coprime numbers are sparse. The remaining numbers
-- use at least one prime of q, which can be added to the excluded set.
private theorem eventuallyFewPrimeFactors (k : ℕ) (excluded : Finset ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℕ in atTop, ((fewPrimeFactors k excluded x).card : ℝ) ≤ c * x := by
  induction k generalizing excluded c with
  | zero =>
    obtain ⟨q, hq, hdis, ht⟩ := smallTotient excluded (half_pos hc)
    filter_upwards [eventuallyCoprime hq hc ht.le] with x hx
    apply le_trans _ hx
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    have hn' := mem_filter.mp (show n ∈ fewPrimeFactors 0 excluded x from hn)
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn'.1).1; omega
    refine mem_filter.mpr ⟨hn'.1, ?_⟩
    by_contra hcop
    obtain ⟨p, hpq, hpn⟩ := commonPrime hq.ne' hn0 hcop
    have hp : p ∈ n.primeFactors \ excluded := mem_sdiff.mpr ⟨hpn, hdis p hpq⟩
    have := card_pos.mpr ⟨p, hp⟩
    omega
  | succ k ih =>
    obtain ⟨q, hq, hdis, ht⟩ := smallTotient excluded (half_pos (half_pos hc))
    filter_upwards [eventuallyCoprime hq (half_pos hc) ht.le,
      ih (excluded ∪ q.primeFactors) (half_pos hc)] with x hcop hfew
    have hsubset : fewPrimeFactors (k + 1) excluded x ⊆
        coprimeUpTo q x ∪ fewPrimeFactors k (excluded ∪ q.primeFactors) x := by
      intro n hn
      have hn' := mem_filter.mp (show n ∈ fewPrimeFactors (k + 1) excluded x from hn)
      by_cases h : q.Coprime n
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hn'.1, h⟩))
      · have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn'.1).1; omega
        obtain ⟨p, hpq, hpn⟩ := commonPrime hq.ne' hn0 h
        have hlt : (n.primeFactors \ (excluded ∪ q.primeFactors)).card <
            (n.primeFactors \ excluded).card := by
          apply card_lt_card
          apply ssubset_iff_subset_ne.mpr
          refine ⟨?_, ?_⟩
          · intro a ha
            rcases mem_sdiff.mp ha with ⟨ha₁, ha₂⟩
            exact mem_sdiff.mpr ⟨ha₁, fun ha₃ => ha₂ (mem_union_left _ ha₃)⟩
          · intro heq
            have hp : p ∈ n.primeFactors \ (excluded ∪ q.primeFactors) :=
              heq.symm ▸ mem_sdiff.mpr ⟨hpn, hdis p hpq⟩
            exact (mem_sdiff.mp hp).2 (mem_union_right _ hpq)
        exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hn'.1, by omega⟩))
    have hcard := (card_le_card hsubset).trans (card_union_le _ _)
    calc
      _ ≤ ((coprimeUpTo q x).card : ℝ) +
          ((fewPrimeFactors k (excluded ∪ q.primeFactors) x).card : ℝ) := by
        exact_mod_cast hcard
      _ ≤ (c / 2) * x + (c / 2) * x := add_le_add hcop hfew
      _ = c * x := by ring

private theorem twoPowDvdTotient {k n : ℕ} (hn : k < n.primeFactors.card) :
    2 ^ k ∣ n.totient := by
  let oddPrimes := n.primeFactors.erase 2
  have hk : k ≤ oddPrimes.card := by
    by_cases h : 2 ∈ n.primeFactors
    · rw [show oddPrimes.card = n.primeFactors.card - 1 from card_erase_of_mem h]
      omega
    · simpa [oddPrimes, erase_eq_of_notMem h] using hn.le
  have hprod : 2 ^ oddPrimes.card ∣ ∏ p ∈ oddPrimes, (p - 1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    exact ((Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).even_sub_one
      (mem_erase.mp hp).1).two_dvd
  have hfactor : (∏ p ∈ oddPrimes, (p - 1)) ∣ n.totient := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)).trans (Nat.dvd_mul_left _ _)
  exact (Nat.pow_dvd_pow 2 hk).trans (hprod.trans hfactor)

private theorem cardMultiples {d : ℕ} (hd : 0 < d) (x : ℕ) :
    ((Icc 1 x).filter fun n => d ∣ n).card ≤ x / d := by
  have hquot : (Icc 1 (x / d)).card = x / d := by simp [Nat.card_Icc]
  rw [← hquot]
  apply card_le_card_of_injOn (fun n => n / d)
  · intro n hn
    obtain ⟨hnI, hnD⟩ := mem_filter.mp (show n ∈ (Icc 1 x).filter (fun j => d ∣ j) from hn)
    have hnP : 0 < n := (mem_Icc.mp hnI).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnP hnD) hd,
      Nat.div_le_div_right (mem_Icc.mp hnI).2⟩
  · intro a ha b hb h
    have haD := (mem_filter.mp (show a ∈ (Icc 1 x).filter (fun j => d ∣ j) from ha)).2
    have hbD := (mem_filter.mp (show b ∈ (Icc 1 x).filter (fun j => d ∣ j) from hb)).2
    simpa only [Nat.div_mul_cancel haD, Nat.div_mul_cancel hbD] using congrArg (· * d) h

private lemma count_rows (N k : ℕ) :
    (pool N).card ≤ N/2^k + (fewPrimeFactors k ∅ N).card := by
  let mults := (Icc 1 N).filter fun d ↦ 2^k ∣ d
  have hs : pool N ⊆ mults.image Nat.succ ∪ (fewPrimeFactors k ∅ N).image jump := by
    intro v hv
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hv
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    have hm1 : 0 < m := by omega
    by_cases h : k < m.primeFactors.card
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨m.totient,mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.totient_pos.mpr hm1,(Nat.totient_le m).trans h2⟩,
          twoPowDvdTotient h⟩,rfl⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨m,mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hm1,h2⟩,by simpa using le_of_not_gt h⟩,rfl⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (cardMultiples (by positivity) _)) card_image_le))

theorem table_width : (fun N ↦ ((pool N).card : ℝ)) =o[atTop] (fun N : ℕ ↦ (N:ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hpow : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k,hk⟩ := (hpow.eventually_ge_atTop (2/ε)).exists
  let d : ℕ := 2^k
  have hd : (0:ℝ) < d := by unfold d; positivity
  have hdε : (1:ℝ)/d ≤ ε/2 := by
    apply (div_le_iff₀ hd).mpr
    have h := (div_le_iff₀ hε).mp hk
    push_cast [d]
    linarith
  filter_upwards [eventuallyFewPrimeFactors k ∅ (half_pos hε)] with N hN
  have hb : ((N/d:ℕ):ℝ) ≤ (N:ℝ)/d :=
    (le_div_iff₀ hd).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
  simp only [Real.norm_eq_abs,Nat.abs_cast]
  calc
    _ ≤ ((N/d:ℕ):ℝ) + ((fewPrimeFactors k ∅ N).card:ℝ) := by exact_mod_cast count_rows N k
    _ ≤ (N:ℝ)/d + ε/2*N := add_le_add hb hN
    _ = (1:ℝ)/d*N + ε/2*N := by ring
    _ ≤ ε/2*N + ε/2*N := add_le_add_left (mul_le_mul_of_nonneg_right hdε (by positivity)) _
    _ = ε*N := by ring

end TotientMesh

def OMA.answer : ℕ → ℝ := fun n => TotientMesh.profile n

theorem OMA.solution :
    Erdos409.erdos_409.parts.i.isTheta.answer = OMA.answer →
    type_of% @Erdos409.erdos_409.parts.i.isTheta := by
  intro h
  rw [h]
  intro c hc
  exact (TotientMesh.asymptotic (c:=c) hc).symm.isTheta
