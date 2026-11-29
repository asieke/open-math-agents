import OMAReductions.R_OeisA80326_conjecture_R1

/-! The witness 1461 is checked using trial division to evaluate its sum and primorial. -/

namespace A80326Check

def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => Nat.minFacAux n k
  | fuel + 1, k =>
    if n < k * k then n
    else if k ∣ n then k else trial n fuel (k + 2)

lemma trial_eq (n fuel k : ℕ) : trial n fuel k = Nat.minFacAux n k := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih => rw [trial, Nat.minFacAux, ih]

def factor (n : ℕ) : ℕ := if 2 ∣ n then 2 else trial n 20 3

lemma factor_eq (n : ℕ) : factor n = n.minFac := by
  simp only [factor, Nat.minFac, trial_eq]

def factors : ℕ → ℕ → List ℕ
  | 0, n => n.primeFactorsList
  | fuel + 1, n => if n < 2 then [] else factor n :: factors fuel (n / factor n)

lemma factors_eq (fuel n : ℕ) : factors fuel n = n.primeFactorsList := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    cases n with
    | zero => simp [factors]
    | succ n =>
      cases n with
      | zero => simp [factors]
      | succ n =>
        rw [factors, if_neg (by omega), ih, factor_eq, Nat.primeFactorsList]

def summand (n : ℕ) : ℚ :=
  let fs := factors 11 n
  if fs.Nodup then
    if (-1 : ℤ) ^ fs.length = 1 then n else 1 / (n : ℚ)
  else 1

lemma summand_eq (n : ℕ) (hn : n ≠ 0) : OeisA80326.term n = summand n := by
  unfold OeisA80326.term summand
  simp only [factors_eq]
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h, ArithmeticFunction.cardFactors_apply,
      if_pos ((Nat.squarefree_iff_nodup_primeFactorsList hn).mp h)]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h,
      if_neg (fun hs => h ((Nat.squarefree_iff_nodup_primeFactorsList hn).mpr hs))]
    simp

def product (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (n + 1), if 2 ≤ k ∧ factor k = k then k else 1

lemma product_eq (n : ℕ) : primorial n = product n := by
  simp only [primorial, Finset.prod_filter, Nat.prime_def_minFac, product, factor_eq]

lemma denom_eq (n : ℕ) :
    OeisA80326.a n = (∑ k ∈ Finset.Icc 1 n, summand k).den := by
  unfold OeisA80326.a
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact summand_eq k (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)

end A80326Check

open A80326Check

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_OeisA80326_conjecture_R1.H1 := by
  intro M hM
  refine ⟨1461, by omega, by decide, ?_⟩
  rw [denom_eq, product_eq]
  decide +kernel
