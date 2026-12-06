import OMAStatements.S_mo_278622

namespace OMA.S_mo_278622
open Polynomial
open scoped BigOperators

lemma sol_success_pos (b₀ b₁ : ℝ) (u : ℕ) : 0 < success b₀ b₁ u := by
  unfold success; positivity

lemma sol_success_lt_one (b₀ b₁ : ℝ) (u : ℕ) : success b₀ b₁ u < 1 := by
  unfold success
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-(b₀+b₁*u))]

lemma sol_transition_nonneg (M : ℕ) (b₀ b₁ : ℝ) (u v : ℕ) : 0 ≤ transition M b₀ b₁ u v := by
  unfold transition
  have h1 := sol_success_pos b₀ b₁ u
  have h2 := sol_success_lt_one b₀ b₁ u
  split_ifs
  · exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (pow_nonneg (by linarith) _)
  · exact le_rfl

lemma sol_mass_nonneg (M : ℕ) (b₀ b₁ : ℝ) : ∀ t v, 0 ≤ mass M b₀ b₁ t v
  | 0, v => by simp only [mass]; split_ifs <;> norm_num
  | t+1, v => by
    simp only [mass]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (sol_mass_nonneg M b₀ b₁ t u)
      (sol_transition_nonneg M b₀ b₁ u v)

lemma sol_transition_zero (M : ℕ) (b₀ b₁ : ℝ) (u v : ℕ) (h : v < u) :
    transition M b₀ b₁ u v = 0 := by
  unfold transition
  rw [if_neg (by omega)]

lemma sol_row_sum (M : ℕ) (b₀ b₁ : ℝ) (u : ℕ) (hu : u ≤ M) :
    ∑ v ∈ Finset.range (M+1), transition M b₀ b₁ u v = 1 := by
  rw [show M + 1 = u + (M - u + 1) by omega, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (fun v hv => sol_transition_zero M b₀ b₁ u v
    (Finset.mem_range.mp hv)), zero_add]
  have := add_pow (success b₀ b₁ u) (1 - success b₀ b₁ u) (M - u)
  rw [add_sub_cancel, one_pow] at this
  rw [this]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  unfold transition
  rw [if_pos (by omega), show u + k - u = k by omega, show M - (u + k) = M - u - k by omega]
  ring

lemma sol_mass_sum (M : ℕ) (b₀ b₁ : ℝ) : ∀ t,
    ∑ v ∈ Finset.range (M+1), mass M b₀ b₁ t v = 1
  | 0 => by
    simp [mass, Finset.sum_ite_eq']
  | t+1 => by
    simp only [mass]
    have : ∀ v ∈ Finset.range (M+1),
        ∑ u ∈ Finset.range (v+1), mass M b₀ b₁ t u * transition M b₀ b₁ u v =
        ∑ u ∈ Finset.range (M+1), mass M b₀ b₁ t u * transition M b₀ b₁ u v := by
      intro v hv
      have hv' := Finset.mem_range.mp hv
      apply Finset.sum_subset
      · intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
      · intro x _ hx
        simp only [Finset.mem_range] at hx
        rw [sol_transition_zero M b₀ b₁ x v (by omega), mul_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    rw [← sol_mass_sum M b₀ b₁ t]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.mul_sum, sol_row_sum M b₀ b₁ u (by have := Finset.mem_range.mp hu; omega),
      mul_one]

lemma sol_log2_step (n : ℕ) (h : 2 ≤ n) : Nat.log2 n = Nat.log2 (n/2) + 1 := by
  rw [Nat.log2_def]; simp [h]

lemma sol_run_succ (P : ℝ[X]) (t : ℕ) : binaryRun P (t+1) =
    ((binaryRun P ((t+1)/2)).1^2 * X^((t+1)%2) %ₘ P, (binaryRun P ((t+1)/2)).2+1) := by
  rw [binaryRun]

lemma sol_run_zero (P : ℝ[X]) : binaryRun P 0 = (1, 0) := by
  rw [binaryRun]

lemma sol_run_snd (P : ℝ[X]) : ∀ t, (binaryRun P t).2 = if t=0 then 0 else t.log2+1
  | 0 => by rw [sol_run_zero]; simp
  | t+1 => by
    rw [sol_run_succ, sol_run_snd P ((t+1)/2)]
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp [Nat.log2_def]
    · rw [if_neg (by omega), if_neg (by omega), sol_log2_step (t+1) (by omega)]

lemma sol_run_dvd (P : ℝ[X]) : ∀ t, P ∣ X^t - (binaryRun P t).1
  | 0 => by rw [sol_run_zero]; simp
  | t+1 => by
    rw [sol_run_succ]
    obtain ⟨a, ha⟩ := sol_run_dvd P ((t+1)/2)
    set H := (binaryRun P ((t+1)/2)).1
    set k := (t+1)/2
    set r := (t+1)%2
    have hkr : t + 1 = k + k + r := by omega
    set f := H^2 * X^r
    have hf : f %ₘ P = f - P * (f /ₘ P) := eq_sub_of_add_eq (modByMonic_add_div f P)
    have hH : H = X^k - P * a := by rw [← ha]; ring
    refine ⟨2 * X^k * a * X^r - P * a^2 * X^r + f /ₘ P, ?_⟩
    simp only
    rw [hf, hkr, pow_add, pow_add]
    simp only [f]
    rw [hH]
    ring

lemma sol_main (M m : ℕ) (hm : m ≤ M) (b₀ b₁ : ℝ) (t : ℕ) :
    let P := characteristic M m b₀ b₁
    let R := binaryPower P t
    R.natDegree ≤ m ∧
    mass M b₀ b₁ t m = (∑ j ∈ Finset.range (m+1), R.coeff j * mass M b₀ b₁ j m) := by
  intro P R
  let T : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of fun i j => transition M b₀ b₁ i j
  let x : ℕ → Fin (m+1) → ℝ := fun t v => mass M b₀ b₁ t v
  have hT : T.IsUpperTriangular := by
    intro i j hij
    exact sol_transition_zero M b₀ b₁ i j hij
  have hchar : T.charpoly = P := by
    rw [Matrix.charpoly_of_isUpperTriangular T hT]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ M := by omega
    simp [T, transition, hi]
  have hmon : P.Monic := hchar ▸ T.charpoly_monic
  have hdeg : P.natDegree = m + 1 := by
    rw [← hchar, Matrix.charpoly_natDegree_eq_dim]; simp
  have hRdeg : R.natDegree ≤ m := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      simp [R, binaryPower, sol_run_zero]
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have hP1 : P ≠ 1 := by
        intro h; rw [h] at hdeg; simp at hdeg
      have := natDegree_modByMonic_lt
        ((binaryRun P ((s+1)/2)).1^2 * X^((s+1)%2)) hmon hP1
      simp only [R, binaryPower, sol_run_succ]
      omega
  refine ⟨hRdeg, ?_⟩
  have hstep : ∀ t, x (t+1) = Matrix.vecMul (x t) T := by
    intro t
    ext v
    simp only [x, mass, Matrix.vecMul, dotProduct, T, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun u => mass M b₀ b₁ t u * transition M b₀ b₁ u v)]
    apply Finset.sum_subset
    · intro y hy; simp only [Finset.mem_range] at hy ⊢; omega
    · intro y _ hy
      simp only [Finset.mem_range] at hy
      rw [sol_transition_zero M b₀ b₁ y v (by omega), mul_zero]
  have hpow : ∀ t, x t = Matrix.vecMul (x 0) (T^t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [hstep, ih, Matrix.vecMul_vecMul, pow_succ]
  obtain ⟨Q, hQ⟩ := sol_run_dvd P t
  have hX : (X : ℝ[X])^t = R + P * Q := by
    rw [← hQ]; simp only [R, binaryPower]; ring
  have hTt : T^t = ∑ j ∈ Finset.range (m+1), R.coeff j • T^j := by
    have := congrArg (aeval T) hX
    rw [map_pow, aeval_X, map_add, map_mul, ← hchar, Matrix.aeval_self_charpoly, zero_mul,
      add_zero, aeval_eq_sum_range' (n := m+1) (by omega)] at this
    exact this
  have := congrFun (hpow t) ⟨m, by omega⟩
  rw [hTt, Matrix.vecMul_sum] at this
  simp only [Matrix.vecMul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [x] at this
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := congrFun (hpow j) ⟨m, by omega⟩
  simp only [x] at hj
  rw [← hj]

end OMA.S_mo_278622

theorem OMA.solution : type_of% @OMA.S_mo_278622.main := by
  intro M m hm b₀ b₁ t
  exact ⟨OMA.S_mo_278622.sol_mass_nonneg M b₀ b₁ t, OMA.S_mo_278622.sol_mass_sum M b₀ b₁ t,
    (OMA.S_mo_278622.sol_main M m hm b₀ b₁ t).1, (OMA.S_mo_278622.sol_main M m hm b₀ b₁ t).2,
    OMA.S_mo_278622.sol_run_snd _ t⟩
