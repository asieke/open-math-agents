import OMAStatements.S_mo_296087

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_296087.main := by
  intro n hn Ω _ μ _ w p hw htotal hequal
  have hsum : (∑ j, ∫ ω, w j ω ∂μ) = 1 := by
    rw [← integral_finsetSum Finset.univ (fun j _ => hw j)]
    exact integral_eq_const htotal
  have hmean (i : Fin n) : (∫ ω, w i ω ∂μ) = 1 / (n : ℝ) := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    apply (eq_div_iff hn').2
    calc
      (∫ ω, w i ω ∂μ) * (n : ℝ) = ∑ _j : Fin n, ∫ ω, w i ω ∂μ := by
        simp [mul_comm]
      _ = ∑ j, ∫ ω, w j ω ∂μ :=
        Finset.sum_congr rfl (fun j _ => hequal i j)
      _ = 1 := hsum
  calc
    (∫ ω, ∑ i, p i * w i ω ∂μ) = ∑ i, ∫ ω, p i * w i ω ∂μ :=
      integral_finsetSum Finset.univ (fun i _ => (hw i).const_mul (p i))
    _ = ∑ i, p i * (1 / (n : ℝ)) := by
      simp only [integral_const_mul, hmean]
    _ = (∑ i, p i) / (n : ℝ) := by
      rw [← Finset.sum_mul, one_div, div_eq_mul_inv]
