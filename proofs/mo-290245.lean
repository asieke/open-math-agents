import OMAStatements.S_mo_290245
import Mathlib.Analysis.Calculus.Deriv.Add

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290245.main) := by
  intro h
  have hl : OMA.S_mo_290245.line 1 1 0 0 = fun x => -x := by
    funext x
    simp [OMA.S_mo_290245.line]
  have := h 1 1 0 0 0 0 1 0 (by norm_num) (by norm_num) 0 (by simp [hl])
  rw [hl] at this
  have h2 : deriv (fun x : ℝ => -x) 0 = -1 := by
    exact deriv_neg'' (𝕜 := ℝ) (x := 0)
  rw [h2] at this
  norm_num at this
