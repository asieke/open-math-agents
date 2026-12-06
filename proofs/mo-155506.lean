import OMAStatements.S_mo_155506
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155506.main) := by
  classical
  intro h
  unfold OMA.S_mo_155506.x₁ OMA.S_mo_155506.x₂ at h
  simp only [MonoidAlgebra.of_apply, mul_add, add_mul, MonoidAlgebra.single_mul_single, mul_one] at h
  have h0 := congrArg (fun f => f.coeff (OMA.S_mo_155506.y₁ * OMA.S_mo_155506.s₁)) h
  have a : OMA.S_mo_155506.y₂ * OMA.S_mo_155506.y₁ ≠ OMA.S_mo_155506.y₁ * OMA.S_mo_155506.s₁ := by
    intro e
    have := congrArg (fun p : Equiv.Perm ℤ => p 0) e
    simp [OMA.S_mo_155506.y₁, OMA.S_mo_155506.y₂, OMA.S_mo_155506.s₁] at this
  have b : OMA.S_mo_155506.s₁ * OMA.S_mo_155506.y₁ ≠ OMA.S_mo_155506.y₁ * OMA.S_mo_155506.s₁ := by
    intro e
    have := congrArg (fun p : Equiv.Perm ℤ => p 0) e
    simp [OMA.S_mo_155506.y₁, OMA.S_mo_155506.y₂, OMA.S_mo_155506.s₁] at this
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply] at h0
  simp only [Finsupp.single_apply, if_neg a, if_neg b, if_true] at h0
  split_ifs at h0
  all_goals norm_num at h0
