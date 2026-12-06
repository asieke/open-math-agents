import OMAStatements.S_mo_106899
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_106899.main := by
  intro R _ n A B
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [OMA.S_mo_106899.liftA]
    rcases h with h | ⟨h1, h2⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · simp only at h1 h2
      subst h1
      simp [h2.ne']
  · rintro ⟨i, a⟩
    simp [OMA.S_mo_106899.liftA]
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [OMA.S_mo_106899.liftB]
    rcases h with h | ⟨h1, h2⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · simp only at h1 h2
      subst h1
      simp [h2.ne']
  · rintro ⟨i, a⟩
    simp [OMA.S_mo_106899.liftB]
  · funext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [OMA.S_mo_106899.liftA, OMA.S_mo_106899.liftB]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']
