import OMAStatements.S_mo_457964

open scoped BigOperators
open OMA.S_mo_457964

theorem OMA.solution : type_of% @OMA.S_mo_457964.main := by
  classical
  intro k G ι _ _ _ _ p _ _ _ e hcentral hidem _ horth hsum
  let F : MonoidAlgebra k G ≃ (∀ i, block (e i)) :=
    { toFun := fun f i => ⟨f * e i, by rw [mul_assoc, hidem i]⟩
      invFun := fun v => ∑ i, (v i).val
      left_inv := by
        intro f
        change ∑ i, f * e i = f
        rw [← Finset.mul_sum, hsum, mul_one]
      right_inv := by
        intro v
        funext i
        apply Subtype.ext
        change (∑ j, (v j).val) * e i = (v i).val
        rw [Finset.sum_mul]
        calc
          ∑ j, (v j).val * e i = (v i).val * e i := by
            apply Finset.sum_eq_single i
            · intro j _ hji
              calc
                (v j).val * e i = ((v j).val * e j) * e i :=
                  congrArg (fun x => x * e i) (v j).property.symm
                _ = 0 := by rw [mul_assoc, horth j i hji, mul_zero]
            · intro hi
              exact (hi (Finset.mem_univ i)).elim
          _ = (v i).val := (v i).property }
  refine ⟨F, ?_, fun _ => rfl, ?_⟩
  · intro f i
    change f * e i = fourierCoordinate f (e i)
    unfold fourierCoordinate Finsupp.sum
    rw [← Finset.sum_mul]
    exact congrArg (fun x => x * e i) (MonoidAlgebra.sum_coeff_single f).symm
  · intro f g i
    change (f * g) * e i = (f * e i) * (g * e i)
    symm
    calc
      (f * e i) * (g * e i) = f * ((e i * g) * e i) := by simp only [mul_assoc]
      _ = f * (g * e i) := by rw [hcentral i g, mul_assoc g, hidem i]
      _ = (f * g) * e i := (mul_assoc f g (e i)).symm
