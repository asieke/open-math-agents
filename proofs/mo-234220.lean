import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace OMA.S_mo_234220

theorem main :
    ∀ (G k : Type) [Group G] [Field k]
      (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) k),
      (∀ g : G, (ρ g).val 1 0 = 0) →
      ∃ χ₁ χ₂ : G →* kˣ,
        (∀ g : G, (χ₁ g : k) = (ρ g).val 0 0) ∧
        (∀ g : G, (χ₂ g : k) = (ρ g).val 1 1) ∧
        (∀ g : G, (ρ g).val.det = (χ₁ g : k) * (χ₂ g : k)) ∧
        (∀ (g : G) (c : k), (ρ g).val.mulVec ![c, 0] = ![(χ₁ g : k) * c, 0]) ∧
        (∀ (g : G) (x y : k), ((ρ g).val.mulVec ![x, y]) 1 = (χ₂ g : k) * y) := by
  intro G k _ _ ρ hρ
  have hmul : ∀ g h : G, (ρ (g * h)).val = (ρ g).val * (ρ h).val := by
    intro g h; rw [map_mul]; rfl
  have hone : (ρ 1).val = 1 := by rw [map_one]; rfl
  let f₁ : G →* k :=
    { toFun := fun g => (ρ g).val 0 0
      map_one' := by simp
      map_mul' := by
        intro g h
        simp only [hmul, Matrix.mul_apply, Fin.sum_univ_two, hρ h]
        ring }
  let f₂ : G →* k :=
    { toFun := fun g => (ρ g).val 1 1
      map_one' := by simp
      map_mul' := by
        intro g h
        simp only [hmul, Matrix.mul_apply, Fin.sum_univ_two, hρ g]
        ring }
  refine ⟨f₁.toHomUnits, f₂.toHomUnits, fun g => rfl, fun g => rfl, ?_, ?_, ?_⟩
  · intro g
    simp only [MonoidHom.coe_toHomUnits]
    show (ρ g).val.det = (ρ g).val 0 0 * (ρ g).val 1 1
    rw [Matrix.det_fin_two, hρ g]; ring
  · intro g c
    simp only [MonoidHom.coe_toHomUnits]
    show (ρ g).val.mulVec ![c, 0] = ![(ρ g).val 0 0 * c, 0]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hρ g, mul_comm]
  · intro g x y
    simp only [MonoidHom.coe_toHomUnits]
    show ((ρ g).val.mulVec ![x, y]) 1 = (ρ g).val 1 1 * y
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hρ g]

end OMA.S_mo_234220
