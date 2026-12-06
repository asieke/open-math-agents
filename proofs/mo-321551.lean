import OMAStatements.S_mo_321551
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hρ h x y z hxz
  have hab : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    sup_le (le_inf le_sup_left hxz) (le_inf (inf_le_left.trans le_sup_right) inf_le_right)
  have h1 := h (x ⊔ y) z
  have h4 := h x (y ⊓ z)
  have h2 := h x y
  have h3 := h y z
  have e1 : x ⊔ y ⊔ z = y ⊔ z := by
    apply le_antisymm
    · exact sup_le (sup_le (hxz.trans le_sup_right) le_sup_left) le_sup_right
    · exact sup_le_sup_right le_sup_right z
  have e2 : x ⊓ (y ⊓ z) = x ⊓ y := by
    apply le_antisymm
    · exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
    · exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hxz))
  rw [e1] at h1
  rw [e2] at h4
  rcases hab.eq_or_lt with heq | hlt
  · exact heq
  · exfalso
    have := hρ hlt
    linarith
