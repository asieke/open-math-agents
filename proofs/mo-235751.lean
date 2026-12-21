import OMAStatements.S_mo_235751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235751.main := by
  intro p n _ G _ _ _ _ hG
  have hc : Group.nilpotencyClass (G × Multiplicative (ZMod p)) = Group.nilpotencyClass G := by
    rw [Group.nilpotencyClass_prod]
    have h1 : Group.nilpotencyClass (Multiplicative (ZMod p)) ≤ 1 := CommGroup.nilpotencyClass_le_one
    have h2 : 1 ≤ Group.nilpotencyClass G := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      rw [Group.nilpotencyClass_zero_iff_subsingleton] at h0
      exact not_subsingleton G h0
    omega
  refine ⟨?_, hc, ?_⟩
  · rw [Nat.card_prod, hG, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card,
      pow_succ]
  · rw [hc]
    ring
