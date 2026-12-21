import OMAStatements.S_mo_383858
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_383858.main := by
  intro α _ _ ⟨A, hsplit, hmono⟩
  have htop : (⊤ : α) ≠ ⊥ := top_ne_bot
  have h1 := (hsplit ⊤ htop).2
  rw [top_inf_eq] at h1
  have h2 := (hsplit (A ⊤)ᶜ h1).1
  apply h2
  apply le_bot_iff.mp
  calc (A ⊤)ᶜ ⊓ A (A ⊤)ᶜ ≤ (A ⊤)ᶜ ⊓ A ⊤ := inf_le_inf_left _ (hmono _ _ le_top)
    _ = ⊥ := compl_inf_self _
    _ ≤ ⊥ := le_rfl
