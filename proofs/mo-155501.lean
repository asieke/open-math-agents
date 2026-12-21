import OMAStatements.S_mo_155501
import Mathlib

open OMA.S_mo_155501 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155501.main) := by
  intro h
  exact h (W := Unit) ⟨fun _ => True, fun _ => True, fun _ => False⟩ () trivial trivial
