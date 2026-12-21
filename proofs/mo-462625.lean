import OMAStatements.S_mo_462625
import Mathlib

open OMA.S_mo_462625 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462625.main) := by
  intro h
  exact h (W := Unit) ⟨fun _ => True, fun _ => 0, fun _ => False⟩ () trivial
