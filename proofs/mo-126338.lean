import OMAStatements.S_mo_126338
import Mathlib

open OMA.S_mo_126338 in
theorem OMA.solution : type_of% @OMA.S_mo_126338.main := by
  intro X M_seq hodd ⟨s, hs⟩ A hA
  refine ⟨fun n _ => s n, fun a hplay => hs ?_⟩
  have h := hodd _ (hA hplay)
  convert h using 1
  funext n
  simp only [play]
  rw [if_neg (by omega)]
  congr 1
  omega
