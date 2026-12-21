import OMAStatements.S_mo_417791
import Mathlib

namespace OMA.P_mo_417791

theorem main_proof :
    (99 : ZMod (13 ^ 2)) ^ 2 = -1 ∧
    (4 : ZMod (13 ^ 2)) * 43 = 3 ∧
    ∃ q : ℤ,
      (∑ c ∈ Finset.Icc (1 : ℕ) 12,
          (c : ZMod (13 ^ 3)) ^ (13 ^ 2 * 3) * (1 - (c : ZMod (13 ^ 3))) ^ (13 ^ 2 * 3)) =
        (13 : ZMod (13 ^ 3)) * (q : ZMod (13 ^ 3)) ∧
      (99 : ZMod (13 ^ 2)) * (q : ZMod (13 ^ 2)) =
        ((-1 : ZMod (13 ^ 2)) ^ 43 *
          ∏ k ∈ (Finset.Ico (1 : ℕ) 43).filter (fun k => ¬ 13 ∣ k), (k : ZMod (13 ^ 2))) ^ 2 := by
  refine ⟨by decide, by decide, 37, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

end OMA.P_mo_417791

theorem OMA.solution : type_of% @OMA.S_mo_417791.main := OMA.P_mo_417791.main_proof
