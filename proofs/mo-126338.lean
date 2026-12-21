import OMAStatements.S_mo_126338
import Mathlib

/-- Player II ignores Player I and plays the sequence `s` that is not in `M`.
The odd-indexed subsequence of every resulting play is `s`, so no play lies in `M`,
hence none lies in `A ⊆ M`. -/
theorem OMA.solution : type_of% @OMA.S_mo_126338.main := by
  intro X M_seq hclosed hs A hA
  obtain ⟨s, hs⟩ := hs
  refine ⟨fun n _ => s n, fun a hplay => hs ?_⟩
  have h := hclosed _ (hA hplay)
  have heq : (fun n => OMA.S_mo_126338.play a (fun n _ => s n) (2 * n + 1)) = s := by
    funext n
    unfold OMA.S_mo_126338.play
    have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    rw [if_neg h1, h2]
  rw [heq] at h
  exact h
