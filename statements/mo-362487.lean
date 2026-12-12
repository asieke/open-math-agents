import Mathlib

/-!
# Functions preserving almost disjointness of partitions

Source: https://mathoverflow.net/questions/362487
Question by Jiayi Liu (CC BY-SA).
Credit: @asieke

The question asks for an analytic proof of the Borel case. A collection
of binary sequences is almost disjoint when for each bit only finitely many
columns are constantly that bit. On the requested dense subset of a nonempty
clopen set, each sufficiently late output bit must copy or complement a
single input bit, as in the finite observation in the question. The input
coordinate and the choice of sign can depend on the output coordinate.
-/

namespace OMA.S_mo_362487

abbrev Bits := ℕ → Bool

def AlmostDisjoint (P : Set Bits) : Prop :=
  ∀ b : Bool, {i : ℕ | ∀ x ∈ P, x i = b}.Finite

theorem main :
    ∀ Γ : Bits → Bits, Measurable Γ →
      (∀ P : Set Bits, AlmostDisjoint P → AlmostDisjoint (Γ '' P)) →
      ∃ U P : Set Bits, IsClopen U ∧ U.Nonempty ∧ P ⊆ U ∧ U ⊆ closure P ∧
        ∀ᶠ n in Filter.atTop, ∃ i : ℕ,
          (∀ x ∈ P, Γ x n = x i) ∨ (∀ x ∈ P, Γ x n = !(x i)) := by
  sorry

end OMA.S_mo_362487
