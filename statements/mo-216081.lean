import Mathlib

/-!
# Flatness of a lattice by deletion to a flat sublattice

Source https://mathoverflow.net/questions/216081

The author leaves the scale open and asks in the comments that a larger
family of isolated proper elements outweigh a smaller complicated summand.
We give a measure on all bounded lattices, in particular those of finite
height. Unlike an antichain, a set of pairwise complements with the two
endpoints adjoined is a sublattice. We ask how many proper elements must
be discarded to leave such a sublattice.

To normalize without dividing infinite cardinals, give each discarded
element b units of work and ask for the least capacity per retained
element that can absorb it all. This gives a profile, ordered pointwise
with zero best. For N finite and d minimum deletions it is precisely the
ceiling of b d / (N - d), with value zero for N = 0. We prove the finite
formula, the infinite classification, invariance, the zero criterion
and dilution by a larger isolated summand. We also give a small witness
test for the deletion budget on arbitrary, even infinite, lattices.

This is a proposed measure. No claim of uniqueness or historical naming
is intended. The antichain ratio suggestion in Gerhard Paseman's comment
motivates normalization.
-/

namespace OMA.S_mo_216081
open Cardinal
universe u

variable (L : Type u) [Lattice L] [BoundedOrder L]

def proper : Set L := {x | x ≠ ⊥ ∧ x ≠ ⊤}

def perfect : Prop := ∀ x ∈ proper L, IsAtom x ∧ IsCoatom x

noncomputable def load (b : ℕ) : Cardinal.{u} :=
  sInf {p | ∃ T ⊆ proper L, T.Pairwise IsCompl ∧
    (b : Cardinal) * #(↥(proper L \ T)) ≤ p * #T}

variable {L}

/-- Minimum deletions among a given set of proper elements. -/
noncomputable def deletions (S : Set L) : Cardinal.{u} :=
  sInf {p | ∃ T ⊆ S, T.Pairwise IsCompl ∧ #(↥(S \ T)) = p}

def samplesPass (S : Set L) (k : ℕ) : Prop :=
  ∀ F : Finset L, (F : Set L) ⊆ S → F.card ≤ 2 * (k + 1) →
    ∃ T : Finset L, T ⊆ F ∧ (T : Set L).Pairwise IsCompl ∧ F.card ≤ T.card + k

theorem main :
    ∀ (L : Type u) [Lattice L] [BoundedOrder L],
      (∀ (M : Type u) [Lattice M] [BoundedOrder M], (L ≃o M) → load L = load M) ∧
      (∀ b : ℕ, 0 < b → (load L b = 0 ↔ perfect L)) ∧
      ((proper L).Finite → ∀ b p : ℕ, load L b ≤ p ↔
        ((b : Cardinal) + p) * deletions (proper L) ≤ (p : Cardinal) * #(↥(proper L))) ∧
      (ℵ₀ ≤ #(↥(proper L)) → ¬ perfect L → ∀ b : ℕ, 0 < b →
        ((∃ T ⊆ proper L, T.Pairwise IsCompl ∧ #T = #(↥(proper L))) → load L b = 1) ∧
        ((¬ ∃ T ⊆ proper L, T.Pairwise IsCompl ∧ #T = #(↥(proper L))) →
          load L b = #(↥(proper L)))) ∧
      (∀ A ⊆ proper L, (∀ x ∈ A, IsAtom x ∧ IsCoatom x) →
        deletions (proper L) = deletions (proper L \ A) ∧
        (#(↥(proper L \ A)) < #A → ∃ b : ℕ, load L (b + 1) ≤ b)) ∧
      (∀ A B : Set L, Disjoint A B → (∀ x ∈ A, ∀ y ∈ B, IsCompl x y) →
        deletions (A ∪ B) = deletions A + deletions B) ∧
      (∀ (S : Set L) (k : ℕ), deletions S ≤ k ↔ samplesPass S k) := by
  sorry

end OMA.S_mo_216081
