import Mathlib

/-!
# Mapping graphs to ordinals

Source https://mathoverflow.net/questions/178234 (Wojowu)

The question asks where graphs such as K₃,₃, K₅ and the Petersen graph occur
in a well-order extending the finite graph minor order. As pointed out in
the comments, no particular extension is specified. We ask for the possible
positions, keeping the order type of the extension fixed. A position is
zero-based, with predecessors indexed by the corresponding strict initial
segment. This treats a largest order type in exactly the same way as any
other realizable type, without assuming an ordinal notation for it.

The answer below uses sequences of graphs excluding the given minor. They
need not contain all minors of their terms or exhaust any prescribed class.
For a graph with an edge, in particular each example in the question, the
finite positions are exactly those starting at the number of distinct proper
minors. Position ω is also possible whenever the order type includes it.
-/

namespace OMA.S_mo_178234

open Set

/-- All finite simple graphs, including the empty graph. -/
abbrev Graph := Σ n : ℕ, SimpleGraph (Fin n)

/-- The branch-set definition of a graph minor. -/
def Minor (G H : Graph) : Prop :=
  ∃ B : Fin G.1 → Set (Fin H.1),
    (∀ v, (H.2.induce (B v)).Connected) ∧
    (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
    ∀ u v, G.2.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, H.2.Adj x y

/-- Represent an unlabeled graph by its principal minor ideal. Equality
is mutual minor containment, equivalently isomorphism for finite graphs.
Inclusion is the minor order. -/
def ideal (G : Graph) := {F | Minor F G}

abbrev Classes := ↥(range ideal)

def cl (G : Graph) : Classes := ⟨ideal G, mem_range_self G⟩

/-- The whole well-order can be used to enumerate the graph minor order. -/
def Realizable (ι : Type) [LinearOrder ι] : Prop :=
  ∃ e : Classes ≃ ι, Monotone e

/-- Some extension of this very order type puts H at i. -/
def Possible {ι : Type} [LinearOrder ι] (H : Classes) (i : ι) : Prop :=
  ∃ e : Classes ≃ ι, Monotone e ∧ e H = i

/-- A sequence with no later term a minor of an earlier term. It must
omit H and everything above H, and include every proper minor of H. -/
def Candidate {ι : Type} [LinearOrder ι] (H : Classes) (i : ι) : Prop :=
  ∃ f : Iio i → Classes, (∀ j k, f j ≤ f k → j ≤ k) ∧
    (∀ j, ¬ H ≤ f j) ∧ ∀ X, X < H → X ∈ range f

theorem main :
    Realizable ℕ ∧
    ∀ (ι : Type) [LinearOrder ι] [WellFoundedLT ι], Realizable ι →
      ∀ (G : Graph) (i : ι),
        (Possible (cl G) i ↔ Candidate (cl G) i) ∧
        ((∃ u v, G.2.Adj u v) →
          (∀ n : ℕ, Nonempty (Iio i ≃o Fin n) →
            (Possible (cl G) i ↔ Nat.card (Iio (cl G)) ≤ n)) ∧
          (Nonempty (Iio i ≃o ℕ) → Possible (cl G) i)) := by
  sorry

end OMA.S_mo_178234
