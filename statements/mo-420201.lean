import Mathlib

/-!
# Weak compactness in the Lipschitz-free space

Source: https://mathoverflow.net/questions/420201
Question by Tomasz Kania (CC BY-SA). Credit: @asieke

We give a criterion in terms of finite configurations. At scale ε, take
any sequence of finite signed packets within ε/4 of the set, keeping
increasing finite lists of the carrier points. At some stage a finite
convex blend of strictly later packets must be within ε of a packet on
the old carrier. This uses the transportation norm only. Together with
boundedness it characterizes relative weak compactness. We give the
criterion for weak compactness itself as well.

We realize the free space by restricting the evaluations to the unit ball
of real Lip₀, with the topology of pointwise convergence there. The sup
norm on these restrictions is the operator norm by definition.
-/

namespace OMA.S_mo_420201

open Set

variable {X : Type*} [MetricSpace X]

/-- The closed unit ball of Lip₀ with base point o. -/
abbrev Tests (o : X) := {f : X → ℝ // f o = 0 ∧ LipschitzWith 1 f}

/-- The evaluation functional, restricted to the unit ball. -/
noncomputable def eval (o x : X) : BoundedContinuousFunction (Tests o) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun f => f.val x, (continuous_apply x).comp continuous_subtype_val⟩
    (dist x o + dist x o) (by
      have h (f : Tests o) : dist (f.val x) 0 ≤ dist x o := by
        simpa [f.property.1] using f.property.2.dist_le_mul x o
      intro f g
      exact (dist_triangle (f.val x) 0 (g.val x)).trans
        (add_le_add (h f) (by simpa only [dist_comm (g.val x) 0] using h g)))

/-- The Lipschitz-free Banach space as a closed linear span. -/
noncomputable def freeSpan (o : X) : Submodule ℝ (BoundedContinuousFunction (Tests o) ℝ) :=
  (Submodule.span ℝ (range (eval o))).topologicalClosure

abbrev Free (o : X) := ↥(freeSpan o)

noncomputable def delta (o x : X) : Free o :=
  ⟨eval o x, Submodule.le_topologicalClosure _
    (Submodule.subset_span (mem_range_self x))⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All real linear combinations of evaluations on a fixed finite carrier. -/
noncomputable def packets (δ : X → E) (S : Finset X) : Submodule ℝ E :=
  Submodule.span ℝ (δ '' (S : Set X))

/-- A test involving finite carriers, convex combinations and distances. -/
def CarrierTest (δ : X → E) (K : Set E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (S : ℕ → Finset X) (p : ℕ → E), Monotone S →
    (∀ j, p j ∈ packets δ (S j)) → (∀ j, ∃ x ∈ K, dist (p j) x < ε / 4) →
    ∃ i, ∃ z ∈ convexHull ℝ (p '' Ioi i), ∃ y ∈ packets δ (S i), dist z y < ε

theorem main : ∀ (X : Type*) [MetricSpace X] (o : X) (K : Set (Free o)),
    (IsCompact (closure (toWeakSpace ℝ (Free o) '' K)) ↔
      Bornology.IsBounded K ∧ CarrierTest (delta o) K) ∧
    (IsCompact (toWeakSpace ℝ (Free o) '' K) ↔
      IsClosed (toWeakSpace ℝ (Free o) '' K) ∧
      Bornology.IsBounded K ∧ CarrierTest (delta o) K) := by
  sorry

end OMA.S_mo_420201
