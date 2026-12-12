import Mathlib

/-!
# Direct integral representations of Banach spaces

Source: https://mathoverflow.net/questions/500942 (Gumby)
Credit: @asieke

The question asks for a class of well-behaved Boolean algebras admitting a
direct integral representation. We give a sharp criterion for the L¹ direct
integral in the separable real case. Write the Boolean algebra as the clopens
of its Stone space K, assumed second countable. No countable additivity of the
projections is required. The criterion controls the sum of the norms of all
the pieces of any vector over any disjoint family.

We specify the direct integral by generators and its norm on simple sections.
At t the fibre is the completion of the rational span of the generators
modulo the kernel of N t. The L¹ direct integral is the completion in the
integrated norm of the clopen-simple sections of this field, identifying
sections of distance zero. These sections suffice since the generators are
countable and the clopens generate the Borel sigma algebra. The displayed
identity sends a generator d on A to P A (j d), and sends multiplication by
a clopen indicator to the corresponding projection by the intersection law.
It gives an isometry onto a dense subspace of X in the equivalent norm V,
so completion gives the desired representation. The same C works in both
directions and C = 1 gives the isometric case.
-/

namespace OMA.S_mo_500942

open TopologicalSpace MeasureTheory

abbrev Core := ℕ →₀ ℚ

variable {K X : Type*} [TopologicalSpace K] [NormedAddCommGroup X] [NormedSpace ℝ X]
  (P : Clopens K → X →L[ℝ] X)

/-- A unital Boolean action by bounded projections. -/
structure BooleanAction : Prop where
  top : ∀ x, P ⊤ x = x
  bot : ∀ x, P ⊥ x = 0
  inter : ∀ A B x, P (A ⊓ B) x = P A (P B x)
  union : ∀ A B, Disjoint A B → ∀ x, P (A ⊔ B) x = P A x + P B x

def VariationBound (C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : ι → Clopens K),
    Pairwise (fun i k => Disjoint (A i) (A k)) →
    ∀ x, ∑ i, ‖P (A i) x‖ ≤ C * ‖x‖

def DirectIntegral [MeasurableSpace K] (C : ℝ) : Prop :=
  ∃ (μ : Measure K) (j : Core →+ X) (N : K → Seminorm ℚ Core) (V : Seminorm ℝ X),
    IsFiniteMeasure μ ∧ DenseRange j ∧
    (∀ (q : ℚ) d, j (q • d) = (q : ℝ) • j d) ∧
    (∀ d, Integrable (fun t => N t d) μ) ∧
    (∀ x, ‖x‖ ≤ V x ∧ V x ≤ C * ‖x‖) ∧
    ∀ (ι : Type) [Fintype ι] (A : ι → Clopens K),
      Pairwise (fun i k => Disjoint (A i) (A k)) →
      ∀ d : ι → Core, V (∑ i, P (A i) (j (d i))) =
        ∑ i, ∫ t in (A i : Set K), N t (d i) ∂μ

theorem main : ∀ {K X : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [TotallyDisconnectedSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
    (P : Clopens K → X →L[ℝ] X), BooleanAction P → ∀ C : ℝ, 1 ≤ C →
    (VariationBound P C ↔ DirectIntegral P C) := by
  sorry

end OMA.S_mo_500942
