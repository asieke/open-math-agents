import Mathlib

/-!
# A Baire obstruction for real analytic section spaces

Source: https://mathoverflow.net/questions/423858
Question by Eduardo Longa (CC BY-SA). Credit: @asieke

No Baire vector topology is possible if even the scalar point observations
on a single sequence specified below are Borel measurable. In particular
this excludes Fréchet topologies with continuous evaluations, independently
of the choice of locally convex topology. Compare Vogt, DOI 10.4064/bc88-0-25,
on complemented Fréchet subspaces for the usual section topology.

We use the embedded model. S is a real analytic submanifold of a Euclidean
space, and the bundle is the range of an analytic family of projections P.
Analyticity of a section means locally admitting an ambient analytic
extension. The theorem itself applies to arbitrary subsets and normed
spaces satisfying the stated data. J parametrizes the analytic sections.
Values of representatives off S play no role.

For the compact finite-rank setting of the question, the standard
reduction to this model uses Grauert's real analytic embedding theorem
on the base and total space. Differentiate the latter embedding along
the fibers at the zero section to get a fiberwise linear injection.
Take orthogonal projection onto the image, analytic by the local frame
formula. See also Michor, Topics in Differential Geometry, §30.12.
These background embedding results are not part of the formal theorem.

Use a positive-dimensional patch with nonzero fiber. Choose an ambient
linear functional L with nonzero differential on the patch. Including L
as one of the analytic coordinates gives the arc γ. Take w nonzero on
the fiber at γ(0) and v witnessing this. The sequence may be chosen
arbitrarily along this arc approaching the center without hitting it.
The nondegeneracy conditions matter since the zero bundle or a compact
discrete base gives only a finite-dimensional section space.
-/

namespace OMA.S_mo_423858

open Set Filter Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def LocalAnalytic (S : Set E) (g : E → F) : Prop :=
  ∀ p ∈ S, ∃ h : E → F, AnalyticAt ℝ h p ∧ h =ᶠ[𝓝[S] p] g

def SectionOf (S : Set E) (P : E → F →L[ℝ] F) (g : E → F) : Prop :=
  LocalAnalytic S g ∧ ∀ p ∈ S, P p (g p) = g p

theorem main :
    ∀ (E F X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup X] [Module ℝ X]
      [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
      [MeasurableSpace X] [BorelSpace X] [BaireSpace X]
      (S : Set E) (P : E → F →L[ℝ] F) (J : X →ₗ[ℝ] (E → F))
      (γ : ℝ → E) (L : E →L[ℝ] ℝ) (v : F) (w : F →L[ℝ] ℝ) (r : ℕ → ℝ),
      (∀ p ∈ S, ∀ u, P p (P p u) = P p u) →
      (∀ u, LocalAnalytic S (fun p => P p u)) →
      (∀ x, SectionOf S P (J x)) →
      (∀ g, SectionOf S P g → ∃ x, EqOn (J x) g S) →
      AnalyticAt ℝ γ 0 →
      (∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ S ∧ L (γ t) - L (γ 0) = t) →
      w (P (γ 0) v) ≠ 0 →
      Tendsto r atTop (𝓝 0) → (∀ n, r n ≠ 0) → (∀ n, γ (r n) ∈ S) →
      ¬ ∀ n, Measurable (fun x => w (J x (γ (r n)))) := by
  sorry

end OMA.S_mo_423858
