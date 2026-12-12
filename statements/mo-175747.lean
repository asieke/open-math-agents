import Mathlib

/-!
# Measures orthogonal to holomorphic functions

Source: https://mathoverflow.net/questions/175747
Question by erz (CC BY-SA). Credit: @asieke

Neil Strickland's answer points out the examples from null-homotopic
contours. We give an internal criterion using only rectangles parallel
to coordinate axes, in every complex dimension.

Test on any finite tuple F of continuous functions. Compute the linear
span W of the vectors of their contour integrals. Discard W by projecting
along it. The resulting tuple must be absolutely integrable with mean
zero. Whenever F is itself integrable the test reduces to a purely
finite interpolation condition: the vector of its moments must be in W.
In particular this simpler criterion alone suffices for compact support,
the case relevant to the compact-open dual.

Write dμ = ρ dν, allowing the total variation and phase of an arbitrary
complex Radon measure. For positive measures take ρ = 1. Use the restriction
to G (ν can be extended by zero). Functions are arbitrary outside G.
No compactness of the support, boundary regularity or convexity assumption
is needed. The ordinary Lebesgue meaning of each integral includes absolute
integrability.
-/

namespace OMA.S_mo_175747

open Set MeasureTheory Complex

abbrev Vec (d : ℕ) := Fin d → ℂ

variable {d n : ℕ}

def axis (x : Vec d) (i : Fin d) (z : ℂ) : Vec d := x + Pi.single i z

def contours (G : Set (Vec d)) (F : Vec d → Vec n) : Set (Vec n) :=
  {b | ∃ (x : Vec d) (i : Fin d) (z w : ℂ),
    Rectangle z w ⊆ axis x i ⁻¹' G ∧
      b = wedgeIntegral z w (F ∘ axis x i) + wedgeIntegral w z (F ∘ axis x i)}

def W (G : Set (Vec d)) (F : Vec d → Vec n) : Submodule ℂ (Vec n) :=
  Submodule.span ℂ (contours G F)

def Annihilates (G : Set (Vec d)) (ν : Measure (Vec d)) (ρ : Vec d → ℂ) : Prop :=
  ∀ f : Vec d → ℂ, DifferentiableOn ℂ f G →
    IntegrableOn (fun x => ρ x * f x) G ν ∧ (∫ x in G, ρ x * f x ∂ν) = 0

def Test (G : Set (Vec d)) (ν : Measure (Vec d)) (ρ : Vec d → ℂ)
    (F : Vec d → Vec n) : Prop :=
  ∃ P : Vec n →L[ℂ] Vec n, LinearMap.ker P.toLinearMap = W G F ∧
    (∀ v, v - P v ∈ W G F) ∧
    IntegrableOn (fun x => ρ x • P (F x)) G ν ∧ (∫ x in G, ρ x • P (F x) ∂ν) = 0

theorem main : ∀ (d : ℕ) (G : Set (Vec d)), IsOpen G →
    ∀ (ν : Measure (Vec d)) (ρ : Vec d → ℂ),
    (Annihilates G ν ρ ↔
      ∀ (n : ℕ) (F : Vec d → Vec n), ContinuousOn F G → Test G ν ρ F) ∧
    (∀ (n : ℕ) (F : Vec d → Vec n), IntegrableOn (fun x => ρ x • F x) G ν →
      (Test G ν ρ F ↔ (∫ x in G, ρ x • F x ∂ν) ∈ W G F)) := by
  sorry

end OMA.S_mo_175747
