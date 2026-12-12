import Mathlib

/-!
# Optimal soft Voronoi cells under a strict false alarm constraint

Source: https://mathoverflow.net/questions/119318
Question by Alexander Chervov (CC BY-SA). Credit: @asieke

Fix the label i being detected. Write P for the law of the received
vector given that i was sent, Q for its law given that another label
was sent. For uniform signals and independent additive noise these are
the noise law shifted by Sᵢ and the uniform mixture of the other shifts.
The formal question uses exactly these two conditional probabilities
and imposes no disjointness between different labels. We solve it for
arbitrary such laws, so the result also covers dependent noise.

Keep the strict inequality in part (1) of the question. We give a
criterion for all maximizers and a construction when they exist. In
particular, with equivalent diffuse laws (as for nonsingular Gaussian
noise) there is no maximizer at levels up to one. Finite unions of
open boxes always give arbitrarily accurate feasible approximations.
The coordinate sup metric on ℝⁿ makes its open balls axis-parallel
cubes and gives the usual Borel sets.
-/

namespace OMA.S_mo_119318

open Set MeasureTheory TopologicalSpace
open scoped ENNReal

abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Code := ℕ × ℚ

variable {n : ℕ}

def cube (n : ℕ) (i : Code) : Set (Space n) :=
  Metric.ball (denseSeq (Space n) i.1) (i.2 : ℝ)

def region (n : ℕ) (s : Finset Code) : Set (Space n) :=
  ⋃ i ∈ s, cube n i

def Feasible (Q : Measure (Space n)) (ε : ℝ≥0∞) (D : Set (Space n)) : Prop :=
  MeasurableSet D ∧ Q D < ε

def Optimal (P Q : Measure (Space n)) (ε : ℝ≥0∞) (D : Set (Space n)) : Prop :=
  Feasible Q ε D ∧ ∀ B, Feasible Q ε B → P B ≤ P D

/-- A full P carrier after removing the part of Q singular to P. -/
def Carrier (P Q : Measure (Space n)) (C : Set (Space n)) : Prop :=
  MeasurableSet C ∧ P Cᶜ = 0 ∧ Q.singularPart P C = 0

/-- A finite list of Q atoms to omit. Only countably many box tests remain. -/
def Passes (P Q : Measure (Space n)) (ε : ℝ≥0∞) (C : Set (Space n))
    (F : Finset (Space n)) : Prop :=
  (∀ x ∈ F, 0 < Q {x}) ∧ Q (C \ (F : Set (Space n))) < ε ∧
    ∀ s : Finset Code, Q (region n s) < ε → P (region n s) ≤ P (C \ (F : Set (Space n)))

theorem main : ∀ (n : ℕ) (P Q : Measure (Space n)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (ε : ℝ≥0∞), 0 < ε →
    (∃ C, Carrier P Q C) ∧
    (∀ C, Carrier P Q C →
      (∀ D, Optimal P Q ε D ↔ Feasible Q ε D ∧
        ∃ F : Finset (Space n), Passes P Q ε C F ∧ D =ᵐ[P] C \ (F : Set (Space n))) ∧
      ((∃ D, Optimal P Q ε D) ↔ ∃ F, Passes P Q ε C F)) ∧
    (∀ η : ℝ≥0∞, 0 < η → ∃ s : Finset Code, Feasible Q ε (region n s) ∧
      ∀ D, Feasible Q ε D → P D ≤ P (region n s) + η) ∧
    (Q ≪ P → NullSingletonClass Q → ε ≤ 1 → ¬ ∃ D, Optimal P Q ε D) := by
  sorry

end OMA.S_mo_119318
