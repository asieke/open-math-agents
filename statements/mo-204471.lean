import Mathlib

/-!
# Contracting a closed rubber band by least squared displacement

Source: https://mathoverflow.net/questions/204471
Question by Manfred Weis (CC BY-SA). Credit: @asieke

Use the continuous rectifiable-curve interpretation of length
parametrization. Speed c means every parameter subinterval has
arc length c times its width, equivalently Lipschitz with norm of
the velocity c almost everywhere in Euclidean space. We express
arc length as total variation. No extra smoothness, embeddedness or
pointwise differentiability at corners is imposed. Endpoints agree,
so each curve represents one period. The factor independent of the
curve in the kinetic energy has been omitted as in the question.

Take c = 1 - Δs/(2π). Determine the contracted band by minimizing
the displayed quadratic energy with only the closed convex chord
inequalities dist(Y(s),Y(t)) ≤ c(t-s) and the endpoint condition.
This convex problem has a unique solution and the relaxation is
exact on every subinterval. We include the squared-error certificate
for arbitrary feasible approximants. In particular this characterizes
the unique solution of the original constant-speed problem.

For actual computation take any strict time mesh including both endpoints.
Solve a finite convex quadratic minimization with Euclidean ball constraints
on adjacent differences, using left-endpoint quadrature. Only the entries
0 through n of the array u matter. Interpolate linearly between the nodes.
We prove realizability of every feasible array, existence of discrete
minimizers, and an explicit squared L² error bound for every relaxed
interpolant of every optimal array, tending to zero with mesh size.
-/

namespace OMA.S_mo_204471

open Set

noncomputable def period : ℝ := 2 * Real.pi

abbrev Param := Icc (0:ℝ) period

noncomputable def start : Param := ⟨0,le_rfl,by unfold period; positivity⟩

noncomputable def finish : Param := ⟨period,by unfold period; positivity,le_rfl⟩

noncomputable def clip := Set.projIcc 0 period (by unfold period; positivity)

abbrev Curve (E : Type) [NormedAddCommGroup E] := BoundedContinuousFunction Param E

variable {E : Type} [NormedAddCommGroup E]

def Relaxed (c : ℝ) (Y : Curve E) : Prop :=
  Y start = Y finish ∧ ∀ s t : Param, s ≤ t → dist (Y s) (Y t) ≤ c * (t.val - s.val)

def Band (c : ℝ) (Y : Curve E) : Prop :=
  Y start = Y finish ∧ ∀ s t : Param, s ≤ t →
    eVariationOn Y (Icc s t) = ENNReal.ofReal (c * (t.val - s.val))

noncomputable def energy (X Y : Curve E) : ℝ :=
  ∫ t in (0:ℝ)..period, dist (X (clip t)) (Y (clip t)) ^ 2

def Nodes (c : ℝ) (n : ℕ) (s : ℕ → Param) (u : ℕ → E) : Prop :=
  u 0 = u n ∧ ∀ i < n, dist (u i) (u (i+1)) ≤ c * ((s (i+1)).val - (s i).val)

noncomputable def cost (X : Curve E) (n : ℕ) (s : ℕ → Param) (u : ℕ → E) : ℝ :=
  ∑ i ∈ Finset.range n, ((s (i+1)).val - (s i).val) * dist (X (s i)) (u i)^2

def Best (X : Curve E) (c : ℝ) (n : ℕ) (s : ℕ → Param) (u : ℕ → E) : Prop :=
  Nodes c n s u ∧ ∀ v, Nodes c n s v → cost X n s u ≤ cost X n s v

def Fitted (c : ℝ) (n : ℕ) (s : ℕ → Param) (u : ℕ → E) (Z : Curve E) : Prop :=
  Relaxed c Z ∧ ∀ i ≤ n, Z (s i) = u i

def MeshSolution (X Y : Curve E) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (s : ℕ → Param), 0 < n → s 0 = start → s n = finish →
    (∀ i < n, s i < s (i+1)) →
    (∀ u : ℕ → E, Nodes c n s u ↔ ∃ Z, Fitted c n s u Z) ∧
    (∃ u, Best X c n s u) ∧
    ∀ (δ : ℝ), (∀ i < n, (s (i+1)).val - (s i).val ≤ δ) →
      ∀ u, Best X c n s u → ∀ Z, Fitted c n s u Z →
        energy Y Z ≤ 8 * period * δ * (3*‖X‖ + period)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Curve E) (c : ℝ), Band 1 X → 0 ≤ c → c ≤ 1 →
      ∃ Y : Curve E, Relaxed c Y ∧ Band c Y ∧
        (∀ Z : Curve E, Relaxed c Z → energy X Y + energy Y Z ≤ energy X Z) ∧
        (∀ Z : Curve E, Relaxed c Z ∨ Band c Z →
          energy X Y ≤ energy X Z ∧ (energy X Y = energy X Z ↔ Z = Y)) ∧
        MeshSolution X Y c := by
  sorry

end OMA.S_mo_204471
