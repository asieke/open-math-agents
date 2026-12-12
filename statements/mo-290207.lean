import Mathlib

/-!
# Numerical integration of naive periods, including positive codimension

Source: https://mathoverflow.net/questions/290207
Formalization by @asieke. We use the intrinsic Euclidean volume measure of
the generic dimension k, as in the circle and quarter-circle examples.
A signed density relative to that measure is allowed.

Algorithmic conventions. Use real closed field decision and quantifier
elimination on rational data. The boundedness test and the projection
interior tests below are first-order tests (use open boxes). Take k as
the greatest successful dimension with default zero for the empty set.
Take positive integer bounds B on the coordinates and U on the density.
The latter exists for a rational function without poles on compact D.

We use the coordinate area formula for the integral. On the k-dimensional
regular locus with tangent projector P, the Jacobian J of a coordinate
projection is the square root of the corresponding principal k-minor of P.
In a projected fiber count positive and negative layers of the density
times J. Integration in the height coordinate gives the fiber sum. The
area formula contributes one more J. Summing over coordinate subsets gives
the intrinsic integral, since the sum of J² is 1 by Cauchy-Binet. Lower
dimensional strata project to null sets. This specifies the measure even
without a chosen atlas. Infinite fibers, on a null set, count as zero.

The result uses the standard finite output of semialgebraic preprocessing.
One bounds the numbers of points of finite fibers by cylindrical
decomposition. For each possible count, eliminate quantifiers in its
level test. Thus on every coordinate line each signed count is controlled
by at most q polynomial signs of degrees at most r, with a common bound M
on the counts. The theorem proves a deterministic precision rule for
these data. Neither decision procedures nor the classical area formula
are theorems being requested here. Grid values are integer counts at
rational arguments, so the output uses rational arithmetic.
-/

namespace OMA.S_mo_290207
open Classical Finset
noncomputable section

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℚ

structure Input (d : ℕ) where
  zeros : List (Poly d)
  nonpos : List (Poly d)
  num : Poly d
  den : Poly d

variable {d : ℕ}

def region (a : Input d) : Set (Point d) :=
  {x | (∀ p ∈ a.zeros, MvPolynomial.aeval x p = 0) ∧
       (∀ p ∈ a.nonpos, MvPolynomial.aeval x p ≤ 0)}

def density (a : Input d) (x : Point d) : ℝ :=
  MvPolynomial.aeval x a.num / MvPolynomial.aeval x a.den

def boxOK (a : Input d) (B : ℕ) : Prop :=
  ∀ x ∈ region a, ∀ i, |x i| ≤ (B : ℝ)

def dimTest (a : Input d) (k : ℕ) : Prop :=
  ∃ j : Fin k ↪ Fin d, (interior ((fun x : Point d => x ∘ j) '' region a)).Nonempty

def dimension (a : Input d) : ℕ :=
  ((range (d+1)).filter (dimTest a)).sup id

def tangent (a : Input d) (x v : Point d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y ∈ region a, ∃ t : ℝ, 0 < t ∧ t < ε ∧
    ∀ i, |(y i - x i) / t - v i| < ε

def projector (a : Input d) (x : Point d) (P : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  P.transpose = P ∧ P * P = P ∧ ∀ v, tangent a x v ↔ P.mulVec v = v

def axes (d k : ℕ) := (univ : Finset (Fin d)).powersetCard k

def sheet (a : Input d) (B U : ℕ) (s : Finset (Fin d)) (w : List ℝ) (sign : ℝ) :
    Set (Point d) :=
  {x | x ∈ region a ∧
    (∀ i : Fin s.card, x (s.orderEmbOfFin rfl i) = (B:ℝ) * (2 * w[i.val]?.getD 0 - 1)) ∧
    ∃ P, projector a x P ∧
      let J := Real.sqrt (P.submatrix (fun i : s => i.val) (fun i : s => i.val)).det
      (U:ℝ) * w[s.card]?.getD 0 < sign * density a x * J}

def layer (a : Input d) (B U : ℕ) (s : Finset (Fin d)) (w : List ℝ) : ℝ :=
  ((sheet a B U s w 1).ncard : ℝ) - ((sheet a B U s w (-1)).ncard : ℝ)

def cube : ℕ → (List ℝ → ℝ) → ℝ
  | 0, f => f []
  | m+1, f => ∫ x in (0:ℝ)..1, cube m (fun l => f (x::l))

def grid (N : ℕ) : ℕ → (List ℝ → ℝ) → ℝ
  | 0, f => f []
  | m+1, f => (N:ℝ)⁻¹ * ∑ j ∈ range N, grid N m (fun l => f (((j+1:ℕ):ℝ)/N :: l))

def scaled (a : Input d) (B U : ℕ) (rule : ℕ → (List ℝ → ℝ) → ℝ) : ℝ :=
  let k := dimension a
  (2 * (B:ℝ))^k * U * ∑ s ∈ axes d k, rule (k+1) (layer a B U s)

/-- The linewise output of quantifier elimination. Zero polynomials are allowed. -/
def Signs (m M q r : ℕ) (f : List ℝ → ℝ) : Prop :=
  (∀ w, List.length w = m → |f w| ≤ (M:ℝ)) ∧
  ∀ l t : List ℝ, l.length + t.length + 1 = m →
    ∃ p : Fin q → Polynomial ℝ, (∀ i, (p i).natDegree ≤ r) ∧
      ∀ x y : ℝ, (∀ i, (p i).eval x ≤ 0 ↔ (p i).eval y ≤ 0) →
        f (l ++ x::t) = f (l ++ y::t)

def budget (d k B U M q r : ℕ) : ℕ :=
  (2 * B)^k * U * (axes d k).card * ((k+1) * (2*M*(q*r)))

theorem main :
    ∀ (d : ℕ) (a : Input d),
    (Bornology.IsBounded (region a) ↔ ∃ B, boxOK a B) ∧
    (∀ j, dimTest a j → j ≤ dimension a) ∧
    (dimension a = 0 ∨ dimTest a (dimension a)) ∧
    ∀ B U M q r : ℕ, boxOK a B → (∀ x ∈ region a, MvPolynomial.aeval x a.den ≠ 0) →
      (∀ x ∈ region a, |density a x| ≤ (U:ℝ)) →
      (∀ s ∈ axes d (dimension a), Signs (dimension a + 1) M q r (layer a B U s)) →
      (∀ N : ℕ, 0 < N →
        |scaled a B U (grid N) - scaled a B U cube| ≤
          (budget d (dimension a) B U M q r : ℝ) / N) ∧
      ∀ h N : ℕ, 0 < N → budget d (dimension a) B U M q r * (2^h) ≤ N →
        |scaled a B U (grid N) - scaled a B U cube| ≤ ((2:ℝ)^h)⁻¹ := by
  sorry

end
end OMA.S_mo_290207
