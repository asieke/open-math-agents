import Mathlib

/-!
# A C¹ obstruction for random projective transformations

Source: https://mathoverflow.net/questions/132221
Credit: @asieke. The question discusses work of Bougerol and Lacroix,
Products of Random Matrices with Applications to Schrödinger Operators,
V.2.5, and Le Page for small Hölder exponents. For the essential radius
convention see R. D. Nussbaum, The radius of the essential spectrum,
Duke Math. J. 37 (1970), 473–478.

Write a real matrix of determinant one as the real linear map
z ↦ a z + b conj(z), with |a|² - |b|² = 1. A projective direction has
coordinate ζ = z / conj(z), or equivalently its doubled angle t modulo
2π. This realizes C¹ on the projective line by real 2π-periodic C¹
functions, with the maximum of the function and derivative sup norms.

We use the spectral radius formula by growth of the images of the
closed unit ball. For the essential spectral radius use the same formula
with finite covering radii instead of radii about zero (Nussbaum's
formula, unchanged by a fixed factor between radius and diameter).
Thus a strict gap is expressed by two positive exponential rates a < b.
Eventually the image admits finite covers at radius a^m, while at
arbitrarily large m its norm exceeds b^m.

No countably supported law with finite second moment in the matrix norm
|a|+|b| has a gap. In particular the additional noncompactness, absence
of finite invariant sets and exponential tails in the question do not
suffice. We also give circumstances with a gap. Take uniform rotations
with mass 1-p and diag(1/2,2) with mass p. These matrices generate an
unbounded group and have no common finite nonempty invariant collection
of directions. The exact threshold for a gap is p < 1/4.
-/

open Set Filter
open scoped Real ComplexConjugate

noncomputable section
namespace OMA.S_mo_132221

abbrev Fn := ℝ → ℝ
def turn : ℝ := 2 * π

structure MatrixLawAtom where
  a : ℂ
  b : ℂ
  detOne : ‖a‖^2 - ‖b‖^2 = 1

def action (A : MatrixLawAtom) (z : ℂ) : ℂ := A.a*z + A.b*conj z

def size (A : MatrixLawAtom) : ℝ := ‖A.a‖ + ‖A.b‖

def phase (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)

def angle (A : MatrixLawAtom) (t : ℝ) : ℝ :=
  t + 2 * A.a.arg + 2 * (1 + (A.b / A.a) * phase (-t)).arg

def atomic (A : ℕ → MatrixLawAtom) (p : ℕ → ℝ) (f : Fn) (t : ℝ) : ℝ :=
  ∑' i, p i * f (angle (A i) t)

def COne (f : Fn) : Prop :=
  Function.Periodic f turn ∧ Differentiable ℝ f ∧ Continuous (deriv f)

def ball (r : ℝ) (f : Fn) : Prop :=
  COne f ∧ (∀ x, |f x| ≤ r) ∧ ∀ x, |deriv f x| ≤ r

def boundedBy (T : Fn → Fn) (r : ℝ) : Prop :=
  ∀ f, ball 1 f → ball r (T f)

def covered (T : Fn → Fn) (r : ℝ) : Prop :=
  ∃ S : Set Fn, S.Finite ∧ (∀ g ∈ S, COne g) ∧
    ∀ f, ball 1 f → ∃ g ∈ S, ball r (T f - g)

def quasicompact (T : Fn → Fn) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧
    (∀ᶠ m : ℕ in atTop, covered (T^[m]) (a^m)) ∧
    ∃ᶠ m : ℕ in atTop, ¬ boundedBy (T^[m]) (b^m)

def stretch : MatrixLawAtom :=
  ⟨5/4,-3/4,by norm_num [norm_div]⟩

def mixed (p : ℝ) (f : Fn) (x : ℝ) : ℝ :=
  p * f (angle stretch x) + (1-p) * ((∫ t in (0:ℝ)..turn, f (x+t)) / turn)

theorem main :
    (∀ (A : MatrixLawAtom) (t : ℝ),
      phase (angle A t) =
        action A (phase (t/2)) / conj (action A (phase (t/2)))) ∧
    (∀ (A : ℕ → MatrixLawAtom) (p : ℕ → ℝ),
      (∀ i, 0 ≤ p i) → HasSum p 1 → Summable (fun i => p i * size (A i)^2) →
      (∃ C : ℝ, boundedBy (atomic A p) C) ∧ ¬ quasicompact (atomic A p)) ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      (∃ C : ℝ, boundedBy (mixed p) C) ∧ (quasicompact (mixed p) ↔ p < 1/4)) ∧
    (∀ R : ℝ, ∃ m : ℕ, R < ‖(action stretch)^[m] Complex.I‖) ∧
    (∀ S : Set ℂ, S.Finite → (∀ z ∈ S, ‖z‖ = 1) →
      (∀ t : ℝ, ∀ z ∈ S, phase t * z ∈ S) → S = ∅) := by
  sorry

end OMA.S_mo_132221
end
