import Mathlib

/-!
# Closed forms using an extended exponential field

Source: https://mathoverflow.net/questions/237919
Question by Anixx (CC BY-SA).
Credit: @asieke

We use the algebraic interpretation in the question and comments. Inputs
and outputs are ordinary complex numbers. Intermediate calculations and a
fixed finite list of constants are allowed in an extension field. Its
exponential is a group homomorphism onto the nonzero elements. Its logarithm
is a chosen right inverse there. They agree on ℂ with exp and the principal
logarithm. No topology, analyticity or restriction on new periods is assumed.

Each expression below is an explicit rational combination of the input and
constants with either one exp, one log, a sine and cosine, or one arctangent.
The denominators involving new constants are required nonzero. The complex
inverse sine uses the logarithmic formula with principal square root, and
inverse cosine is its complement. Trigonometric functions have the usual
complex meanings on their natural domains, with Mathlib's total conventions
also used at singularities.
-/

namespace OMA.S_mo_237919
noncomputable section

def asinC (z : ℂ) := -Complex.I * Complex.log
  (Complex.I * z + Complex.sqrt (1 - z ^ 2))

def acosC (z : ℂ) := (Real.pi : ℂ) / 2 - asinC z

variable {K : Type} [Field K] (i : ℂ →+* K) (E L : K → K)

def sine (x : K) :=
  (E (i Complex.I * x) - E (-(i Complex.I * x))) / (2 * i Complex.I)

def cosine (x : K) :=
  (E (i Complex.I * x) + E (-(i Complex.I * x))) / 2

def arc (x : K) :=
  -(i Complex.I) / 2 * L ((1 + x * i Complex.I) / (1 - x * i Complex.I))

def ExtendsComplex : Prop :=
  (∀ x y, E (x + y) = E x * E y) ∧ (∀ x, E x ≠ 0) ∧
  (∀ x, x ≠ 0 → E (L x) = x) ∧ (∀ z, E (i z) = i (Complex.exp z)) ∧
  (∀ z, L (i z) = i (Complex.log z)) ∧
  (∀ z, sine i E (i z) = i (Complex.sin z)) ∧
  (∀ z, cosine i E (i z) = i (Complex.cos z)) ∧
  (∀ z, arc i L (i z) = i (Complex.arctan z))

def ViaExp (f : ℂ → ℂ) : Prop :=
  ∃ a b c : K, ∀ z : ℂ, b - (a + i z) ≠ 0 ∧
    E (b / (b - (a + i z))) - c = i (f z)

def ViaLog (f : ℂ → ℂ) : Prop :=
  ∃ a b c : K, ∀ z : ℂ, a + i z ≠ 0 ∧ b - (c + i z) ≠ 0 ∧
    L (a + i z) - b / (b - (c + i z)) = i (f z)

def ViaTrig (f : ℂ → ℂ) : Prop :=
  ∃ a b c : K, ∀ z : ℂ, b - (a + i z) ≠ 0 ∧
    let x := (b / (b - (a + i z))) / i Complex.I
    cosine i E x + i Complex.I * sine i E x - c = i (f z)

def ViaArc (f : ℂ → ℂ) : Prop :=
  ∃ a b c : K, ∀ z : ℂ, a + i z ≠ 0 ∧ a + i z + 1 ≠ 0 ∧ b - (c + i z) ≠ 0 ∧
    let x := (a + i z - 1) / ((a + i z + 1) * i Complex.I)
    1 - x * i Complex.I ≠ 0 ∧
      2 * i Complex.I * arc i L x - b / (b - (c + i z)) = i (f z)

theorem main :
    ∃ (K : Type) (_ : Field K) (i : ℂ →+* K) (E L : K → K),
      ¬ Function.Surjective i ∧ ExtendsComplex i E L ∧
      ViaExp i E Complex.log ∧ ViaLog i L Complex.exp ∧
      ViaTrig i E asinC ∧ ViaTrig i E acosC ∧ ViaTrig i E Complex.arctan ∧
      ViaArc i L Complex.sin ∧ ViaArc i L Complex.cos ∧ ViaArc i L Complex.tan := by
  sorry

end
end OMA.S_mo_237919
