import Mathlib

/-!
# Removing the middle Young idempotent in the degenerate affine Hecke algebra

Source: https://mathoverflow.net/questions/469530
Background: A. Kleshchev, Linear and Projective Representations of
Symmetric Groups, chapters 3–4. See also Fan Zhou's notes
https://www.math.columbia.edu/~fanzhou/files/notes_degen_aff_hecke.pdf
Credit: @asieke

Here is an algorithm, including the obstruction test and a formula for
all answers. Work with exact coefficients. It uses ordinary commutative
polynomial ideal membership, so one can for example use Gröbner
division, keeping track of the combinations of the input generators.
No bound on the degree of the answer is required.

We solve L F R = B. Take L = e_T, R = e_R and B = e_T P e_S Q e_R
in the question. L can be given by any sum of words in simple
transpositions with scalar coefficients (even dot polynomials on
the right of each word are allowed). No hypothesis on T, S, R or
their shapes is necessary. B can be arbitrary, so one test derived
from the two outside factors applies to every middle polynomial
product or linear combination of products.

I is the set of strands. T indexes adjacent pairs a,b, in order.
The PBW data required below are just the basic crossed relations
s X_a = X_b s - 1, s X_b = X_a s + 1, commutation with other dots
and scalars, and injective left polynomial coordinates (in the usual
PBW basis of permutations). Thus the result also works with extra
relations provided such coordinates still exist.

Put D = ∏_{i ≠ j} (X_i - X_j). Split D s into two terms with
permutation and identity commutation rules. Expanding gives one
column per permutation and a power of D to clear denominators.
Include *all* permuted copies of the PBW equations, introducing
a variable Y for each row. The columns become linear forms in Y
over the dot ring. Compute membership in their ordinary ideal,
or use the equivalent finite remainder test after flattening the
two sets of variables over ℂ. For any successful ideal certificate,
take the Y-constant terms, transport them back by inverse column
permutations and average. This last step enforces consistency of
the orbit values and avoids spurious solutions. All calculations
stay over the polynomial ring.
-/

namespace OMA.S_mo_469530
open Finset MvPolynomial
noncomputable section

abbrev A (I : Type) := MvPolynomial I ℂ
abbrev G (I : Type) := Equiv.Perm I

structure Data (I T H : Type) [DecidableEq I] [Ring H] where
  a : T → I
  b : T → I
  ne : ∀ t, b t ≠ a t
  dot : A I →+* H
  s : T → H
  scalar : ∀ (t : T) (r : ℂ), s t * dot (C r) = dot (C r) * s t
  cross : ∀ t i, s t * dot (X i) =
    dot (X (Equiv.swap (a t) (b t) i)) * s t +
      (if i = b t then 1 else if i = a t then -1 else 0)
  normal : H →+ (G I → A I)
  faithful : Function.Injective normal
  pbw : ∀ p v w, normal (dot p * v) w = p * normal v w

inductive Input (I T : Type)
  | dot : A I → Input I T
  | plus : Input I T → Input I T → Input I T
  | step : T → Input I T → Input I T

variable {I T H : Type} [DecidableEq I] [Fintype I] [Ring H] (d : Data I T H)

def value : Input I T → H
  | .dot p => d.dot p
  | .plus u v => value u + value v
  | .step t u => d.s t * value u

def count : Input I T → ℕ
  | .dot _ => 0
  | .plus u v => count u + count v
  | .step _ u => count u + 1

def gap (z : I × I) : A I := if z.1 = z.2 then 1 else X z.1 - X z.2

def D (I : Type) [DecidableEq I] [Fintype I] : A I := ∏ z : I × I, gap z

def omitGap (t : T) : A I := ∏ z ∈ univ.erase (d.b t,d.a t), gap z

def u (t : T) := d.dot (D I) * d.s t - d.dot (omitGap d t)

def swap (t : T) : G I := Equiv.swap (d.a t) (d.b t)

def act (g : G I) (p : A I) : A I := rename g p

def parts (R : H) : Input I T → G I → H
  | .dot p, g => if g = 1 then d.dot p * R else 0
  | .plus v w, g => d.dot (D I ^ count w) * parts R v g +
    d.dot (D I ^ count v) * parts R w g
  | .step t v, g => u d t * parts R v ((swap d t)⁻¹ * g) +
    d.dot (omitGap d t) * parts R v g

abbrev Row (I : Type) := G I × G I
abbrev Aux (I : Type) := MvPolynomial (Row I) (A I)

def pack (f : Row I → A I) : Aux I := ∑ i, C (f i) * X i

def column (v : Input I T) (R : H) (g : G I) : Aux I :=
  pack fun i => act i.1 (d.normal (parts d R v (i.1⁻¹ * g)) i.2)

def rhs (v : Input I T) (B : H) : Aux I :=
  pack fun i => act i.1 (D I ^ count v * d.normal B i.2)

def recover (c : G I → Aux I) : A I :=
  C (Fintype.card (G I) : ℂ)⁻¹ * ∑ g, act g⁻¹ (constantCoeff (c g))

def reduced (E : Finset ((Row I ⊕ I) →₀ ℕ)) (r : Aux I) : Prop :=
  ∀ a ∈ ((sumAlgEquiv ℂ (Row I) I).symm r).support, ∀ b ∈ E, ¬ b ≤ a

theorem main :
    ∀ {I T H : Type} [DecidableEq I] [Fintype I] [Ring H] (d : Data I T H)
      (v : Input I T) (R : H),
      (∀ F, d.dot (D I ^ count v) * (value d v * d.dot F * R) =
        ∑ g, d.dot (act g F) * parts d R v g) ∧
      (∀ B, (∃ F, value d v * d.dot F * R = B) ↔
        rhs d v B ∈ Ideal.span (Set.range (column d v R))) ∧
      (∀ F B, value d v * d.dot F * R = B ↔
        ∃ c : G I → Aux I, ∑ g, c g * column d v R g = rhs d v B ∧ recover c = F) ∧
      ∃ E : Finset ((Row I ⊕ I) →₀ ℕ),
        (∀ b : Aux I, ∃ (c : G I → Aux I) (r : Aux I),
          b = (∑ g, c g * column d v R g) + r ∧ reduced E r) ∧
        ∀ B (c : G I → Aux I) (r : Aux I),
          rhs d v B = (∑ g, c g * column d v R g) + r → reduced E r →
            ((∃ F, value d v * d.dot F * R = B) ↔ r = 0) := by
  sorry

end
end OMA.S_mo_469530
