import Mathlib

/-!
# Mixed moments of a normal–Wishart law

Source https://mathoverflow.net/questions/280106 by ejlouw. The comments
distinguish moments of the separate marginals. Here an expression may
involve both the mean and precision, with arbitrary real coefficients.
We give a finite gamma formula and a necessary and sufficient test for
the moment to exist, including cancellations.

Use the standard Bartlett representation of the Wishart law (M. S.
Bartlett, 1933), with W = S Sᵀ and any invertible S. In zero-based
indices the independent diagonal entries of the lower triangle L are
positive chi variates with ν-i degrees of freedom. Its strictly lower
entries and the extra vector z are independent standard normals. For
A = S L take K = A Aᵀ and μ = m + (A⁻¹)ᵀz / √λ. Conditional on L this
gives mean m and covariance (λ K)⁻¹ as required. Unused upper entries
are dummy independent normals. This specifies the normal–Wishart law
directly by its sampling representation. All densities below are with
respect to Lebesgue measure in those independent coordinates.

The only polynomial denominator needed is D = det L, a monomial.
Clear it, collect like terms, and lower the shape on each diagonal by
the degree in μ. For each remaining monomial, adding its exponents
to the shifted shapes must give strictly positive numbers.

In dimensions d ≥ 2 a raw monomial with r mean factors and any number
of precision entries has a finite moment exactly when r < ν-d+1. This
shortcut cannot be used in dimension one since then a precision factor
can cancel a singularity. The collected polynomial test covers all d.
-/

namespace OMA.S_mo_280106
open MeasureTheory Matrix MvPolynomial
open scoped Matrix
noncomputable section

abbrev Idx (d : ℕ) := Fin d ⊕ (Fin d × Fin d)
abbrev Poly (d : ℕ) := MvPolynomial (Idx d) ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d : ℕ}

def diagOnly : Idx d → Bool
  | .inl _ => false
  | .inr (i,j) => decide (i = j)

def shape (ν : ℝ) (q : ℕ) : Idx d → ℝ
  | .inl _ => 1
  | .inr (i,j) => if i = j then ν - i.val - q else 1

def kernel (δ : Bool) (b x : ℝ) : ℝ :=
  if x = 0 ∨ (δ = true ∧ x < 0) then 0
  else |x| ^ (b-1) * Real.exp (-(1/2) * x^2)

def factor (δ : Bool) (b : ℝ) (k : ℕ) : ℝ :=
  (if δ then 1 else 1+(-1:ℝ)^k) *
  ((1/2:ℝ) ^ (-(b+k)/2) * (1/2) * Real.Gamma ((b+k)/2))

def Z (d : ℕ) (ν : ℝ) : ℝ :=
  ∏ i : Idx d, factor (diagOnly i) (shape ν 0 i) 0

def density (ν : ℝ) (x : Idx d → ℝ) : ℝ :=
  (∏ i, kernel (diagOnly i) (shape ν 0 i) (x i)) / Z d ν

def lower {R : Type} [Zero R] (x : Idx d → R) : Matrix (Fin d) (Fin d) R :=
  fun i j => if j ≤ i then x (.inr (i,j)) else 0

def mean (m : Fin d → ℝ) (lam : ℝ) (S : Mat d) (x : Idx d → ℝ) : Fin d → ℝ :=
  m + (Real.sqrt lam)⁻¹ • (((S * lower x)⁻¹)ᵀ *ᵥ fun i => x (.inl i))

def precision (S : Mat d) (x : Idx d → ℝ) : Mat d :=
  (S * lower x) * (S * lower x)ᵀ

inductive Expr (d : ℕ)
  | const (r : ℝ)
  | mu (i : Fin d)
  | prec (i j : Fin d)
  | add (p q : Expr d)
  | mul (p q : Expr d)

def Expr.value (a : Fin d → ℝ) (K : Mat d) : Expr d → ℝ
  | .const r => r
  | .mu i => a i
  | .prec i j => K i j
  | .add p q => p.value a K + q.value a K
  | .mul p q => p.value a K * q.value a K

def Expr.degree : Expr d → ℕ
  | .const _ | .prec _ _ => 0
  | .mu _ => 1
  | .add p q => max p.degree q.degree
  | .mul p q => p.degree + q.degree

def D (d : ℕ) : Poly d := ∏ i : Fin d, X (.inr (i,i))

def symbolic (S : Mat d) : Matrix (Fin d) (Fin d) (Poly d) :=
  S.map C * lower X

def Expr.numerator (m : Fin d → ℝ) (lam : ℝ) (S : Mat d) : Expr d → Poly d
  | .const r => C r
  | .mu i => C (m i) * D d +
      C ((Real.sqrt lam)⁻¹ * S.det⁻¹) * ((symbolic S).adjugateᵀ *ᵥ fun j => X (.inl j)) i
  | .prec i j => (symbolic S * (symbolic S)ᵀ) i j
  | .add p q => p.numerator m lam S * D d ^ (max p.degree q.degree - p.degree) +
                q.numerator m lam S * D d ^ (max p.degree q.degree - q.degree)
  | .mul p q => p.numerator m lam S * q.numerator m lam S

/-- A single product of mean and precision entries with nonzero scalar coefficient. -/
def Expr.raw : Expr d → Prop
  | .const c => c ≠ 0
  | .mu _ | .prec _ _ => True
  | .add _ _ => False
  | .mul p q => p.raw ∧ q.raw

def admissible (ν : ℝ) (q : ℕ) (P : Poly d) : Prop :=
  ∀ e ∈ P.support, ∀ i, 0 < shape ν q i + (e i : ℝ)

def formula (ν : ℝ) (q : ℕ) (P : Poly d) : ℝ :=
  (∑ e ∈ P.support, coeff e P * ∏ i, factor (diagOnly i) (shape ν q i) (e i)) / Z d ν

theorem main : ∀ (d : ℕ) (ν lam : ℝ) (S : Mat d) (m : Fin d → ℝ),
    (d : ℝ) - 1 < ν → 0 < lam → S.det ≠ 0 →
    (∀ x : Idx d → ℝ, 0 ≤ density ν x) ∧
    (∫ x : Idx d → ℝ, density ν x) = 1 ∧
    ∀ e : Expr d,
      let f := fun x => e.value (mean m lam S x) (precision S x) * density ν x
      let P := e.numerator m lam S
      (Integrable f ↔ admissible ν e.degree P) ∧
      (Integrable f → (∫ x, f x) = formula ν e.degree P) ∧
      (2 ≤ d → e.raw → (Integrable f ↔ (e.degree : ℝ) < ν - d + 1)) := by
  sorry

end
end OMA.S_mo_280106
