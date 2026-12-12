import Mathlib

/-!
# A finite denominator formula for L(a ωₖ), including negative integers

Source: https://mathoverflow.net/questions/475085
Background: the Shapovalov pairing, and the usual quadratic Casimir
of a semisimple Lie algebra, as in D. Burde, Lie algebras, Chapter 3,
https://homepage.univie.ac.at/dietrich.burde/papers/burde_70_lie_algebra_course.pdf
Credit: @asieke

Use the variables Xᵢ = exp(-αᵢ) and remove the initial exp(a ωₖ)
from the character. The answer is numerator / denominator below.
Both are finite. Only one bounded lattice quadric is needed in the
numerator. Its coefficients are finite sums of signed minor sizes
of explicit polynomial matrices. There is no Kazhdan–Lusztig input
and no induction through the grades in the formula. The word matrices
can be large. The aim is a closed formula, with no efficiency claim.

Input conventions for finite type. Roots and grades are tuples of
simple-root coordinates. Write B for the Gram matrix and A for the
Cartan matrix with coroot first. Thus ρᵢ = (ρ, αᵢ) is Bᵢᵢ/2.
K is any upper bound on the squared lengths of the dual basis
vectors, giving the displayed coordinate bounds by Cauchy–Schwarz.
The positive pairing condition follows by expanding (β,β) for a
nonzero β in the positive cone. Simple reflection permutes the
positive roots other than the corresponding simple root.

The representation input uses just weight-space data in Chevalley
coordinates. The grade β piece is spanned by lowering words on the
highest vector. The simple raising operators satisfy the indicated
commutator, kill the highest vector, and lower grade. The absence of
any further singular vector expresses simplicity for a cyclic highest
weight module. The top projection is normalized on the highest vector.

For each positive root choose opposite root vectors dual under the
invariant form. J is the product F E on a grade, zero if the upper
grade is absent. The relation between adjacent grades is [E,F] = H
in this normalization. The last operator equality is the quadratic
Casimir in normal order. Indeed it is scalar (λ,λ+2ρ) on a cyclic
highest weight module and its Cartan part on weight μ contributes
(μ,μ+2ρ). These standard operator identities apply also in infinite
dimension. No character, linkage or multiplicity identity is assumed.
-/

namespace OMA.S_mo_475085
open Finset Module Matrix MvPowerSeries
open scoped Classical
noncomputable section

variable {n : ℕ}

abbrev Grade (n : ℕ) := Fin n →₀ ℕ
abbrev Series (n : ℕ) := MvPowerSeries (Fin n) ℂ

def atom (i : Fin n) : Grade n := Finsupp.single i 1

def ht (b : Grade n) := ∑ i, b i

def coroot (A : Fin n → Fin n → ℤ) (i : Fin n) (b : Grade n) :=
  ∑ j, A i j * b j

def sqLen (B : Fin n → Fin n → ℂ) (b : Grade n) :=
  ∑ i, (b i : ℂ) * ∑ j, B i j * b j

structure Roots (n : ℕ) where
  pos : Finset (Grade n)
  A : Fin n → Fin n → ℤ
  B : Fin n → Fin n → ℂ
  K : ℝ
  sym : ∀ i j, B i j = B j i
  diag : ∀ i, A i i = 2
  compat : ∀ i j, B i j = B i i / 2 * A i j
  positive : ∀ b ≠ 0, ∃ i, 1 ≤ coroot A i b
  Kpos : 0 < K
  bound : ∀ b i, (b i : ℝ)^2 ≤ K * ‖sqLen B b‖
  simple : ∀ i, atom i ∈ pos
  reflect : ∀ i, ∃ σ : Equiv.Perm (Grade n),
    (pos.erase (atom i)).map σ.toEmbedding = pos.erase (atom i) ∧
    ∀ b ∈ pos.erase (atom i), ∀ j,
      (σ b j : ℤ) = (b j : ℤ) - if j = i then coroot A i b else 0

variable (R : Roots n) (k : Fin n) (a : ℂ)

def rho (i : Fin n) := R.B i i / 2

def label (i : Fin n) : ℂ := if i = k then a else 0

def weight (i : Fin n) := rho R i * label k a i

def gap (L : Fin n → ℂ) (b : Grade n) :=
  (∑ i, 2 * (L i + rho R i) * b i) - sqLen R.B b

def innerAt (L : Fin n → ℂ) (b r : Grade n) :=
  ∑ i, (r i : ℂ) * (L i - ∑ j, R.B i j * b j)

def cutoff := ⌈R.K * ∑ i, ‖2 * (weight R k a i + rho R i)‖⌉₊

def shell : Finset (Grade n) :=
  let top := Finsupp.equivFunOnFinite.symm fun _ : Fin n => cutoff R k a
  (Icc 0 top).filter fun b => gap R (weight R k a) b = 0

def content (w : List (Fin n)) := (w.map atom).sum

def words (b : Grade n) : Finset (List (Fin n)) :=
  (univ.image (List.ofFn (n := ht b) (α := Fin n))).filter fun w => content w = b

abbrev FreeWords (n : ℕ) := List (Fin n) →₀ ℂ

def removeLetter (i : Fin n) (w : List (Fin n)) : FreeWords n :=
  ∑ j ∈ range w.length, if w[j]? = some i then
    Finsupp.single (w.take j ++ w.drop (j+1))
      (label k a i - (coroot R.A i (content (w.drop (j+1))) : ℂ))
    else 0

def deletion (i : Fin n) : End ℂ (FreeWords n) :=
  Finsupp.linearCombination ℂ (removeLetter R k a i)

def pairing (b : Grade n) : Matrix ↥(words b) ↥(words b) ℂ :=
  Matrix.of fun u w =>
    ((u.val.reverse.map (deletion R k a)).prod (Finsupp.single w.val 1)) []

def size (b : Grade n) : ℕ :=
  ((range ((words b).card + 1)).filter fun r =>
    ∃ f g : Fin r → ↥(words b), ((pairing R k a b).submatrix f g).det ≠ 0).sup id

def mon (b : Grade n) : Series n := monomial b 1

def denominator := ∏ r ∈ R.pos, (1 - mon r)

def numerator : Series n :=
  ∑ b ∈ shell R k a, monomial b
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal b, coeff p.1 (denominator R) * (size R k a p.2 : ℂ))

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def ket (v : V) (F : Fin n → End ℂ V) (w : List (Fin n)) := (w.map F).prod v

def piece (v : V) (F : Fin n → End ℂ V) (b : Grade n) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range (fun w : ↥(words b) => ket v F w.val))

def SimpleHighest (v : V) (F E : Fin n → End ℂ V) (π : V →ₗ[ℂ] ℂ) :=
  (∀ w, π (ket v F w) = if w = [] then 1 else 0) ∧
  (∀ i, E i v = 0) ∧
  (∀ i j w, E i (F j (ket v F w)) = F j (E i (ket v F w)) +
    if j = i then (label k a i - (coroot R.A i (content w) : ℂ)) • ket v F w else 0) ∧
  (∀ b i x, x ∈ piece v F b → E i x ∈ piece v F (b - atom i)) ∧
  (∀ b i x, x ∈ piece v F b → b i = 0 → E i x = 0) ∧
  (∀ b ≠ 0, ∀ x ∈ piece v F b, (∀ i, E i x = 0) → x = 0)

def Casimir (v : V) (F : Fin n → End ℂ V) :=
  ∃ J : Grade n → ∀ b, End ℂ (piece v F b),
    (∀ r ∈ R.pos, ∀ b, ¬r ≤ b → J r b = 0) ∧
    (∀ r ∈ R.pos, ∀ b, ∃ (e : piece v F (r+b) →ₗ[ℂ] piece v F b)
      (f : piece v F b →ₗ[ℂ] piece v F (r+b)),
      J r (r+b) = f.comp e ∧ e.comp f = J r b + innerAt R (weight R k a) b r • LinearMap.id) ∧
    (∀ b, (2 : ℂ) • (∑ r ∈ R.pos, J r b) =
      gap R (weight R k a) b • LinearMap.id)

def character (v : V) (F : Fin n → End ℂ V) : Series n :=
  fun b => (finrank ℂ (piece v F b) : ℂ)

theorem main :
    ∀ {n : ℕ} (R : Roots n) (k : Fin n) (a : ℂ)
      {V : Type} [AddCommGroup V] [Module ℂ V]
      (v : V) (F E : Fin n → End ℂ V) (π : V →ₗ[ℂ] ℂ),
      SimpleHighest R k a v F E π → Casimir R k a v F →
      (∀ b, finrank ℂ (piece v F b) = size R k a b) ∧
      (∀ b, coeff b (denominator R * character v F) ≠ 0 → b ∈ shell R k a) ∧
      denominator R * character v F = numerator R k a := by
  sorry

end
end OMA.S_mo_475085
