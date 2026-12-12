import Mathlib

/-!
# Which Weyl denominator gives a uniformly short numerator?

Source https://mathoverflow.net/questions/487134
Credit: @asieke

There is a normalization issue in the question. For odd k the displayed
constant term of Δ^k f g vanishes for invariant f,g, by a simple reflection.
Already for A₁ and k=1, any e²+c+e⁻² passes the displayed lower test.
The first assertion checks this degeneracy. In the usual normalization
giving characters at k=1 the weight is, up to overall sign, Δ^(2k),
and one inverts the monomials of the test polynomial. See Heckman,
An elementary approach to the hypergeometric shift operators of Opdam,
for the symmetric convention.

Can the half power Δ^k still give a short numerator? No, even for A₁
and k=2. We give the exact symmetric and both nonsymmetric polynomials
and show that all three numerators have arbitrarily many exponential
terms. Use j for the coefficient of e^(n−2j), so the centered second
difference is multiplication by Δ². The weight Δ⁴ acts by applying it
twice. Within the pair ±n order the positive weight first. Reversing
the convention reflects the nonsymmetric examples. Orthogonality to
lower terms of opposite parity is automatic.

There *is* a uniform formula using the full weight, both symmetric and
nonsymmetric. We give it in a form that works for any orbit blocks.
For symmetric polynomials take the blocks to be Weyl orbits and the
basis monomials to be sums over distinct orbit elements (rescale for
stabilizer factors). For nonsymmetric polynomials take singleton blocks.
In either case P_i is the block monomial plus the listed lower terms.
Assume the triangular orthogonal basis in the question. The theorem
gives every coefficient of Δ^d P_i as its squared norm times a signed
sum over chains, divided by the size of the target block. Only chains
staying above the initial dominant weight are needed. Take d=2k in
the usual convention, or d equal to the actual weight exponent if
multiplicity is indexed differently.

Here are the root data used in this general statement. Use the Weyl
denominator identity Δ = ∑ sign(w) e^(wρ). Fold weights to the dominant
chamber, writing the result in simple-root coordinates multiplied by a
common denominator. This map is subadditive since the dominant translate
dominates every translate. Use the translating Weyl element as a tag
(M = |W|). The bound H is the folded coordinate vector of ρ. Block
symmetry asks for the transitivity preserving the weight and all blocks,
automatic for singleton blocks and given by the Weyl group for symmetric
blocks with d even. The proof derives the explicit support bound
  M ∏ (d H_b + 1)
independent of the input highest weight. No restriction on the rank
or the shape of the lower sets is needed.
-/

namespace OMA.S_mo_487134

open Finset
open scoped Classical

abbrev Coeff := ℤ → ℚ

def delta (f : Coeff) : Coeff := fun j => f (j-1) - f (j+1)

def lap (f : Coeff) : Coeff := fun j => f (j-1) - 2 * f j + f (j+1)

def trunc (n : ℤ) (f : Coeff) : Coeff :=
  fun j => if 0 ≤ j ∧ j ≤ n then f j else 0

def symmP (n : ℤ) : Coeff :=
  trunc n (fun j => (j+1 : ℚ) * (n-j+1) / (n+1))

def plusP (n : ℤ) : Coeff :=
  trunc n (fun j => (j+1 : ℚ) * (n-j) * (n-j+1) / (n*(n+1)))

def minusP (n : ℤ) : Coeff :=
  trunc n (fun j => (j+1 : ℚ) * (j+2) * (n-j+1) / ((n+1)*(n+2)))

def Tests (n : ℤ) (p : Coeff) : Prop :=
  (∀ j, j < 0 ∨ n < j → p j = 0) ∧
  ∀ j, 0 < j → j < n → lap (lap p) j = 0

def SymmJac (n : ℤ) (p : Coeff) : Prop :=
  Tests n p ∧ p 0 = 1 ∧ ∀ j, p (n-j) = p j

def PositiveJac (n : ℤ) (p : Coeff) : Prop := Tests n p ∧ p 0 = 1 ∧ p n = 0
def NegativeJac (n : ℤ) (p : Coeff) : Prop := Tests n p ∧ p n = 1 ∧ lap (lap p) 0 = 0

variable {L W I B : Type} [AddCommGroup L] [Fintype W] {d M : ℕ}

noncomputable def denom (rho : W → L) (sign : W → ℚ) (d : ℕ) (x : L) : ℚ :=
  ∑ f : Fin d → W, if ∑ i, rho (f i) = x then ∏ i, sign (f i) else 0

structure Frame (L W I B : Type) [AddCommGroup L] [Fintype W] (d M : ℕ) where
  rho : W → L
  sign : W → ℚ
  H : B → ℕ
  fold : L → B → ℤ
  tri : ∀ x y b, fold (x+y) b ≤ fold x b + fold y b
  zero : ∀ b, fold 0 b = 0
  top : ∀ w b, fold (rho w) b ≤ H b
  tag : L → Fin M
  inj : ∀ x y, fold x = fold y → tag x = tag y → x = y
  block : I → Finset L
  dom : I → B → ℤ
  cover : ∀ x, ∃ i, x ∈ block i
  constant : ∀ i x, x ∈ block i → fold x = dom i
  symmetry : ∀ i u v, u ∈ block i → v ∈ block i →
    ∃ σ : L ≃+ L, σ u = v ∧ (∀ j z, σ z ∈ block j ↔ z ∈ block j) ∧
      ∀ x, denom rho sign d (σ x) = denom rho sign d x
  lower : I → Finset I
  rank : I → ℕ
  lt : ∀ i j, j ∈ lower i → rank j < rank i
  le : ∀ i j, j ∈ lower i → dom j ≤ dom i
  C : I → I → ℚ

variable (F : Frame L W I B d M)

noncomputable def raw (i : I) (x : L) : ℚ :=
  ∑ u ∈ F.block i, denom F.rho F.sign d (x-u)

noncomputable def numerator (i : I) (x : L) : ℚ :=
  raw F i x + ∑ j ∈ F.lower i, F.C i j * raw F j x

noncomputable def batch (i j : I) := ∑ x ∈ F.block j, numerator F i x

noncomputable def gram (i j : I) :=
  batch F i j + ∑ s ∈ F.lower j, F.C j s * batch F i s

def Orthogonal : Prop := ∀ i j, i ≠ j → gram F i j = 0

noncomputable def chains (i : I) : ℕ → I → ℚ
  | 0, j => if i = j then 1 else 0
  | t+1, j => (if i = j then 1 else 0) -
      ∑ s ∈ F.lower j with F.dom i ≤ F.dom s, F.C j s * chains i t s

theorem main :
    (∀ f : Coeff, (∀ j, f (-j) = f j) → delta f 0 = 0) ∧
    (∀ n : ℤ, 0 < n → ∀ p : Coeff,
      (SymmJac n p ↔ p = symmP n) ∧
      (PositiveJac n p ↔ p = plusP n) ∧
      (NegativeJac n p ↔ p = minusP n)) ∧
    (∀ N : ℕ, ∃ n : ℤ, 0 < n ∧ ∀ j : ℤ, 0 ≤ j → j ≤ N →
      lap (symmP n) j ≠ 0 ∧ lap (plusP n) j ≠ 0 ∧ lap (minusP n) j ≠ 0) ∧
    ∀ (L W I B : Type) [AddCommGroup L] [Fintype W] [Fintype B]
      (d M : ℕ) (F : Frame L W I B d M), Orthogonal F → ∀ i,
      (∀ x, numerator F i x ≠ 0 → ∀ b,
        F.dom i b ≤ F.fold x b ∧ F.fold x b ≤ F.dom i b + d * (F.H b : ℤ)) ∧
      (∀ j x, x ∈ F.block j →
        (F.block j).card * numerator F i x = gram F i i * chains F i (F.rank j) j) ∧
      {x | numerator F i x ≠ 0}.Finite ∧
      {x | numerator F i x ≠ 0}.ncard ≤ M * ∏ b, (d * F.H b + 1) := by
  sorry

end OMA.S_mo_487134
