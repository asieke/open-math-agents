import Mathlib

/-!
# Maximum permanent of regular binary matrices in nondivisible orders

Source: https://yair-lavi.com/mincs-list/problem-4/ (Henryk Minc, Problem 4, 1978).
Credit: @asieke

A matrix is specified by the support of each column. The entries are zero or one
and every such matrix occurs. Both row and column sums must be k. The source
asks for the maximum, without proposing a value. The candidate here uses one
coefficient of a power of a polynomial in two families of variables, followed
by an integer root. It does not require a maximizing matrix as input.

The variables x track row sums, and a separate family of y variables tracks
each marked choice of one position in a column. The exponent of each y in the
desired monomial is one. The number of families can be very large. The
formula is intended as an exact expression, without an efficiency claim.
-/

namespace OMA.S_minc_maximum_permanent_k_regular_nondivisible

open MvPolynomial

/-- The binary matrix whose column j has ones in the set C j. -/
def binary {n : ℕ} (C : Fin n → Finset (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => if i ∈ C j then 1 else 0

/-- A single column, with x variables on the left and y variables on the right. -/
noncomputable def column (n k m : ℕ) :
    MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℕ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    (∏ i ∈ S, X (Sum.inl i)) * ∏ j : Fin m, ∑ i ∈ S, X (Sum.inr (j, i))

/-- The exponents of the coefficient to extract. -/
noncomputable def exponents (n k m : ℕ) : (Fin n ⊕ (Fin m × Fin n)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => k) (fun _ => 1))

/-- A uniform finite order for the coefficient formula. -/
def order (n : ℕ) : ℕ := (n * n + 1) * Nat.factorial n

/-- The proposed value, using only n and k. -/
noncomputable def value (n k : ℕ) : ℕ :=
  Nat.nthRoot (order n) (coeff (exponents n k (order n)) (column n k (order n) ^ n))

theorem main :
    ∀ n k : ℕ, 2 ≤ k → k < n → ¬ k ∣ n →
      IsGreatest {p : ℕ | ∃ C : Fin n → Finset (Fin n),
        (∀ j, (C j).card = k) ∧ (∀ i, ∑ j, binary C i j = k) ∧
        (binary C).permanent = p} (value n k) := by
  sorry

end OMA.S_minc_maximum_permanent_k_regular_nondivisible
