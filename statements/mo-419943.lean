import Mathlib

/-!
# Primes as expected values?

Source: https://mathoverflow.net/questions/419943
Question by Orges Leka (CC BY-SA).
Credit: @asieke

We follow question 1's indexing. For the k-th prime (one-based), sample
with replacement from the reduced residues greater than one modulo the
product of the first k−1 primes. The sample space is nonempty for k ≥ 3.
The prime gap at k thus corresponds to minima at k+1 and k, correcting
the index shift in question 2.

1. Independence across different k is a question about a joint law.
The sampling rule specifies the two marginals but leaves this law open.
We ask exactly when independence and dependence are possible for the
minima, including the degenerate sample space at k = 3.

2. The question requests bounds from probability inequalities without
specifying a rate. We give finite-sample upper and lower bounds using
only the mean at k, with the explicit width tending to zero. At k = 3
the single residue is 5, so the next gap is stated separately.
-/

namespace OMA.S_mo_419943

open Finset Filter

noncomputable def p (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

noncomputable def modulus (k : ℕ) : ℕ :=
  ∏ i ∈ range (k - 1), Nat.nth Nat.Prime i

noncomputable def pool (k : ℕ) : Finset ℕ :=
  (Icc 2 (modulus k)).filter (fun a => a.Coprime (modulus k))

/-- A uniformly random tuple represents independent uniform draws with replacement. -/
abbrev Draw (k m : ℕ) := Fin m → ↥(pool k)

noncomputable def least {k m : ℕ} (x : Draw k m) : ℕ :=
  if h : 0 < m then
    univ.inf' ⟨⟨0, h⟩, mem_univ _⟩ (fun i => (x i).val)
  else 0

/-- Joint masses in units of 1/(number of pairs of tuples).
Row and column sums prescribe uniform tuple marginals. -/
def Joint {k l m : ℕ} (w : Draw k m → Draw l m → ℝ) : Prop :=
  (∀ x y, 0 ≤ w x y) ∧
  (∀ x, ∑ y, w x y = Fintype.card (Draw l m)) ∧
  (∀ y, ∑ x, w x y = Fintype.card (Draw k m))

/-- Independence of minima, by factorization of their joint mass function. -/
def Independent {k l m : ℕ} (w : Draw k m → Draw l m → ℝ) : Prop :=
  ∀ u v : ℕ,
    let A := univ.filter (fun x : Draw k m => least x = u)
    let B := univ.filter (fun y : Draw l m => least y = v)
    (∑ x ∈ A, ∑ y ∈ B, w x y) = (A.card : ℝ) * B.card

noncomputable def mean (k m : ℕ) : ℝ :=
  (∑ x : Draw k m, (least x : ℝ)) / Fintype.card (Draw k m)

/-- Divide the excess mean by the probability of missing the least residue. -/
noncomputable def upper (k m : ℕ) : ℝ :=
  (mean k m - p k) / (((pool k).card - 1 : ℝ) / (pool k).card) ^ m

noncomputable def width (k m : ℕ) : ℝ :=
  modulus k * (((pool k).card - 2 : ℝ) / ((pool k).card - 1 : ℝ)) ^ m

theorem main :
    (∀ k l m : ℕ, 3 ≤ k → 3 ≤ l → k ≠ l → 0 < m →
      (∃ w : Draw k m → Draw l m → ℝ, Joint w ∧ Independent w) ∧
      ((∃ w : Draw k m → Draw l m → ℝ, Joint w ∧ ¬ Independent w) ↔
        4 ≤ k ∧ 4 ≤ l)) ∧
    (p 4 - p 3 = 2 ∧ ∀ k : ℕ, 4 ≤ k →
      (∀ m : ℕ, 0 < m →
        upper k m - width k m ≤ (p (k+1) : ℝ) - p k ∧
        (p (k+1) : ℝ) - p k ≤ upper k m) ∧
      Tendsto (width k) atTop (nhds 0)) := by
  sorry

end OMA.S_mo_419943
