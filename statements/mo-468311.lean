import Mathlib

/-!
# SL₂ multiplicities from cycles of slot permutations

Source: https://mathoverflow.net/questions/468311 (Malkoun)
Background: Will Sawin's comment there on the Schur–Weyl reduction.
Credit: @asieke

The formula below uses signed counts of two-colorings. It uses neither
symmetric-group irreducible matrices nor ranks. It works for any weighted
list of permutations acting on (ℂ²)⊗ⁿ. Thus for the two questions take
I = H × G and p(h,g) = h g h⁻¹ or h g respectively, with c(h,g) the
coefficient of g in the character projector. For irreducible χ this is
χ(1) χ(g⁻¹)/|G|. The proof does not require the resulting operator to be
a projection or normal.

A tensor word has weight n-2k if its second basis vector occurs in k
slots. The layer at k indexes those words by their sets of such slots.
The matrix on this layer is the indicated sum of slot permutations.
The Lie algebra raising operator replaces one occurrence of the second
basis vector by the first. Thus the kernel on the image gives the
highest vectors. As usual for finite dimensional SL₂(ℂ) modules, the
dimension of this kernel in weight n-2j is the multiplicity of
Sym^(n-2j)(ℂ²), for 2j ≤ n. We prove both that dimension formula and
the complete character identity: the irreducible with highest weight
n-2j contributes one copy in every layer j through n-j.

For each r, arrange r rows of n slots. A permutation of the rows and a
pair of input permutations at each row give a permutation of the grid.
Use one bit per cycle, requiring exactly k ones in each row. Take the
signed weighted sum below and retain the largest r with nonzero sum.
First differences give the desired multiplicities.
-/

namespace OMA.S_mo_468311
open Finset Matrix Equiv
open scoped Classical ComplexConjugate
noncomputable section

variable {n r : ℕ} {I : Type}

abbrev Layer (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

def move (g : Perm (Fin n)) {k : ℕ} (s : Layer n k) : Layer n k :=
  ⟨s.val.map g.toEmbedding, by simp [s.property]⟩

def raise (n k : ℕ) : Matrix (Layer n k) (Layer n (k+1)) ℂ :=
  Matrix.of fun a b => if a.val ⊆ b.val then 1 else 0

variable (p : I → Perm (Fin n)) (c : I → ℂ)

def turn (σ : Perm (Fin r)) (q : Fin r → I × I) (x : Fin r × Fin n) :=
  (σ x.1, (p (q x.1).2).symm (p (q x.1).1 x.2))

abbrev Orbits (σ : Perm (Fin r)) (q : Fin r → I × I) :=
  Quot (fun x y => turn p σ q x = y)

def colors (k : ℕ) (σ : Perm (Fin r)) (q : Fin r → I × I) :=
  Nat.card {u : Orbits p σ q → Bool // ∀ b : Fin r,
    (univ.filter fun a : Fin n => u (Quot.mk _ (b,a)) = true).card = k}

def weight (q : Fin r → I × I) : ℂ :=
  ∏ b, conj (c (q b).1) * c (q b).2

variable [Fintype I]

def signed (k r : ℕ) : ℂ :=
  ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) *
    ∑ q : Fin r → I × I, weight c q * (colors p k σ q : ℂ)

def size (k : ℕ) :=
  (range (Fintype.card (Layer n k) + 1)).sup
    (fun r => if signed p c k r ≠ 0 then r else 0)

def copies : ℕ → ℕ
  | 0 => size p c 0
  | k+1 => size p c (k+1) - size p c k

def tensor (k : ℕ) : Matrix (Layer n k) (Layer n k) ℂ :=
  Matrix.of fun a b => ∑ i, if move (p i) b = a then c i else 0

def space (k : ℕ) := LinearMap.range (tensor p c k).mulVecLin

def highest : ℕ → ℕ
  | 0 => Module.finrank ℂ (space p c 0)
  | k+1 => Module.finrank ℂ (space p c (k+1) ⊓ LinearMap.ker (raise n k).mulVecLin :
      Submodule ℂ (Layer n (k+1) → ℂ))

theorem main :
    ∀ {n : ℕ} {I : Type} [Fintype I] (p : I → Perm (Fin n)) (c : I → ℂ),
      (∀ k, raise n k * tensor p c (k+1) = tensor p c k * raise n k) ∧
      (∀ j, 2*j ≤ n → highest p c j = copies p c j) ∧
      (∀ k, k ≤ n → Module.finrank ℂ (space p c k) =
        ∑ j ∈ range (min k (n-k)+1), copies p c j) := by
  sorry

end
end OMA.S_mo_468311
