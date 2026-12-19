import Mathlib

/-!
# Connected components of a certain real homogeneous space

Source: https://mathoverflow.net/questions/213000
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.

## The question
Let `m > 0`, `G = SU(2m,4m)` and `H = SU(2m,2m) × SU(2m)`, embedded block-diagonally in `G`, and `X = G/H`
(an affine variety over `ℝ`). The asker computes with Galois cohomology that `#π₀(X(ℝ)) = m + 1` and asks for a
classical proof. We state the count; the proof is meant to be classical (signature count, no Galois cohomology).

## Encoding
* `ℂ^{6m} = (ℂ^{2m} ⊕ ℂ^{2m}) ⊕ ℂ^{2m}`, index type `Idx m = (Fin (2m) ⊕ Fin (2m)) ⊕ Fin (2m)`, with the Hermitian
  form `J = diag(I_{2m}, -I_{2m}, -I_{2m})` of signature `(2m, 4m)`.
* `G(ℂ) = SL_{6m}(ℂ)` with its Mathlib (analytic) topology. The real form `G = SU(J) = SU(2m,4m)` is given by the
  antiholomorphic involution `σ(g) = J (gᴴ)⁻¹ J`, whose fixed points are exactly `SU(J)`.
* `H(ℂ) = SL_{4m}(ℂ) × SL_{2m}(ℂ)` embedded block-diagonally (first `4m` coordinates, last `2m` coordinates).
  On the first block `J` restricts to `diag(I_{2m}, -I_{2m})` (signature `(2m,2m)`), on the second to `-I_{2m}`
  (definite), so `σ` preserves `H(ℂ)` and the real form of `H` is `SU(2m,2m) × SU(2m)`.
* `X(ℂ) = G(ℂ)/H(ℂ)` (left cosets) with the quotient topology, which is the analytic topology of the complex
  points of the affine variety `G/H` (`H` is reductive, so `G/H` is affine and `(G/H)(ℂ) = G(ℂ)/H(ℂ)`).
* `X(ℝ)` is the set of points of `X(ℂ)` fixed by complex conjugation, i.e. the cosets `gH` with `g⁻¹ σ(g) ∈ H(ℂ)`,
  with the subspace topology (the Euclidean topology of the real points).
-/

namespace OMA.S_mo_213000

open Matrix

/-- Index type of `ℂ^{6m} = (ℂ^{2m} ⊕ ℂ^{2m}) ⊕ ℂ^{2m}`. -/
abbrev Idx (m : ℕ) : Type := (Fin (2 * m) ⊕ Fin (2 * m)) ⊕ Fin (2 * m)

/-- The Hermitian form `J = diag(I_{2m}, -I_{2m}, -I_{2m})` of signature `(2m, 4m)` on `ℂ^{6m}`. -/
def J (m : ℕ) : Matrix (Idx m) (Idx m) ℂ :=
  diagonal (Sum.elim (Sum.elim (fun _ => 1) (fun _ => -1)) (fun _ => -1))

/-- The complex points `G(ℂ) = SL_{6m}(ℂ)` of `G = SU(2m,4m)`. -/
abbrev GC (m : ℕ) : Type := SpecialLinearGroup (Idx m) ℂ

/-- The complex conjugation `σ(g) = J (gᴴ)⁻¹ J` of the real form `SU(J) = SU(2m,4m)` of `SL_{6m}`. -/
noncomputable def sigma (m : ℕ) (g : GC m) : GC m :=
  ⟨J m * ((g : Matrix (Idx m) (Idx m) ℂ)ᴴ)⁻¹ * J m, by
    simp [J, det_diagonal, Fintype.prod_sum_type, det_nonsing_inv, det_conjTranspose]⟩

/-- The block-diagonal embedding `SL_{4m}(ℂ) × SL_{2m}(ℂ) → SL_{6m}(ℂ)`, `(a, b) ↦ diag(a, b)`. -/
def blockDiag (m : ℕ) :
    SpecialLinearGroup (Fin (2 * m) ⊕ Fin (2 * m)) ℂ × SpecialLinearGroup (Fin (2 * m)) ℂ →* GC m where
  toFun ab := ⟨fromBlocks (ab.1 : Matrix _ _ ℂ) 0 0 (ab.2 : Matrix _ _ ℂ), by
    simp [det_fromBlocks_zero₂₁]⟩
  map_one' := by
    ext i j
    simp [fromBlocks_one]
  map_mul' a b := by
    ext i j
    change _ = (fromBlocks (a.1 : Matrix (Fin (2 * m) ⊕ Fin (2 * m)) (Fin (2 * m) ⊕ Fin (2 * m)) ℂ) 0 0
        (a.2 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) *
      fromBlocks (b.1 : Matrix (Fin (2 * m) ⊕ Fin (2 * m)) (Fin (2 * m) ⊕ Fin (2 * m)) ℂ) 0 0
        (b.2 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) : Matrix (Idx m) (Idx m) ℂ) i j
    simp [fromBlocks_multiply]

/-- The complex points `H(ℂ) = SL_{4m}(ℂ) × SL_{2m}(ℂ)` of `H = SU(2m,2m) × SU(2m)`, embedded block-diagonally. -/
def HC (m : ℕ) : Subgroup (GC m) := (blockDiag m).range

/-- The real points `X(ℝ)` of `X = G/H`: the cosets `gH ∈ G(ℂ)/H(ℂ)` fixed by complex conjugation,
i.e. with `g⁻¹ σ(g) ∈ H(ℂ)`. -/
def XR (m : ℕ) : Set (GC m ⧸ HC m) :=
  {x | ∃ g : GC m, x = (g : GC m ⧸ HC m) ∧ g⁻¹ * sigma m g ∈ HC m}

/-- `#π₀(X(ℝ)) = m + 1` for every `m > 0`. -/
theorem main : ∀ m : ℕ, 0 < m → Nat.card (ConnectedComponents (XR m)) = m + 1 := by
  sorry

end OMA.S_mo_213000
