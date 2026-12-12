import Mathlib

/-!
# Integrating out the free scale block of a Wishart kernel

Source: https://mathoverflow.net/questions/398216 (RenatoRenatoRenato)
Credit: @asieke

The variables of integration specified in the question are entries of the
scale V, with W fixed. We integrate once per distinct entry of the symmetric
block C, in dimension p = q+1. Positive factors independent of V, such as
powers of det W, may be put back by multiplication.

We allow any real α in the denominator (det V)^α. This distinguishes the
literal formula, α = 1, from the usual Wishart normalization, α = n/2.
The former diverges for every q ≥ 1. In general the threshold is α > q.
For the finite case we give a formula involving only linear algebra, real
powers and one ordinary gamma factor per eliminated row. This is a Schur
recursion for the inverse Wishart normalizing integral.

The nested sums of index sets order the coordinates so that adding one
row and column means adjoining a singleton. The integral below uses
ordinary Lebesgue measure on each new diagonal entry and each new vector
of off-diagonal entries. It extends the integrand by zero off the cone.
-/

namespace OMA.S_mo_398216

open Matrix MeasureTheory
open scoped Matrix ENNReal

def Ix : ℕ → Type
  | 0 => Empty
  | q+1 => Unit ⊕ Ix q

instance ixFin : (q : ℕ) → Fintype (Ix q)
  | 0 => inferInstanceAs (Fintype Empty)
  | q+1 =>
    let _ := ixFin q
    inferInstanceAs (Fintype (Unit ⊕ Ix q))

instance ixDec : (q : ℕ) → DecidableEq (Ix q)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | q+1 =>
    let _ := ixDec q
    inferInstanceAs (DecidableEq (Unit ⊕ Ix q))

abbrev Mat (ι : Type) := Matrix ι ι ℝ

def entry (x : ℝ) : Mat Unit := Matrix.of fun _ _ => x

def vec {ι : Type} (v : ι → ℝ) : Matrix ι Unit ℝ := Matrix.of fun i _ => v i

def border {ι : Type} (a : ℝ) (b : ι → ℝ) (C : Mat ι) : Mat (Unit ⊕ ι) :=
  fromBlocks (entry a) (vec b)ᴴ (vec b) C

noncomputable def symInt : (q : ℕ) → (Mat (Ix q) → ℝ≥0∞) → ℝ≥0∞
  | 0, F => F 0
  | q+1, F => symInt q fun C => ∫⁻ b : Ix q → ℝ, ∫⁻ a : ℝ, F (border a b C)

open Classical in
noncomputable def kernel {ι : Type} [Fintype ι] [DecidableEq ι] (α : ℝ)
    (W V : Mat ι) : ℝ≥0∞ :=
  if V.PosDef then ENNReal.ofReal (V.det ^ (-α) * Real.exp (-trace (V⁻¹ * W) / 2)) else 0

noncomputable def residual {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ℝ) (b : ι → ℝ) (W : Mat (Unit ⊕ ι)) : Mat ι :=
  let L : Matrix ι (Unit ⊕ ι) ℝ := Matrix.fromCols ((-a⁻¹) • vec b) 1
  L * W * Lᴴ

noncomputable def pivot {ι : Type} [Fintype ι] [DecidableEq ι] (W : Mat (Unit ⊕ ι)) : ℝ :=
  W.toBlocks₁₁ () () - (W.toBlocks₁₂ * W.toBlocks₂₂⁻¹ * W.toBlocks₂₁) () ()

noncomputable def factor (n : ℕ) (α D s : ℝ) : ℝ :=
  let k := α - 1 - (n : ℝ)/2
  (2 * Real.pi) ^ ((n : ℝ)/2) * D ^ (-(1 : ℝ)/2) * (s/2) ^ (-k) * Real.Gamma k

noncomputable def closedForm : (q : ℕ) → ℝ → Mat (Ix q) → ℝ
  | 0, _, _ => 1
  | n+1, α, W =>
    let M : Mat (Unit ⊕ Ix n) := W
    factor n α M.toBlocks₂₂.det (pivot M) * closedForm n (α-1) M.toBlocks₂₂

theorem main : ∀ (q : ℕ), 0 < q → ∀ (a : ℝ), 0 < a → ∀ (b : Ix q → ℝ)
    (W : Mat (Unit ⊕ Ix q)), W.PosDef → ∀ α : ℝ,
    symInt q (fun C => kernel α W (border a b C)) =
      if (q : ℝ) < α then
        ENNReal.ofReal (a ^ (-α) * Real.exp (-W.toBlocks₁₁ () () / (2*a)) *
          closedForm q α (residual a b W))
      else ∞ := by
  sorry

end OMA.S_mo_398216
