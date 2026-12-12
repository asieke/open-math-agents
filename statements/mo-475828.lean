import Mathlib

/-!
# Arbitrary sums of rank-one complex Wisharts

Source: https://mathoverflow.net/questions/475828 (user3826143)
Credit: @asieke

Take any covariance factors Lᵢ with Γᵢ = Lᵢ Lᵢᴴ, including singular ones.
In the standard circular Gaussian model the i-th column is yᵢ = Lᵢ zᵢ.
The zᵢ are independent, each with density π⁻ᵈ exp(−∑ⱼ |zⱼ|²) on ℂᵈ.
Thus W = ∑ᵢ yᵢ yᵢᴴ. We give a finite formula for every matrix moment,
the matrix Laplace transform on the positive cone, and upper tail bounds
for the largest eigenvalue, one for each positive moment order.

The formula sums over words of length k. A letter (i,a,b) represents
the matrix Lᵢ Eₐᵦ Lᵢᴴ. The product keeps word order. A word contributes
only if, for every (i,j), there are equally many occurrences of j as
the left and right index in letters from column i. Its multiplicity
is then the product of the factorials of these common counts.
-/

namespace OMA.S_mo_475828

open Matrix MeasureTheory
open scoped Matrix ENNReal ComplexOrder

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Sample (d m : ℕ) := Fin m → Fin d → ℂ
abbrev Letter (d m : ℕ) := Fin m × Fin d × Fin d

noncomputable def density (z : ℂ) : ℝ := Real.exp (-‖z‖^2) / Real.pi

noncomputable def gaussian (d : ℕ) : Measure (Fin d → ℂ) :=
  volume.withDensity fun z => ENNReal.ofReal (∏ j, density (z j))

noncomputable def law (d m : ℕ) : Measure (Sample d m) :=
  Measure.pi (fun _ => gaussian d)

variable {d m : ℕ}

def column (z : Fin d → ℂ) : Matrix (Fin d) Unit ℂ := Matrix.of fun i _ => z i

noncomputable def W (L : Fin m → Mat d) (z : Sample d m) : Mat d :=
  ∑ i, (L i * column (z i)) * (L i * column (z i))ᴴ

noncomputable def atom (L : Fin m → Mat d) (e : Letter d m) : Mat d :=
  L e.1 * single e.2.1 e.2.2 1 * (L e.1)ᴴ

def count {k : ℕ} (a : Fin k → Fin m × Fin d) (i : Fin m) (j : Fin d) : ℕ :=
  ∑ r, if a r = (i,j) then 1 else 0

def weight (n r : ℕ) : ℂ := if n = r then (n.factorial : ℂ) else 0

noncomputable def moment (L : Fin m → Mat d) (k : ℕ) : Mat d :=
  ∑ w : Fin k → Letter d m,
    (∏ i, ∏ j, weight (count (fun r => ((w r).1, (w r).2.1)) i j)
      (count (fun r => ((w r).1, (w r).2.2)) i j)) •
      (List.ofFn fun r => atom L (w r)).prod

theorem main : ∀ (d m : ℕ) (Γ : Fin m → Mat d), (∀ i, (Γ i).PosSemidef) →
    (∃ L : Fin m → Mat d, ∀ i, L i * (L i)ᴴ = Γ i) ∧
    IsProbabilityMeasure (law d m) ∧
    ∀ L : Fin m → Mat d, (∀ i, L i * (L i)ᴴ = Γ i) →
      (∀ k : ℕ, ∀ a b : Fin d,
        Integrable (fun z => (W L z ^ k) a b) (law d m) ∧
        (∫ z, (W L z ^ k) a b ∂law d m) = moment L k a b) ∧
      (∀ a b : Fin d, (∫ z, W L z a b ∂law d m) = (∑ i, Γ i) a b) ∧
      (∀ T : Mat d, T.PosSemidef →
        (∫ z, Real.exp (-(trace (T * W L z)).re) ∂law d m) =
          ∏ i, ‖(1 + (L i)ᴴ * T * L i).det‖⁻¹) ∧
      (∀ k : ℕ, 0 < k → ∀ t : ℝ, 0 < t →
        t^k * (law d m).real {z | ∃ x ∈ spectrum ℝ (W L z), t ≤ x} ≤
          (trace (moment L k)).re) := by
  sorry

end OMA.S_mo_475828
