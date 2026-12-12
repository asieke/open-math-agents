import Mathlib

/-!
# A simultaneous tail bound for the Pearson correlation matrix

Source https://mathoverflow.net/questions/215710 by mic.

We take the usual jointly Gaussian reading, with T = d+1 independent
observations, and read Y_j in the displayed error as X_j. Use any Gram
factorization of the population correlation matrix by unit vectors v_i.
Thus all positive semidefinite correlation matrices, including singular
ones, are allowed. Each factor has an independent standard Gaussian
column of T raw observations. Centering is orthogonal projection off
the constant vector, i.e. subtracting the arithmetic sample mean.

The geometric parameter K counts planes sufficient to contain each
pair of population vectors together. Any choice works. For example,
in factor dimension at least two one can take one plane per unordered
pair (one plane also suffices for a singleton). Extra independent
factors with zero coefficients are harmless. For rank at most two a
single plane suffices however large N is. The integer m is freely
tunable, with larger m giving a better exponential rate. The second
estimate allows separate denominators B_p for the different planes.
A pair of population correlation r requires only
max(t, 1-r²+t|r|) on a plane covering it. The common choice 1+t²/4
always works by completing a square.
-/

namespace OMA.S_mo_215710
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Real
noncomputable section

abbrev V (L : ℕ) := EuclideanSpace ℝ (Fin L)

def contrasts (d : ℕ) : Submodule ℝ (V (d+1)) :=
  (ℝ ∙ (WithLp.toLp 2 (fun _ : Fin (d+1) => (1 : ℝ)) : V (d+1)))ᗮ

def pearson {d : ℕ} (x y : V (d+1)) : ℝ :=
  let P := (contrasts d).orthogonalProjectionOnto
  ⟪P x, P y⟫_ℝ / (‖P x‖ * ‖P y‖)

def column {L T : ℕ} (v : V L) (g : Fin L → V T) : V T :=
  ∑ l, v l • g l

def Covers {N L K : ℕ} (v : Fin N → V L) (u w : Fin K → V L) : Prop :=
  (∀ p, ‖u p‖ = 1 ∧ ‖w p‖ = 1 ∧ ⟪u p,w p⟫_ℝ = 0) ∧
  ∀ i j, ∃ p, ∃ a b c f : ℝ, v i = a • u p + b • w p ∧ v j = c • u p + f • w p

def tail {N L : ℕ} (v : Fin N → V L) (d : ℕ) (t : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin L => stdGaussian (V (d+1))).real
    {g | ∃ i j, t ≤ |pearson (column (v i) g) (column (v j) g) - ⟪v i,v j⟫_ℝ|}

def Admissible {N L K : ℕ} (v : Fin N → V L) (u w : Fin K → V L)
    (t : ℝ) (B : Fin K → ℝ) : Prop :=
  (∀ p, t ≤ B p) ∧
  ∀ i j, ∃ p, ∃ a b c f : ℝ, v i = a • u p + b • w p ∧ v j = c • u p + f • w p ∧
    1 - ⟪v i,v j⟫_ℝ^2 + t*|⟪v i,v j⟫_ℝ| ≤ B p

theorem main : ∀ (N L : ℕ) (v : Fin N → V L), (∀ i, ‖v i‖ = 1) →
    (2 ≤ L → ∃ K ≤ max 1 (N.choose 2), ∃ u w : Fin K → V L, Covers v u w) ∧
    (∀ (K d m : ℕ) (u w : Fin K → V L),
      1 ≤ d → 3 ≤ m → Covers v u w → ∀ t : ℝ, 0 < t →
      (let η := Real.cos (π / m) * t / (1 + t^2 / 4)
       tail v d t ≤ if t ≤ 2 then min 1 ((K : ℝ) * m * (Real.sqrt (1 - η^2))^d) else 0) ∧
      ∀ B : Fin K → ℝ, Admissible v u w t B →
        tail v d t ≤ ∑ p, (m : ℝ) * (Real.sqrt (1 - (Real.cos (π/m)*t/B p)^2))^d) := by
  sorry
end
end OMA.S_mo_215710
