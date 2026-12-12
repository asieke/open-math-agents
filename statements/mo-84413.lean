import Mathlib

/-!
# A concrete derivative interpolation theorem with a sharp translation estimate

Source: https://mathoverflow.net/questions/84413
Credit: @asieke. Background on the two methods in A. P. Calderón,
Intermediate spaces and interpolation, the complex method, Studia Math.
24 (1964), 113–190, and Bergh and Löfström, Interpolation Spaces, §4.1.

Take the sup norm couple with weights 1 and exp(r n) on sequences.
The second endpoint is contained contractively in the first, so the sum
norm is the ordinary sup norm. Boundary norm inequalities below are written
coordinatewise. The second method at θ gives exactly the weight exp(θ r n).

We sharpen this classical type of interpolation formula by also optimizing
the limiting Lipschitz norm of differences under tiny vertical translations.
Its least possible value is twice the limsup of the weighted coordinates.
Both optima are simultaneous. Taking A = 2M recovers the norm formula.

This explains what using derivatives gains. A sequence saturating the
weighted bound at every coordinate has a second-method primitive but
cannot be obtained by value interpolation with uniformly continuous
boundary traces. The comparison class permits linear strip growth, hence
includes the usual bounded first-method functions with continuous traces
vanishing at infinity. As usual we take 0 < θ < 1 for interior derivatives.
-/

open Filter Topology Set

noncomputable section
namespace OMA.S_mo_84413

abbrev SeqSpace := BoundedContinuousFunction ℕ ℂ

def strip : Set ℂ := Complex.re ⁻¹' Icc 0 1

def interiorStrip : Set ℂ := Complex.re ⁻¹' Ioo 0 1

def edge (z : ℂ) : Prop := z.re = 0 ∨ z.re = 1

def slide (z : ℂ) (h : ℝ) : ℂ := z + Complex.I * h

def delta (G : ℂ → SeqSpace) (h : ℝ) (z : ℂ) := G (slide z h) - G z

def wt (r : ℕ → ℝ) (z : ℂ) (n : ℕ) := Real.exp (r n * z.re)

structure Regular (G : ℂ → SeqSpace) : Prop where
  cont : ContinuousOn G strip
  diff : DifferentiableOn ℂ G interiorStrip
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip, ‖G z‖ ≤ C * (1 + ‖z‖)

def ValueBound (r : ℕ → ℝ) (G : ℂ → SeqSpace) (M : ℝ) : Prop :=
  ∀ z : ℂ, edge z → ∀ n : ℕ, wt r z n * ‖G z n‖ ≤ M

def LipBound (r : ℕ → ℝ) (G : ℂ → SeqSpace) (M : ℝ) : Prop :=
  ∀ h : ℝ, ValueBound r (delta G h) (M * |h|)

def ShiftBound (r : ℕ → ℝ) (G : ℂ → SeqSpace) (A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝 0, LipBound r (delta G h) (A + ε)

def ValueClass (r : ℕ → ℝ) (F : ℂ → SeqSpace) : Prop :=
  Regular F ∧ (∃ M : ℝ, 0 ≤ M ∧ ValueBound r F M) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝 0, ValueBound r (delta F h) ε

theorem main : ∀ (r : ℕ → ℝ), (∀ n, 1 ≤ r n) → Tendsto r atTop atTop →
    ∀ θ : ℝ, θ ∈ Ioo (0:ℝ) 1 →
    (∀ (x : SeqSpace) (M A : ℝ), 0 ≤ M → 0 ≤ A →
      ((∃ G : ℂ → SeqSpace, Regular G ∧ LipBound r G M ∧ ShiftBound r G A ∧
          HasDerivAt G x (θ : ℂ)) ↔
       ((∀ n : ℕ, wt r θ n * ‖x n‖ ≤ M) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 2 * (wt r θ n * ‖x n‖) ≤ A + ε))) ∧
    (∃ x : SeqSpace, (∀ n : ℕ, wt r θ n * ‖x n‖ = 1) ∧
      (∃ G : ℂ → SeqSpace, Regular G ∧ LipBound r G 1 ∧ ShiftBound r G 2 ∧
        HasDerivAt G x (θ : ℂ)) ∧
      ¬ ∃ F : ℂ → SeqSpace, ValueClass r F ∧ F (θ : ℂ) = x) := by
  sorry

end OMA.S_mo_84413
end
