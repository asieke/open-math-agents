import Mathlib

/-!
# Interpolating the spike component of a continuous Shannon transform

Source: https://mathoverflow.net/questions/46219
Credit: @asieke. Question by Mr Colin. For background on spike
deconvolution see S. Mallat, A Wavelet Tour of Signal Processing,
3rd edition, §13.3. We use continuous real translations and scales.

The question asks whether wavelet interpolation can work and how to
select the region of influence of a spike. We give a sufficient method
with a worst-case error certificate. Model spikes as Dirac masses at
marked, separated locations z, with arbitrary unknown complex amplitudes c.
F denotes the clean Fourier spectrum. Use the two-sided Shannon mother,
dilation 1/r and the L¹ dilation convention, so the translation Fourier
transform of each coefficient slice is multiplication by the band window.
There is no periodicity assumption. The output is in Fourier coordinates,
so Plancherel gives the same L² error for the recovered signal.

Interpolate the spike response through the noisy observed CWT values
at the marked centers at one fine scale 1/H. Subtract the resulting
interpolant at every retained scale. This accounts even for the sidelobes,
whose pointwise bound is given first. Inverse CWT averages over one
octave with log scale u and retains frequencies up to B. The additional
edit D is in the translation variable, with slice L¹ norm at most δ.
Thus even changing individual coefficient values arbitrarily on null
sets costs zero. No a priori bound on spike amplitudes is needed.

The last assertions address complex wavelets generally. In translation
Fourier coordinates, P is the complex analysis multiplier along a log-scale
ray. Canonical synthesis has the given perturbation bound at that frequency.
A continuous mother spectrum G nonzero at DC fails the requisite energy
test, as happens for a Gaussian or an uncorrected Gabor-modulated Gaussian.
These are results about the continuous inverse, without a numerical model
of any particular implementation.
-/

open MeasureTheory
open scoped Real ComplexConjugate
noncomputable section
namespace OMA.S_mo_46219

variable {n : ℕ}

def phase (x ξ : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x * ξ)

def band (r : ℝ) := Set.Icc r (2*r) ∪ Set.Icc (-(2*r)) (-r)

def wave (r : ℝ) (F : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ ξ in band r, phase x ξ * F ξ

def train (z : Fin n → ℝ) (c : Fin n → ℂ) (ξ : ℝ) :=
  ∑ i, c i * phase (-z i) ξ

def observed (F : ℝ → ℂ) (z : Fin n → ℝ) (c : Fin n → ℂ) (ξ : ℝ) :=
  F ξ + train z c ξ

def window (r : ℝ) (F : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  if r ≤ |ξ| ∧ |ξ| ≤ 2*r then F ξ else 0

def edited (U : ℝ → ℂ) (z : Fin n → ℝ) (a : Fin n → ℂ)
    (D : ℝ → ℝ → ℂ) (r ξ : ℝ) : ℂ :=
  window r U ξ - window r (train z a) ξ + ∫ x, phase (-ξ) x * D r x

def synth (B : ℝ) (Y : ℝ → ℝ → ℂ) (ξ : ℝ) :=
  if |ξ| ≤ B then ∫ u in Set.Icc (0:ℝ) 1, Y (|ξ| / 2^u) ξ else 0

def energy (P : ℝ → ℂ) := ∫ t, ‖P t‖^2

def inverseRay (P Y : ℝ → ℂ) := (∫ t, conj (P t) * Y t) / (energy P : ℂ)

theorem main :
    (∀ (H x : ℝ), 0 < H → x ≠ 0 →
      ‖wave H (fun _ => 1) x‖ ≤ 2/(π*|x|)) ∧
    (∀ (n : ℕ) (z : Fin n → ℝ) (ρ H : ℝ), 0 < ρ → 0 < H →
      (∀ i j, i ≠ j → ρ ≤ |z i - z j|) →
      0 < 2*H - n*(2/(π*ρ)) →
      ∀ (F : ℝ → ℂ), Measurable F → MemLp F 2 volume →
      ∀ (E η : ℝ), 0 ≤ E → 0 ≤ η → energy F ≤ E^2 →
      ∀ (c y : Fin n → ℂ),
        (∀ j, ‖y j - wave H (observed F z c) (z j)‖ ≤ η) →
        (∃! a : Fin n → ℂ, ∀ j, wave H (train z a) (z j) = y j) ∧
        ∀ a : Fin n → ℂ, (∀ j, wave H (train z a) (z j) = y j) →
        let κ := (Real.sqrt (2*H)*E + η) / (2*H - n*(2/(π*ρ)))
        (∀ j, ‖a j - c j‖ ≤ κ) ∧
        ∀ (B δ : ℝ), 0 < B → 0 ≤ δ →
        ∀ D : ℝ → ℝ → ℂ, Measurable (Function.uncurry D) →
          (∀ r, 0 < r → Integrable (D r) ∧ (∫ x, ‖D r x‖) ≤ δ) →
          let R := synth B (edited (observed F z c) z a D)
          MemLp (fun ξ => R ξ - F ξ) 2 volume ∧
          energy (fun ξ => R ξ - F ξ) ≤
            2*B*(n*κ + δ)^2 + ∫ ξ in {ξ | B < |ξ|}, ‖F ξ‖^2) ∧
    (∀ P D : ℝ → ℂ, MemLp P 2 volume → 0 < energy P → MemLp D 2 volume →
      ∀ v : ℂ, ‖inverseRay P (fun t => P t * v + D t) - v‖^2 * energy P ≤ energy D) ∧
    (∀ G : ℝ → ℂ, ContinuousAt G 0 → G 0 ≠ 0 →
      ¬MemLp (fun t : ℝ => G (2^t)) 2 volume) := by
  sorry

end OMA.S_mo_46219
end
