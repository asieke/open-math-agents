import Mathlib

/-!
# Explicit periodic elliptic estimates from concentration of the data

Source: https://mathoverflow.net/questions/108398
Credit: @asieke. The source and its answer discuss De Giorgi iteration.
For related borderline estimates with Neumann conditions see A. Alberico
and A. Cianchi, Borderline sharp estimates for solutions to Neumann problems,
Ann. Acad. Sci. Fenn. Math. 32 (2007), 27–53.

Fix the parameter r arbitrarily. Write l for λ(r), f for f(·,r) and A for
a(·,r). The torus has period one in each coordinate and mass one.
Use the equivalent difference quotient convention for weak derivatives:
the quotients converge in L¹ to an L² gradient. For H¹ functions the
quotients in fact converge in L². Conversely L¹ convergence already
identifies the weak derivative by integrating against smooth tests.

A weak solution is tested against every periodic H¹ function. We work
with measurable representatives. No regularity in r is needed and only
the lower ellipticity bound enters. The main estimate works with any
summable profile of local L² masses as specified below. In particular
the result gives closed formulas for L² forcing through dimension three,
and for bounded forcing in every dimension. In dimension four and above no L² to
L∞ bound is possible, even for the identity matrix and continuous data.
The examples in the proof are finite trigonometric polynomials.
-/

open MeasureTheory Filter Topology
noncomputable section
namespace OMA.S_mo_108398

abbrev X (d : ℕ) := UnitAddTorus (Fin d)
abbrev prob (d : ℕ) : Measure (X d) :=
  Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)
abbrev Field (d : ℕ) := Fin d → X d → ℝ
abbrev Tensor (d : ℕ) := X d → Fin d → Fin d → ℝ

variable {d : ℕ}

def shift (i : Fin d) (n : ℕ) : X d :=
  Pi.single i (((n : ℝ) + 1)⁻¹ : ℝ)

def diff (u : X d → ℝ) (i : Fin d) (n : ℕ) (x : X d) : ℝ :=
  ((n : ℝ) + 1) * (u (x + shift i n) - u x)

structure Gradient (u : X d → ℝ) (G : Field d) : Prop where
  measurable : Measurable u
  square : MemLp u 2 (prob d)
  deriv : ∀ i, MemLp (G i) 2 (prob d)
  limit : ∀ i, Tendsto (fun n => ∫ x, |diff u i n x - G i x| ∂prob d) atTop (𝓝 0)

def form (A : Tensor d) (x : X d) (z w : Fin d → ℝ) : ℝ :=
  ∑ i, (∑ j, A x i j * z j) * w i

def density (A : Tensor d) (G H : Field d) (x : X d) :=
  form A x (fun j => G j x) (fun i => H i x)

structure Weak (l : ℝ) (A : Tensor d) (f u : X d → ℝ) (G : Field d) : Prop where
  positive : 0 < l
  elliptic : ∀ᵐ x ∂prob d, ∀ z, l * ∑ i, z i ^ 2 ≤ form A x z z
  source : MemLp f 2 (prob d)
  solution : Gradient u G
  centered : (∫ x, u x ∂prob d) = 0
  equation : ∀ v H, Gradient v H → Integrable (density A G H) (prob d) ∧
    (∫ x, density A G H x ∂prob d) = ∫ x, f x * v x ∂prob d

def scale (d k : ℕ) : ℝ := 2 * ((2 : ℝ)^d)^(k+1)

def Profile (f : X d → ℝ) (M : ℕ → ℝ) : Prop :=
  ∀ k, 0 < M k ∧ ∀ S : Set (X d), MeasurableSet S →
    scale d k ^ 2 * (prob d).real S ≤ 1 → (∫ x in S, f x ^ 2 ∂prob d) ≤ M k ^ 2

def stepCost (d : ℕ) (M : ℕ → ℝ) (k : ℕ) : ℝ :=
  4 * scale d (k+1) * M k / 16^k

theorem main :
    ∀ (d : ℕ), 0 < d →
    (∀ (l : ℝ) (A : Tensor d) (f u : X d → ℝ) (G : Field d),
      Weak l A f u G → ∀ F : ℝ, 0 < F → (∫ x, f x ^ 2 ∂prob d) ≤ F ^ 2 →
        (∀ M : ℕ → ℝ, Profile f M → Summable (stepCost d M) →
          ∀ᵐ x ∂prob d, |u x| ≤ (scale d 0 * F + ∑' k, stepCost d M k) / l) ∧
        (d ≤ 3 → ∀ᵐ x ∂prob d, |u x| ≤ (scale d 0 + 8 * scale d 1) * F / l) ∧
        ((∀ᵐ x ∂prob d, |f x| ≤ F) →
          ∀ᵐ x ∂prob d, |u x| ≤ (scale d 0 + 8 * 2^d) * F / l)) ∧
    (4 ≤ d → ∀ C : ℝ, ∃ (f u : X d → ℝ) (G : Field d),
      Weak 1 (fun _ i j => if i = j then 1 else 0) f u G ∧ Continuous f ∧ Continuous u ∧
      (∫ x, f x ^ 2 ∂prob d) ≤ 1 ∧ 0 < prob d {x | C < |u x|}) := by
  sorry

end OMA.S_mo_108398
end
