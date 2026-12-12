import Mathlib

/-!
# Analyticity of volume in embedding and normal graph charts

Source: https://mathoverflow.net/questions/422240 (Eduardo Longa)
Credit: @asieke

Both questions have an affirmative answer. Here is a coordinate form
including arbitrary codimension. We use an analytic local addition e,
in particular the Riemannian exponential for an analytic metric g.

The integration variables are source coordinates. Use finitely many
relatively compact chart pieces and a smooth partition of unity, taking
the partition weights into the finite measures. In an embedding chart
one writes the new map as e(p,w), with first derivatives given by the
differential of e on the columns (dp,dw). The first assertion takes
these values and derivatives as the affine variables. The second uses
a scalar parameter function f, setting w = fN and
dw = df N + f dN for the fixed normal field N. The jet at a fixed
map is the offset A, and L evaluates the first jet of a variation.
Thus L is uniformly bounded in the C^k norm for every k ≥ 1. The
compact sets in the hypotheses may be the ranges over the closed
chart pieces. Positivity of the determinant is precisely the immersion
condition in Riemannian coordinates.

The resulting local power series sum over the finite chart cover. For
smooth maps one can restrict the C^1 series by the continuous inclusion
in these charts. The same applies to the usual finer analytic mapping
space topology. No analyticity of the fixed immersion or its normal as
functions of the source point is required. In fact the theorem allows
measurable jet data with relatively compact range in the regular set,
even without operator-norm measurability of the evaluation family.
-/

namespace OMA.S_mo_422240

open MeasureTheory Set Filter
open scoped Topology

abbrev Point (m : ℕ) := Fin m → ℝ
abbrev Values (n m : ℕ) := Point m × (Fin n → Point m)
abbrev Jet (n m : ℕ) := (Point m × Point m) × (Fin n → Point m × Point m)
abbrev NormalData (n m : ℕ) := Values n m × Values n m × ℝ × (Fin n → ℝ)
abbrev MetricField (m : ℕ) := Point m → Point m →L[ℝ] Point m →L[ℝ] ℝ

variable {n m : ℕ}

noncomputable def normal (z : NormalData n m) : Jet n m :=
  let (p,N,f,df) := z
  ((p.1,f • N.1),fun i => (p.2 i,df i • N.1 + f • N.2 i))

noncomputable def gram (e : Point m × Point m → Point m) (g : MetricField m)
    (z : Jet n m) : Matrix (Fin n) (Fin n) ℝ :=
  let v := fun i => fderiv ℝ e z.1 (z.2 i)
  Matrix.of fun i j => g (e z.1) (v i) (v j)

noncomputable def density (e : Point m × Point m → Point m) (g : MetricField m)
    (z : Jet n m) : ℝ := Real.sqrt (gram e g z).det

def VolumeAnalytic (n m : ℕ) {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] (J : Z → Jet n m) : Prop :=
  ∀ (ι X : Type) [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : ι → Point m × Point m → Point m) (g : ι → MetricField m)
    (K : ι → Set Z), (∀ i, IsCompact (K i)) →
    (∀ i, ∀ z ∈ K i, AnalyticAt ℝ (e i) (J z).1 ∧
      AnalyticAt ℝ (g i) (e i (J z).1) ∧ 0 < (gram (e i) (g i) (J z)).det) →
    ∀ (Ω : ι → Type) [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
      (A : ∀ i, Ω i → Z) (L : ∀ i, Ω i → X →L[ℝ] Z),
      (∀ i, Measurable (A i)) → (∀ i x, A i x ∈ K i) →
      (∀ i v, Measurable (fun x => L i x v)) →
      (∀ i, ∃ B : ℝ, ∀ x, ‖L i x‖ ≤ B) →
      let area := fun i v x => density (e i) (g i) (J (A i x + L i x v))
      (∀ᶠ v in 𝓝 (0:X), ∀ i, Integrable (area i v) (μ i)) ∧
        AnalyticAt ℝ (fun v => ∑ i, ∫ x, area i v x ∂μ i) 0

theorem main : ∀ n m : ℕ, VolumeAnalytic n m id ∧ VolumeAnalytic n m normal := by
  sorry

end OMA.S_mo_422240
