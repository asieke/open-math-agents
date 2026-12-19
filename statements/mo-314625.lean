import Mathlib

/-!
# Gelfand spectrum as a measure space

Source: https://mathoverflow.net/questions/314625
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## The question

Let `(X, m)` be a Lebesgue probability space and `A` a closed subalgebra of the real `L^∞(X, m)`. The complexification
of `A` is `C(S)` for its Gelfand spectrum `S`, and `m` induces a measure `μ` on `S`. Under what condition on `A` are the
(completed) measure spaces `(X, m)` and `(S, μ)` naturally isomorphic (in the asker's words: their isomorphism
preserves the integrals of the functions from `A`)? Is it enough to require that `A` separate points in `X`?

`main` states the asker's proposed condition: if `A` separates points, then `(X, m)` and `(S, μ)` are naturally
isomorphic.

## Translation

* `(X, m)`: a standard Borel space with a probability measure. Its completion is a general Lebesgue probability space.
  The completion is taken into account in `NaturallyIsomorphic`, which uses null-measurable sets.
* `L^∞(X, m)`: Mathlib has no multiplication on `Lp ℝ ∞ m`, but the space `X →ₘ[m] ℝ` of a.e.-classes of measurable
  functions has the pointwise product. `L^∞` is the subset `Lp ℝ ∞ m` of it, with its essential sup norm. A closed
  (unital) subalgebra of `L^∞` is a submodule of `X →ₘ[m] ℝ` that contains `1`, is stable under products, consists of
  essentially bounded classes, and is closed for the `L^∞` norm (`IsClosedSubalgebraLinfty`). It must be unital because
  the asker realises the complexification as `C(S)` with `S` compact.
* Gelfand spectrum: `Spec A` is the set of real characters of `A` (linear, multiplicative, `1 ↦ 1`) with the weak*
  topology, i.e. the topology induced by the evaluations `χ ↦ χ f`, and its Borel σ-algebra. The complexification of
  `A` is a commutative C*-algebra, so its characters are *-homomorphisms; they are real on `A` and are the complex-linear
  extensions of the real characters. Characters of a unital Banach algebra are automatically continuous. So `Spec A` is
  homeomorphic to the Gelfand spectrum `S` of the complexification, and `χ ↦ χ f` is the Gelfand transform of `f`.
* The induced measure `μ`: the Riesz measure of the state `f ↦ ∫ f dm`, i.e. a finite regular Borel measure on `S`
  with `∫ χ f dμ = ∫ f dm` for all `f ∈ A` (`IsInducedMeasure`). It exists by the Riesz–Markov–Kakutani theorem. It is
  unique because the Gelfand transforms of `A` are dense in `C(S, ℝ)` (Stone–Weierstrass) and a finite regular measure
  is determined by its integrals of continuous functions. So `∃ μ, IsInducedMeasure A μ ∧ …` says the same thing as
  `… holds for the induced measure`.
* Naturally isomorphic completed measure spaces (`NaturallyIsomorphic`): an isomorphism mod 0 in the sense of Rokhlin.
  It consists of maps `T : X → S` and `U : S → X` that are measurable for the completed σ-algebras (preimages of
  null-measurable sets are null-measurable), are measure preserving, and are inverse to each other almost everywhere.
  It is natural: `T` carries each `f ∈ A` to its Gelfand transform, `χ_{T x}(f) = f(x)` for a.e. `x`, so the integral
  `∫ f dm` of each `f ∈ A` becomes `∫ f̂ dμ`. This is how the asker's gloss is read. Any measure-preserving map preserves
  integrals of transported functions, so the gloss only has content if the isomorphism matches `f` with `f̂`.
* `A` separates points of `X` (`SeparatesPoints`): some sequence of elements of `A` has measurable representatives that
  separate the points of `X`. The family is countable because representatives can be changed freely on null sets, so a
  family of any size could separate points trivially (even the constants could). Because `1 ∈ A`, it makes no
  difference whether all points of `X` or only the points of a conull subset are separated.
-/

namespace OMA.S_mo_314625

open MeasureTheory
open scoped ENNReal

/-- `A` is a closed unital subalgebra of the real `L^∞(X, m)`, seen inside the algebra `X →ₘ[m] ℝ` of a.e.-classes:
it contains `1`, is stable under (pointwise a.e.) products, consists of essentially bounded classes, and is closed
for the `L^∞` norm. -/
def IsClosedSubalgebraLinfty {X : Type} [MeasurableSpace X] {m : Measure X}
    (A : Submodule ℝ (X →ₘ[m] ℝ)) : Prop :=
  (1 : X →ₘ[m] ℝ) ∈ A ∧ (∀ f ∈ A, ∀ g ∈ A, f * g ∈ A) ∧ (∀ f ∈ A, f ∈ Lp ℝ ∞ m) ∧
    IsClosed {f : Lp ℝ ∞ m | (f : X →ₘ[m] ℝ) ∈ A}

/-- `A` separates points of `X`: a sequence of elements of `A` has measurable representatives that separate the
points of `X`. -/
def SeparatesPoints {X : Type} [MeasurableSpace X] {m : Measure X}
    (A : Submodule ℝ (X →ₘ[m] ℝ)) : Prop :=
  ∃ (f : ℕ → A) (g : ℕ → X → ℝ),
    (∀ n, Measurable (g n) ∧ ((f n : X →ₘ[m] ℝ) : X → ℝ) =ᵐ[m] g n) ∧
      ∀ x y : X, (∀ n, g n x = g n y) → x = y

/-- The Gelfand spectrum of `A`: its real characters, i.e. the linear maps `χ : A → ℝ` with `χ 1 = 1` and
`χ (f * g) = χ f * χ g`. -/
def Spec {X : Type} [MeasurableSpace X] {m : Measure X} (A : Submodule ℝ (X →ₘ[m] ℝ)) : Type :=
  {χ : A →ₗ[ℝ] ℝ // (∀ h : (1 : X →ₘ[m] ℝ) ∈ A, χ ⟨1, h⟩ = 1) ∧
    ∀ (f g : A) (h : (f : X →ₘ[m] ℝ) * g ∈ A), χ ⟨(f : X →ₘ[m] ℝ) * g, h⟩ = χ f * χ g}

/-- The Gelfand transform of `f ∈ A`: the function `χ ↦ χ f` on the spectrum. -/
def gelfand {X : Type} [MeasurableSpace X] {m : Measure X} {A : Submodule ℝ (X →ₘ[m] ℝ)}
    (f : A) (χ : Spec A) : ℝ :=
  χ.1 f

/-- The weak* (Gelfand) topology on the spectrum: the coarsest one making every Gelfand transform continuous. -/
instance {X : Type} [MeasurableSpace X] {m : Measure X} (A : Submodule ℝ (X →ₘ[m] ℝ)) :
    TopologicalSpace (Spec A) :=
  TopologicalSpace.induced (fun χ (f : A) => gelfand f χ) inferInstance

/-- The Borel σ-algebra of the spectrum. -/
instance {X : Type} [MeasurableSpace X] {m : Measure X} (A : Submodule ℝ (X →ₘ[m] ℝ)) :
    MeasurableSpace (Spec A) :=
  borel (Spec A)

instance {X : Type} [MeasurableSpace X] {m : Measure X} (A : Submodule ℝ (X →ₘ[m] ℝ)) :
    BorelSpace (Spec A) :=
  ⟨rfl⟩

/-- `μ` is the measure induced on the spectrum by `m`: the finite regular (Radon) Borel measure representing the state
`f ↦ ∫ f dm` of `C(S)`, i.e. `∫ f̂ dμ = ∫ f dm` for every `f ∈ A`. -/
def IsInducedMeasure {X : Type} [MeasurableSpace X] {m : Measure X} (A : Submodule ℝ (X →ₘ[m] ℝ))
    (μ : Measure (Spec A)) : Prop :=
  IsFiniteMeasure μ ∧ μ.Regular ∧ ∀ f : A, ∫ χ, gelfand f χ ∂μ = ∫ x, (f : X →ₘ[m] ℝ) x ∂m

/-- The completed measure spaces `(X, m)` and `(Spec A, μ)` are naturally isomorphic. There are maps `T`, `U` that are
measurable for the completed σ-algebras, measure preserving, and inverse to each other mod 0, and `T` carries every
`f ∈ A` to its Gelfand transform. -/
def NaturallyIsomorphic {X : Type} [MeasurableSpace X] {m : Measure X} (A : Submodule ℝ (X →ₘ[m] ℝ))
    (μ : Measure (Spec A)) : Prop :=
  ∃ (T : X → Spec A) (U : Spec A → X),
    (∀ E : Set (Spec A), NullMeasurableSet E μ → NullMeasurableSet (T ⁻¹' E) m ∧ m (T ⁻¹' E) = μ E) ∧
    (∀ F : Set X, NullMeasurableSet F m → NullMeasurableSet (U ⁻¹' F) μ ∧ μ (U ⁻¹' F) = m F) ∧
    (∀ᵐ x ∂m, U (T x) = x) ∧ (∀ᵐ s ∂μ, T (U s) = s) ∧
    ∀ f : A, ∀ᵐ x ∂m, gelfand f (T x) = (f : X →ₘ[m] ℝ) x

/-- The asker's proposed condition: for a closed subalgebra `A` of `L^∞(X, m)` that separates points, the completed
measure spaces `(X, m)` and `(S, μ)` are naturally isomorphic, where `μ` is the measure induced by `m` on the Gelfand
spectrum `S` of `A`. -/
theorem main : ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (m : Measure X)
    [IsProbabilityMeasure m] (A : Submodule ℝ (X →ₘ[m] ℝ)),
    IsClosedSubalgebraLinfty A → SeparatesPoints A →
      ∃ μ : Measure (Spec A), IsInducedMeasure A μ ∧ NaturallyIsomorphic A μ := by
  sorry

end OMA.S_mo_314625
