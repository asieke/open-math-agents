import Mathlib

/-!
# Ergodicity and decomposition of Liouville volume for cotangent lifts

Source: https://mathoverflow.net/questions/451247 (Ali Taghavi)
Credit: @asieke

Use polar coordinates off the null zero section of a positive-dimensional
cotangent bundle. X below is the unit cosphere bundle for any auxiliary
metric, with smooth angular measure σ including base volume. A point (v,t)
denotes the covector exp(t) v. Thus Liouville volume has density exp(dim M * t)
relative to σ times Lebesgue measure. We allow any equivalent probability Q
and positive finite Borel weight b encoding this volume as b dQ. For example
one can weight base volume by a positive integrable function, choose uniform
unit covectors and take a standard normal log radius independently.

Write T for the pullback in these coordinates. For a unit covector v at x,
(T (v,0)).1 is the normalization of (Df at f⁻¹x)ᵀ v and (T (v,0)).2 is
the log of its norm. Linearity gives the displayed translation rule.
The statement takes the volume preservation in the question as given.
It works even for measurable lifts with these properties.

The exact criterion uses only unit covectors, iterated normalized transpose
derivatives and their log norm growth. Any two positive angular sets must
communicate with growth arbitrarily close to each prescribed real value.
Indeed the criterion is unchanged by removing null sets from either test
set. In particular the action on unit covectors, hence also the action
of f on the base, must be ergodic in measure class. An invariant metric
makes all growth zero and so rules out ergodicity.

We also give a general decomposition as an integral of nonzero sigma-finite
ergodic measures, with an invariant indexing map. In the proof, disintegrate
Q over the invariant sets and multiply each conditional law by b. A bounded
reversible averaging operator detects all invariant subsets in almost every
fiber using only countably many tests.
-/

namespace OMA.S_mo_451247

open MeasureTheory Set
open scoped ENNReal

def Communicates {X : Type} [MeasurableSpace X] (σ : Measure X)
    (T : X × ℝ ≃ᵐ X × ℝ) : Prop :=
  ∀ A B, MeasurableSet A → MeasurableSet B → 0 < σ A → 0 < σ B →
    ∀ r ε : ℝ, 0 < ε → ∃ x ∈ A, ∃ U : X × ℝ ≃ᵐ X × ℝ, (U = T ∨ U = T.symm) ∧
      ∃ n : ℕ, (U^[n] (x,0)).1 ∈ B ∧ |(U^[n] (x,0)).2 - r| < ε

noncomputable def weighted {Z : Type} [MeasurableSpace Z] (Q : Measure Z) (b : Z → ℝ) :=
  Q.withDensity fun z => ENNReal.ofReal (b z)

def Decomposition {Z : Type} [MeasurableSpace Z] (T : Z ≃ᵐ Z)
    (Q μ : Measure Z) : Prop :=
  ∃ κ : Z → Measure Z, (∀ z, κ (T z) = κ z) ∧
    (∀ A, MeasurableSet A → Measurable (fun z => κ z A) ∧
      μ A = ∫⁻ z, κ z A ∂Q) ∧
    ∀ᵐ z ∂Q, SigmaFinite (κ z) ∧ κ z ≠ 0 ∧ Ergodic T (κ z)

theorem main :
    ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
      (σ : Measure X) [SigmaFinite σ] (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q]
      (b : X × ℝ → ℝ) (T : X × ℝ ≃ᵐ X × ℝ),
      Q ≪ σ.prod volume → σ.prod volume ≪ Q → Measurable b → (∀ z, 0 < b z) →
      (∀ x t, T (x,t) = ((T (x,0)).1, t + (T (x,0)).2)) →
      MeasurePreserving T (weighted Q b) (weighted Q b) →
      (Ergodic T (weighted Q b) ↔ Communicates σ T) ∧
        Decomposition T Q (weighted Q b) := by
  sorry

end OMA.S_mo_451247
