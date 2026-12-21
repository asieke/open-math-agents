import OMAStatements.S_mo_134019
import Mathlib

namespace OMA.P_mo_134019

open MeasureTheory OMA.S_mo_134019

lemma orthant_meas {n : ℕ} (σ : Fin n → Bool) : MeasurableSet (orthant σ) := by
  have : orthant σ = ⋂ i, {x : Fin n → ℝ | 0 < signVal (σ i) * x i} := by
    ext x; simp [orthant]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (by fun_prop)

lemma orthant_disj {n : ℕ} : Pairwise (Function.onFun Disjoint (orthant (n := n))) := by
  intro σ τ hστ
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hy
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
    by_contra h; push Not at h; exact hστ (funext h)
  have h1 := hx i
  have h2 := hy i
  cases hσ : σ i <;> cases hτ : τ i <;> simp_all [signVal] <;> linarith

lemma compl_sub {n : ℕ} : (⋃ σ, orthant (n := n) σ)ᶜ ⊆ ⋃ i, {x : Fin n → ℝ | x i = 0} := by
  intro x hx
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists] at h
  apply hx
  refine Set.mem_iUnion.2 ⟨fun i => decide (0 < x i), fun i => ?_⟩
  have := h i
  by_cases hp : 0 < x i
  · simp [signVal, hp]
  · have : x i < 0 := lt_of_le_of_ne (not_lt.1 hp) this
    simp [signVal, hp]; linarith

lemma ae_univ {n : ℕ} : (⋃ σ, orthant (n := n) σ) =ᵐ[volume] (Set.univ : Set (Fin n → ℝ)) := by
  rw [ae_eq_univ]
  refine measure_mono_null compl_sub ?_
  refine measure_iUnion_null fun i => ?_
  rw [MeasureTheory.volume_pi]
  exact Measure.pi_hyperplane _ i 0

lemma eqOn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (σ : Fin n → Bool) :
    Set.EqOn (integrand A b) (orthantIntegrand A b σ) (orthant σ) := by
  intro x hx
  simp only [integrand, orthantIntegrand]
  congr 1
  have : ∀ i, |x i| = signVal (σ i) * x i := by
    intro i
    have h := hx i
    cases hσ : σ i <;> simp_all [signVal] <;> linarith
  simp only [this, sub_mul, Finset.sum_sub_distrib]
  ring

end OMA.P_mo_134019

open OMA.P_mo_134019 OMA.S_mo_134019 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_134019.main := by
  intro n A b hint
  rw [← setIntegral_univ, ← setIntegral_congr_set ae_univ,
    integral_iUnion_fintype orthant_meas orthant_disj (fun _ => hint.integrableOn)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact setIntegral_congr_fun (orthant_meas σ) (eqOn A b σ)
