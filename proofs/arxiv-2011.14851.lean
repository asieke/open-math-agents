import OMAStatements.S_arxiv_2011_14851

open MeasureTheory

namespace OMA.S_arxiv_2011_14851

lemma ae_ne_coordinates {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∀ᵐ times : Fin (n + 1) → ℝ ∂volume, times i ≠ times j := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have hne : ∀ᵐ z : ℝ × (Fin n → ℝ) ∂volume, z.1 ≠ z.2 k := by
    have hm : MeasurableSet {z : ℝ × (Fin n → ℝ) | z.1 = z.2 k} :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
    simp only [ae_iff, Classical.not_not, Measure.volume_eq_prod]
    rw [Measure.prod_apply_symm hm]
    have hsection (rest : Fin n → ℝ) :
        (fun x : ℝ => (x, rest)) ⁻¹' {z : ℝ × (Fin n → ℝ) | z.1 = z.2 k} = {rest k} := rfl
    simp only [hsection, measure_singleton, lintegral_zero]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ i
  rw [← he.map_eq] at hne
  exact e.measurableEmbedding.ae_map_iff.mp hne

lemma ae_injective_times (n : ℕ) :
    ∀ᵐ times : Fin (n + 1) → ℝ ∂volume, Function.Injective times := by
  have hne : ∀ᵐ times : Fin (n + 1) → ℝ ∂volume,
      ∀ i j, i ≠ j → times i ≠ times j :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
      · exact (ae_ne_coordinates hij).mono fun _ h _ => h
  exact hne.mono fun _ ht _ _ heq => by
    by_contra hij
    exact ht _ _ hij heq

end OMA.S_arxiv_2011_14851

open OMA.S_arxiv_2011_14851

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_14851.main := by
  classical
  intro n a x₀ t
  filter_upwards [ae_restrict_of_ae (ae_injective_times n)] with times hinj
  let σ := Tuple.sort times
  have hzero (τ : Equiv.Perm (Fin (n + 1))) (hτ : τ ≠ σ) :
      orderedTerm a x₀ t times τ = 0 := by
    have hnot : ¬ Monotone (times ∘ τ) := by
      intro hmono
      apply hτ
      have hsorted := Tuple.unique_monotone hmono (Tuple.monotone_sort times)
      exact Equiv.ext fun i => hinj (congrFun hsorted i)
    simp [orderedTerm, hnot]
  have hsum : (∑ τ : Equiv.Perm (Fin (n + 1)), orderedTerm a x₀ t times τ) =
      orderedTerm a x₀ t times σ := Fintype.sum_eq_single σ hzero
  have hsquares : (∑ τ : Equiv.Perm (Fin (n + 1)), (orderedTerm a x₀ t times τ) ^ 2) =
      (orderedTerm a x₀ t times σ) ^ 2 :=
    Fintype.sum_eq_single σ fun τ hτ => by simp [hzero τ hτ]
  rw [hsum, hsquares]
