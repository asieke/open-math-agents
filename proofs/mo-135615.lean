import OMAStatements.S_mo_135615

namespace OMA.S_mo_135615
open MeasureTheory

lemma mean_shift_aux (a : ℝ) (μ : Measure ℝ) (h : P2 μ) :
    mean (shift a μ) = mean μ + a := by
  obtain ⟨hp, hL⟩ := h
  have hi : Integrable (fun x : ℝ => x) μ := hL.integrable (by norm_num)
  unfold mean shift
  rw [integral_map (by fun_prop) (by fun_prop)]
  rw [integral_add hi (integrable_const a)]
  simp

lemma P2_shift_aux (a : ℝ) (μ : Measure ℝ) (h : P2 μ) : P2 (shift a μ) := by
  obtain ⟨hp, hL⟩ := h
  have hm : Measurable (fun x : ℝ => x + a) := by fun_prop
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_⟩
  unfold shift
  rw [memLp_map_measure_iff (by fun_prop) hm.aemeasurable]
  exact hL.add (memLp_const a)

lemma shift_shift_aux (a b : ℝ) (μ : Measure ℝ) (hab : a + b = 0) :
    shift b (shift a μ) = μ := by
  unfold shift
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have : ((fun x : ℝ => x + b) ∘ fun x : ℝ => x + a) = id := by
    funext x
    simp only [Function.comp_apply, id]
    linarith
  rw [this, Measure.map_id]

end OMA.S_mo_135615

open MeasureTheory OMA.S_mo_135615

theorem OMA.solution : type_of% @OMA.S_mo_135615.main := by
  refine ⟨?_, ?_⟩
  · intro μ hμ
    have hfm : mean (feedback μ) = mean μ + mean μ := mean_shift_aux (mean μ) μ hμ
    refine ⟨P2_shift_aux (mean μ) μ hμ, ?_, ?_, ?_⟩
    · intro a
      rw [mean_shift_aux a μ hμ]
      constructor
      · intro h; linarith
      · intro h; linarith
    · rw [hfm]
      exact shift_shift_aux (mean μ) _ μ (by ring)
    · have h2 : mean (shift (-(mean μ) / 2) μ) = mean μ + -(mean μ) / 2 :=
        mean_shift_aux _ μ hμ
      unfold feedback
      rw [h2]
      exact shift_shift_aux _ _ μ (by ring)
  · intro Ω _ P _ X V hX hV hXL hVL
    have hXi : Integrable X P := hXL.integrable (by norm_num)
    have hVi : Integrable V P := hVL.integrable (by norm_num)
    have key : (fun t : ℝ => mean (P.map (fun ω => X ω + t * V ω)))
        = fun t : ℝ => (∫ ω, X ω ∂P) + t * ∫ ω, V ω ∂P := by
      funext t
      unfold mean
      rw [integral_map (by fun_prop) (by fun_prop)]
      rw [integral_add hXi (hVi.const_mul t), integral_const_mul]
    rw [key]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ ω, V ω ∂P)).const_add (∫ ω, X ω ∂P)
