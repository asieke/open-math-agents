import OMAStatements.S_mo_154710
open MeasureTheory Set

namespace Aux

def Om : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < Real.exp (-2 * p.1)}

lemma Om_eq : Om = regionBetween (fun _ => (0:ℝ)) (fun x => Real.exp (-2 * x)) (Ioi 0) := by
  ext p; simp [Om, regionBetween]

lemma Om_open : IsOpen Om := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | p.2 < Real.exp (-2 * p.1)} :=
    isOpen_lt continuous_snd (by fun_prop)
  exact h1.inter (h2.inter h3)

lemma Om_conn : IsConnected Om := by
  have : Om = (fun q : ℝ × ℝ => (q.1, q.2 * Real.exp (-2 * q.1))) '' (Ioi 0 ×ˢ Ioo 0 1) := by
    ext p
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(p.1, p.2 / Real.exp (-2 * p.1)), ⟨h1, ?_, ?_⟩, ?_⟩
      · exact div_pos h2 (Real.exp_pos _)
      · rw [div_lt_one (Real.exp_pos _)]; exact h3
      · ext
        · rfl
        · simp only; field_simp
    · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨h1, mul_pos h2 (Real.exp_pos _), ?_⟩
      simp only
      calc q.2 * Real.exp (-2 * q.1) < 1 * Real.exp (-2 * q.1) :=
            mul_lt_mul_of_pos_right h3 (Real.exp_pos _)
        _ = _ := one_mul _
  rw [this]
  have hc : IsConnected (Ioi (0:ℝ) ×ˢ Ioo (0:ℝ) 1) :=
    isConnected_Ioi.prod (isConnected_Ioo (by norm_num))
  exact hc.image _ (by fun_prop)

lemma Om_fin : volume Om < ⊤ := by
  rw [Om_eq, Measure.volume_eq_prod]
  have hm : Measurable (fun x : ℝ => Real.exp (-2 * x)) := by fun_prop
  rw [volume_regionBetween_eq_lintegral (μ := volume) measurable_const.aemeasurable
    hm.aemeasurable measurableSet_Ioi]
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-2 * x)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 (by norm_num : (0:ℝ) < 2) |>.congr_fun (fun x _ => by simp) measurableSet_Ioi
  have := hi.lintegral_lt_top
  simpa using this


lemma bdd_memLp (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hb : ∀ p ∈ Om, ‖f p‖ ≤ 1) :
    MemLp f 2 (volume.restrict Om) := by
  haveI : IsFiniteMeasure (volume.restrict Om) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Om_fin⟩
  refine MemLp.of_bound hf.aestronglyMeasurable 1 ?_
  exact (ae_restrict_iff' Om_open.measurableSet).2 (Filter.Eventually.of_forall hb)

lemma u_bd : ∀ p ∈ Om, ‖p.2 * Real.exp p.1‖ ≤ 1 := by
  rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3 ⊢
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos h2 (Real.exp_pos _))]
  have : y * Real.exp x ≤ Real.exp (-2 * x) * Real.exp x :=
    mul_le_mul_of_nonneg_right h3.le (Real.exp_pos _).le
  rw [← Real.exp_add] at this
  refine this.trans ?_
  rw [Real.exp_le_one_iff]; linarith

lemma not_memLp : ¬ MemLp (fun p : ℝ × ℝ => Real.exp p.1) 2 (volume.restrict Om) := by
  intro h
  rw [memLp_two_iff_integrable_sq_norm h.1] at h
  have h1 := h.2
  unfold HasFiniteIntegral at h1
  rw [← lintegral_indicator Om_open.measurableSet] at h1
  set g : ℝ × ℝ → ENNReal := fun p => ‖‖Real.exp p.1‖ ^ 2‖ₑ with hg
  have hgm : Measurable g := by
    simp only [hg]; fun_prop
  have key : ∀ x : ℝ, 0 < x → ∫⁻ y, Om.indicator g (x, y) = 1 := by
    intro x hx
    have : (fun y => Om.indicator g (x, y)) =
        (Ioo 0 (Real.exp (-2 * x))).indicator (fun _ => g (x, 0)) := by
      funext y
      by_cases hy : y ∈ Ioo 0 (Real.exp (-2 * x))
      · have : (x, y) ∈ Om := ⟨hx, hy.1, hy.2⟩
        rw [Set.indicator_of_mem this, Set.indicator_of_mem hy]
      · have : (x, y) ∉ Om := fun hh => hy ⟨hh.2.1, hh.2.2⟩
        rw [Set.indicator_of_notMem this, Set.indicator_of_notMem hy]
    rw [this, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
    simp only [hg, sub_zero, Real.enorm_eq_ofReal_abs]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    have : Real.exp x ^ 2 * Real.exp (-2 * x) = 1 := by
      have h0 : x + x + -2 * x = 0 := by ring
      rw [sq, ← Real.exp_add, ← Real.exp_add, h0, Real.exp_zero]
    rw [this, ENNReal.ofReal_one]
  rw [Measure.volume_eq_prod, lintegral_prod _ (hgm.indicator Om_open.measurableSet).aemeasurable] at h1
  have h2 : ∫⁻ x, (Ioi (0:ℝ)).indicator (fun _ => (1 : ENNReal)) x ≤
      ∫⁻ x, ∫⁻ y, Om.indicator g (x, y) := by
    refine lintegral_mono fun x => ?_
    by_cases hx : 0 < x
    · rw [key x hx, Set.indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx)]
    · rw [Set.indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx)]; exact zero_le
  rw [lintegral_indicator_const measurableSet_Ioi, Real.volume_Ioi, one_mul] at h2
  exact absurd (lt_of_le_of_lt h2 h1) (lt_irrefl _)


lemma d2x (x y : ℝ) : iteratedDeriv 2 (fun t : ℝ => y * Real.exp t) x = y * Real.exp x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have : deriv (fun t : ℝ => y * Real.exp t) = fun t => y * Real.exp t := by
    funext t; simp
  rw [this]; simp

lemma d2y (x y : ℝ) : iteratedDeriv 2 (fun t : ℝ => t * Real.exp x) y = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have : deriv (fun t : ℝ => t * Real.exp x) = fun _ => Real.exp x := by
    funext t; simp
  rw [this]; simp

end Aux

theorem OMA.solution : type_of% @OMA.S_mo_154710.main := by
  refine ⟨Aux.Om, fun p => p.2 * Real.exp p.1, Aux.Om_open, Aux.Om_conn, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_snd.mul (Real.contDiff_exp.comp contDiff_fst))
  · exact Aux.bdd_memLp _ (by fun_prop) Aux.u_bd
  · have : (fun p : ℝ × ℝ =>
        iteratedDeriv 2 (fun t : ℝ => p.2 * Real.exp t) p.1 +
        iteratedDeriv 2 (fun t : ℝ => t * Real.exp p.1) p.2) = fun p => p.2 * Real.exp p.1 := by
      funext p; rw [Aux.d2x, Aux.d2y, add_zero]
    simp only [this]
    exact Aux.bdd_memLp _ (by fun_prop) Aux.u_bd
  · have : (fun p : ℝ × ℝ =>
        deriv (fun t : ℝ => deriv (fun s : ℝ => t * Real.exp s) p.1) p.2) =
        fun p => Real.exp p.1 := by
      funext p
      have : (fun t : ℝ => deriv (fun s : ℝ => t * Real.exp s) p.1) = fun t => t * Real.exp p.1 := by
        funext t; simp
      rw [this]; simp
    simp only [this]
    exact Aux.not_memLp
