import OMAStatements.S_arxiv_2302_10249

open MeasureTheory
open scoped ENNReal
open OMA.S_arxiv_2302_10249

namespace RenyiWeakTriangle

lemma key {α : Type} [MeasurableSpace α] (μ ν π : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (q l : ℝ) (hq : 1 < q) (hl0 : 0 < l) (hl1 : l < 1) (hμν : μ ≪ ν) (hνπ : ν ≪ π) :
    ∫⁻ x, μ.rnDeriv π x ^ q ∂π ≤
      (∫⁻ x, μ.rnDeriv ν x ^ (q / l) ∂ν) ^ l *
        (∫⁻ x, ν.rnDeriv π x ^ ((q - l) / (1 - l)) ∂π) ^ (1 - l) := by
  have hfm : Measurable (μ.rnDeriv ν) := Measure.measurable_rnDeriv _ _
  have hgm : Measurable (ν.rnDeriv π) := Measure.measurable_rnDeriv _ _
  have hl1' : 0 < 1 - l := by linarith
  have h1 : ∫⁻ x, μ.rnDeriv π x ^ q ∂π
      = ∫⁻ x, ν.rnDeriv π x * (μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ (q - 1)) ∂π := by
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := π) hμν] with x hx
    rw [← hx]
    simp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
    have : ν.rnDeriv π x ^ q = ν.rnDeriv π x * ν.rnDeriv π x ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by linarith), ENNReal.rpow_one]
    rw [this]; ring
  have h2 : ∫⁻ x, ν.rnDeriv π x * (μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ (q - 1)) ∂π
      = ∫⁻ x, μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ (q - 1) ∂ν :=
    MeasureTheory.lintegral_rnDeriv_mul hνπ (by fun_prop)
  have hpq : (1 / l).HolderConjugate (1 / (1 - l)) :=
    Real.holderConjugate_one_div hl0 hl1' (by ring)
  have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq (f := fun x => μ.rnDeriv ν x ^ q)
    (g := fun x => ν.rnDeriv π x ^ (q - 1)) (by fun_prop) (by fun_prop)
  have h4 : ∫⁻ x, (ν.rnDeriv π x ^ (q - 1)) ^ (1 / (1 - l)) ∂ν
      = ∫⁻ x, ν.rnDeriv π x ^ ((q - l) / (1 - l)) ∂π := by
    rw [← MeasureTheory.lintegral_rnDeriv_mul hνπ (by fun_prop)]
    apply lintegral_congr
    intro x
    rw [← ENNReal.rpow_mul]
    have e : (q - l) / (1 - l) = 1 + (q - 1) * (1 / (1 - l)) := by
      field_simp; ring
    have e2 : 0 ≤ (q - 1) * (1 / (1 - l)) :=
      mul_nonneg (by linarith) (by positivity)
    rw [e, ENNReal.rpow_add_of_nonneg _ _ (by norm_num) e2, ENNReal.rpow_one]
  have h5 : ∫⁻ x, (μ.rnDeriv ν x ^ q) ^ (1 / l) ∂ν = ∫⁻ x, μ.rnDeriv ν x ^ (q / l) ∂ν := by
    apply lintegral_congr
    intro x
    rw [← ENNReal.rpow_mul, mul_one_div]
  rw [h1, h2]
  simp only [Pi.mul_apply] at h3
  rw [h4, h5] at h3
  simpa using h3

lemma moment_ne_zero {α : Type} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (p : ℝ) (hp : 0 < p) :
    renyiMoment p μ ν ≠ 0 := by
  unfold renyiMoment
  split_ifs with h
  · intro h0
    rw [lintegral_eq_zero_iff ((Measure.measurable_rnDeriv _ _).pow_const _)] at h0
    have h1 : ∫⁻ x, μ.rnDeriv ν x ∂ν = 0 := by
      rw [lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)]
      filter_upwards [h0] with x hx
      simpa [hp, hp.le, not_lt.mpr hp.le] using hx
    rw [Measure.lintegral_rnDeriv h] at h1
    simp at h1
  · exact ENNReal.top_ne_zero

lemma moment_le {α : Type} [MeasurableSpace α] (μ ν π : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (q l : ℝ) (hq : 1 < q) (hl0 : 0 < l) (hl1 : l < 1) :
    renyiMoment q μ π ≤
      renyiMoment (q / l) μ ν ^ l * renyiMoment ((q - l) / (1 - l)) ν π ^ (1 - l) := by
  have hl1' : 0 < 1 - l := by linarith
  have hA0 := moment_ne_zero μ ν (q / l) (by positivity)
  have hB0 := moment_ne_zero ν π ((q - l) / (1 - l)) (div_pos (by linarith) hl1')
  by_cases hμν : μ ≪ ν
  · by_cases hνπ : ν ≪ π
    · have hμπ : μ ≪ π := hμν.trans hνπ
      unfold renyiMoment
      rw [if_pos hμν, if_pos hνπ, if_pos hμπ]
      exact key μ ν π q l hq hl0 hl1 hμν hνπ
    · have : renyiMoment ((q - l) / (1 - l)) ν π = ⊤ := by
        unfold renyiMoment; rw [if_neg hνπ]
      rw [this, ENNReal.top_rpow_of_pos hl1', ENNReal.mul_top]
      · exact le_top
      · simp [hA0, hl0.le]
  · have : renyiMoment (q / l) μ ν = ⊤ := by
      unfold renyiMoment; rw [if_neg hμν]
    rw [this, ENNReal.top_rpow_of_pos hl0, ENNReal.top_mul]
    · exact le_top
    · simp [hB0, hl1.le]

lemma coe_mul_ne_bot (c : ℝ) (hc : 0 < c) (x : EReal) (hx : x ≠ ⊥) : (c : EReal) * x ≠ ⊥ := by
  induction x using EReal.rec with
  | bot => exact absurd rfl hx
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  | top => rw [EReal.coe_mul_top_of_pos hc]; simp

end RenyiWeakTriangle

open RenyiWeakTriangle

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10249.main := by
  intro α _ μ ν π _ _ _ q l hq hl0 hl1
  have hl1' : 0 < 1 - l := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hql : 0 < q - l := by linarith
  have hA0 := moment_ne_zero μ ν (q / l) (by positivity)
  have hB0 := moment_ne_zero ν π ((q - l) / (1 - l)) (div_pos hql hl1')
  have hle := moment_le μ ν π q l hq hl0 hl1
  have c1 : (0 : ℝ) < (q / l - 1)⁻¹ := by
    rw [inv_pos, sub_pos, lt_div_iff₀ hl0]; nlinarith
  have c2 : (0 : ℝ) < ((q - l) / (1 - l) - 1)⁻¹ := by
    rw [inv_pos, sub_pos, lt_div_iff₀ hl1']; linarith
  have c3 : (0 : ℝ) < (q - l) / (q - 1) := div_pos hql hq1
  have e1 : (q / l - 1)⁻¹ = l / (q - l) := by
    field_simp
  have e2 : ((q - l) / (1 - l) - 1)⁻¹ = (1 - l) / (q - 1) := by
    have : (q - l) / (1 - l) - 1 = (q - 1) / (1 - l) := by field_simp; ring
    rw [this, inv_div]
  unfold renyi
  rw [e1] at c1
  rw [e2] at c2
  rw [e1, e2]
  generalize renyiMoment (q / l) μ ν = A at *
  generalize renyiMoment ((q - l) / (1 - l)) ν π = B at *
  generalize renyiMoment q μ π = C at *
  by_cases hAt : A = ⊤
  · have : ((((q - l) / (q - 1)) : ℝ) : EReal) * (((l / (q - l) : ℝ) : EReal) * ENNReal.log A)
        = ⊤ := by
      rw [hAt, ENNReal.log_top, EReal.coe_mul_top_of_pos c1, EReal.coe_mul_top_of_pos c3]
    rw [this, EReal.top_add_of_ne_bot]
    · exact le_top
    · exact coe_mul_ne_bot _ c2 _ (by simpa using hB0)
  by_cases hBt : B = ⊤
  · have : (((1 - l) / (q - 1) : ℝ) : EReal) * ENNReal.log B = ⊤ := by
      rw [hBt, ENNReal.log_top, EReal.coe_mul_top_of_pos c2]
    rw [this, EReal.add_top_of_ne_bot]
    · exact le_top
    · exact coe_mul_ne_bot _ c3 _ (coe_mul_ne_bot _ c1 _ (by simpa using hA0))
  have hlog : ENNReal.log C ≤
      (l : EReal) * ENNReal.log A + ((1 - l : ℝ) : EReal) * ENNReal.log B := by
    calc ENNReal.log C ≤ ENNReal.log (A ^ l * B ^ (1 - l)) := ENNReal.log_le_log hle
      _ = _ := by rw [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_rpow]
  rw [ENNReal.log_pos_real hA0 hAt, ENNReal.log_pos_real hB0 hBt] at hlog ⊢
  calc (((q - 1)⁻¹ : ℝ) : EReal) * ENNReal.log C
      ≤ (((q - 1)⁻¹ : ℝ) : EReal) * ((l : EReal) * (Real.log A.toReal : ℝ)
          + ((1 - l : ℝ) : EReal) * (Real.log B.toReal : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by exact_mod_cast (inv_pos.mpr hq1).le)
    _ = _ := by
      norm_cast
      field_simp
