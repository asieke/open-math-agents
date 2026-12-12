import OMAStatements.S_mo_384371

/-!
Paired opposite directions give a strict increase of the objective
at every other center. The remaining optimization uses a tangent
inequality with an integrable right side, including at zero density.
-/

open OMA.S_mo_384371 MeasureTheory Real Set Filter
noncomputable section
namespace LogCoshCenter

variable {v b : ℝ} {f : Coord → ℝ}

private lemma radial (g : ℝ → ℝ) :
    (∫ p, g p.1 ∂μ) = (2 * π) * ∫ t in Ioi (0:ℝ), g t := by
  unfold μ
  rw [integral_fun_fst g, smul_eq_mul]
  congr 1
  rw [← univ_prod_univ, measureReal_prod_prod, measureReal_add_apply]
  simp [measureReal_def, Real.volume_Ioo, Real.pi_pos.le]
  ring

private lemma mass (hv : 0 < v) : (∫ p, maximizer v p ∂μ) = 1 := by
  unfold maximizer
  rw [integral_div, radial (fun t => exp (-(v⁻¹*t)))]
  have h := integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ) < 1 from zero_lt_one) (inv_pos.mpr hv)
  simp only [sub_self, Real.rpow_zero, one_mul, rpow_one, Gamma_one, one_div, inv_inv, mul_one] at h
  rw [h, div_self (by positivity)]

private lemma moment (hv : 0 < v) : (∫ p, p.1 * maximizer v p ∂μ) = v := by
  unfold maximizer
  simp_rw [← mul_div_assoc]
  rw [integral_div, radial (fun t => t * exp (-(v⁻¹*t)))]
  have h := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 2) (inv_pos.mpr hv)
  rw [show (2:ℝ)-1 = 1 by norm_num] at h
  simp only [rpow_one, rpow_two, Gamma_two, one_div, inv_inv, mul_one] at h
  rw [h]
  field_simp

private lemma mass_int (hv : 0 < v) : Integrable (maximizer v) μ := by
  by_contra h
  exact one_ne_zero ((mass hv).symm.trans (integral_undef h))

private lemma moment_int (hv : 0 < v) :
    Integrable (fun p => p.1 * maximizer v p) μ := by
  by_contra h
  exact hv.ne' ((moment hv).symm.trans (integral_undef h))

private lemma pos (hv : 0 < v) (p : Coord) : 0 < maximizer v p := by
  unfold maximizer
  positivity

private lemma coord_pos : ∀ᵐ p ∂μ, 0 < p.1 :=
  Measure.quasiMeasurePreserving_fst.ae (self_mem_ae_restrict measurableSet_Ioi)

private lemma origin (φ : ℝ) (p : Coord) : loss 1 φ p = p.1 := by simp [loss]

private def flip : Coord → Coord := Prod.map id (Prod.map (!·) id)

private lemma flip_mp : MeasurePreserving flip μ μ := by
  have h : MeasurePreserving (!·) (Measure.dirac true + Measure.dirac false)
      (Measure.dirac true + Measure.dirac false) := by
    refine ⟨measurable_of_countable _, ?_⟩
    rw [Measure.map_add _ _ (measurable_of_countable _), Measure.map_dirac, Measure.map_dirac]
    exact add_comm _ _
  exact (MeasurePreserving.id _).prod (h.prod (MeasurePreserving.id _))

private def delta (b φ : ℝ) (p : Coord) :=
  Real.sqrt (b^2 - 1) * Real.sqrt (exp p.1 ^ 2 - 1) *
    ((if p.2.1 then 1 else -1) * cos (p.2.2 - φ))

private lemma delta_sq (hb : 1 ≤ b) (φ : ℝ) (p : Coord) (hp : 0 < p.1) :
    delta b φ p ^ 2 ≤ (b^2-1) * (exp p.1 ^ 2 - 1) := by
  have h := one_le_exp hp.le
  have hc : ((if p.2.1 then (1:ℝ) else -1) * cos (p.2.2 - φ))^2 ≤ 1 := by
    rw [mul_pow]
    have ht : cos (p.2.2 - φ)^2 ≤ 1 := by
      nlinarith [cos_le_one (p.2.2 - φ), neg_one_le_cos (p.2.2 - φ)]
    split <;> simpa using ht
  unfold delta
  have hb₁ : 0 ≤ b^2 - 1 := by nlinarith
  have hp₁ : 0 ≤ exp p.1 ^ 2 - 1 := by nlinarith
  rw [mul_pow, mul_pow, Real.sq_sqrt hb₁, Real.sq_sqrt hp₁]
  exact mul_le_of_le_one_right (mul_nonneg hb₁ hp₁) hc

private lemma delta_bound (hb : 1 ≤ b) (φ : ℝ) (p : Coord) (hp : 0 < p.1) :
    |delta b φ p| ≤ b * exp p.1 - 1 := by
  have h := one_le_exp hp.le
  have h₁ : 0 ≤ b * exp p.1 - 1 := by nlinarith
  have h₂ : delta b φ p ^ 2 ≤ (b * exp p.1 - 1)^2 := by
    nlinarith [delta_sq hb φ p hp, sq_nonneg (b - exp p.1)]
  exact (sq_le_sq.mp h₂).trans_eq (abs_of_nonneg h₁)

private lemma l_bounds (hb : 1 ≤ b) (φ : ℝ) (p : Coord) (hp : 0 < p.1) :
    0 ≤ loss b φ p ∧ loss b φ p ≤ log (2*b) + p.1 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (delta_bound hb φ p hp)
  have h : 1 ≤ b * exp p.1 - delta b φ p := by linarith
  have h' : 0 < 2*b := by linarith
  refine ⟨log_nonneg h, ?_⟩
  change log (b * exp p.1 - delta b φ p) ≤ _
  have H := log_le_log (zero_lt_one.trans_le h)
    (show b * exp p.1 - delta b φ p ≤ (2*b) * exp p.1 by linarith)
  rwa [log_mul h'.ne' (exp_pos _).ne', log_exp] at H

private lemma paired (hb : 1 < b) (φ : ℝ) (p : Coord) (hp : 0 < p.1) :
    2*p.1 < loss b φ p + loss b φ (flip p) := by
  have hh : loss b φ (flip p) = log (b * exp p.1 + delta b φ p) := by
    cases hg : p.2.1 <;> simp [loss, flip, delta, Prod.map, hg, sub_eq_add_neg]
  rw [hh]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (delta_bound hb.le φ p hp)
  change _ < log (b * exp p.1 - delta b φ p) + _
  rw [← log_mul (by linarith : b * exp p.1 - delta b φ p ≠ 0) (by linarith)]
  have H : exp p.1 * exp p.1 <
      (b * exp p.1 - delta b φ p) * (b * exp p.1 + delta b φ p) := by
    nlinarith [delta_sq hb.le φ p hp]
  have H' := log_lt_log (by positivity) H
  rwa [log_mul (exp_pos _).ne' (exp_pos _).ne', log_exp, ← two_mul] at H'

private lemma cint (hv : 0 < v) (hb : 1 ≤ b) (φ : ℝ) :
    Integrable (fun p => loss b φ p * maximizer v p) μ := by
  refine (((mass_int hv).const_mul (log (2*b))).add (moment_int hv)).mono' ?_ ?_
  · have hs : Measurable (fun p : Coord => if p.2.1 then (1:ℝ) else -1) :=
      (measurable_of_countable (fun t : Bool => if t then (1:ℝ) else -1)).comp measurable_snd.fst
    have h : Measurable (loss b φ) := by unfold loss; fun_prop
    exact h.aestronglyMeasurable.mul (mass_int hv).aestronglyMeasurable
  · filter_upwards [coord_pos] with p hp
    obtain ⟨hl,hu⟩ := l_bounds hb φ p hp
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl (pos hv p).le)]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hu (pos hv p).le

private lemma strict_center (hv : 0 < v) (hb : 1 < b) (φ : ℝ) :
    v < cost (maximizer v) b φ := by
  let g := fun p => loss b φ p * maximizer v p
  let h := fun p : Coord => g p + g (flip p) - 2 * (p.1 * maximizer v p)
  have hg : Integrable g μ := cint hv hb.le φ
  have hf := (flip_mp.integrable_comp hg.aestronglyMeasurable).mpr hg
  have hi : Integrable h μ := (hg.add hf).sub ((moment_int hv).const_mul 2)
  have hpos : ∀ᵐ p ∂μ, 0 < h p := by
    filter_upwards [coord_pos] with p hp
    have H := mul_lt_mul_of_pos_right (paired hb φ p hp) (pos hv p)
    change 0 < loss b φ p * maximizer v p + loss b φ (flip p) * maximizer v p - _
    linarith
  have hne : μ ≠ 0 := by
    intro h0
    have hm := mass hv
    simp [h0] at hm
  have hn : ∀ᵐ p ∂μ, 0 ≤ h p := hpos.mono fun _ hp => hp.le
  have hgt : 0 < ∫ p, h p ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro H
    have := ae_neBot.mpr hne
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp H.symm
    obtain ⟨p,hp,h₀⟩ := (hpos.and hz).exists
    exact hp.ne' h₀
  have he : (∫ p, g (flip p) ∂μ) = ∫ p, g p ∂μ := by
    have H := integral_map flip_mp.measurable.aemeasurable
      (show AEStronglyMeasurable g (μ.map flip) by rw [flip_mp.map_eq]; exact hg.aestronglyMeasurable)
    rwa [flip_mp.map_eq, eq_comm] at H
  unfold h at hgt
  erw [integral_sub (hg.add hf) ((moment_int hv).const_mul 2), integral_add hg hf,
    integral_const_mul, moment hv] at hgt
  change 0 < (∫ p, g p ∂μ) + (∫ p, g (flip p) ∂μ) - 2*v at hgt
  change v < ∫ p, g p ∂μ
  linarith

private lemma admiss (hv : 0 < v) : admissible v (maximizer v) := by
  refine ⟨Eventually.of_forall fun p => (pos hv p).le, mass_int hv, mass hv, ?_, ?_⟩
  · simpa only [cost, origin] using moment hv
  intro b φ hb
  refine ⟨cint hv hb φ, ?_⟩
  rcases hb.eq_or_lt with h | h
  · subst b
    simp only [cost, origin, moment hv, le_refl]
  · exact (strict_center hv h φ).le

private def tangent (v : ℝ) (f : Coord → ℝ) (p : Coord) :=
  maximizer v p + p.1 * f p * (1 + v⁻¹) + f p * (log (2*π*v) - 1)

private lemma log_m (hv : 0 < v) (p : Coord) :
    log (maximizer v p) = -(v⁻¹*p.1) - log (2*π*v) := by
  rw [maximizer, log_div (exp_pos _).ne' (by positivity), log_exp]

private lemma touch (hv : 0 < v) :
    contribution (maximizer v) = tangent v (maximizer v) := by
  ext p
  rw [contribution, tangent, log_m hv]
  ring

private lemma strict_tangent (hv : 0 < v) (p : Coord) (hf : 0 ≤ f p)
    (hn : f p ≠ maximizer v p) : contribution f p < tangent v f p := by
  unfold contribution tangent
  rcases hf.eq_or_lt with h | h
  · rw [← h]
    linarith [pos hv p]
  have H := Real.log_lt_sub_one_of_pos (div_pos (pos hv p) h)
    (mt (div_eq_one_iff_eq h.ne').mp (Ne.symm hn))
  rw [log_div (pos hv p).ne' h.ne', log_m hv] at H
  have H' := mul_lt_mul_of_pos_left H h
  rw [mul_sub (f p) (_ / _) 1, mul_div_cancel₀ _ h.ne'] at H'
  linarith

private lemma tangent_bound (hv : 0 < v) (hf : admissible v f) :
    contribution f ≤ᵐ[μ] tangent v f := by
  filter_upwards [hf.1] with p hp
  by_cases hn : f p = maximizer v p
  · simpa only [contribution, tangent, hn] using (congrFun (touch hv) p).le
  exact (strict_tangent hv p hp hn).le

private lemma int_tangent (hv : 0 < v) (hf : admissible v f) :
    Integrable (tangent v f) μ ∧
      (∫ p, tangent v f p ∂μ) = 1 + v + log (2*π*v) := by
  obtain ⟨_,hi,hm,hc,ht⟩ := hf
  have ht' := (ht 1 0 le_rfl).1
  simp only [cost, origin] at hc ht'
  have h₁ := ht'.mul_const (1+v⁻¹)
  have h₂ := hi.mul_const (log (2*π*v) - 1)
  refine ⟨((mass_int hv).add h₁).add h₂, ?_⟩
  unfold tangent
  erw [integral_add ((mass_int hv).add h₁) h₂, integral_add (mass_int hv) h₁,
    mass hv, integral_mul_const, integral_mul_const, hc, hm]
  field_simp
  ring

private lemma ent_m (hv : 0 < v) :
    entropy (maximizer v) = ((1 + v + log (2*π*v) : ℝ) : EReal) := by
  obtain ⟨hi,he⟩ := int_tangent hv (admiss hv)
  rw [entropy, touch hv, if_pos hi, he]

private lemma positive_part (hv : 0 < v) (hf : admissible v f) :
    Integrable (fun p => max (contribution f p) 0) μ := by
  apply (int_tangent hv hf).1.pos_part.mono'
  · have hm := hf.2.1.aemeasurable
    have hg : AEMeasurable (contribution f) μ :=
      hm.mul (measurable_fst.aemeasurable.sub (Real.measurable_log.comp_aemeasurable hm))
    exact hg.aestronglyMeasurable.sup aestronglyMeasurable_const
  · filter_upwards [tangent_bound hv hf] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max hp le_rfl

private lemma equal (hv : 0 < v) (hf : admissible v f)
    (he : entropy f = entropy (maximizer v)) : f =ᵐ[μ] maximizer v := by
  rw [ent_m hv, entropy] at he
  split at he
  · rename_i hi
    have h := EReal.coe_eq_coe_iff.mp he
    have h₁ := int_tangent hv hf
    have h₂ : 0 ≤ᵐ[μ] tangent v f - contribution f :=
      (tangent_bound hv hf).mono fun _ hu => sub_nonneg.mpr hu
    have h₃ : (∫ p, (tangent v f - contribution f) p ∂μ) = 0 := by
      simp only [Pi.sub_apply, integral_sub h₁.1 hi, h₁.2, h, sub_self]
    have hz := (integral_eq_zero_iff_of_nonneg_ae h₂ (h₁.1.sub hi)).mp h₃
    filter_upwards [hz,hf.1] with p hp hp'
    by_contra hn
    exact (sub_pos.mpr (strict_tangent hv p hp' hn)).ne' hp
  · exact ((EReal.bot_lt_coe _).ne he).elim

private lemma ent_congr (h : f =ᵐ[μ] maximizer v) :
    entropy f = entropy (maximizer v) := by
  have H : contribution f =ᵐ[μ] contribution (maximizer v) := by
    filter_upwards [h] with p hp
    rw [contribution, contribution, hp]
  unfold entropy
  by_cases hi : Integrable (contribution f) μ
  · rw [if_pos hi, if_pos (hi.congr H), integral_congr_ae H]
  · have hn : ¬Integrable (contribution (maximizer v)) μ := fun h' => hi (h'.congr H.symm)
    rw [if_neg hi, if_neg hn]

end LogCoshCenter
end

open LogCoshCenter

theorem OMA.solution : type_of% @OMA.S_mo_384371.main := by
  intro v hv
  refine ⟨admiss hv, fun _ φ hb => strict_center hv hb φ, ent_m hv, ?_⟩
  intro f hf
  refine ⟨positive_part hv hf, ?_, ⟨equal hv hf, ent_congr⟩⟩
  rw [ent_m hv, entropy]
  split
  · rename_i hi
    obtain ⟨ht,he⟩ := int_tangent hv hf
    exact EReal.coe_le_coe_iff.mpr ((integral_mono_ae hi ht (tangent_bound hv hf)).trans_eq he)
  · exact bot_le
