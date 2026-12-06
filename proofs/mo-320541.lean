import OMAStatements.S_mo_320541

open OMA.S_mo_320541

namespace OMA.P_mo_320541

lemma pp_scale {f : ℝ → ℝ} (hf : PositivePeriodic f) {c : ℝ} (hc : 0 < c) :
    PositivePeriodic (fun x => c * f x) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨contDiff_const.mul h1, ?_, fun x => mul_pos hc (h3 x)⟩
  intro x
  simp only
  rw [h2 x]

lemma mass_scale (f : ℝ → ℝ) (c : ℝ) :
    mass (fun x => c * f x) = c ^ 2 * mass f := by
  unfold mass
  simp only [mul_pow, intervalIntegral.integral_const_mul]

lemma mass_pos {f : ℝ → ℝ} (hf : PositivePeriodic f) : 0 < mass f := by
  obtain ⟨h1, h2, h3⟩ := hf
  unfold mass
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (h1.continuous.pow 2).intervalIntegrable _ _
  · intro x _
    exact pow_pos (h3 x) 2
  · norm_num

lemma energy_scale {f : ℝ → ℝ} (hf : PositivePeriodic f) {c : ℝ} (hc : 0 < c) :
    energy (fun x => c * f x) = c ^ 2 * energy f - c ^ 2 * Real.log c * mass f := by
  obtain ⟨h1, h2, h3⟩ := hf
  unfold energy mass
  have hcont : Continuous f := h1.continuous
  have hd : ∀ x, deriv (fun x => c * f x) x ^ 2 = c ^ 2 * deriv f x ^ 2 := by
    intro x
    have h : deriv (fun x => c * f x) x = c * deriv f x := deriv_const_mul_field c
    rw [h, mul_pow]
  have hlog : ∀ x, (c * f x) ^ 2 * Real.log (c * f x)
      = c ^ 2 * (f x ^ 2 * Real.log (f x)) + c ^ 2 * Real.log c * f x ^ 2 := by
    intro x
    rw [Real.log_mul hc.ne' (h3 x).ne']
    ring
  have hi1 : IntervalIntegrable (fun x => c ^ 2 * (f x ^ 2 * Real.log (f x)))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((hcont.pow 2).mul
      (hcont.log (fun x => (h3 x).ne')))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => c ^ 2 * Real.log c * f x ^ 2)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (hcont.pow 2)).intervalIntegrable _ _
  simp only [hd, hlog]
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

lemma mul_log_gt {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) : x - 1 < x * Real.log x := by
  have hinv : 0 < x⁻¹ := inv_pos.mpr hx
  have hne : x⁻¹ ≠ 1 := by
    intro h
    exact hx1 (inv_eq_one.mp h)
  have h := Real.log_lt_sub_one_of_pos hinv hne
  rw [Real.log_inv] at h
  have h2 : x * (-Real.log x) < x * (x⁻¹ - 1) := mul_lt_mul_of_pos_left h hx
  have h3 : x * (x⁻¹ - 1) = 1 - x := by
    field_simp
  linarith

lemma competitor {f g : ℝ → ℝ} (hf : PositivePeriodic f) (hg : PositivePeriodic g)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s * mass f + t * mass g = 1) :
    ∃ u v : ℝ → ℝ, PositivePeriodic u ∧ PositivePeriodic v ∧
      mass u + mass v = 1 ∧
      energy u + energy v = s * energy f + t * energy g
        - s * Real.log s / 2 * mass f - t * Real.log t / 2 * mass g := by
  have hs' : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have ht' : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  refine ⟨fun x => Real.sqrt s * f x, fun x => Real.sqrt t * g x,
    pp_scale hf hs', pp_scale hg ht', ?_, ?_⟩
  · rw [mass_scale, mass_scale, Real.sq_sqrt hs.le, Real.sq_sqrt ht.le]
    exact hst
  · rw [energy_scale hf hs', energy_scale hg ht', Real.sq_sqrt hs.le, Real.sq_sqrt ht.le,
      Real.log_sqrt hs.le, Real.log_sqrt ht.le]
    ring

end OMA.P_mo_320541

open OMA.P_mo_320541

theorem OMA.solution : type_of% @OMA.S_mo_320541.main := by
  intro f g hf hg hm
  have hmf : 0 < mass f := mass_pos hf
  have hmg : 0 < mass g := mass_pos hg
  have hmf1 : mass f < 1 := by linarith
  have hmg1 : mass g < 1 := by linarith
  -- two competitors, symmetric about the original pair
  have hA : (1 - mass g / 2) * mass f + (1 + mass f / 2) * mass g = 1 := by
    linear_combination hm
  have hB : (1 + mass g / 2) * mass f + (1 - mass f / 2) * mass g = 1 := by
    linear_combination hm
  obtain ⟨u1, v1, hu1, hv1, hm1, he1⟩ :=
    competitor hf hg (by linarith : (0 : ℝ) < 1 - mass g / 2)
      (by linarith : (0 : ℝ) < 1 + mass f / 2) hA
  obtain ⟨u2, v2, hu2, hv2, hm2, he2⟩ :=
    competitor hf hg (by linarith : (0 : ℝ) < 1 + mass g / 2)
      (by linarith : (0 : ℝ) < 1 - mass f / 2) hB
  have k1 := mul_log_gt (by linarith : (0 : ℝ) < 1 - mass g / 2) (by linarith)
  have k2 := mul_log_gt (by linarith : (0 : ℝ) < 1 + mass g / 2) (by linarith)
  have k3 := mul_log_gt (by linarith : (0 : ℝ) < 1 + mass f / 2) (by linarith)
  have k4 := mul_log_gt (by linarith : (0 : ℝ) < 1 - mass f / 2) (by linarith)
  have hsum : (energy u1 + energy v1) + (energy u2 + energy v2)
      < 2 * (energy f + energy g) := by
    rw [he1, he2]
    have p1 : 0 < ((1 - mass g / 2) * Real.log (1 - mass g / 2)
        + (1 + mass g / 2) * Real.log (1 + mass g / 2)) * mass f :=
      mul_pos (by linarith) hmf
    have p2 : 0 < ((1 + mass f / 2) * Real.log (1 + mass f / 2)
        + (1 - mass f / 2) * Real.log (1 - mass f / 2)) * mass g :=
      mul_pos (by linarith) hmg
    linarith
  by_cases hc : energy u1 + energy v1 < energy f + energy g
  · exact ⟨u1, v1, hu1, hv1, hm1, hc⟩
  · exact ⟨u2, v2, hu2, hv2, hm2, by linarith⟩
