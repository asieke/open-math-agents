import OMAStatements.S_mo_231932

open OMA.S_mo_231932 (enc dec)

theorem OMA.solution : type_of% @OMA.S_mo_231932.main := by
  intro p hp hp1
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  constructor
  · intro x hx hx1
    by_cases hxp : x < p
    · have henc : enc p x = (true, x / p) := by simp [enc, hxp]
      rw [henc]
      change 0 ≤ x / p ∧ x / p < 1 ∧ p * (x / p) = x
      refine ⟨div_nonneg hx hp.le, (div_lt_iff₀ hp).2 ?_, ?_⟩
      · simpa only [one_mul] using hxp
      · field_simp [hp.ne']
    · have henc : enc p x = (false, (x - p) / (1 - p)) := by simp [enc, hxp]
      rw [henc]
      change 0 ≤ (x - p) / (1 - p) ∧ (x - p) / (1 - p) < 1 ∧
        p + (1 - p) * ((x - p) / (1 - p)) = x
      refine ⟨div_nonneg (sub_nonneg.mpr (le_of_not_gt hxp)) hq.le,
        (div_lt_iff₀ hq).2 ?_, ?_⟩
      · simpa only [one_mul] using sub_lt_sub_right hx1 p
      · field_simp [hq.ne']
        ring
  · intro b u hu hu1
    cases b with
    | false =>
      have hprod : 0 ≤ (1 - p) * u := mul_nonneg hq.le hu
      have hlt : (1 - p) * u < 1 - p := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hu1 hq
      have hbranch : ¬ p + (1 - p) * u < p := by linarith
      change 0 ≤ p + (1 - p) * u ∧ p + (1 - p) * u < 1 ∧
        enc p (p + (1 - p) * u) = (false, u)
      refine ⟨by linarith, by linarith, ?_⟩
      have hres : (p + (1 - p) * u - p) / (1 - p) = u := by
        field_simp [hq.ne']
        ring
      rw [enc, if_neg hbranch, hres]
    | true =>
      have hlt : p * u < p := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hu1 hp
      change 0 ≤ p * u ∧ p * u < 1 ∧ enc p (p * u) = (true, u)
      refine ⟨mul_nonneg hp.le hu, hlt.trans hp1, ?_⟩
      have hres : p * u / p = u := by
        field_simp [hp.ne']
      rw [enc, if_pos hlt, hres]
