import OMAStatements.S_mo_311533

open Real Filter Topology

namespace OMA.P311533

noncomputable def F (m : ℕ) : ℝ := Real.log (Stirling.stirlingSeq (m + 1) / √π)

lemma F_sub (m : ℕ) : F m - F (m + 1) =
    Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) := by
  have h1 := Stirling.stirlingSeq'_pos m
  have h2 := Stirling.stirlingSeq'_pos (m + 1)
  have hp : 0 < √π := by positivity
  unfold F
  rw [Real.log_div h1.ne' hp.ne', Real.log_div h2.ne' hp.ne']
  ring

lemma F_tendsto : Tendsto F atTop (𝓝 0) := by
  have hp : 0 < √π := by positivity
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)).div_const √π
  rw [div_self hp.ne'] at h
  have := h.log one_ne_zero
  rw [Real.log_one] at this
  exact this

lemma d_upper (m : ℕ) : F m - F (m + 1) < 1 / (12 * ((m:ℝ) + 1)) - 1 / (12 * ((m:ℝ) + 2)) := by
  rw [F_sub]
  have hx : (0:ℝ) ≤ m := m.cast_nonneg
  set r : ℝ := ((1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_pow, one_pow, div_lt_one (by positivity)]; push_cast; nlinarith [hx]
  have hg : HasSum (fun k : ℕ => r ^ (k + 1) / 3) (r * (1 - r)⁻¹ / 3) := by
    have := ((hasSum_geometric_of_lt_one hr0.le hr1).mul_left r).div_const 3
    have e : (fun k : ℕ => r ^ (k + 1) / 3) = fun i => r * r ^ i / 3 := by funext k; ring
    rw [e]; exact this
  have hlt := hasSum_lt (f := fun k : ℕ => (1 : ℝ) / (2 * ↑(k + 1) + 1) * r ^ (k + 1))
    (g := fun k : ℕ => r ^ (k + 1) / 3) (i := 1) ?_ ?_ (Stirling.log_stirlingSeq_sdiff_hasSum m) hg
  · refine hlt.trans_le (le_of_eq ?_)
    have h1r : 1 - r = 4 * ((m:ℝ) + 1) * ((m:ℝ) + 2) * r := by
      rw [hr]; push_cast; field_simp; ring
    rw [h1r]
    have : (0:ℝ) < (m:ℝ) + 1 := by positivity
    have : (0:ℝ) < (m:ℝ) + 2 := by positivity
    field_simp
    ring
  · intro k
    have : (1:ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith
    calc (1 : ℝ) / (2 * ↑(k + 1) + 1) * r ^ (k + 1) ≤ 1 / 3 * r ^ (k + 1) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = r ^ (k + 1) / 3 := by ring
  · show (1 : ℝ) / (2 * ((1 + 1 : ℕ) : ℝ) + 1) * r ^ (1 + 1) < r ^ (1 + 1) / 3
    have : 0 < r ^ (1 + 1) := by positivity
    push_cast
    nlinarith

lemma d_lower (m : ℕ) :
    1 / (12 * ((m:ℝ) + 1) + 1) - 1 / (12 * ((m:ℝ) + 2) + 1) < F m - F (m + 1) := by
  rw [F_sub]
  have hx : (0:ℝ) ≤ m := m.cast_nonneg
  set r : ℝ := ((1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r / 3 < 1 := by
    rw [hr, div_pow, one_pow, div_div, div_lt_one (by positivity)]; push_cast; nlinarith [hx]
  have hg : HasSum (fun k : ℕ => (r / 3) ^ (k + 1)) (r / 3 * (1 - r / 3)⁻¹) := by
    have := ((hasSum_geometric_of_lt_one (by positivity) hr1).mul_left (r / 3))
    have e : (fun k : ℕ => (r / 3) ^ (k + 1)) = fun i => r / 3 * (r / 3) ^ i := by funext k; ring
    rw [e]; exact this
  have hS : HasSum (fun k : ℕ => (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * r ^ (k + 1))
      (Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2))) :=
    Stirling.log_stirlingSeq_sdiff_hasSum m
  have hlt := hasSum_lt (i := 1) ?_ ?_ hg hS
  · refine lt_of_le_of_lt ?_ hlt
    have h1r : 1 - r / 3 = (12 * (m:ℝ)^2 + 36 * m + 26) * r / 3 := by
      rw [hr]; push_cast; field_simp; ring
    have e : r / 3 * (1 - r / 3)⁻¹ = 1 / (12 * (m:ℝ)^2 + 36 * m + 26) := by
      rw [h1r]
      have : (0:ℝ) < 12 * (m:ℝ)^2 + 36 * m + 26 := by positivity
      field_simp
    rw [e, div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hx]
  · intro k
    have hb : (1:ℝ) + ((k + 1 : ℕ) : ℝ) * 2 ≤ (1 + 2) ^ (k + 1) := one_add_mul_le_pow (by norm_num) _
    show (r / 3) ^ (k + 1) ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) * r ^ (k + 1)
    rw [div_pow, div_mul_eq_mul_div, one_mul]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    push_cast at hb ⊢
    norm_num at hb
    linarith
  · show (r / 3) ^ (1 + 1) < (1 : ℝ) / (2 * ((1 + 1 : ℕ) : ℝ) + 1) * r ^ (1 + 1)
    have : 0 < r ^ (1 + 1) := by positivity
    rw [div_pow]
    push_cast
    nlinarith

lemma F_lower (m : ℕ) : 1 / (12 * ((m:ℝ) + 1) + 1) < F m := by
  let G : ℕ → ℝ := fun j => F j - 1 / (12 * ((j:ℝ) + 1) + 1)
  have hG : Antitone G := by
    apply antitone_nat_of_succ_le
    intro j
    have := d_lower j
    simp only [G]
    push_cast
    have e : (j:ℝ) + 1 + 1 = (j:ℝ) + 2 := by ring
    rw [e]
    linarith
  have hT : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => 1 / (12 * ((j:ℝ) + 1) + 1)) atTop (𝓝 0) := by
      apply squeeze_zero (fun j => by positivity) (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : (0:ℝ) ≤ j := j.cast_nonneg
      linarith
    have := F_tendsto.sub h1
    rw [sub_zero] at this
    exact this
  have h0 := hG.le_of_tendsto hT (m + 1)
  have := d_lower m
  simp only [G] at h0
  push_cast at h0
  have e : (m:ℝ) + 1 + 1 = (m:ℝ) + 2 := by ring
  rw [e] at h0
  linarith

lemma F_upper (m : ℕ) : F m < 1 / (12 * ((m:ℝ) + 1)) := by
  let G : ℕ → ℝ := fun j => 1 / (12 * ((j:ℝ) + 1)) - F j
  have hG : Antitone G := by
    apply antitone_nat_of_succ_le
    intro j
    have := d_upper j
    simp only [G]
    push_cast
    have e : (j:ℝ) + 1 + 1 = (j:ℝ) + 2 := by ring
    rw [e]
    linarith
  have hT : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => 1 / (12 * ((j:ℝ) + 1))) atTop (𝓝 0) := by
      apply squeeze_zero (fun j => by positivity) (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : (0:ℝ) ≤ j := j.cast_nonneg
      linarith
    have := h1.sub F_tendsto
    rw [sub_zero] at this
    exact this
  have h0 := hG.le_of_tendsto hT (m + 1)
  have := d_upper m
  simp only [G] at h0
  push_cast at h0
  have e : (m:ℝ) + 1 + 1 = (m:ℝ) + 2 := by ring
  rw [e] at h0
  linarith

lemma fact_eq (m : ℕ) :
    ((m + 1).factorial : ℝ) = √(2 * π) * (((m + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ) + 1 / 2)
      * exp (-((m + 1 : ℕ) : ℝ))) * exp (F m) := by
  have hs := Stirling.stirlingSeq'_pos m
  have hp : 0 < √π := by positivity
  rw [F, Real.exp_log (div_pos hs hp)]
  set n : ℕ := m + 1 with hn
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  rw [Stirling.stirlingSeq, Real.rpow_add hn0, Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), div_pow, Real.exp_one_pow,
    Real.exp_neg]
  have h1 : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn0
  have h2 : 0 < √(2:ℝ) := by positivity
  have h3 : 0 < Real.exp (n:ℝ) := by positivity
  have h4 : 0 < (n:ℝ) ^ n := by positivity
  field_simp

end OMA.P311533

theorem OMA.solution : type_of% @OMA.S_mo_311533.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hL := OMA.P311533.F_lower m
  have hU := OMA.P311533.F_upper m
  have hE := OMA.P311533.fact_eq m
  have hK : 0 < √(2 * π) * (((m + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ) + 1 / 2)
      * Real.exp (-((m + 1 : ℕ) : ℝ))) := by positivity
  have c1 : (1:ℝ) / (12 * ((m + 1 : ℕ) : ℝ) + 1) = 1 / (12 * ((m:ℝ) + 1) + 1) := by push_cast; ring
  have c2 : (1:ℝ) / (12 * ((m + 1 : ℕ) : ℝ)) = 1 / (12 * ((m:ℝ) + 1)) := by push_cast; ring
  rw [Real.exp_add, Real.exp_add, c1, c2]
  have a1 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hL) hK
  have a2 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hU) hK
  rw [← hE] at a1 a2
  constructor
  · refine lt_of_eq_of_lt ?_ a1
    ring
  · refine lt_of_lt_of_eq a2 ?_
    ring
