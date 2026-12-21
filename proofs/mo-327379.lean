import OMAStatements.S_mo_327379
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_327379.main := by
  intro X Y Z W _ _ _ _ _ _ _ _ τ J D hnorm hcpt hcompat
  have part1 : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧ ∀ x : X, ‖τ x‖ ≤ ε * ‖x‖ + Cε * ‖J x‖ := by
    intro ε hε
    by_contra hcon
    push_neg at hcon
    choose x hx using fun n : ℕ => hcon ((n : ℝ) + 1) (by positivity)
    have hxpos : ∀ n, 0 < ‖x n‖ := by
      intro n
      by_contra h
      have h0 : ‖x n‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
      have h1 : ‖τ (x n)‖ ≤ ‖τ‖ * ‖x n‖ := τ.le_opNorm _
      have h2 : 0 ≤ ((n : ℝ) + 1) * ‖J (x n)‖ := by positivity
      have h3 := hx n
      rw [h0, mul_zero] at h1 h3
      linarith
    set u : ℕ → X := fun n => (‖x n‖⁻¹) • x n with hu
    have hun : ∀ n, ‖u n‖ = 1 := by
      intro n
      simp only [hu, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (hxpos n).ne'
    have hτu : ∀ n : ℕ, ε + ((n : ℝ) + 1) * ‖J (u n)‖ < ‖τ (u n)‖ := by
      intro n
      have e1 : τ (u n) = ‖x n‖⁻¹ • τ (x n) := by simp [hu]
      have e2 : J (u n) = ‖x n‖⁻¹ • J (x n) := by simp [hu]
      rw [e1, e2, norm_smul, norm_smul, norm_inv, norm_norm]
      have hp := hxpos n
      have h3 := hx n
      rw [← sub_pos]
      have : ‖x n‖⁻¹ * ‖τ (x n)‖ - (ε + ((n : ℝ) + 1) * (‖x n‖⁻¹ * ‖J (x n)‖)) =
          ‖x n‖⁻¹ * (‖τ (x n)‖ - (ε * ‖x n‖ + ((n : ℝ) + 1) * ‖J (x n)‖)) := by
        field_simp
      rw [this]
      exact mul_pos (inv_pos.2 hp) (by linarith)
    have hJu : Tendsto (fun n => J (u n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hb : ∀ n : ℕ, ‖J (u n)‖ ≤ ‖τ‖ * (1 / ((n : ℝ) + 1)) := by
        intro n
        have h1 : ‖τ (u n)‖ ≤ ‖τ‖ := by
          have := τ.le_opNorm (u n); rwa [hun, mul_one] at this
        have h2 := hτu n
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        nlinarith [norm_nonneg (J (u n))]
      have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ‖τ‖
      rw [mul_zero] at hlim
      exact squeeze_zero (fun n => norm_nonneg _) hb hlim
    obtain ⟨φ, y, hφ, hy⟩ := hcpt u (fun n => (hun n).le)
    have hJsub : Tendsto (fun k => J (u (φ k))) atTop (𝓝 0) := hJu.comp hφ.tendsto_atTop
    have hy0 : y = 0 := hcompat (fun k => u (φ k)) y (fun n => (hun _).le) hJsub hy
    have hn : Tendsto (fun k => ‖τ (u (φ k))‖) atTop (𝓝 ‖y‖) := hy.norm
    rw [hy0, norm_zero] at hn
    obtain ⟨k, hk⟩ := (hn.eventually (gt_mem_nhds hε)).exists
    have h1 := hτu (φ k)
    have h2 : 0 ≤ ((φ k : ℝ) + 1) * ‖J (u (φ k))‖ := by positivity
    linarith
  refine ⟨part1, ?_⟩
  intro C hC
  set ε := Real.sqrt (1 / (2 * C)) with hεdef
  have hε : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hε2 : 2 * C * ε ^ 2 = 1 := by
    rw [hεdef, Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨Cε, hCε, h⟩ := part1 ε hε
  refine ⟨1 + 2 * C * Cε ^ 2, by positivity, fun x => ?_⟩
  have hx := h x
  have hsq : ‖τ x‖ ^ 2 ≤ (ε * ‖x‖ + Cε * ‖J x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h1 : C * ‖τ x‖ ^ 2 ≤ C * (ε * ‖x‖ + Cε * ‖J x‖) ^ 2 := mul_le_mul_of_nonneg_left hsq hC.le
  have h2 : (ε * ‖x‖ + Cε * ‖J x‖) ^ 2 ≤ 2 * (ε ^ 2 * ‖x‖ ^ 2) + 2 * (Cε ^ 2 * ‖J x‖ ^ 2) := by
    nlinarith [sq_nonneg (ε * ‖x‖ - Cε * ‖J x‖)]
  have h2' := mul_le_mul_of_nonneg_left h2 hC.le
  have h3 : C * (2 * (ε ^ 2 * ‖x‖ ^ 2)) = ‖x‖ ^ 2 := by
    calc C * (2 * (ε ^ 2 * ‖x‖ ^ 2)) = (2 * C * ε ^ 2) * ‖x‖ ^ 2 := by ring
      _ = ‖x‖ ^ 2 := by rw [hε2, one_mul]
  have h4 := hnorm x
  nlinarith [h1, h2', h3, h4]
