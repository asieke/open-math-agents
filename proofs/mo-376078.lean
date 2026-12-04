import OMAStatements.S_mo_376078

theorem OMA.solution : type_of% @OMA.S_mo_376078.main := by
  constructor
  · intro η ε hη hηone hε hεone
    obtain ⟨α, hα⟩ := exists_nat_ge (2 / η)
    have hαη : 2 ≤ (α : ℝ) * η := (div_le_iff₀ hη).1 hα
    let d : ℝ := η ^ (2 * α)
    let f : ℕ → ℝ := fun k => if k = α then d else 0
    have hd : 0 < d := pow_pos hη _
    refine ⟨d, α, f, 0, hd, ?_, le_rfl, ?_, ?_, ?_, ?_⟩
    · exact pow_lt_pow_right_of_lt_one₀ hη hηone (by omega)
    · have hf : f =ᶠ[Filter.atTop] (fun _ : ℕ => (0 : ℝ)) := by
        refine Filter.eventually_atTop.2 ⟨α + 1, ?_⟩
        intro k hk
        have hne : k ≠ α := by omega
        simp [f, hne]
      exact (Filter.tendsto_congr' hf).2 tendsto_const_nhds
    · intro k
      by_cases hk : k = α
      · subst k
        simp only [f, if_pos rfl, zero_sub, abs_neg, abs_of_pos hd]
        dsimp [d]
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_ge hη hηone.le
        push_cast
        nlinarith only [hαη]
      · simp [f, hk, (Real.rpow_pos_of_pos hη _).le]
    · intro k hklo hkhi
      have hlo : 2 * α < 2 * k + 2 :=
        (pow_lt_pow_iff_right_of_lt_one₀ hη hηone).1 hklo
      have hhi : 2 * k ≤ 2 * α :=
        (pow_le_pow_iff_right_of_lt_one₀ hη hηone).1 hkhi
      have hk : k = α := by omega
      subst k
      have hM : 1 ≤ (1 + η ^ 2) ^ α := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg η))
      have hηcube : 0 ≤ η ^ 3 := by positivity
      simp only [f, if_pos rfl, abs_of_pos hd, div_self hd.ne']
      constructor
      · apply (div_le_iff₀ (by linarith only [hM])).2
        linarith only [hηcube, hM]
      · calc
          1 ≤ 1 * (1 + η ^ 2) ^ α := by simpa only [one_mul] using hM
          _ ≤ (1 + η ^ 3) * (1 + η ^ 2) ^ α :=
            mul_le_mul_of_nonneg_right (by linarith only [hηcube]) (by positivity)
    · rw [abs_zero, zero_div]
      exact mul_pos (sub_pos.mpr hεone) (Real.rpow_pos_of_pos hd _)
  · intro E _ _ η ε d α T U x y x₀ y₀ hη hηquarter hηε hε hεone
      hd hdhalf hdlo hdhi hT hTinv hTU hbase hx hy
    let M : ℝ := (1 + η ^ 2) ^ α
    let δ : ℝ := 3 * η ^ 2 + η ^ 4
    change (∀ w, ‖T w‖ ≤ M * ‖w‖) at hT
    change (∀ w, ‖w‖ ≤ M * ‖T w‖) at hTinv
    have hMone : 1 ≤ M := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg η))
    have hM : 0 < M := zero_lt_one.trans_le hMone
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hscale : η ^ 2 * η ^ (2 * α) ≤ d := by
      rw [← pow_add]
      rw [Nat.add_comm]
      exact hdlo.le
    have hyT : ‖T (y - y₀)‖ ≤ 2 * (η ^ 4 * η ^ (2 * α)) :=
      (hTU _).trans (mul_le_mul_of_nonneg_left hy (by norm_num))
    have hperturb :
        |‖T (x - y)‖ - ‖T (x₀ - y₀)‖| ≤ ‖T (x - x₀)‖ + ‖T (y - y₀)‖ := by
      calc
        _ ≤ ‖T (x - y) - T (x₀ - y₀)‖ := abs_norm_sub_norm_le _ _
        _ = ‖T (x - x₀) - T (y - y₀)‖ := by
          rw [← map_sub, ← map_sub]
          congr 2
          abel
        _ ≤ _ := norm_sub_le _ _
    have herr : |‖T (x - y)‖ - d| ≤ δ * d := by
      calc
        _ ≤ |‖T (x - y)‖ - ‖T (x₀ - y₀)‖| + |‖T (x₀ - y₀)‖ - d| :=
          abs_sub_le _ _ _
        _ ≤ η ^ 4 * η ^ (2 * α) + 2 * (η ^ 4 * η ^ (2 * α)) +
            η ^ 6 * η ^ (2 * α) :=
          add_le_add (hperturb.trans (add_le_add hx hyT)) hbase
        _ = δ * (η ^ 2 * η ^ (2 * α)) := by dsimp [δ]; ring
        _ ≤ δ * d := mul_le_mul_of_nonneg_left hscale hδ
    obtain ⟨herrlo, herrhi⟩ := abs_le.mp herr
    have hnormlo : 1 - δ ≤ M * (‖x - y‖ / d) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hd).2
      linarith only [herrlo, hT (x - y)]
    have hnormhi : ‖x - y‖ / d ≤ (1 + δ) * M := by
      apply (div_le_iff₀ hd).2
      calc
        _ ≤ M * ‖T (x - y)‖ := hTinv _
        _ ≤ M * ((1 + δ) * d) :=
          mul_le_mul_of_nonneg_left (by linarith only [herrhi]) hM.le
        _ = _ := by ring
    have hηsq : η ^ 2 ≤ η / 4 := by
      nlinarith only [mul_le_mul_of_nonneg_left hηquarter hη.le]
    have hηfour : η ^ 4 ≤ η ^ 2 := by
      have hsqone : η ^ 2 ≤ 1 := by linarith only [hηsq, hηquarter]
      nlinarith only [mul_le_mul_of_nonneg_left hsqone (sq_nonneg η)]
    have hδη : δ ≤ η := by
      dsimp [δ]
      linarith only [hηsq, hηfour]
    have hηbudget : η ^ 2 ≤ ε / 2 := by linarith only [hηsq, hηε, hε]
    have hδbudget : δ ≤ ε / 4 := by linarith only [hδη, hηε, hε]
    have hloghalf : (1 : ℝ) / 2 ≤ -Real.log d := by
      linarith only [Real.log_le_sub_one_of_pos hd, hdhalf]
    have hlogα : (α : ℝ) ≤ -Real.log d := by
      have hdlog := Real.log_le_log hd hdhi
      rw [Real.log_pow] at hdlog
      push_cast at hdlog
      have hlogη : Real.log η ≤ -(1 / 2 : ℝ) := by
        linarith only [Real.log_le_sub_one_of_pos hη, hηquarter]
      have hαnonneg : 0 ≤ 2 * (α : ℝ) := by positivity
      nlinarith only [hdlog, mul_le_mul_of_nonneg_left hlogη hαnonneg]
    have hplus : 0 < 1 + δ := by linarith only [hδ]
    have hlogM : Real.log M ≤ (α : ℝ) * η ^ 2 := by
      dsimp [M]
      rw [Real.log_pow]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg α)
      linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + η ^ 2 by positivity)]
    have hpower : (1 + δ) * M ≤ d ^ (-ε) := by
      apply (Real.le_rpow_iff_log_le (mul_pos hplus hM) hd).2
      rw [Real.log_mul hplus.ne' hM.ne']
      have hehalf : 0 ≤ ε / 2 := by positivity
      nlinarith only [Real.log_le_sub_one_of_pos hplus, hlogM, hδbudget,
        mul_le_mul_of_nonneg_left hηbudget (Nat.cast_nonneg α),
        mul_le_mul_of_nonneg_left hloghalf hehalf,
        mul_le_mul_of_nonneg_left hlogα hehalf]
    have hrecip : d ^ ε * M ≤ 1 := by
      have hp : 0 < d ^ ε := Real.rpow_pos_of_pos hd _
      calc
        _ ≤ d ^ ε * ((1 + δ) * M) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hδ hM.le]) hp.le
        _ ≤ d ^ ε * d ^ (-ε) := mul_le_mul_of_nonneg_left hpower hp.le
        _ = 1 := by rw [Real.rpow_neg hd.le, mul_inv_cancel₀ hp.ne']
    refine ⟨?_, hnormhi.trans hpower⟩
    apply le_of_mul_le_mul_left _ hM
    calc
      M * ((1 - ε) * d ^ ε) = (1 - ε) * (d ^ ε * M) := by ring
      _ ≤ (1 - ε) * 1 := mul_le_mul_of_nonneg_left hrecip (sub_nonneg.mpr hεone)
      _ ≤ M * (‖x - y‖ / d) := by linarith only [hnormlo, hδbudget, hε]
