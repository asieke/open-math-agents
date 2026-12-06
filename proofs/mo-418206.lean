import OMAStatements.S_mo_418206

open OMA.S_mo_418206 Filter
open scoped Topology RealInnerProductSpace

lemma left_holds {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    NetCondition (Metric.closedBall (0 : X) 1) (3/5) (1/5) := by
  intro I _ _ _ u x hu hconv hdist
  have h1 := hconv (innerSL ℝ x)
  simp only [innerSL_apply_apply] at h1
  have h2 : ∀ i, 2 * ⟪x, u i⟫ ≤ 1 + ‖x‖^2 - 9/25 := by
    intro i
    have hn : ‖u i‖ ≤ 1 := by simpa using hu i
    have hd := hdist i
    have hd2 : (3/5:ℝ)^2 ≤ ‖u i - x‖^2 := by
      apply pow_le_pow_left₀ (by norm_num) hd
    have e : ‖u i - x‖^2 = ‖u i‖^2 - 2 * ⟪x, u i⟫ + ‖x‖^2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have : ‖u i‖^2 ≤ 1 := by nlinarith [norm_nonneg (u i)]
    nlinarith
  have h3 : 2 * ⟪x, x⟫ ≤ 1 + ‖x‖^2 - 9/25 :=
    le_of_tendsto (h1.const_mul 2) (Eventually.of_forall h2)
  rw [real_inner_self_eq_norm_sq] at h3
  have : ‖x‖^2 ≤ (4/5)^2 := by nlinarith
  have := abs_le_of_sq_le_sq' this (by norm_num)
  linarith [this.2]

lemma lp_orth : Orthonormal ℝ (fun n : ℕ => lp.single (E := fun _ : ℕ => ℝ) 2 n (1:ℝ)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left]
  by_cases h : i = j
  · subst h; simp
  · simp [h, lp.single_apply]

lemma orth_weak {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (e : ℕ → X) (horth : Orthonormal ℝ e) (φ : X →L[ℝ] ℝ) :
    Tendsto (fun n => φ (e n)) atTop (𝓝 0) := by
  set v : X := (InnerProductSpace.toDual ℝ X).symm φ with hv
  have hφ : ∀ w, φ w = ⟪v, w⟫ := by
    intro w
    rw [hv, InnerProductSpace.toDual_symm_apply]
  have hs := (horth.inner_products_summable (x := v)).tendsto_atTop_zero
  have h2 := (Real.continuous_sqrt.tendsto 0).comp hs
  simp only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at h2
  have h3 : Tendsto (fun n => ⟪v, e n⟫) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [real_inner_comm] using h2
  simpa [hφ] using h3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418206.main) := by
  rintro ⟨b, a, hb0, hb1, ha, h⟩
  have hX := h (lp (fun _ : ℕ => ℝ) 2) (Metric.closedBall 0 1) subset_rfl
    (by rw [(convex_closedBall (0:lp (fun _ : ℕ => ℝ) 2) 1).convexHull_eq]
        exact Metric.isClosed_closedBall.closure_eq)
    (3/5) (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hR := hX.mp left_holds
  set e : ℕ → lp (fun _ : ℕ => ℝ) 2 := fun n => lp.single 2 n (1:ℝ) with he
  have horth : Orthonormal ℝ e := lp_orth
  set x : lp (fun _ : ℕ => ℝ) 2 := (4/5 : ℝ) • e 0 with hx
  have hxn : ‖x‖ = 4/5 := by
    rw [hx, norm_smul, horth.1 0]; norm_num
  have := hR ℕ (fun n => x + (3/5:ℝ) • e (n+1)) x ?_ ?_ ?_
  · rw [hxn] at this
    linarith
  · intro n
    simp only [Metric.mem_closedBall, dist_zero_right]
    have h0 : ⟪e 0, e (n+1)⟫ = 0 := by
      have := horth.2 (show (0:ℕ) ≠ n+1 by omega)
      simpa using this
    have h1 : ‖x + (3/5:ℝ) • e (n+1)‖^2 = 1 := by
      have h0' : ⟪x, e (n+1)⟫ = 0 := by
        rw [hx, real_inner_smul_left, h0, mul_zero]
      rw [norm_add_sq_real, hxn, real_inner_smul_right, h0', norm_smul, horth.1 (n+1)]
      norm_num
    have h' : ‖x + (3/5:ℝ) • e (n+1)‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h1]; norm_num)
    rw [h']
  · intro φ
    have h5 := orth_weak e horth φ
    have h6 : Tendsto (fun n => φ (e (n+1))) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat (f := fun n => φ (e n)) 1).mpr h5
    have h7 := (h6.const_mul (3/5:ℝ)).const_add (φ x)
    simpa [map_add, map_smul] using h7
  · intro n
    simp only [add_sub_cancel_left, norm_smul, horth.1]
    norm_num
    nlinarith
