import OMAStatements.S_mo_326392

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_326392.main := by
  intro 𝕜 E ι _ _ _ T b eig hT hb heig q hq
  by_contra hq0
  have hself : ∀ n : ℕ, ∀ x y, inner 𝕜 ((T ^ n) x) y = inner 𝕜 x ((T ^ n) y) := by
    intro n
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      rw [pow_succ, ContinuousLinearMap.mul_apply, ih, hT, ← ContinuousLinearMap.mul_apply,
        ← pow_succ', pow_succ]
  obtain ⟨i, hi⟩ : ∃ i, b.repr q i ≠ 0 := by
    by_contra h
    push Not at h
    apply hq0
    have : b.repr q = 0 := by ext i; simpa using h i
    simpa using congrArg b.repr.symm this
  rw [HilbertBasis.repr_apply_apply] at hi
  set c := inner 𝕜 (b i) q with hc
  have hpow : ∀ n : ℕ, (T ^ n) (b i) = eig i ^ n • b i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, hb, smul_smul, pow_succ]
  have hbound : ∀ n : ℕ, ‖eig i‖ ^ n * ‖c‖ ≤ ‖(T ^ n) q‖ := by
    intro n
    have h1 : inner 𝕜 (b i) ((T ^ n) q) = (starRingEnd 𝕜) (eig i) ^ n * c := by
      rw [← hself, hpow, inner_smul_left, map_pow]
    have h2 := norm_inner_le_norm (𝕜 := 𝕜) (b i) ((T ^ n) q)
    rw [h1, b.orthonormal.1 i, one_mul, norm_mul, norm_pow, RCLike.norm_conj] at h2
    exact h2
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hi
  have hepos : 0 < ‖eig i‖ := norm_pos_iff.mpr (heig i)
  have hg : Tendsto (fun n : ℕ => ‖eig i‖ * ‖c‖ ^ (1 / (n : ℝ))) atTop (𝓝 (‖eig i‖ * 1)) := by
    apply Tendsto.const_mul
    have := (tendsto_const_nhds (x := ‖c‖)).rpow (tendsto_one_div_atTop_nhds_zero_nat)
      (Or.inl hcpos.ne')
    simpa using this
  have hle : ∀ᶠ n : ℕ in atTop, ‖eig i‖ * ‖c‖ ^ (1 / (n : ℝ)) ≤ ‖(T ^ n) q‖ ^ (1 / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    calc ‖eig i‖ * ‖c‖ ^ (1 / (n : ℝ))
        = (‖eig i‖ ^ n * ‖c‖) ^ (1 / (n : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hcpos.le, one_div,
            Real.pow_rpow_inv_natCast hepos.le hn0]
      _ ≤ ‖(T ^ n) q‖ ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (hbound n) (by positivity)
  have := le_of_tendsto_of_tendsto hg hq hle
  linarith
