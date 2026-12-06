import OMAStatements.S_mo_293371

theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  have key : ∀ y : ℝ, Real.sqrt 2 ≤ y → Real.sqrt 2 ≤ OMA.S_mo_293371.f y := by
    intro y hy
    unfold OMA.S_mo_293371.f
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2l : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
    have h2g : (1.4 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    split_ifs with h
    · exact Real.sqrt_le_sqrt h
    · replace h := not_le.mp h
      have hpos : 0 < 2 - y := by linarith
      rw [le_div_iff₀ hpos]
      nlinarith
  have hphi : Real.sqrt 2 ≤ (1 + Real.sqrt 5) / 2 := by
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h5g : (2 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2l : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  have main1 : ∀ n : ℕ, 1 ≤ n → Real.sqrt 2 ≤ OMA.S_mo_293371.x n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      unfold OMA.S_mo_293371.x
      rw [Function.iterate_one]
      exact key _ hphi
    | succ m hm ih =>
      unfold OMA.S_mo_293371.x at ih ⊢
      rw [Function.iterate_succ_apply']
      exact key _ ih
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨main1, ?_, ?_⟩
  · have := main1 11 (by norm_num)
    linarith
  · intro ht
    have h1 : ∀ᶠ n in Filter.atTop, OMA.S_mo_293371.x n < Real.sqrt 2 :=
      ht.eventually (gt_mem_nhds hs)
    have h2 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    exact absurd (main1 n hn2) (not_le.mpr hn1)
