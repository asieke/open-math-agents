import OMAStatements.S_arxiv_2402_10657

open MeasureTheory Set OMA.S_arxiv_2402_10657

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_10657.main := by
  intro ρ hρ hInt hMass M σM
  have hM : 0 < M := hMass
  have hσM : 0 < σM := by
    dsimp only [σM, criticalDensity]
    positivity
  let y (r : ℝ) := 2 * enclosedMass ρ r / r
  let s (r : ℝ) := r / (2 * M)
  let u (σ : ℝ) := σ / σM
  have hs (r : ℝ) (hr : 0 < r) : 0 < s r :=
    div_pos hr (by positivity)
  have hu (σ : ℝ) (hcap : ∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) : 0 ≤ u σ :=
    div_nonneg ((hρ 0 le_rfl).trans (hcap 0 le_rfl)) hσM.le
  have bounds (σ r : ℝ) (hcap : ∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) (hr : 0 < r) :
      0 ≤ y r ∧ y r * s r ≤ 1 ∧ y r ≤ u σ * s r ^ 2 := by
    have hsub : Ioc (0 : ℝ) r ⊆ Ioi 0 := fun _ ht => ht.1
    have hnonneg : 0 ≤ enclosedMass ρ r := by
      unfold enclosedMass
      apply mul_nonneg (by positivity)
      exact intervalIntegral.integral_nonneg hr.le fun t ht =>
        mul_nonneg (sq_nonneg t) (hρ t ht.1)
    have htotal : enclosedMass ρ r ≤ M := by
      change enclosedMass ρ r ≤ totalMass ρ
      unfold enclosedMass totalMass
      rw [intervalIntegral.integral_of_le hr.le]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply setIntegral_mono_set hInt _ hsub.eventuallyLE
      exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        mul_nonneg (sq_nonneg t) (hρ t (mem_Ioi.mp ht).le)
    have hIntRadial : IntervalIntegrable (fun t => t ^ 2 * ρ t) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2 (hInt.mono_set hsub)
    have hIntCap : IntervalIntegrable (fun t : ℝ => t ^ 2 * σ) volume 0 r :=
      ((continuous_id.pow 2).mul continuous_const).intervalIntegrable 0 r
    have hvolume : (∫ t in 0..r, t ^ 2 * ρ t) ≤ r ^ 3 / 3 * σ := by
      calc
        _ ≤ ∫ t in 0..r, t ^ 2 * σ :=
          intervalIntegral.integral_mono_on hr.le hIntRadial hIntCap fun t ht =>
            mul_le_mul_of_nonneg_left (hcap t ht.1) (sq_nonneg t)
        _ = _ := by
          rw [intervalIntegral.integral_mul_const, integral_pow]
          norm_num
    have hcancel : y r * s r = enclosedMass ρ r / M := by
      dsimp only [y, s]
      field_simp [hr.ne', hM.ne']
    have hscale : u σ * s r ^ 2 * r = 2 * (4 * Real.pi * (r ^ 3 / 3 * σ)) := by
      dsimp only [u, s, σM, criticalDensity]
      field_simp [hM.ne', Real.pi_pos.ne']
      ring
    refine ⟨div_nonneg (mul_nonneg (by norm_num) hnonneg) hr.le, ?_, ?_⟩
    · rw [hcancel, div_le_iff₀ hM, one_mul]
      exact htotal
    · change 2 * enclosedMass ρ r / r ≤ _
      rw [div_le_iff₀ hr, hscale, enclosedMass]
      gcongr
  have rootBound (σ r : ℝ) (hcap : ∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) (hr : 0 < r) :
      y r ≤ u σ ^ ((1 : ℝ) / 3) := by
    obtain ⟨hy, hys, hycap⟩ := bounds σ r hcap hr
    have hcube : y r ^ 3 ≤ u σ := calc
      y r ^ 3 = y r * y r ^ 2 := by ring
      _ ≤ (u σ * s r ^ 2) * y r ^ 2 := mul_le_mul_of_nonneg_right hycap (sq_nonneg _)
      _ = u σ * (y r * s r) ^ 2 := by ring
      _ ≤ u σ * 1 ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hy (hs r hr).le) hys 2) (hu σ hcap)
      _ = _ := by ring
    calc
      y r = (y r ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (y r) 3, ← Real.rpow_mul hy]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hy 3) hcube (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro σ hcap _ r hr
    exact rootBound σ r hcap hr
  · intro σ hcap hlt r hr
    have hlt' : u σ < 1 := (div_lt_iff₀ hσM).2 (by simpa only [one_mul] using hlt)
    refine ⟨rootBound σ r hcap hr, ?_⟩
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow (hu σ hcap) hlt' (by norm_num : 0 < (1 : ℝ) / 3)
  · intro hcap r hr heq
    have hy : y r = 1 := heq
    have huCrit : u σM = 1 := div_self hσM.ne'
    obtain ⟨_, hupper, hlower⟩ := bounds σM r hcap hr
    rw [hy, one_mul] at hupper
    rw [hy, huCrit, one_mul] at hlower
    have hsLower : 1 ≤ s r := calc
      1 ≤ s r ^ 2 := hlower
      _ = s r * s r := pow_two _
      _ ≤ 1 * s r := mul_le_mul_of_nonneg_right hupper (hs r hr).le
      _ = s r := one_mul _
    have hsEq : s r = 1 := le_antisymm hupper hsLower
    have hdenom : 2 * M ≠ 0 := ne_of_gt (by positivity)
    simpa only [one_mul] using (div_eq_iff hdenom).mp hsEq
