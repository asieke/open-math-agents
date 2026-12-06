import OMAStatements.S_mo_270246

open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270246.main) := by
  intro h
  obtain ⟨N, r, hr, Φ, hpos, hd⟩ := h 0 (fun v => v 0) (contDiff_apply ℝ ℝ (0 : Fin 1))
  have key : ∀ (u G : ℝ → ℝ), ContDiff ℝ ∞ u → (∀ t, HasDerivAt G (u t) t) →
      (∀ t ∈ Set.Icc (0:ℝ) (r/2),
        OMA.S_mo_270246.inside N r t (OMA.S_mo_270246.jet u t)) →
      Φ (r/2) (OMA.S_mo_270246.jet u (r/2)) * Real.exp (-G (r/2))
        = Φ 0 (OMA.S_mo_270246.jet u 0) * Real.exp (-G 0) := by
    intro u G hu hG hin
    have hf : ∀ t ∈ Set.Icc (0:ℝ) (r/2), HasDerivAt
        (fun t => Φ t (OMA.S_mo_270246.jet u t))
        (u t * Φ t (OMA.S_mo_270246.jet u t)) t := by
      intro t ht
      have h1 := hd u hu t (hin t ht)
      have e : OMA.S_mo_270246.jet u t 0 = u t := by
        simp [OMA.S_mo_270246.jet]
      simp only [e] at h1
      exact h1
    have hh : ∀ t ∈ Set.Icc (0:ℝ) (r/2), HasDerivAt
        (fun t => Φ t (OMA.S_mo_270246.jet u t) * Real.exp (-G t)) 0 t := by
      intro t ht
      have h2 : HasDerivAt
        (fun t => Φ t (OMA.S_mo_270246.jet u t) * Real.exp (-G t))
        (u t * Φ t (OMA.S_mo_270246.jet u t) * Real.exp (-G t)
          + Φ t (OMA.S_mo_270246.jet u t) * (Real.exp (-G t) * -u t)) t :=
        (hf t ht).mul ((hG t).neg.exp)
      exact h2.congr_deriv (by ring)
    have := constant_of_has_deriv_right_zero
      (f := fun t => Φ t (OMA.S_mo_270246.jet u t) * Real.exp (-G t)) (a := 0) (b := r/2)
      (fun t ht => (hh t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) (r/2)
      ⟨by linarith, le_refl _⟩
    exact this
  -- the bump
  let bump : ContDiffBump (r/2) := ⟨r/8, r/4, by linarith, by linarith⟩
  have hb : ContDiff ℝ ∞ (fun t => bump t) := bump.contDiff
  have hb0 : ∀ᶠ t in nhds (0:ℝ), bump t = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < r/4 by linarith)] with t ht
    apply bump.zero_of_le_dist
    rw [Real.dist_eq]
    rw [Metric.mem_ball, Real.dist_eq] at ht
    show r/4 ≤ _
    have := abs_lt.mp ht
    rw [abs_of_neg (by linarith [this.1, this.2])]
    linarith [this.1, this.2]
  have hb1 : ∀ᶠ t in nhds (r/2), bump t = 1 := by
    filter_upwards [bump.eventuallyEq_one] with t ht
    simpa using ht
  -- derivative bound
  have hdb : ContDiff ℝ ∞ (deriv (fun t => bump t)) := (contDiff_infty_iff_deriv.mp hb).2
  have hM : ∀ i : ℕ, ∃ M : ℝ, ∀ t ∈ Set.Icc (0:ℝ) (r/2),
      |iteratedDeriv i (deriv (fun t => bump t)) t| ≤ M := by
    intro i
    have hc : Continuous (iteratedDeriv i (deriv (fun t => bump t))) :=
      (hdb.continuous_iteratedDeriv i (by exact_mod_cast le_top))
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := r/2)).exists_bound_of_continuousOn
      hc.continuousOn
    exact ⟨M, fun t ht => by simpa using hM t ht⟩
  choose M hM using hM
  set T : ℝ := ∑ i ∈ Finset.range N, |M i| with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  set ε : ℝ := r / (2 * (T + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hεT : ε * T < r := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  set v : ℝ → ℝ := fun t => ε * deriv (fun t => bump t) t with hv
  have hvs : ContDiff ℝ ∞ v := contDiff_const.mul hdb
  have hitv : ∀ i t, iteratedDeriv i v t = ε * iteratedDeriv i (deriv (fun t => bump t)) t := by
    intro i t
    exact iteratedDeriv_const_mul_field ε _
  have hG : ∀ t, HasDerivAt (fun t => ε * bump t) (v t) t := by
    intro t
    have := ((hb.differentiable (by simp)) t).hasDerivAt.const_mul ε
    exact this
  have hin : ∀ t ∈ Set.Icc (0:ℝ) (r/2),
      OMA.S_mo_270246.inside N r t (OMA.S_mo_270246.jet v t) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    · intro i hi
      show |iteratedDeriv i v t| < r
      rw [hitv, abs_mul, abs_of_pos hεpos]
      have h1 := hM i t ht
      have h2 : |M i| ≤ T := Finset.single_le_sum (f := fun i => |M i|)
        (fun i _ => abs_nonneg _) (Finset.mem_range.mpr hi)
      have : ε * |iteratedDeriv i (deriv (fun t => bump t)) t| ≤ ε * T :=
        mul_le_mul_of_nonneg_left (h1.trans ((le_abs_self _).trans h2)) hεpos.le
      linarith
  have hin0 : ∀ t ∈ Set.Icc (0:ℝ) (r/2),
      OMA.S_mo_270246.inside N r t (OMA.S_mo_270246.jet (fun _ => (0:ℝ)) t) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    · intro i hi
      simp [OMA.S_mo_270246.jet, iteratedDeriv_const]
      exact hr
  have k0 := key (fun _ => 0) (fun _ => 0) contDiff_const (fun t => hasDerivAt_const t 0) hin0
  have k1 := key v (fun t => ε * bump t) hvs hG hin
  -- jets of v at 0 and r/2 vanish
  have hjet : ∀ x : ℝ, (∀ᶠ t in nhds x, bump t = bump x) →
      OMA.S_mo_270246.jet v x = OMA.S_mo_270246.jet (fun _ => (0:ℝ)) x := by
    intro x hx
    funext i
    have hev : v =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
      have : (deriv (fun t => bump t)) =ᶠ[nhds x] deriv (fun _ => bump x) := by
        filter_upwards [hx.eventually_nhds] with y hy
        exact Filter.EventuallyEq.deriv_eq hy
      filter_upwards [this] with y hy
      simp [hv, hy]
    simp only [OMA.S_mo_270246.jet]
    rw [hev.iteratedDeriv_eq]
  have j0 := hjet 0 (by filter_upwards [hb0] with t ht; rw [ht, hb0.self_of_nhds])
  have j1 := hjet (r/2) (by filter_upwards [hb1] with t ht; rw [ht, hb1.self_of_nhds])
  rw [j0] at k1
  rw [j1] at k1
  rw [hb0.self_of_nhds] at k1
  rw [hb1.self_of_nhds] at k1
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at k0 k1
  have hp : 0 < Φ (r/2) (OMA.S_mo_270246.jet (fun _ => (0:ℝ)) (r/2)) :=
    hpos _ _ (hin0 (r/2) ⟨by linarith, le_refl _⟩)
  rw [← k0] at k1
  have h3 : Real.exp (-ε) < 1 := by
    have := Real.exp_lt_exp.mpr (show -ε < 0 by linarith)
    simpa using this
  nlinarith [mul_lt_mul_of_pos_left h3 hp]
