import OMAStatements.S_mo_88739

namespace Kauf

open Metric Set Filter Topology

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

def Sq : Set E2 := {s | 0 ≤ s 0 ∧ s 0 < 1 ∧ 0 ≤ s 1 ∧ s 1 < 1}

def P (L : E3 →L[ℝ] E2) : Prop := ∀ u w, (L u) 0 * (L w) 1 = (L u) 1 * (L w) 0

structure Data (ι : Type) [Fintype ι] where
  p : ι → E3
  v : ι → E2
  b : ∀ i, ContDiffBump (p i)
  Ψ : ℕ → E3 → E2
  Φ : E3 → E2
  hb_in : ∀ i, (b i).rIn = 21/20
  hb_out : ∀ i, (b i).rOut = 11/10
  hsep : ∀ i j, i ≠ j → 11/5 < ‖p i - p j‖
  hin : ∀ i, ‖p i‖ ≤ 59/10
  hΨ0 : ∀ x, Ψ 0 x = ∑ i, (b i x) • v i
  hΨS : ∀ n x, Ψ (n+1) x = (1/8:ℝ) • ∑ i, Ψ n ((7:ℝ) • (x - p i))
  hΦ : ∀ x, Φ x = ∑' n, Ψ n x
  hcov : ∀ s ∈ Sq, ∃ i, ∃ s' ∈ Sq, s = v i + (1/8:ℝ) • s'

theorem fderiv_supp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (G : E3 → W)
    (hG : ∀ y, 7 < ‖y‖ → G y = 0) : ∀ y, 7 < ‖y‖ → fderiv ℝ G y = 0 := by
  intro y hy
  have hopen : IsOpen {z : E3 | 7 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have : G =ᶠ[𝓝 y] fun _ => (0:W) := by
    filter_upwards [hopen.mem_nhds hy] with z hz using hG z hz
  rw [this.fderiv_eq]; simp

namespace Data
variable {ι : Type} [Fintype ι] (D : Data ι)

theorem far_of_near {x : E3} {i j : ι} (h : ‖x - D.p i‖ ≤ 11/10) (hij : j ≠ i) :
    11/10 < ‖x - D.p j‖ := by
  have h1 := D.hsep i j (Ne.symm hij)
  have h2 : ‖D.p i - D.p j‖ ≤ ‖x - D.p i‖ + ‖x - D.p j‖ := by
    have : D.p i - D.p j = (x - D.p j) - (x - D.p i) := by abel
    rw [this]
    calc ‖(x - D.p j) - (x - D.p i)‖ ≤ ‖x - D.p j‖ + ‖x - D.p i‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  linarith

theorem far_of_big {x : E3} (h : 7 < ‖x‖) (j : ι) : 11/10 < ‖x - D.p j‖ := by
  have h1 := D.hin j
  have h2 : ‖x‖ - ‖D.p j‖ ≤ ‖x - D.p j‖ := norm_sub_norm_le _ _
  linarith

theorem T_single {W : Type*} [NormedAddCommGroup W] (G : E3 → W) (hG : ∀ y, 7 < ‖y‖ → G y = 0)
    {x : E3} {i : ι} (h : ‖x - D.p i‖ ≤ 1) :
    ∑ j, G ((7:ℝ) • (x - D.p j)) = G ((7:ℝ) • (x - D.p i)) := by
  refine Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)
  apply hG
  have := D.far_of_near (by linarith : ‖x - D.p i‖ ≤ 11/10) hj
  rw [norm_smul, Real.norm_ofNat]
  linarith

theorem T_zero {W : Type*} [NormedAddCommGroup W] (G : E3 → W) (hG : ∀ y, 7 < ‖y‖ → G y = 0)
    {x : E3} (h : ∀ i, 1 < ‖x - D.p i‖) :
    ∑ j, G ((7:ℝ) • (x - D.p j)) = 0 := by
  refine Finset.sum_eq_zero (fun j _ => hG _ ?_)
  rw [norm_smul, Real.norm_ofNat]; linarith [h j]

theorem T_bound {W : Type*} [NormedAddCommGroup W] (G : E3 → W) (hG : ∀ y, 7 < ‖y‖ → G y = 0)
    {C : ℝ} (hC : ∀ y, ‖G y‖ ≤ C) (x : E3) :
    ‖∑ j, G ((7:ℝ) • (x - D.p j))‖ ≤ C := by
  by_cases h : ∃ i, ‖x - D.p i‖ ≤ 1
  · obtain ⟨i, hi⟩ := h
    rw [D.T_single G hG hi]; exact hC _
  · simp only [not_exists, not_le] at h
    rw [D.T_zero G hG h, norm_zero]
    exact le_trans (norm_nonneg _) (hC 0)

theorem T_supp {W : Type*} [NormedAddCommGroup W] (G : E3 → W) (hG : ∀ y, 7 < ‖y‖ → G y = 0)
    {x : E3} (h : 7 < ‖x‖) : ∑ j, G ((7:ℝ) • (x - D.p j)) = 0 :=
  D.T_zero G hG (fun i => by linarith [D.far_of_big h i])

theorem hasFDerivAt_T {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (G : E3 → W)
    (hG : Differentiable ℝ G) (x : E3) :
    HasFDerivAt (fun x => ∑ j, G ((7:ℝ) • (x - D.p j)))
      ((7:ℝ) • ∑ j, fderiv ℝ G ((7:ℝ) • (x - D.p j))) x := by
  rw [Finset.smul_sum]
  apply HasFDerivAt.fun_sum
  intro j _
  have h1 : HasFDerivAt (fun x : E3 => (7:ℝ) • (x - D.p j))
      ((7:ℝ) • ContinuousLinearMap.id ℝ E3) x :=
    ((hasFDerivAt_id x).sub_const (D.p j)).const_smul (7:ℝ)
  have h2 : HasFDerivAt (fun y : E3 => G ((7:ℝ) • (y - D.p j))) _ x :=
    (hG ((7:ℝ) • (x - D.p j))).hasFDerivAt.comp x h1
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h2
  exact h2

theorem H_contDiff : ContDiff ℝ 1 (D.Ψ 0) := by
  have : D.Ψ 0 = fun x => ∑ i, (D.b i x) • D.v i := funext D.hΨ0
  rw [this]
  exact ContDiff.sum (fun i _ => ((D.b i).contDiff (n := 1)).smul contDiff_const)

theorem H_supp : ∀ y, 7 < ‖y‖ → D.Ψ 0 y = 0 := by
  intro y hy
  rw [D.hΨ0]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [(D.b i).zero_of_le_dist, zero_smul]
  rw [D.hb_out, dist_eq_norm]
  exact (D.far_of_big hy i).le

theorem H_bound : ∀ x, ‖D.Ψ 0 x‖ ≤ ∑ i, ‖D.v i‖ := by
  intro x
  rw [D.hΨ0]
  have h1 : ‖∑ i, (D.b i x) • D.v i‖ ≤ ∑ i, ‖(D.b i x) • D.v i‖ :=
    norm_sum_le Finset.univ (fun i => (D.b i x) • D.v i)
  have h2 : ∑ i, ‖(D.b i x) • D.v i‖ ≤ ∑ i, ‖D.v i‖ := by
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((D.b i).nonneg' x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (D.b i).le_one
  exact h1.trans h2

theorem dH_bound : ∃ C, ∀ x, ‖fderiv ℝ (D.Ψ 0) x‖ ≤ C := by
  have hc : Continuous (fderiv ℝ (D.Ψ 0)) := D.H_contDiff.continuous_fderiv one_ne_zero
  have hs : HasCompactSupport (fderiv ℝ (D.Ψ 0)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:E3) 7) (fun x hx => ?_)
    apply fderiv_supp _ D.H_supp
    simpa [mem_closedBall, dist_zero_right] using hx
  exact hc.bounded_above_of_compact_support hs

theorem Ψ_props {C₀ C₁ : ℝ} (h0 : ∀ x, ‖D.Ψ 0 x‖ ≤ C₀) (h1 : ∀ x, ‖fderiv ℝ (D.Ψ 0) x‖ ≤ C₁) :
    ∀ n, ContDiff ℝ 1 (D.Ψ n) ∧ (∀ y, 7 < ‖y‖ → D.Ψ n y = 0) ∧
      (∀ x, ‖D.Ψ n x‖ ≤ C₀ * (1/8:ℝ)^n) ∧ (∀ x, ‖fderiv ℝ (D.Ψ n) x‖ ≤ C₁ * (7/8:ℝ)^n) := by
  intro n
  induction n with
  | zero =>
    exact ⟨D.H_contDiff, D.H_supp, fun x => by simpa using h0 x, fun x => by simpa using h1 x⟩
  | succ n ih =>
    obtain ⟨ihc, ihs, ihb, ihd⟩ := ih
    have hfun : D.Ψ (n+1) = fun x => (1/8:ℝ) • ∑ i, D.Ψ n ((7:ℝ) • (x - D.p i)) :=
      funext (D.hΨS n)
    have hdiff : Differentiable ℝ (D.Ψ n) := ihc.differentiable one_ne_zero
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfun]
      have h1 : ∀ i, ContDiff ℝ 1 (fun x : E3 => D.Ψ n ((7:ℝ) • (x - D.p i))) := fun i =>
        ihc.comp ((contDiff_id.sub contDiff_const).const_smul (7:ℝ))
      have h2 : ContDiff ℝ 1 (fun x : E3 => ∑ i, D.Ψ n ((7:ℝ) • (x - D.p i))) :=
        ContDiff.sum (fun i _ => h1 i)
      exact h2.const_smul (1/8:ℝ)
    · intro y hy
      rw [D.hΨS, D.T_supp _ ihs hy, smul_zero]
    · intro x
      rw [D.hΨS, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/8), pow_succ]
      have := D.T_bound _ ihs ihb x
      linarith
    · intro x
      have hd : fderiv ℝ (fun x : E3 => (1/8:ℝ) • ∑ j, D.Ψ n ((7:ℝ) • (x - D.p j))) x =
          (1/8:ℝ) • ((7:ℝ) • ∑ j, fderiv ℝ (D.Ψ n) ((7:ℝ) • (x - D.p j))) :=
        ((D.hasFDerivAt_T _ hdiff x).const_smul (1/8:ℝ)).fderiv
      rw [hfun, hd, smul_smul, norm_smul, Real.norm_eq_abs, pow_succ]
      have := D.T_bound _ (fderiv_supp _ ihs) ihd x
      have h78 : |(1/8:ℝ) * 7| = 7/8 := by norm_num [abs_of_pos]
      rw [h78]
      linarith

theorem exists_consts :
    ∃ C₀ C₁ : ℝ, (∀ x, ‖D.Ψ 0 x‖ ≤ C₀) ∧ (∀ x, ‖fderiv ℝ (D.Ψ 0) x‖ ≤ C₁) := by
  obtain ⟨C₁, h⟩ := D.dH_bound
  exact ⟨_, C₁, D.H_bound, h⟩

theorem Φ_contDiff : ContDiff ℝ 1 D.Φ := by
  obtain ⟨C₀, C₁, h0, h1⟩ := D.exists_consts
  have hp := D.Ψ_props h0 h1
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (h0 0)
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (h1 0)
  have hΦ : D.Φ = fun x => ∑' n, D.Ψ n x := funext D.hΦ
  rw [hΦ]
  have hsum : Summable (fun n : ℕ => (C₀ + C₁) * (7/8:ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have key : ContDiff ℝ ((1:ℕ∞) : WithTop ℕ∞) (fun x => ∑' n, D.Ψ n x) := by
    refine contDiff_tsum (v := fun _ n => (C₀ + C₁) * (7/8:ℝ)^n)
      (fun n => by exact_mod_cast (hp n).1) (fun _ _ => hsum) ?_
    intro k n x hk
    have hk' : k ≤ 1 := by exact_mod_cast hk
    have h78 : (1/8:ℝ)^n ≤ (7/8:ℝ)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hpos : (0:ℝ) ≤ (7/8:ℝ)^n := by positivity
    interval_cases k
    · rw [norm_iteratedFDeriv_zero]
      calc ‖D.Ψ n x‖ ≤ C₀ * (1/8:ℝ)^n := (hp n).2.2.1 x
        _ ≤ C₀ * (7/8:ℝ)^n := by gcongr
        _ ≤ (C₀ + C₁) * (7/8:ℝ)^n := by nlinarith
    · rw [norm_iteratedFDeriv_one]
      calc ‖fderiv ℝ (D.Ψ n) x‖ ≤ C₁ * (7/8:ℝ)^n := (hp n).2.2.2 x
        _ ≤ (C₀ + C₁) * (7/8:ℝ)^n := by nlinarith
  exact_mod_cast key

theorem Ψ_summable (y : E3) : Summable (fun n => D.Ψ n y) := by
  obtain ⟨C₀, C₁, h0, h1⟩ := D.exists_consts
  have hp := D.Ψ_props h0 h1
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C₀)
    (fun n => (hp n).2.2.1 y)

theorem Φ_eq (x : E3) :
    D.Φ x = D.Ψ 0 x + (1/8:ℝ) • ∑ j, D.Φ ((7:ℝ) • (x - D.p j)) := by
  rw [D.hΦ, (D.Ψ_summable x).tsum_eq_zero_add]
  congr 1
  have h1 : (fun n => D.Ψ (n+1) x) = fun n => (1/8:ℝ) • ∑ j, D.Ψ n ((7:ℝ) • (x - D.p j)) :=
    funext (fun n => D.hΨS n x)
  rw [h1, Summable.tsum_const_smul _ (summable_sum (fun j _ => D.Ψ_summable _)),
    Summable.tsum_finsetSum (fun j _ => D.Ψ_summable _)]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => (D.hΦ _).symm)

theorem Φ_supp : ∀ y, 7 < ‖y‖ → D.Φ y = 0 := by
  intro y hy
  obtain ⟨C₀, C₁, h0, h1⟩ := D.exists_consts
  have hp := D.Ψ_props h0 h1
  rw [D.hΦ]
  have : (fun n => D.Ψ n y) = fun _ => 0 := funext (fun n => (hp n).2.1 y hy)
  rw [this, tsum_zero]

theorem dΦ_eq (x : E3) : fderiv ℝ D.Φ x =
    fderiv ℝ (D.Ψ 0) x + (7/8:ℝ) • ∑ j, fderiv ℝ D.Φ ((7:ℝ) • (x - D.p j)) := by
  have hd : Differentiable ℝ D.Φ := D.Φ_contDiff.differentiable one_ne_zero
  have h := ((D.H_contDiff.differentiable one_ne_zero x).hasFDerivAt).add
    ((D.hasFDerivAt_T D.Φ hd x).const_smul (1/8:ℝ))
  have h' := h.congr_of_eventuallyEq (Filter.Eventually.of_forall D.Φ_eq)
  rw [h'.fderiv, smul_smul]
  norm_num

theorem db_far {x : E3} {j : ι} (h : 11/10 < ‖x - D.p j‖) : fderiv ℝ (D.b j) x = 0 := by
  apply fderiv_of_notMem_tsupport
  rw [(D.b j).tsupport_eq, mem_closedBall, D.hb_out, dist_eq_norm]
  exact not_le.mpr h

theorem db_near {x : E3} {j : ι} (h : ‖x - D.p j‖ ≤ 1) : fderiv ℝ (D.b j) x = 0 := by
  have hx : x ∈ ball (D.p j) (D.b j).rIn := by
    rw [mem_ball, D.hb_in, dist_eq_norm]; linarith
  rw [((D.b j).eventuallyEq_one_of_mem_ball hx).fderiv_eq]
  simp

theorem dH_eq (x : E3) :
    fderiv ℝ (D.Ψ 0) x = ∑ j, (fderiv ℝ (D.b j) x).smulRight (D.v j) := by
  have hfun : D.Ψ 0 = fun x => ∑ i, (D.b i x) • D.v i := funext D.hΨ0
  rw [hfun]
  apply HasFDerivAt.fderiv
  apply HasFDerivAt.fun_sum
  intro j _
  exact (((D.b j).contDiff (n := 1)).differentiable (by norm_num) x).hasFDerivAt.smul_const
    (D.v j)

end Data

theorem P_zero : P 0 := fun u w => by simp

theorem P_smul {L : E3 →L[ℝ] E2} (c : ℝ) (h : P L) : P (c • L) := fun u w => by
  have := h u w
  simp only [_root_.smul_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination c * c * this

theorem P_smulRight (l : E3 →L[ℝ] ℝ) (v : E2) : P (l.smulRight v) := fun u w => by
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem P_not_surj {L : E3 →L[ℝ] E2} (h : P L) : ¬ Function.Surjective L := by
  intro hs
  obtain ⟨u, hu⟩ := hs (EuclideanSpace.single 0 1)
  obtain ⟨w, hw⟩ := hs (EuclideanSpace.single 1 1)
  have := h u w
  rw [hu, hw] at this
  simp at this

namespace Data
variable {ι : Type} [Fintype ι] (D : Data ι)

theorem dH_P (x : E3) : P (fderiv ℝ (D.Ψ 0) x) := by
  rw [D.dH_eq]
  by_cases h : ∃ i, ‖x - D.p i‖ ≤ 11/10
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i
      (fun j _ hj => by rw [D.db_far (D.far_of_near hi hj)]; ext; simp)
      (fun h => absurd (Finset.mem_univ i) h)]
    exact P_smulRight _ _
  · simp only [not_exists, not_le] at h
    rw [Finset.sum_eq_zero (fun j _ => by rw [D.db_far (h j)]; ext; simp)]
    exact P_zero

theorem dH_zero {x : E3} {i : ι} (hi : ‖x - D.p i‖ ≤ 1) : fderiv ℝ (D.Ψ 0) x = 0 := by
  rw [D.dH_eq]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  by_cases hj : j = i
  · subst hj; rw [D.db_near hi]; ext; simp
  · rw [D.db_far (D.far_of_near (by linarith) hj)]; ext; simp

theorem dΦ_bound : ∃ M, ∀ x, ‖fderiv ℝ D.Φ x‖ ≤ M := by
  have hc : Continuous (fderiv ℝ D.Φ) := D.Φ_contDiff.continuous_fderiv one_ne_zero
  have hs : HasCompactSupport (fderiv ℝ D.Φ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:E3) 7) (fun x hx => ?_)
    apply fderiv_supp _ D.Φ_supp
    simpa [mem_closedBall, dist_zero_right] using hx
  exact hc.bounded_above_of_compact_support hs

theorem dΦ_P (x : E3) : P (fderiv ℝ D.Φ x) := by
  obtain ⟨M, hM⟩ := D.dΦ_bound
  have key : ∀ n : ℕ, ∀ x, P (fderiv ℝ D.Φ x) ∨ ‖fderiv ℝ D.Φ x‖ ≤ M * (7/8:ℝ)^n := by
    intro n
    induction n with
    | zero => intro x; right; simpa using hM x
    | succ n ih =>
      intro x
      by_cases h : ∃ i, ‖x - D.p i‖ ≤ 1
      · obtain ⟨i, hi⟩ := h
        have e : fderiv ℝ D.Φ x = (7/8:ℝ) • fderiv ℝ D.Φ ((7:ℝ) • (x - D.p i)) := by
          rw [D.dΦ_eq x, D.dH_zero hi, zero_add, D.T_single _ (fderiv_supp _ D.Φ_supp) hi]
        rcases ih ((7:ℝ) • (x - D.p i)) with hP | hb
        · left; rw [e]; exact P_smul _ hP
        · right
          rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 7/8), pow_succ]
          linarith
      · simp only [not_exists, not_le] at h
        left
        have hz : ∑ j, fderiv ℝ D.Φ ((7:ℝ) • (x - D.p j)) = (0 : E3 →L[ℝ] E2) :=
          D.T_zero _ (fderiv_supp _ D.Φ_supp) h
        have e : fderiv ℝ D.Φ x = fderiv ℝ (D.Ψ 0) x := by
          rw [D.dΦ_eq x, hz]
          exact (congrArg (fun L => fderiv ℝ (D.Ψ 0) x + L) (smul_zero (7/8:ℝ))).trans
            (add_zero _)
        rw [e]
        exact D.dH_P x
  by_contra hP
  have hb : ∀ n : ℕ, ‖fderiv ℝ D.Φ x‖ ≤ M * (7/8:ℝ)^n := fun n => (key n x).resolve_left hP
  have hzero : ‖fderiv ℝ D.Φ x‖ ≤ 0 := by
    have hlim : Tendsto (fun n : ℕ => M * (7/8:ℝ)^n) atTop (𝓝 (M * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul M
    rw [mul_zero] at hlim
    exact ge_of_tendsto' hlim hb
  have h0 : fderiv ℝ D.Φ x = 0 := norm_le_zero_iff.mp hzero
  exact hP (h0 ▸ P_zero)

theorem Φ_self {y : E3} (hy : ‖y‖ ≤ 7) (i : ι) :
    D.Φ (D.p i + (1/7:ℝ) • y) = D.v i + (1/8:ℝ) • D.Φ y := by
  have hx : ‖(D.p i + (1/7:ℝ) • y) - D.p i‖ ≤ 1 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 1/7)]
    linarith
  rw [D.Φ_eq, D.T_single _ D.Φ_supp hx, D.hΨ0]
  have h7 : (7:ℝ) • ((D.p i + (1/7:ℝ) • y) - D.p i) = y := by
    rw [add_sub_cancel_left, smul_smul]; norm_num
  rw [h7]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [(D.b i).one_of_mem_closedBall, one_smul]
    rw [mem_closedBall, D.hb_in, dist_eq_norm]; linarith
  · intro j _ hj
    rw [(D.b j).zero_of_le_dist, zero_smul]
    rw [D.hb_out, dist_eq_norm]
    exact (D.far_of_near (by linarith) hj).le
  · intro h; exact absurd (Finset.mem_univ i) h

end Data

theorem Sq_norm {s : E2} (hs : s ∈ Sq) : ‖s‖ ≤ 2 := by
  obtain ⟨h0, h0', h1, h1'⟩ := hs
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  nlinarith

namespace Data
variable {ι : Type} [Fintype ι] (D : Data ι)

theorem approx : ∀ n : ℕ, ∀ s ∈ Sq, ∃ x : E3, ‖x‖ ≤ 7 ∧
    ‖D.Φ x - s‖ ≤ (‖D.Φ 0‖ + 2) * (1/8:ℝ)^n := by
  intro n
  induction n with
  | zero =>
    intro s hs
    refine ⟨0, by simp, ?_⟩
    have h1 := norm_sub_le (D.Φ 0) s
    have h2 := Sq_norm hs
    simp only [pow_zero, mul_one]; linarith
  | succ n ih =>
    intro s hs
    obtain ⟨i, s', hs', rfl⟩ := D.hcov s hs
    obtain ⟨x, hx, hxs⟩ := ih s' hs'
    refine ⟨D.p i + (1/7:ℝ) • x, ?_, ?_⟩
    · have h1 := norm_add_le (D.p i) ((1/7:ℝ) • x)
      have h2 : ‖(1/7:ℝ) • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/7)]; linarith
      linarith [D.hin i]
    · rw [D.Φ_self hx]
      have e : D.v i + (1/8:ℝ) • D.Φ x - (D.v i + (1/8:ℝ) • s') = (1/8:ℝ) • (D.Φ x - s') := by
        rw [smul_sub]; abel
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/8), pow_succ]
      linarith

theorem Sq_subset : Sq ⊆ Set.range D.Φ := by
  intro s hs
  have hcpt : IsCompact (D.Φ '' closedBall (0:E3) 7) :=
    (isCompact_closedBall _ _).image D.Φ_contDiff.continuous
  have hcl : s ∈ closure (D.Φ '' closedBall (0:E3) 7) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => (‖D.Φ 0‖ + 2) * (1/8:ℝ)^n) atTop
        (𝓝 ((‖D.Φ 0‖ + 2) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at hlim
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
    obtain ⟨x, hx, hxs⟩ := D.approx n s hs
    refine ⟨D.Φ x, ⟨x, by simpa [mem_closedBall, dist_zero_right] using hx, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt hxs hn
  rw [hcpt.isClosed.closure_eq] at hcl
  obtain ⟨x, _, hx⟩ := hcl
  exact ⟨x, hx⟩

end Data

theorem counter {ι : Type} [Fintype ι] (D : Data ι) : ¬ (∀ (U : Set E3) (V : Set E2) (f : E3 → E2), IsOpen U → IsOpen V →
    U.Nonempty → ContDiffOn ℝ 1 f U → f '' U = V →
    ∃ x ∈ U, Function.Surjective (fderiv ℝ f x)) := by
  intro h
  have c : ∀ i : Fin 2, Continuous (fun s : E2 => s i) := fun i => by fun_prop
  have hV : IsOpen {s : E2 | s 0 ∈ Ioo (0:ℝ) 1 ∧ s 1 ∈ Ioo (0:ℝ) 1} :=
    (isOpen_Ioo.preimage (c 0)).inter (isOpen_Ioo.preimage (c 1))
  have hVS : {s : E2 | s 0 ∈ Ioo (0:ℝ) 1 ∧ s 1 ∈ Ioo (0:ℝ) 1} ⊆ Sq :=
    fun s hs => ⟨hs.1.1.le, hs.1.2, hs.2.1.le, hs.2.2⟩
  have hVr := hVS.trans D.Sq_subset
  have hVne : ({s : E2 | s 0 ∈ Ioo (0:ℝ) 1 ∧ s 1 ∈ Ioo (0:ℝ) 1}).Nonempty :=
    ⟨!₂[1/2, 1/2], by constructor <;> constructor <;> norm_num⟩
  obtain ⟨x, hxU, hsurj⟩ := h (D.Φ ⁻¹' _) _ D.Φ (hV.preimage D.Φ_contDiff.continuous) hV
    (by obtain ⟨s, hs⟩ := hVne; obtain ⟨x, rfl⟩ := hVr hs; exact ⟨x, hs⟩)
    D.Φ_contDiff.contDiffOn (image_preimage_eq_of_subset hVr)
  exact P_not_surj (D.dΦ_P x) hsurj

def dg (e : Fin 8 × Fin 8) (c : Fin 3) : ℕ :=
  if c = 0 then e.1.val % 4 else if c = 1 then e.2.val % 4 else e.1.val / 4 + 2 * (e.2.val / 4)

theorem dg0 (e : Fin 8 × Fin 8) : dg e 0 = e.1.val % 4 := rfl

theorem dg1 (e : Fin 8 × Fin 8) : dg e 1 = e.2.val % 4 := rfl

theorem dg2 (e : Fin 8 × Fin 8) : dg e 2 = e.1.val / 4 + 2 * (e.2.val / 4) := rfl

theorem dg_le (e : Fin 8 × Fin 8) (c : Fin 3) : dg e c ≤ 3 := by
  have h1 := e.1.isLt
  have h2 := e.2.isLt
  unfold dg
  split_ifs <;> omega

theorem dg_inj {i j : Fin 8 × Fin 8} (h : ∀ c, dg i c = dg j c) : i = j := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [dg0, dg0] at h0
  rw [dg1, dg1] at h1
  rw [dg2, dg2] at h2
  have a1 := i.1.isLt
  have a2 := i.2.isLt
  have b1 := j.1.isLt
  have b2 := j.2.isLt
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem g_sep {a a' : ℕ} (h : a ≠ a') :
    9/4 ≤ |((9/4:ℝ) * (a:ℝ) - 27/8) - ((9/4:ℝ) * (a':ℝ) - 27/8)| := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have h' : (a:ℝ) + 1 ≤ (a':ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith
  · have h' : (a':ℝ) + 1 ≤ (a:ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith

theorem sep_aux (p : Fin 8 × Fin 8 → E3)
    (hp : ∀ e c, p e c = (9/4:ℝ) * (dg e c : ℝ) - 27/8) :
    (∀ i j, i ≠ j → 11/5 < ‖p i - p j‖) ∧ (∀ i, ‖p i‖ ≤ 59/10) := by
  constructor
  · intro i j hij
    have hex : ∃ c, dg i c ≠ dg j c := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hij (dg_inj hc)
    obtain ⟨c, hc⟩ := hex
    have h1 : ‖(p i - p j) c‖ ≤ ‖p i - p j‖ := PiLp.norm_apply_le (p i - p j) c
    have h2 : (p i - p j) c =
        ((9/4:ℝ) * (dg i c : ℝ) - 27/8) - ((9/4:ℝ) * (dg j c : ℝ) - 27/8) := by
      rw [PiLp.sub_apply, hp, hp]
    rw [h2, Real.norm_eq_abs] at h1
    have h3 := g_sep hc
    linarith
  · intro i
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [Fin.sum_univ_three]
    have hb : ∀ c, ‖p i c‖ ^ 2 ≤ (27/8:ℝ)^2 := by
      intro c
      rw [Real.norm_eq_abs, sq_abs, hp]
      have h1 : (dg i c : ℝ) ≤ 3 := by exact_mod_cast dg_le i c
      have h2 : (0:ℝ) ≤ (dg i c : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg h2 (sub_nonneg.mpr h1)]
    have h := add_le_add (add_le_add (hb 0) (hb 1)) (hb 2)
    refine h.trans (by norm_num)

theorem digit8 (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    ∃ k : Fin 8, 0 ≤ 8 * t - (k.val : ℝ) ∧ 8 * t - (k.val : ℝ) < 1 := by
  have h8 : (0:ℝ) ≤ 8 * t := by linarith
  have hlt : ⌊8 * t⌋₊ < 8 := by
    rw [Nat.floor_lt h8]; push_cast; linarith
  refine ⟨⟨⌊8 * t⌋₊, hlt⟩, ?_, ?_⟩
  · have := Nat.floor_le h8
    simp only
    linarith
  · have := Nat.lt_floor_add_one (8 * t)
    simp only
    linarith

theorem cov_aux (v : Fin 8 × Fin 8 → E2)
    (hv : ∀ e, v e 0 = (e.1.val:ℝ)/8 ∧ v e 1 = (e.2.val:ℝ)/8) :
    ∀ s ∈ Sq, ∃ i, ∃ s' ∈ Sq, s = v i + (1/8:ℝ) • s' := by
  intro s hs
  obtain ⟨a0, a1, b0, b1⟩ := hs
  obtain ⟨k0, hk0, hk0'⟩ := digit8 (s 0) a0 a1
  obtain ⟨k1, hk1, hk1'⟩ := digit8 (s 1) b0 b1
  have hv0 : v (k0, k1) 0 = (k0.val:ℝ)/8 := (hv (k0, k1)).1
  have hv1 : v (k0, k1) 1 = (k1.val:ℝ)/8 := (hv (k0, k1)).2
  refine ⟨(k0, k1), !₂[8 * s 0 - (k0.val:ℝ), 8 * s 1 - (k1.val:ℝ)], ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hk0
  · exact hk0'
  · exact hk1
  · exact hk1'
  · ext c
    fin_cases c
    · simp [hv0]; ring
    · simp [hv1]; ring

theorem exists_data_gen {ι : Type} [Fintype ι] (p : ι → E3) (v : ι → E2)
    (hsep : ∀ i j, i ≠ j → 11/5 < ‖p i - p j‖) (hin : ∀ i, ‖p i‖ ≤ 59/10)
    (hcov : ∀ s ∈ Sq, ∃ i, ∃ s' ∈ Sq, s = v i + (1/8:ℝ) • s') : Nonempty (Data ι) := by
  let b : ∀ i, ContDiffBump (p i) := fun i => ⟨21/20, 11/10, by norm_num, by norm_num⟩
  let Ψ : ℕ → E3 → E2 := fun n => Nat.rec (motive := fun _ => E3 → E2)
    (fun x => ∑ i, (b i x) • v i) (fun _ F x => (1/8:ℝ) • ∑ i, F ((7:ℝ) • (x - p i))) n
  exact ⟨{ p := p, v := v, b := b, Ψ := Ψ, Φ := fun x => ∑' n, Ψ n x,
           hb_in := fun _ => rfl, hb_out := fun _ => rfl,
           hsep := hsep, hin := hin, hΨ0 := fun _ => rfl, hΨS := fun _ _ => rfl,
           hΦ := fun _ => rfl, hcov := hcov }⟩

theorem exists_data : Nonempty (Data (Fin 8 × Fin 8)) := by
  have hp := sep_aux (fun e => WithLp.toLp 2 (fun c => (9/4:ℝ) * (dg e c : ℝ) - 27/8))
    (fun e c => rfl)
  exact exists_data_gen _ (fun e => !₂[(e.1.val:ℝ)/8, (e.2.val:ℝ)/8]) hp.1 hp.2
    (cov_aux _ (fun e => ⟨rfl, rfl⟩))

end Kauf

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_88739.main) := by
  obtain ⟨D⟩ := Kauf.exists_data
  exact Kauf.counter D
