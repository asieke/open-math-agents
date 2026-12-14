import OMAStatements.S_mo_357696
import Mathlib

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace OMA.Pf357696

open OMA.S_mo_357696

lemma mm_zero (g : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hg : DiffContOnCl ℂ g (Metric.ball 0 ρ))
    (a : ℝ) (h0 : ‖g 0‖ < a) (hs : ∀ w ∈ Metric.sphere (0:ℂ) ρ, a ≤ ‖g w‖) :
    ∃ w ∈ Metric.ball (0:ℂ) ρ, g w = 0 := by
  by_contra hne
  push Not at hne
  have ha : 0 < a := lt_of_le_of_lt (norm_nonneg _) h0
  have hcl : ∀ x ∈ closure (Metric.ball (0:ℂ) ρ), g x ≠ 0 := by
    intro x hx
    rw [closure_ball _ hρ.ne'] at hx
    rcases (Metric.mem_closedBall.1 hx).lt_or_eq with h | h
    · exact hne x (Metric.mem_ball.2 h)
    · intro hgx
      have := hs x (Metric.mem_sphere.2 h)
      rw [hgx, norm_zero] at this
      linarith
  have hinv : DiffContOnCl ℂ (fun w => (g w)⁻¹) (Metric.ball 0 ρ) := hg.inv hcl
  have hb := Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball) hinv
    (C := a⁻¹) (by
      intro z hz
      rw [frontier_ball _ hρ.ne'] at hz
      have := hs z hz
      rw [norm_inv]
      exact inv_anti₀ ha this) (z := 0) (subset_closure (Metric.mem_ball_self hρ))
  have hg0 : g 0 ≠ 0 := hne 0 (Metric.mem_ball_self hρ)
  rw [norm_inv] at hb
  have hpos : 0 < ‖g 0‖ := norm_pos_iff.2 hg0
  have := (inv_le_inv₀ hpos ha).1 hb
  linarith

lemma cauchy_fderiv (f : Plane → ℂ) (z : Plane) (σ M : ℝ) (hσ : 0 < σ) (hM : 0 ≤ M)
    (hd : ∀ p, ‖p - z‖ ≤ σ → DifferentiableAt ℂ f p)
    (hb : ∀ p, ‖p - z‖ = σ → ‖f p‖ ≤ M) : ‖fderiv ℂ f z‖ ≤ M / σ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM hσ.le)
  intro h
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
  set r := σ / ‖h‖ with hr
  have hr0 : 0 < r := div_pos hσ hn
  set φ : ℂ → ℂ := fun l => f (z + l • h) with hφ
  have hnorm : ∀ l : ℂ, ‖(z + l • h) - z‖ = ‖l‖ * ‖h‖ := by
    intro l; simp [norm_smul]
  have hdiff : DifferentiableOn ℂ φ (closure (Metric.ball 0 r)) := by
    rw [closure_ball _ hr0.ne']
    intro l hl
    have hl' : ‖l‖ ≤ r := by simpa using hl
    have : ‖(z + l • h) - z‖ ≤ σ := by
      rw [hnorm]
      calc ‖l‖ * ‖h‖ ≤ r * ‖h‖ := mul_le_mul_of_nonneg_right hl' hn.le
        _ = σ := by rw [hr]; field_simp
    have h1 := hd _ this
    have h2 : DifferentiableAt ℂ (fun l : ℂ => z + l • h) l :=
      (differentiableAt_const z).add (differentiableAt_id.smul_const h)
    exact (h1.comp l h2).differentiableWithinAt
  have hcau := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hdiff.diffContOnCl
    (C := M) (by
      intro l hl
      have hl' : ‖l‖ = r := by simpa using hl
      apply hb
      rw [hnorm, hl', hr]; field_simp)
  have hder : HasDerivAt φ (fderiv ℂ f z h) 0 := by
    have h2 : HasDerivAt (fun l : ℂ => z + l • h) h 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).smul_const h).const_add z
    have h1 : HasFDerivAt f (fderiv ℂ f z) (z + (0:ℂ) • h) := by
      simpa using (hd z (by simp; exact hσ.le)).hasFDerivAt
    exact h1.comp_hasDerivAt (0:ℂ) h2
  rw [hder.deriv] at hcau
  calc ‖(fderiv ℂ f z) h‖ ≤ M / r := hcau
    _ = M / σ * ‖h‖ := by rw [hr]; field_simp

lemma vol_le_muH (A : Set ℂ) : volume A ≤ μH[2] A := by
  set e := Complex.measurableEquivPi
  have hL : LipschitzWith 1 e := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul]
    rw [dist_pi_le_iff dist_nonneg]
    intro i
    fin_cases i
    · simp only [e, Complex.measurableEquivPi_apply, Real.dist_eq, Complex.dist_eq]
      simpa using Complex.abs_re_le_norm (x - y)
    · simp only [e, Complex.measurableEquivPi_apply, Real.dist_eq, Complex.dist_eq]
      simpa using Complex.abs_im_le_norm (x - y)
  have h1 := hL.hausdorffMeasure_image_le (d := 2) (by norm_num) A
  have h2 : (μH[2] : Measure (Fin 2 → ℝ)) = volume := by
    have := hausdorffMeasure_pi_real (ι := Fin 2)
    simpa using this
  have h3 : volume (e '' A) = volume A := by
    rw [e.image_eq_preimage_symm]
    have := (Complex.volume_preserving_equiv_pi.symm e)
    rw [← this.map_eq, e.symm.map_apply]
  rw [h2, h3] at h1
  simpa using h1

lemma exists_functional (v : Plane) (hv : v ≠ 0) :
    ∃ u : Plane, ∃ ℓ : Plane →L[ℂ] ℂ, ℓ u = 1 ∧ ℓ v = 0 := by
  set ℓ0 : Plane →L[ℂ] ℂ := v 1 • EuclideanSpace.proj 0 - v 0 • EuclideanSpace.proj 1 with hℓ0
  have hℓ0v : ℓ0 v = 0 := by simp [hℓ0]; ring
  have : ∃ u : Plane, ℓ0 u ≠ 0 := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1; apply hv; ext i; fin_cases i <;> simp [h0, h1]
      exact ⟨EuclideanSpace.single 0 1, by simp [hℓ0, h1]⟩
    · exact ⟨EuclideanSpace.single 1 1, by simp [hℓ0, h0]⟩
  obtain ⟨u, hu⟩ := this
  refine ⟨u, (ℓ0 u)⁻¹ • ℓ0, ?_, ?_⟩
  · simp [hu]
  · simp [hℓ0v]

lemma close_lemma (F : ℝ → Plane → ℂ) (R ρ1 : ℝ) (hρR : ρ1 < R)
    (hc : ContinuousOn (fun q : ℝ × Plane => F q.1 q.2) (Ico 0 1 ×ˢ Metric.ball 0 R))
    (η : ℝ) (hη : 0 < η) :
    ∃ τ > 0, ∀ t, 0 < t → t < τ → ∀ z : Plane, ‖z‖ ≤ ρ1 → ‖F t z - F 0 z‖ < η := by
  have hsub : Icc (0:ℝ) (1/2) ×ˢ Metric.closedBall (0:Plane) ρ1 ⊆ Ico 0 1 ×ˢ Metric.ball 0 R := by
    intro q hq
    simp only [mem_prod, mem_Icc, mem_Ico, Metric.mem_closedBall, Metric.mem_ball] at hq ⊢
    refine ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, by linarith [hq.2]⟩
  have hK : IsCompact (Icc (0:ℝ) (1/2) ×ˢ Metric.closedBall (0:Plane) ρ1) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hu := hK.uniformContinuousOn_of_continuous (hc.mono hsub)
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hδ'⟩ := hu η hη
  refine ⟨min δ (1/2), lt_min hδ (by norm_num), ?_⟩
  intro t ht htτ z hz
  have h1 : (t, z) ∈ Icc (0:ℝ) (1/2) ×ˢ Metric.closedBall (0:Plane) ρ1 := by
    simp only [mem_prod, mem_Icc, Metric.mem_closedBall, dist_zero_right]
    exact ⟨⟨ht.le, (lt_of_lt_of_le htτ (min_le_right _ _)).le⟩, hz⟩
  have h2 : ((0:ℝ), z) ∈ Icc (0:ℝ) (1/2) ×ˢ Metric.closedBall (0:Plane) ρ1 := by
    simp only [mem_prod, mem_Icc, Metric.mem_closedBall, dist_zero_right]
    exact ⟨⟨le_refl _, by norm_num⟩, hz⟩
  have h3 : dist (t, z) ((0:ℝ), z) < δ := by
    rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero]
    rw [abs_of_pos ht, max_eq_left ht.le]
    exact lt_of_lt_of_le htτ (min_le_left _ _)
  have := hδ' _ h1 _ h2 h3
  simpa [dist_eq_norm] using this

lemma expansion (f : Plane → ℂ) (R : ℝ) (hR : 0 < R)
    (han : AnalyticOnNhd ℂ f (Metric.ball 0 R)) (h0 : f 0 = 0) (hd0 : fderiv ℂ f 0 = 0)
    (hiso : ∀ z ∈ Metric.ball (0:Plane) R, f z = 0 → fderiv ℂ f z = 0 → z = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ P : Plane → ℂ, Continuous P ∧ (∀ (c : ℂ) y, P (c • y) = c ^ m * P y) ∧
      (∃ v, P v ≠ 0) ∧ ∃ ρ0 > 0, ∃ C > 0, ∃ C2 > 0, ∀ y : Plane, ‖y‖ < ρ0 →
        ‖f y - P y‖ ≤ C * ‖y‖ ^ (m+1) ∧ ‖f y‖ ≤ C2 * ‖y‖ ^ 2 := by
  obtain ⟨p, hp⟩ := han 0 (Metric.mem_ball_self hR)
  have hex : ∃ n, ∃ z : Plane, p n (fun _ => z) ≠ 0 := by
    by_contra hne
    push Not at hne
    have hev : ∀ᶠ y in 𝓝 (0:Plane), f y = 0 := by
      filter_upwards [hp.eventually_hasSum] with y hy
      have : HasSum (fun n => p n (fun _ => y)) 0 := by
        simp only [hne]; exact hasSum_zero
      simpa using hy.unique this
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hev
    set r := min ε R / 2 with hr
    have hr0 : 0 < r := by positivity
    set z : Plane := EuclideanSpace.single 0 (r : ℂ) with hz
    have hzn : ‖z‖ = r := by simp [hz, abs_of_pos hr0]
    have hrε : r < ε := by
      have := min_le_left ε R; rw [hr]; linarith
    have hrR : r < R := by
      have := min_le_right ε R; rw [hr]; linarith
    have hzb : z ∈ Metric.ball (0:Plane) R := by simpa [hzn] using hrR
    have hfz : f =ᶠ[𝓝 z] fun _ => 0 := by
      have : Metric.ball (0:Plane) ε ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds (by simpa [hzn] using hrε)
      filter_upwards [this] with y hy
      exact hεb (by simpa using hy)
    have hz0 := hiso z hzb (hfz.eq_of_nhds) (by rw [hfz.fderiv_eq]; simp)
    have : r = 0 := by rw [← hzn, hz0]; simp
    linarith
  classical
  set m := Nat.find hex with hm
  have hmin : ∀ k < m, ∀ z : Plane, p k (fun _ => z) = 0 := by
    intro k hk z
    have := Nat.find_min hex hk
    push Not at this
    exact this z
  obtain ⟨v, hv⟩ : ∃ z : Plane, p m (fun _ => z) ≠ 0 := Nat.find_spec hex
  have hp0 : ∀ z : Plane, p 0 (fun _ => z) = 0 := by
    intro z; rw [hp.coeff_zero]; simpa using h0
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso; apply hv; rw [h]; exact hp0 v
    · exact h
  refine ⟨m, hm1, fun y => p m (fun _ => y), ?_, ?_, ⟨v, hv⟩, ?_⟩
  · exact (p m).coe_continuous.comp (continuous_pi fun _ => continuous_id)
  · intro c y
    have := (p m).map_smul_univ (fun _ => c) (fun _ => y)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    simpa using this
  · have hb1 := hp.isBigO_sub_partialSum_pow (m+1)
    have hb2 := hp.isBigO_sub_partialSum_pow 2
    have hps1 : ∀ y : Plane, p.partialSum (m+1) y = p m (fun _ => y) := by
      intro y
      rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_eq_zero]
      · simp
      · intro k hk; exact hmin k (Finset.mem_range.1 hk) y
    have hp1 : ∀ y : Plane, p 1 (fun _ => y) = 0 := by
      intro y
      have := hp.fderiv_eq
      rw [hd0] at this
      have h2 := congrArg (fun L => L y) this
      simp at h2
      have e : (fun _ : Fin 1 => y) = ![y] := by ext i; fin_cases i; rfl
      rw [e, ← h2]
    have hps2 : ∀ y : Plane, p.partialSum 2 y = 0 := by
      intro y
      simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, hp0, hp1]
    simp only [hps1, hps2, zero_add, sub_zero] at hb1 hb2
    obtain ⟨C, hC, hC'⟩ := hb1.exists_pos
    obtain ⟨C2, hC2, hC2'⟩ := hb2.exists_pos
    have e1 := hC'.bound
    have e2 := hC2'.bound
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
    refine ⟨ε, hε, C, hC, C2, hC2, ?_⟩
    intro y hy
    have := hεb (y := y) (by simpa using hy)
    simpa using this

lemma zero_exists (f f0 : Plane → ℂ) (R : ℝ)
    (hdiff : ∀ p ∈ Metric.ball (0:Plane) R, DifferentiableAt ℂ f p)
    (m : ℕ) (hm1 : 1 ≤ m) (P : Plane → ℂ) (hhom : ∀ (c : ℂ) y, P (c • y) = c ^ m * P y)
    (ρ0 C : ℝ) (hC : 0 < C)
    (hexp : ∀ y : Plane, ‖y‖ < ρ0 → ‖f0 y - P y‖ ≤ C * ‖y‖ ^ (m+1))
    (u v : Plane) (ℓ : Plane →L[ℂ] ℂ) (hℓu : ℓ u = 1) (hℓv : ℓ v = 0)
    (a δ0 K A σ0 : ℝ) (ha : 0 < a) (hδ : ∀ ε : ℂ, ‖ε‖ < δ0 → a ≤ ‖P (v + ε • u)‖)
    (hK1 : 1 ≤ K) (hKδ : 1 / K < δ0) (hKab : ‖P u‖ < a * K ^ m) (hA : A = ‖u‖ + K * ‖v‖)
    (hσρ : (A+1) * σ0 < ρ0) (hσR : (A+1) * σ0 < R)
    (hσg : 2 * C * A ^ (m+1) * σ0 ≤ (a * K ^ m - ‖P u‖) / 2)
    (σ η : ℝ) (hσ : 0 < σ) (hσσ0 : σ ≤ σ0)
    (hη : η ≤ (a * K ^ m - ‖P u‖) * (σ / 2) ^ m / 8)
    (hcl : ∀ z : Plane, ‖z‖ ≤ (A+1) * σ0 → ‖f z - f0 z‖ < η) :
    ∀ s : ℂ, σ / 2 < ‖s‖ → ‖s‖ < σ →
      ∃ z : Plane, z ∈ Metric.ball (0:Plane) R ∧ f z = 0 ∧ ℓ z = s ∧ ‖z‖ ≤ A * ‖s‖ := by
  intro s hs1 hs2
  set X := ‖s‖ with hXdef
  have hX : 0 < X := by linarith
  have hs0 : s ≠ 0 := norm_pos_iff.1 hX
  have hA0 : 0 ≤ A := by rw [hA]; have : 0 ≤ K := by linarith
                         positivity
  have hK0 : 0 < K := by linarith
  set ρ := K * X with hρdef
  have hρ : 0 < ρ := mul_pos hK0 hX
  set g : ℂ → ℂ := fun w => f (s • u + w • v) with hg
  have hnb : ∀ w : ℂ, ‖w‖ ≤ ρ → ‖s • u + w • v‖ ≤ A * X := by
    intro w hw
    calc ‖s • u + w • v‖ ≤ ‖s • u‖ + ‖w • v‖ := norm_add_le _ _
      _ = X * ‖u‖ + ‖w‖ * ‖v‖ := by rw [norm_smul, norm_smul]
      _ ≤ X * ‖u‖ + (K * X) * ‖v‖ := by gcongr
      _ = A * X := by rw [hA]; ring
  have hAX : A * X ≤ A * σ0 := mul_le_mul_of_nonneg_left (by linarith) hA0
  have hAσ0 : A * σ0 < (A+1) * σ0 := by
    have : 0 < σ0 := by linarith
    nlinarith
  have hdiffg : DifferentiableOn ℂ g (closure (Metric.ball 0 ρ)) := by
    rw [closure_ball _ hρ.ne']
    intro w hw
    have hw' : ‖w‖ ≤ ρ := by simpa using hw
    have hp : s • u + w • v ∈ Metric.ball (0:Plane) R := by
      rw [mem_ball_zero_iff]; linarith [hnb w hw']
    have h2 : DifferentiableAt ℂ (fun w : ℂ => s • u + w • v) w :=
      (differentiableAt_const _).add (differentiableAt_id.smul_const v)
    exact ((hdiff _ hp).comp w h2).differentiableWithinAt
  set G := a * K ^ m - ‖P u‖ with hG
  have hG0 : 0 < G := by rw [hG]; linarith
  -- key quantities
  have hXm : (σ / 2) ^ m ≤ X ^ m := pow_le_pow_left₀ (by positivity) hs1.le m
  have hpowA : C * (A * X) ^ (m+1) ≤ (G / 4) * X ^ m := by
    have e1 : C * (A * X) ^ (m+1) = (C * A ^ (m+1) * X) * X ^ m := by ring
    rw [e1]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : C * A ^ (m+1) * X ≤ C * A ^ (m+1) * σ0 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hηb : 2 * η ≤ (G / 4) * X ^ m := by
    have : G * (σ / 2) ^ m ≤ G * X ^ m := mul_le_mul_of_nonneg_left hXm hG0.le
    linarith
  set thr := a * K ^ m * X ^ m - C * (A * X) ^ (m+1) - η with hthr
  -- center bound
  have hcenter : ‖g 0‖ < thr := by
    have hp : ‖s • u‖ ≤ A * X := by simpa using hnb 0 (by simp; exact hρ.le)
    have hp2 : ‖s • u‖ < ρ0 := by linarith
    have e1 := hexp (s • u) hp2
    have e2 := hcl (s • u) (by linarith)
    have e3 : ‖P (s • u)‖ = X ^ m * ‖P u‖ := by rw [hhom, norm_mul, norm_pow]
    have e4 : C * ‖s • u‖ ^ (m+1) ≤ C * (A * X) ^ (m+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp _) hC.le
    have e5 : ‖f (s • u)‖ ≤ ‖f (s • u) - f0 (s • u)‖ + ‖f0 (s • u) - P (s • u)‖ + ‖P (s • u)‖ := by
      calc ‖f (s • u)‖ = ‖(f (s • u) - f0 (s • u)) + (f0 (s • u) - P (s • u)) + P (s • u)‖ := by
            congr 1; ring
        _ ≤ _ := norm_add₃_le
    have e6 : ‖g 0‖ = ‖f (s • u)‖ := by simp [hg]
    have e7 : a * K ^ m * X ^ m = (G + ‖P u‖) * X ^ m := by rw [hG]; ring
    rw [e6, hthr, e7]
    have : 0 ≤ G * X ^ m := by positivity
    linarith
  have hsphere : ∀ w ∈ Metric.sphere (0:ℂ) ρ, thr ≤ ‖g w‖ := by
    intro w hw
    have hw' : ‖w‖ = ρ := by simpa using hw
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw'; linarith
    have hp : ‖s • u + w • v‖ ≤ A * X := hnb w hw'.le
    have hp2 : ‖s • u + w • v‖ < ρ0 := by linarith
    have e1 := hexp _ hp2
    have e2 := hcl (s • u + w • v) (by linarith)
    have eq1 : s • u + w • v = w • (v + (s / w) • u) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hw0, add_comm]
    have hsw : ‖s / w‖ < δ0 := by
      rw [norm_div, hw', hρdef]
      have : X / (K * X) = 1 / K := by field_simp
      rw [this]; exact hKδ
    have e3 : a * K ^ m * X ^ m ≤ ‖P (s • u + w • v)‖ := by
      rw [eq1, hhom, norm_mul, norm_pow, hw', hρdef, mul_pow]
      have := hδ _ hsw
      have : 0 ≤ K ^ m * X ^ m := by positivity
      nlinarith
    have e4 : C * ‖s • u + w • v‖ ^ (m+1) ≤ C * (A * X) ^ (m+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp _) hC.le
    have e5 : ‖P (s • u + w • v)‖ ≤ ‖g w‖ + ‖f (s • u + w • v) - f0 (s • u + w • v)‖
        + ‖f0 (s • u + w • v) - P (s • u + w • v)‖ := by
      have h := norm_sub_le (g w - (f (s • u + w • v) - f0 (s • u + w • v)))
        (f0 (s • u + w • v) - P (s • u + w • v))
      have h' := norm_sub_le (g w) (f (s • u + w • v) - f0 (s • u + w • v))
      have : g w - (f (s • u + w • v) - f0 (s • u + w • v))
          - (f0 (s • u + w • v) - P (s • u + w • v)) = P (s • u + w • v) := by
        simp only [hg]; ring
      rw [this] at h
      linarith
    rw [hthr]
    linarith
  obtain ⟨w0, hw0, hgw0⟩ := mm_zero g ρ hρ hdiffg.diffContOnCl thr hcenter hsphere
  have hw0' : ‖w0‖ ≤ ρ := by
    have := Metric.mem_ball.1 hw0; rw [dist_zero_right] at this; exact this.le
  refine ⟨s • u + w0 • v, ?_, hgw0, ?_, hnb w0 hw0'⟩
  · rw [mem_ball_zero_iff]; linarith [hnb w0 hw0']
  · simp [hℓu, hℓv]

lemma deriv_bound (f f0 : Plane → ℂ) (R ρ0 C2 A σ η : ℝ)
    (hdiff : ∀ p ∈ Metric.ball (0:Plane) R, DifferentiableAt ℂ f p)
    (hf0 : ∀ y : Plane, ‖y‖ < ρ0 → ‖f0 y‖ ≤ C2 * ‖y‖ ^ 2) (hC2 : 0 ≤ C2)
    (hA : 0 ≤ A) (hσ : 0 < σ) (hR : (A+1) * σ < R) (hρ : (A+1) * σ < ρ0) (hη : η ≤ σ ^ 2)
    (hcl : ∀ z : Plane, ‖z‖ ≤ (A+1) * σ → ‖f z - f0 z‖ < η) :
    ∀ z : Plane, ‖z‖ ≤ A * σ → ‖fderiv ℂ f z‖ ≤ (C2 * (A+1) ^ 2 + 1) * σ := by
  intro z hz
  have hM : 0 ≤ (C2 * (A+1) ^ 2 + 1) * σ ^ 2 := by positivity
  have hnb : ∀ p : Plane, ‖p - z‖ ≤ σ → ‖p‖ ≤ (A+1) * σ := by
    intro p hp
    calc ‖p‖ = ‖(p - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖p - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ (A+1) * σ := by linarith
  have := cauchy_fderiv f z σ _ hσ hM (by
      intro p hp
      apply hdiff
      rw [mem_ball_zero_iff]; linarith [hnb p hp])
    (by
      intro p hp
      have h1 := hnb p hp.le
      have h2 := hf0 p (by linarith)
      have h3 := hcl p h1
      have h4 : ‖f p‖ ≤ ‖f p - f0 p‖ + ‖f0 p‖ := by
        calc ‖f p‖ = ‖(f p - f0 p) + f0 p‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      have h5 : C2 * ‖p‖ ^ 2 ≤ C2 * ((A+1) * σ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) hC2
      nlinarith)
  calc ‖fderiv ℂ f z‖ ≤ (C2 * (A+1) ^ 2 + 1) * σ ^ 2 / σ := this
    _ = (C2 * (A+1) ^ 2 + 1) * σ := by field_simp

lemma measure_piece {mP : MeasurableSpace Plane} [BorelSpace Plane] (Q : Set Plane)
    (ℓ : Plane →L[ℂ] ℂ) (σ B : ℝ) (hσ : 0 < σ) (hB : 0 < B) (hQ : MeasurableSet Q)
    (w : Plane → ℝ≥0∞)
    (hann : ∀ s : ℂ, σ / 2 < ‖s‖ → ‖s‖ < σ → s ∈ ℓ '' Q)
    (hw : ∀ z ∈ Q, ENNReal.ofReal (1 / (B * σ) ^ 2) ≤ w z) :
    ENNReal.ofReal (Real.pi / (16 * B ^ 2 * (‖ℓ‖ + 1) ^ 2)) ≤ ∫⁻ z in Q, w z ∂μH[2] := by
  set L := ‖ℓ‖ + 1 with hLdef
  have hL : 0 < L := by positivity
  have hlip : LipschitzWith (Real.toNNReal L) ℓ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal _ hL.le, dist_eq_norm, dist_eq_norm, ← map_sub]
    calc ‖ℓ (x - y)‖ ≤ ‖ℓ‖ * ‖x - y‖ := ℓ.le_opNorm _
      _ ≤ L * ‖x - y‖ := by gcongr; linarith
  have h1 := hlip.hausdorffMeasure_image_le (d := 2) (by norm_num) Q
  have hLL : ((Real.toNNReal L : ℝ≥0∞)) ^ (2:ℝ) = ENNReal.ofReal (L ^ 2) := by
    rw [show ((Real.toNNReal L : ℝ≥0∞)) = ENNReal.ofReal L from rfl,
      ENNReal.ofReal_rpow_of_nonneg hL.le (by norm_num)]
    congr 1
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [hLL] at h1
  set c : ℂ := ((3 * σ / 4 : ℝ) : ℂ) with hc
  have h2 : Metric.ball c (σ / 4) ⊆ ℓ '' Q := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hcn : ‖c‖ = 3 * σ / 4 := by
      rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply hann
    · have := norm_sub_norm_le c s
      rw [norm_sub_rev] at this
      linarith
    · have := norm_le_insert' s c
      have := norm_add_le (s - c) c
      rw [sub_add_cancel] at this
      linarith
  have h3 : volume (Metric.ball c (σ / 4)) ≤ μH[2] (ℓ '' Q) :=
    (vol_le_muH _).trans (measure_mono h2)
  rw [Complex.volume_ball] at h3
  have h4 : ENNReal.ofReal (σ / 4) ^ 2 * (NNReal.pi : ℝ≥0∞) =
      ENNReal.ofReal (Real.pi * σ ^ 2 / 16) := by
    rw [← ENNReal.ofReal_pow (by positivity), show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi], ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [h4] at h3
  have h5 : ENNReal.ofReal (Real.pi * σ ^ 2 / 16) ≤ ENNReal.ofReal (L ^ 2) * μH[2] Q :=
    h3.trans h1
  have h6 : ∫⁻ z in Q, ENNReal.ofReal (1 / (B * σ) ^ 2) ∂μH[2] ≤ ∫⁻ z in Q, w z ∂μH[2] :=
    setLIntegral_mono' hQ hw
  rw [setLIntegral_const] at h6
  refine le_trans ?_ h6
  have e1 : ENNReal.ofReal (Real.pi / (16 * B ^ 2 * L ^ 2)) =
      ENNReal.ofReal (1 / (B * σ) ^ 2) * (ENNReal.ofReal (1 / L ^ 2) *
        ENNReal.ofReal (Real.pi * σ ^ 2 / 16)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [e1]
  gcongr
  calc ENNReal.ofReal (1 / L ^ 2) * ENNReal.ofReal (Real.pi * σ ^ 2 / 16)
      ≤ ENNReal.ofReal (1 / L ^ 2) * (ENNReal.ofReal (L ^ 2) * μH[2] Q) := by gcongr
    _ = (ENNReal.ofReal (1 / L ^ 2) * ENNReal.ofReal (L ^ 2)) * μH[2] Q := by ring
    _ = μH[2] Q := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      rw [show 1 / L ^ 2 * L ^ 2 = 1 by field_simp]
      simp

lemma meas_zero_set {mP : MeasurableSpace Plane} [BorelSpace Plane] (f : Plane → ℂ) (R : ℝ)
    (hf : ContinuousOn f (Metric.ball 0 R)) :
    MeasurableSet {z | z ∈ Metric.ball (0:Plane) R ∧ f z = 0} := by
  have ho : IsOpen (Metric.ball (0:Plane) R ∩ f ⁻¹' {0}ᶜ) :=
    hf.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
  have : {z | z ∈ Metric.ball (0:Plane) R ∧ f z = 0} =
      Metric.ball (0:Plane) R \ (Metric.ball (0:Plane) R ∩ f ⁻¹' {0}ᶜ) := by
    ext z; simp only [mem_setOf_eq, mem_diff, mem_inter_iff, mem_preimage, mem_compl_iff,
      mem_singleton_iff]; tauto
  rw [this]
  exact measurableSet_ball.diff ho.measurableSet

theorem main_aux : ∀ (R : ℝ), 0 < R → ∀ F : ℝ → Plane → ℂ,
      ContinuousOn (fun q : ℝ × Plane => F q.1 q.2)
        (Ico (0 : ℝ) 1 ×ˢ Metric.ball (0 : Plane) R) →
      (∀ t ∈ Ico (0 : ℝ) 1, AnalyticOnNhd ℂ (F t) (Metric.ball (0 : Plane) R)) →
      F 0 0 = 0 → fderiv ℂ (F 0) 0 = 0 →
      (∀ z ∈ Metric.ball (0 : Plane) R, F 0 z = 0 → fderiv ℂ (F 0) z = 0 → z = 0) →
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Metric.ball (0 : Plane) R,
        F t z = 0 → fderiv ℂ (F t) z ≠ 0) →
      Tendsto (fun t => gelFandLerayArea R (F t)) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 ⊤) := by
  intro R hR F hcont han h00 hd0 hiso _hreg
  have h0I : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_refl _, by norm_num⟩
  obtain ⟨m, hm1, P, hPc, hhom, ⟨v, hv⟩, ρ0, hρ0, C, hC, C2, hC2, hexp⟩ :=
    expansion (F 0) R hR (han 0 h0I) h00 hd0 hiso
  have hv0 : v ≠ 0 := by
    rintro rfl; apply hv
    have := hhom 0 0
    rw [zero_smul, zero_pow (by omega), zero_mul] at this
    exact this
  obtain ⟨u, ℓ, hℓu, hℓv⟩ := exists_functional v hv0
  set a := ‖P v‖ / 2 with ha_def
  have hPv : 0 < ‖P v‖ := norm_pos_iff.2 hv
  have ha : 0 < a := by positivity
  have hcontε : Continuous (fun ε : ℂ => ‖P (v + ε • u)‖) :=
    (hPc.comp (continuous_const.add (continuous_id.smul continuous_const))).norm
  obtain ⟨δ0, hδ0, hδ⟩ : ∃ δ0 > 0, ∀ ε : ℂ, ‖ε‖ < δ0 → a ≤ ‖P (v + ε • u)‖ := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hcontε 0 a ha
    refine ⟨δ, hδ, fun ε hε => ?_⟩
    have := h ε (by simpa using hε)
    simp only [zero_smul, add_zero, Real.dist_eq] at this
    have := (abs_lt.1 this).1
    linarith
  set b := ‖P u‖ with hb_def
  have hb0 : 0 ≤ b := norm_nonneg _
  set K := 1 + 1 / δ0 + b / a with hK_def
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 1 / δ0 := by positivity
    have : 0 ≤ b / a := by positivity
    linarith
  have hKδ : 1 / K < δ0 := by
    have h1 : 1 / δ0 < K := by
      have : 0 ≤ b / a := by positivity
      linarith
    have := one_div_lt_one_div_of_lt (by positivity) h1
    simpa using this
  have hKab : b < a * K ^ m := by
    have h1 : K ≤ K ^ m := le_self_pow₀ hK1 (by omega)
    have h2 : a * K = a + a * (1 / δ0) + b := by
      rw [hK_def]; field_simp
    have h3 : 0 < a * (1 / δ0) := by positivity
    have h4 : a * K ≤ a * K ^ m := mul_le_mul_of_nonneg_left h1 ha.le
    linarith
  set A := ‖u‖ + K * ‖v‖ with hA_def
  have hA0 : 0 ≤ A := by positivity
  set G := a * K ^ m - b with hG_def
  have hG0 : 0 < G := by rw [hG_def]; linarith
  set σ0 := min (ρ0 / (2 * (A + 1))) (min (R / (2 * (A + 1))) (G / (4 * (C * A ^ (m+1)) + 1)))
    with hσ0_def
  have hσ0 : 0 < σ0 := by
    apply lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hσρ : (A + 1) * σ0 < ρ0 := by
    have h1 : σ0 ≤ ρ0 / (2 * (A + 1)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hσR : (A + 1) * σ0 < R := by
    have h1 : σ0 ≤ R / (2 * (A + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hσg : 2 * C * A ^ (m+1) * σ0 ≤ G / 2 := by
    have h1 : σ0 ≤ G / (4 * (C * A ^ (m+1)) + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hclose := close_lemma F R ((A + 1) * σ0) hσR hcont
  have hdiffF : ∀ t ∈ Ico (0:ℝ) 1, ∀ p ∈ Metric.ball (0:Plane) R, DifferentiableAt ℂ (F t) p :=
    fun t ht p hp => (han t ht p hp).differentiableAt
  have hcontF : ∀ t ∈ Ico (0:ℝ) 1, ContinuousOn (F t) (Metric.ball 0 R) :=
    fun t ht => (han t ht).continuousOn
  set B := C2 * (A + 1) ^ 2 + 1 with hB_def
  have hB : 0 < B := by positivity
  set c0 := Real.pi / (16 * B ^ 2 * (‖ℓ‖ + 1) ^ 2) with hc0_def
  have hc0 : 0 < c0 := by positivity
  letI : MeasurableSpace Plane := borel Plane
  haveI : BorelSpace Plane := ⟨rfl⟩
  set σk : ℕ → ℝ := fun k => σ0 / 2 ^ k with hσk
  set Q : ℝ → ℕ → Set Plane := fun t k =>
    {z | z ∈ Metric.ball (0:Plane) R ∧ F t z = 0} ∩
      {z | σk k / 2 ≤ ‖ℓ z‖ ∧ ‖ℓ z‖ < σk k ∧ ‖z‖ ≤ A * ‖ℓ z‖} with hQ
  have hmeasQ : ∀ t ∈ Ico (0:ℝ) 1, ∀ k, MeasurableSet (Q t k) := by
    intro t ht k
    apply (meas_zero_set (F t) R (hcontF t ht)).inter
    have hc1 : Continuous fun z : Plane => ‖ℓ z‖ := ℓ.continuous.norm
    exact (measurableSet_le measurable_const hc1.measurable).inter
      ((measurableSet_lt hc1.measurable measurable_const).inter
        (measurableSet_le continuous_norm.measurable (continuous_const.mul hc1).measurable))
  have perk : ∀ k : ℕ, ∀ᶠ t in 𝓝[>] (0:ℝ), ENNReal.ofReal c0 ≤
      ∫⁻ z in Q t k, (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ ∂μH[2] := by
    intro k
    set σ := σk k with hσ_def
    have hσ : 0 < σ := by positivity
    have hσσ0 : σ ≤ σ0 := div_le_self hσ0.le (one_le_pow₀ (by norm_num))
    set η := min (σ ^ 2) (G * (σ / 2) ^ m / 8) with hη_def
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    obtain ⟨τ, hτ, hτ'⟩ := hclose η hη
    have hmem : Ioo (0:ℝ) (min τ 1) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (lt_min hτ one_pos)
    filter_upwards [hmem] with t ht
    have htI : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
    have hcl := hτ' t ht.1 (lt_of_lt_of_le ht.2 (min_le_left _ _))
    have hzero := zero_exists (F t) (F 0) R (hdiffF t htI) m hm1 P hhom ρ0 C hC
      (fun y hy => (hexp y hy).1) u v ℓ hℓu hℓv a δ0 K A σ0 ha hδ hK1 hKδ hKab rfl hσρ hσR hσg
      σ η hσ hσσ0 (min_le_right _ _) hcl
    have hAσ : (A + 1) * σ ≤ (A + 1) * σ0 := mul_le_mul_of_nonneg_left hσσ0 (by positivity)
    have hder := deriv_bound (F t) (F 0) R ρ0 C2 A σ η (hdiffF t htI)
      (fun y hy => (hexp y hy).2) hC2.le hA0 hσ (by linarith) (by linarith) (min_le_left _ _)
      (fun z hz => hcl z (le_trans hz hAσ))
    apply measure_piece (Q t k) ℓ σ B hσ hB (hmeasQ t htI k)
    · intro s hs1 hs2
      obtain ⟨z, hzB, hz0, hℓz, hzn⟩ := hzero s hs1 hs2
      refine ⟨z, ⟨⟨hzB, hz0⟩, ?_⟩, hℓz⟩
      show σk k / 2 ≤ ‖ℓ z‖ ∧ ‖ℓ z‖ < σk k ∧ ‖z‖ ≤ A * ‖ℓ z‖
      rw [hℓz]
      exact ⟨hs1.le, hs2, hzn⟩
    · intro z hz
      have hzn : ‖z‖ ≤ A * σ :=
        hz.2.2.2.trans (mul_le_mul_of_nonneg_left hz.2.2.1.le hA0)
      have h0 := hder z hzn
      have h1 : ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2) ≤ ENNReal.ofReal ((B * σ) ^ 2) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h0 2)
      calc ENNReal.ofReal (1 / (B * σ) ^ 2) = (ENNReal.ofReal ((B * σ) ^ 2))⁻¹ := by
            rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
        _ ≤ _ := ENNReal.inv_le_inv.2 h1
  have key : ∀ i l : ℕ, i < l → σk l ≤ σk i / 2 := by
    intro i l hil
    simp only [hσk]
    rw [div_div, ← pow_succ]
    exact div_le_div_of_nonneg_left hσ0.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hil)
  unfold gelFandLerayArea
  apply ENNReal.tendsto_nhds_top
  intro n
  set N : ℕ := ⌈(n:ℝ) / (Real.pi / 4 * c0)⌉₊ + 1 with hN
  have hNn : (n:ℝ) < Real.pi / 4 * (N * c0) := by
    have h1 := Nat.le_ceil ((n:ℝ) / (Real.pi / 4 * c0))
    have h2 : (n:ℝ) / (Real.pi / 4 * c0) < N := by
      rw [hN]; push_cast; linarith
    rw [div_lt_iff₀ (by positivity)] at h2
    linarith
  filter_upwards [(Finset.range N).eventually_all.2 (fun k _ => perk k),
    Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with t ht ht01
  have htI : t ∈ Ico (0:ℝ) 1 := ⟨ht01.1.le, ht01.2⟩
  have hsub : (⋃ k ∈ Finset.range N, Q t k) ⊆ {z | z ∈ Metric.ball (0:Plane) R ∧ F t z = 0} := by
    intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨k, _, hk⟩ := hz
    exact hk.1
  have hdisj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint (Q t) := by
    intro j _ k _ hjk
    rw [Function.onFun, Set.disjoint_left]
    intro z hzj hzk
    rcases lt_or_gt_of_ne hjk with h | h
    · have := key j k h
      linarith [hzj.2.1, hzk.2.2.1]
    · have := key k j h
      linarith [hzk.2.1, hzj.2.2.1]
  have hsum : (N : ℝ≥0∞) * ENNReal.ofReal c0 ≤
      ∑ k ∈ Finset.range N, ∫⁻ z in Q t k, (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ ∂μH[2] := by
    have := Finset.sum_le_sum (fun k hk => ht k hk)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
  rw [← lintegral_biUnion_finset hdisj (fun k _ => hmeasQ t htI k)] at hsum
  have hmono := lintegral_mono_set (μ := μH[2])
    (f := fun z => (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹) hsub
  have hlt : (n : ℝ≥0∞) < ENNReal.ofReal (Real.pi / 4) * ((N : ℝ≥0∞) * ENNReal.ofReal c0) := by
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hNn
  calc (n : ℝ≥0∞) < ENNReal.ofReal (Real.pi / 4) * ((N : ℝ≥0∞) * ENNReal.ofReal c0) := hlt
    _ ≤ _ := by
      gcongr
      exact hsum.trans hmono

end OMA.Pf357696

theorem OMA.solution : type_of% @OMA.S_mo_357696.main := by
  exact OMA.Pf357696.main_aux
