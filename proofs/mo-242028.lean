import OMAStatements.S_mo_242028

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace MO242028

abbrev F2 := EuclideanSpace ℝ (Fin 2)

instance factF2 : Fact (Module.finrank ℝ F2 = 2) := ⟨finrank_euclideanSpace_fin⟩

noncomputable def ori : Orientation ℝ F2 (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

noncomputable def Jr : F2 →L[ℝ] F2 :=
  ori.rightAngleRotation.toLinearIsometry.toContinuousLinearMap

lemma Jr_inner (x : F2) : ⟪x, Jr x⟫ = 0 := by
  rw [real_inner_comm]; exact ori.inner_rightAngleRotation_self x

lemma Jr_norm (x : F2) : ‖Jr x‖ = ‖x‖ := by
  simp [Jr]

noncomputable def psi (x : F2) : ℝ := expNegInvGlue (1/16 - ‖x‖ ^ 2)

noncomputable def fld (x : F2) : F2 := psi x • Jr x

lemma psi_contDiff : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) psi :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma fld_contDiff : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) fld :=
  psi_contDiff.smul Jr.contDiff

lemma fld_eq_zero {x : F2} (hx : 1/4 ≤ ‖x‖) : fld x = 0 := by
  have : psi x = 0 := by
    apply expNegInvGlue.zero_of_nonpos
    nlinarith [norm_nonneg x]
  simp [fld, this]

lemma fld_ne_zero_imp {x : F2} (hx : fld x ≠ 0) : ‖x‖ < 1/4 := by
  by_contra h; exact hx (fld_eq_zero (not_lt.mp h))

lemma fld_hasCompactSupport : HasCompactSupport fld := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : F2) (1/4))
  intro x hx
  apply fld_eq_zero
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hx.le

lemma psi_fderiv_Jr (x : F2) : fderiv ℝ psi x (Jr x) = 0 := by
  have h1 : HasFDerivAt (fun y : F2 => 1/16 - ‖y‖ ^ 2) (-(2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub _
  have h2 := ((expNegInvGlue.contDiff (n := 1)).differentiable (by norm_num)
    (1/16 - ‖x‖ ^ 2)).hasFDerivAt.comp x h1
  rw [show psi = expNegInvGlue ∘ (fun y : F2 => 1/16 - ‖y‖ ^ 2) from rfl, h2.fderiv]
  simp [Jr_inner]

lemma fld_trace (x : F2) :
    LinearMap.trace ℝ F2 (fderiv ℝ fld x).toLinearMap = 0 := by
  have hpsi : HasFDerivAt psi (fderiv ℝ psi x) x :=
    (psi_contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h := hpsi.smul Jr.hasFDerivAt
  rw [show fld = psi • (Jr : F2 → F2) from rfl, h.fderiv,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have : ∀ i, ⟪b i, ((psi x • Jr + (fderiv ℝ psi x).smulRight (Jr x) : F2 →L[ℝ] F2) :
      F2 →ₗ[ℝ] F2) (b i)⟫ = (fderiv ℝ psi x) (⟪b i, Jr x⟫ • b i) := by
    intro i
    simp [inner_add_right, inner_smul_right, Jr_inner, mul_comm]
  simp only [this, ← map_sum, b.sum_repr', psi_fderiv_Jr]

noncomputable def e0 : F2 := EuclideanSpace.single 0 1

lemma e0_norm : ‖e0‖ = 1 := by simp [e0]

lemma disj {x : F2} {m k : ℕ} (hmk : m ≠ k) (hm : ‖x - (m : ℝ) • e0‖ ≤ 1/4)
    (hk : ‖x - (k : ℝ) • e0‖ ≤ 1/4) : False := by
  have h1 : ‖(m : ℝ) • e0 - (k : ℝ) • e0‖ ≤ 1/2 := by
    have := norm_sub_le (x - (k : ℝ) • e0) (x - (m : ℝ) • e0)
    calc ‖(m : ℝ) • e0 - (k : ℝ) • e0‖ = ‖(x - (k : ℝ) • e0) - (x - (m : ℝ) • e0)‖ := by
          congr 1; abel
      _ ≤ 1/2 := by linarith
  rw [← sub_smul, norm_smul, e0_norm, mul_one, Real.norm_eq_abs] at h1
  have h2 : (1 : ℝ) ≤ |(m : ℝ) - k| := by
    rcases lt_or_gt_of_ne hmk with h | h
    · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  linarith

lemma coeFn_sum_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure F2} (S : Finset ℕ) (c : ℕ → ℝ) (f : ℕ → Lp G 2 μ) :
    ⇑(∑ m ∈ S, c m • f m) =ᵐ[μ] fun x => ∑ m ∈ S, c m • f m x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero G 2 μ] with x hx
    rw [Finset.sum_empty, Finset.sum_empty]; exact hx
  | insert a S ha ih =>
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ m ∈ S, c m • f m), Lp.coeFn_smul (c a) (f a),
      ih]
      with x h1 h2 h3
    rw [Finset.sum_insert ha, h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]; rfl

lemma pointwise_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h0 : F2 → G) (hs : ∀ y, h0 y ≠ 0 → ‖y‖ ≤ 1/4) (S : Finset ℕ) (c : ℕ → ℝ) (x : F2) :
    ‖∑ m ∈ S, c m • h0 (x - (m : ℝ) • e0)‖ₑ ^ 2 ≤
      ∑ m ∈ S, ‖c m‖ₑ ^ 2 * ‖h0 (x - (m : ℝ) • e0)‖ₑ ^ 2 := by
  by_cases hex : ∃ m ∈ S, h0 (x - (m : ℝ) • e0) ≠ 0
  · obtain ⟨m0, hm0, hne⟩ := hex
    rw [Finset.sum_eq_single_of_mem m0 hm0]
    · rw [enorm_smul, mul_pow]
      exact Finset.single_le_sum (f := fun m => ‖c m‖ₑ ^ 2 * ‖h0 (x - (m : ℝ) • e0)‖ₑ ^ 2)
        (fun _ _ => by positivity) hm0
    · intro k _ hk
      by_contra hne'
      have hk' : h0 (x - (k : ℝ) • e0) ≠ 0 := by
        intro h; apply hne'; simp [h]
      exact disj hk (hs _ hk') (hs _ hne)
  · push Not at hex
    rw [Finset.sum_eq_zero (fun m hm => by simp [hex m hm])]
    simp

lemma sum_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h0 : F2 → G) (hc : Continuous h0) (hcs : HasCompactSupport h0)
    (hs : ∀ y, h0 y ≠ 0 → ‖y‖ ≤ 1/4)
    (hm : ∀ m : ℕ, MemLp (fun x => h0 (x - (m : ℝ) • e0)) 2 (volume.restrict (Set.univ : Set F2)))
    (S : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ m ∈ S, c m • (hm m).toLp _‖ ^ 2 ≤
      (eLpNorm h0 2 volume).toReal ^ 2 * ∑ m ∈ S, c m ^ 2 := by
  set μ := volume.restrict (Set.univ : Set F2)
  have hae : ∀ᵐ x ∂μ, ∀ m, (hm m).toLp _ x = h0 (x - (m : ℝ) • e0) :=
    ae_all_iff.2 (fun m => (hm m).coeFn_toLp)
  have hsum : ⇑(∑ m ∈ S, c m • (hm m).toLp _) =ᵐ[μ]
      fun x => ∑ m ∈ S, c m • h0 (x - (m : ℝ) • e0) := by
    filter_upwards [coeFn_sum_smul S c (fun m => (hm m).toLp _), hae] with x h1 h2
    rw [h1]; simp [h2]
  rw [Lp.norm_def, eLpNorm_congr_ae hsum]
  simp only [μ, Measure.restrict_univ]
  have key : ∀ g : F2 → G, eLpNorm g 2 volume ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
    intro g
    have := eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := volume) (p := 2) two_ne_zero
    simpa [ENNReal.rpow_two] using this
  have hfin : eLpNorm h0 2 volume ≠ ⊤ :=
    (hc.memLp_of_hasCompactSupport (μ := volume) (p := 2) hcs).eLpNorm_lt_top.ne
  have hmeas : ∀ m : ℕ, Measurable fun x => ‖h0 (x - (m : ℝ) • e0)‖ₑ ^ 2 := fun m =>
    ((hc.comp (continuous_id.sub continuous_const)).enorm.measurable).pow_const 2
  have hle : eLpNorm (fun x => ∑ m ∈ S, c m • h0 (x - (m : ℝ) • e0)) 2 volume ^ 2 ≤
      ∑ m ∈ S, ‖c m‖ₑ ^ 2 * eLpNorm h0 2 volume ^ 2 := by
    rw [key, key]
    calc ∫⁻ x, ‖∑ m ∈ S, c m • h0 (x - (m : ℝ) • e0)‖ₑ ^ 2
        ≤ ∫⁻ x, ∑ m ∈ S, ‖c m‖ₑ ^ 2 * ‖h0 (x - (m : ℝ) • e0)‖ₑ ^ 2 :=
          lintegral_mono (fun x => pointwise_bound h0 hs S c x)
      _ = ∑ m ∈ S, ‖c m‖ₑ ^ 2 * ∫⁻ x, ‖h0 (x - (m : ℝ) • e0)‖ₑ ^ 2 := by
          rw [lintegral_finsetSum _ (fun m _ => (hmeas m).const_mul _)]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [lintegral_const_mul _ (hmeas m)]
      _ = ∑ m ∈ S, ‖c m‖ₑ ^ 2 * ∫⁻ x, ‖h0 x‖ₑ ^ 2 := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [lintegral_sub_right_eq_self (fun y => ‖h0 y‖ₑ ^ 2)]
  have hR : (∑ m ∈ S, ‖c m‖ₑ ^ 2 * eLpNorm h0 2 volume ^ 2) ≠ ⊤ := by
    apply ENNReal.sum_ne_top.2
    intro m _
    exact ENNReal.mul_ne_top (by simp) (by simp [hfin])
  have := ENNReal.toReal_mono hR hle
  rw [ENNReal.toReal_pow, ENNReal.toReal_sum (fun m _ => ENNReal.mul_ne_top (by simp)
    (by simp [hfin]))] at this
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm, Real.norm_eq_abs, sq_abs]
    at this
  rw [Finset.mul_sum]
  calc _ ≤ _ := this
    _ = _ := Finset.sum_congr rfl (fun m _ => by ring)

lemma weak_of_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (u : ℕ → X) (K : ℝ)
    (hK0 : 0 ≤ K) (hK : ∀ (N : ℕ) (c : ℕ → ℝ),
      ‖∑ m ∈ Finset.range N, c m • u m‖ ^ 2 ≤ K * ∑ m ∈ Finset.range N, c m ^ 2)
    (ℓ : X →L[ℝ] ℝ) : Filter.Tendsto (fun m => ℓ (u m)) Filter.atTop (nhds 0) := by
  set a := fun m => ℓ (u m) with ha
  have hb : ∀ N, ∑ m ∈ Finset.range N, a m ^ 2 ≤ ‖ℓ‖ ^ 2 * K := by
    intro N
    set S := ∑ m ∈ Finset.range N, a m ^ 2
    set w := ∑ m ∈ Finset.range N, a m • u m
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h1 : S = ℓ w := by
      simp [S, w, map_sum, map_smul, smul_eq_mul, sq, a]
    have h2 : S ≤ ‖ℓ‖ * ‖w‖ := by
      rw [h1]; exact (le_abs_self _).trans (ℓ.le_opNorm _)
    have h3 := hK N a
    have h4 : S ^ 2 ≤ ‖ℓ‖ ^ 2 * (K * S) := by
      calc S ^ 2 ≤ (‖ℓ‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ hS0 h2 2
        _ = ‖ℓ‖ ^ 2 * ‖w‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    have hC : 0 ≤ ‖ℓ‖ ^ 2 * K := mul_nonneg (sq_nonneg _) hK0
    nlinarith
  have hsum : Summable (fun m => a m ^ 2) :=
    summable_of_sum_range_le (fun n => sq_nonneg _) hb
  have h0 := hsum.tendsto_atTop_zero
  have h1 := (Real.continuous_sqrt.tendsto 0).comp h0
  simp only [Real.sqrt_zero] at h1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine h1.congr (fun m => ?_)
  simp [Real.sqrt_sq_eq_abs]

lemma memLp_tr {G : Type*} [NormedAddCommGroup G] (h0 : F2 → G) (hc : Continuous h0)
    (hcs : HasCompactSupport h0) (c : F2) :
    MemLp (fun x => h0 (x - c)) 2 (volume.restrict (Set.univ : Set F2)) :=
  (hc.comp (continuous_id.sub continuous_const)).memLp_of_hasCompactSupport
    (hcs.comp_homeomorph (Homeomorph.subRight c))

lemma tr_test (c : F2) :
    OMA.S_mo_242028.IsTestField (Set.univ : Set (OMA.S_mo_242028.E 2)) (fun x => fld (x - c)) := by
  refine ⟨fld_contDiff.comp (contDiff_id.sub contDiff_const),
    fld_hasCompactSupport.comp_homeomorph (Homeomorph.subRight c), Set.subset_univ _, ?_⟩
  intro x
  rw [fderiv_comp_sub]
  exact fld_trace _

lemma fld_cont : Continuous fld := fld_contDiff.continuous

lemma dfld_cont : Continuous (fderiv ℝ fld) := fld_contDiff.continuous_fderiv (by simp)

lemma dfld_supp : HasCompactSupport (fderiv ℝ fld) := fld_hasCompactSupport.fderiv (𝕜 := ℝ)

lemma dfld_small (y : F2) (hy : fderiv ℝ fld y ≠ 0) : ‖y‖ ≤ 1/4 := by
  by_contra h
  push Not at h
  apply hy
  have hev : fld =ᶠ[nhds y] fun _ => 0 := by
    have hopen : IsOpen {z : F2 | 1/4 < ‖z‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds h] with z hz
    exact fld_eq_zero (le_of_lt hz)
  rw [hev.fderiv_eq]
  simp

lemma fld_small (y : F2) (hy : fld y ≠ 0) : ‖y‖ ≤ 1/4 := (fld_ne_zero_imp hy).le

lemma eLpNorm_tr {G : Type*} [NormedAddCommGroup G] (h0 : F2 → G) (hc : Continuous h0)
    (c : F2) :
    eLpNorm (fun x => h0 (x - c)) 2 (volume.restrict (Set.univ : Set F2)) =
      eLpNorm h0 2 volume := by
  rw [Measure.restrict_univ]
  exact eLpNorm_comp_measurePreserving (g := h0) (f := fun x => x - c)
    hc.aestronglyMeasurable (measurePreserving_sub_right volume c)

lemma fld_eLpNorm_pos : 0 < (eLpNorm fld 2 volume).toReal := by
  apply ENNReal.toReal_pos
  · intro h0
    rw [eLpNorm_eq_zero_iff fld_cont.aestronglyMeasurable two_ne_zero] at h0
    have h := (fld_cont.ae_eq_iff_eq volume continuous_const).1 h0
    have hx : fld ((1/8 : ℝ) • e0) = 0 := congrFun h ((1/8 : ℝ) • e0)
    have hpos : 0 < psi ((1/8 : ℝ) • e0) := by
      apply expNegInvGlue.pos_of_pos
      rw [norm_smul, e0_norm]; norm_num
    have hJ : Jr ((1/8 : ℝ) • e0) ≠ 0 := by
      rw [← norm_ne_zero_iff, Jr_norm, norm_smul, e0_norm]; norm_num
    exact smul_ne_zero hpos.ne' hJ hx
  · exact (fld_cont.memLp_of_hasCompactSupport (μ := volume) (p := 2)
      fld_hasCompactSupport).eLpNorm_lt_top.ne

end MO242028

open MO242028 OMA.S_mo_242028

lemma weak_core {X : Type*} (u : ℕ → X) (L : X → ℝ) (Nrm : X → ℝ) (C K : ℝ)
    (hK0 : 0 ≤ K) (hC : 0 ≤ C)
    (hlin : ∀ (N : ℕ) (c : ℕ → ℝ), ∃ w : X,
      L w = ∑ m ∈ Finset.range N, c m * L (u m) ∧ Nrm w ^ 2 ≤ K * ∑ m ∈ Finset.range N, c m ^ 2)
    (hN : ∀ x, 0 ≤ Nrm x)
    (hb : ∀ x, |L x| ≤ C * Nrm x) :
    Filter.Tendsto (fun m => L (u m)) Filter.atTop (nhds 0) := by
  set a := fun m => L (u m) with ha
  have hb' : ∀ N, ∑ m ∈ Finset.range N, a m ^ 2 ≤ C ^ 2 * K := by
    intro N
    obtain ⟨w, hw1, hw2⟩ := hlin N a
    set S := ∑ m ∈ Finset.range N, a m ^ 2
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h1 : S = L w := by
      rw [hw1]; simp [S, sq, a]
    have h2 : S ≤ C * Nrm w := by
      rw [h1]; exact (le_abs_self _).trans (hb w)
    have h4 : S ^ 2 ≤ C ^ 2 * (K * S) := by
      calc S ^ 2 ≤ (C * Nrm w) ^ 2 := pow_le_pow_left₀ hS0 h2 2
        _ = C ^ 2 * Nrm w ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hw2 (sq_nonneg _)
    have hC' : 0 ≤ C ^ 2 * K := mul_nonneg (sq_nonneg _) hK0
    nlinarith
  have hsum : Summable (fun m => a m ^ 2) :=
    summable_of_sum_range_le (fun n => sq_nonneg _) hb'
  have h0 := hsum.tendsto_atTop_zero
  have h1 := (Real.continuous_sqrt.tendsto 0).comp h0
  simp only [Real.sqrt_zero] at h1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine h1.congr (fun m => ?_)
  simp [Real.sqrt_sq_eq_abs]

lemma scale_bound {X : Type*} [SMul ℝ X] (L : X → ℝ) (Nm : X → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hN0 : ∀ x, 0 ≤ Nm x) (hNs : ∀ (r : ℝ) x, Nm (r • x) = |r| * Nm x)
    (hLs : ∀ (r : ℝ) x, L (r • x) = r * L x) (key : ∀ x, Nm x < δ → |L x| < 1) :
    ∀ x, |L x| ≤ 2 / δ * Nm x := by
  intro x
  rcases (hN0 x).lt_or_eq with hpos | hzero
  · have ht0 : 0 < δ / (2 * Nm x) := by positivity
    have h1 := key ((δ / (2 * Nm x)) • x) (by
      rw [hNs, abs_of_pos ht0]
      have : δ / (2 * Nm x) * Nm x = δ / 2 := by
        field_simp
      linarith)
    rw [hLs, abs_mul, abs_of_pos ht0] at h1
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith
  · rw [← hzero, mul_zero]
    by_contra hne
    push Not at hne
    have h1 := key ((2 / |L x|) • x) (by rw [hNs, ← hzero, mul_zero]; exact hδ)
    rw [hLs, abs_mul, abs_of_pos (by positivity)] at h1
    rw [div_mul_cancel₀ _ hne.ne'] at h1
    norm_num at h1

open MO242028 OMA.S_mo_242028

noncomputable def NrmV (x : V (Set.univ : Set (E 2))) : ℝ :=
  ‖(((x : H (Set.univ : Set (E 2)) × DerivativeL2 (Set.univ : Set (E 2))).1 :
      FieldL2 (Set.univ : Set (E 2))))‖ +
    ‖(x : H (Set.univ : Set (E 2)) × DerivativeL2 (Set.univ : Set (E 2))).2‖

lemma NrmV_nonneg (x : V (Set.univ : Set (E 2))) : 0 ≤ NrmV x := by
  unfold NrmV; positivity

lemma NrmV_smul (t : ℝ) (x : V (Set.univ : Set (E 2))) : NrmV (t • x) = |t| * NrmV x := by
  unfold NrmV
  simp [norm_smul, mul_add]

noncomputable def phiV (x : V (Set.univ : Set (E 2))) :
    FieldL2 (Set.univ : Set (E 2)) × DerivativeL2 (Set.univ : Set (E 2)) :=
  (((x : H (Set.univ : Set (E 2)) × DerivativeL2 (Set.univ : Set (E 2))).1 :
      FieldL2 (Set.univ : Set (E 2))), (x : H (Set.univ : Set (E 2)) × DerivativeL2 (Set.univ : Set (E 2))).2)

lemma phiV_ind : Topology.IsInducing phiV :=
  (Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id).comp
      Topology.IsInducing.subtypeVal

lemma phiV_zero : phiV 0 = 0 := by
  simp [phiV]

lemma open_pre (ℓ : V (Set.univ : Set (E 2)) →L[ℝ] ℝ) :
    ∃ t, IsOpen t ∧ phiV ⁻¹' t = ℓ ⁻¹' Metric.ball 0 1 := by
  have hopen : IsOpen (ℓ ⁻¹' Metric.ball 0 1) := Metric.isOpen_ball.preimage ℓ.continuous
  exact phiV_ind.isOpen_iff.1 hopen

lemma lsmul (ℓ : V (Set.univ : Set (E 2)) →L[ℝ] ℝ) (r : ℝ) (x : V (Set.univ : Set (E 2))) :
    ℓ (r • x) = r * ℓ x := ℓ.map_smul r x

lemma bound_V (ℓ : V (Set.univ : Set (E 2)) →L[ℝ] ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x, |ℓ x| ≤ C * NrmV x := by
  have h := open_pre ℓ
  rcases h with ⟨t, h⟩
  rcases h with ⟨ht, hsub⟩
  have h0t : (0 : FieldL2 (Set.univ : Set (E 2)) × DerivativeL2 (Set.univ : Set (E 2))) ∈ t := by
    rw [← phiV_zero]
    show (0 : V (Set.univ : Set (E 2))) ∈ phiV ⁻¹' t
    rw [hsub]
    simp
  have hb := Metric.isOpen_iff.1 ht 0 h0t
  rcases hb with ⟨δ, hb⟩
  rcases hb with ⟨hδ, hball⟩
  have key : ∀ x, NrmV x < δ → |ℓ x| < 1 := by
    intro x hx
    have hx1 : phiV x ∈ Metric.ball 0 δ := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      unfold NrmV at hx
      constructor
      · have := norm_nonneg (x : H (Set.univ : Set (E 2)) × DerivativeL2 (Set.univ : Set (E 2))).2
        exact lt_of_le_of_lt (le_add_of_nonneg_right this) hx
      · have := norm_nonneg (((x : H (Set.univ : Set (E 2)) × DerivativeL2 (Set.univ : Set (E 2))).1 :
          FieldL2 (Set.univ : Set (E 2))))
        exact lt_of_le_of_lt (le_add_of_nonneg_left this) hx
    have := hball hx1
    have h3 : x ∈ ℓ ⁻¹' Metric.ball 0 1 := (Set.ext_iff.1 hsub x).1 this
    have h4 : ‖ℓ x‖ < 1 := mem_ball_zero_iff.1 h3
    rwa [Real.norm_eq_abs] at h4
  exact ⟨2 / δ, by positivity, scale_bound ℓ NrmV δ hδ NrmV_nonneg NrmV_smul (lsmul ℓ) key⟩

lemma hm1 (m : ℕ) : MemLp (fun x => fld (x - (m : ℝ) • e0)) 2
    (volume.restrict (Set.univ : Set (E 2))) :=
  memLp_tr fld fld_cont fld_hasCompactSupport _

lemma hm2 (m : ℕ) : MemLp (fun x => fderiv ℝ fld (x - (m : ℝ) • e0)) 2
    (volume.restrict (Set.univ : Set (E 2))) :=
  memLp_tr _ dfld_cont dfld_supp _

noncomputable def pElt (m : ℕ) :
    FieldL2 (Set.univ : Set (E 2)) × DerivativeL2 (Set.univ : Set (E 2)) :=
  ((hm1 m).toLp _, (hm2 m).toLp _)

lemma pElt_mem (m : ℕ) : pElt m ∈ testGraphs (Set.univ : Set (E 2)) := by
  refine ⟨fun x => fld (x - (m : ℝ) • e0), tr_test _, (hm1 m).coeFn_toLp, ?_⟩
  have : fderiv ℝ (fun x => fld (x - (m : ℝ) • e0)) =
      fun x => fderiv ℝ fld (x - (m : ℝ) • e0) := funext (fun x => fderiv_comp_sub _)
  rw [this]
  exact (hm2 m).coeFn_toLp

lemma pElt_H (m : ℕ) : (pElt m).1 ∈ H (Set.univ : Set (E 2)) :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨pElt m, pElt_mem m, rfl⟩)

noncomputable def uElt (m : ℕ) : V (Set.univ : Set (E 2)) :=
  ⟨(⟨(pElt m).1, pElt_H m⟩, (pElt m).2),
    Submodule.le_topologicalClosure _ (Submodule.subset_span (pElt_mem m))⟩

lemma ladd (ℓ : V (Set.univ : Set (E 2)) →L[ℝ] ℝ) (a b : V (Set.univ : Set (E 2))) :
    ℓ (a + b) = ℓ a + ℓ b := ℓ.map_add a b

lemma lzero (ℓ : V (Set.univ : Set (E 2)) →L[ℝ] ℝ) :
    ℓ 0 = 0 := ℓ.map_zero

noncomputable def wN (c : ℕ → ℝ) : ℕ → V (Set.univ : Set (E 2))
  | 0 => 0
  | N + 1 => wN c N + c N • uElt N

lemma wN_succ (c : ℕ → ℝ) (N : ℕ) : wN c (N + 1) = wN c N + c N • uElt N := rfl

lemma wN_zero (c : ℕ → ℝ) : wN c 0 = 0 := rfl

lemma lsum (ℓ : V (Set.univ : Set (E 2)) →L[ℝ] ℝ) (c : ℕ → ℝ) (N : ℕ) :
    ℓ (wN c N) = ∑ m ∈ Finset.range N, c m * ℓ (uElt m) := by
  induction N with
  | zero =>
    exact (congrArg ℓ (wN_zero c)).trans ((lzero ℓ).trans (Finset.sum_range_zero _).symm)
  | succ N ih =>
    have e1 : ℓ (wN c (N+1)) = ℓ (wN c N + c N • uElt N) := congrArg ℓ (wN_succ c N)
    have e2 := ladd ℓ (wN c N) (c N • uElt N)
    have e3 := lsmul ℓ (c N) (uElt N)
    have step : ℓ (wN c (N+1)) = ℓ (wN c N) + c N * ℓ (uElt N) :=
      e1.trans (e2.trans (congrArg (fun y => ℓ (wN c N) + y) e3))
    calc ℓ (wN c (N+1)) = ℓ (wN c N) + c N * ℓ (uElt N) := step
      _ = (∑ m ∈ Finset.range N, c m * ℓ (uElt m)) + c N * ℓ (uElt N) :=
          congrArg (fun y => y + c N * ℓ (uElt N)) ih
      _ = _ := (Finset.sum_range_succ _ N).symm

lemma coe_sum1 (c : ℕ → ℝ) (N : ℕ) :
    (((wN c N : V (Set.univ : Set (E 2))) :
      H (Set.univ : Set (E 2)) × DerivativeL2 (Set.univ : Set (E 2))).1 :
        FieldL2 (Set.univ : Set (E 2))) = ∑ m ∈ Finset.range N, c m • (hm1 m).toLp _ := by
  induction N with
  | zero => rw [Finset.sum_range_zero]; rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

lemma coe_sum2 (c : ℕ → ℝ) (N : ℕ) :
    ((wN c N : V (Set.univ : Set (E 2))) :
      H (Set.univ : Set (E 2)) × DerivativeL2 (Set.univ : Set (E 2))).2 =
        ∑ m ∈ Finset.range N, c m • (hm2 m).toLp _ := by
  induction N with
  | zero => rw [Finset.sum_range_zero]; rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

lemma NrmV_sum (c : ℕ → ℝ) (N : ℕ) :
    NrmV (wN c N) ^ 2 ≤
      2 * ((eLpNorm fld 2 volume).toReal ^ 2 + (eLpNorm (fderiv ℝ fld) 2 volume).toReal ^ 2) *
        ∑ m ∈ Finset.range N, c m ^ 2 := by
  unfold NrmV
  rw [coe_sum1, coe_sum2]
  have b1 := sum_bound fld fld_cont fld_hasCompactSupport fld_small hm1 (Finset.range N) c
  have b2 := sum_bound _ dfld_cont dfld_supp dfld_small hm2 (Finset.range N) c
  have hS : 0 ≤ ∑ m ∈ Finset.range N, c m ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  set a := ‖∑ m ∈ Finset.range N, c m • (hm1 m).toLp _‖
  set b := ‖∑ m ∈ Finset.range N, c m • (hm2 m).toLp _‖
  nlinarith [sq_nonneg (a - b)]

lemma uElt_weak : ∀ ℓ : V (Set.univ : Set (E 2)) →L[ℝ] ℝ,
    Filter.Tendsto (fun m => ℓ (uElt m)) Filter.atTop (nhds (ℓ 0)) := by
  intro ℓ
  rw [lzero]
  have hb := bound_V ℓ
  rcases hb with ⟨C, hb⟩
  rcases hb with ⟨hC, hb⟩
  refine weak_core uElt ℓ NrmV C
    (2 * ((eLpNorm fld 2 volume).toReal ^ 2 + (eLpNorm (fderiv ℝ fld) 2 volume).toReal ^ 2))
    (by positivity) hC (fun N c => ?_) NrmV_nonneg hb
  exact ⟨wN c N, lsum ℓ c N, NrmV_sum c N⟩

lemma uElt_norm (m : ℕ) :
    ‖((uElt m : H (Set.univ : Set (E 2)) × DerivativeL2 (Set.univ : Set (E 2))).1 :
      FieldL2 (Set.univ : Set (E 2)))‖ = (eLpNorm fld 2 volume).toReal := by
  change ‖(hm1 m).toLp _‖ = _
  rw [Lp.norm_toLp, eLpNorm_tr fld fld_cont]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242028.main) := by
  intro hmain
  have hopen : IsOpen (Set.univ : Set (E 2)) := isOpen_univ
  have hfr : HasContDiffFrontier (Set.univ : Set (E 2)) 2 := by
    intro x hx; simp at hx
  have h := hmain 2 (Set.univ : Set (E 2)) 2 hopen le_rfl hfr uElt 0 uElt_weak
  rcases h with ⟨s, h⟩
  rcases h with ⟨_, hs⟩
  have h2 := (continuous_subtype_val.tendsto _).comp hs
  have h3 : Filter.Tendsto (fun m => ((uElt (s m) : H (Set.univ : Set (E 2)) ×
      DerivativeL2 (Set.univ : Set (E 2))).1 : FieldL2 (Set.univ : Set (E 2))))
      Filter.atTop (nhds 0) := h2
  have h4 := (tendsto_zero_iff_norm_tendsto_zero.1 h3)
  simp only [uElt_norm] at h4
  have := tendsto_nhds_unique tendsto_const_nhds h4
  linarith [fld_eLpNorm_pos]
