import OMAStatements.S_mo_479441

/-!
Proof of mo-479441.

Per Fourier mode, the left Riemann sums of the Wiener integral are centred Gaussians (independent
Brownian increments); they are Cauchy in `L²`, so the integral exists, and its law is the limit of the
Gaussian laws (characteristic functions), with variance `∫_0^t ⟨n⟩^{-2} ∂_s(ρ_s(n)²) ds = ρ_t(n)²/⟨n⟩²`
(`ρ_s(n) = 0` for small `s` since `⟨n⟩ ≥ 1` and `ρ` has bounded support). The coordinates are
independent because each is a.s. a measurable function of its own Brownian path, so their joint law is
the product measure, which is the image of `ϑ` under the diagonal multiplier `ρ_t(D)`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OMAProof479441

open OMA.S_mo_479441

lemma hasLaw_sum_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (D : ℕ → Ω → ℝ) (δ : ℝ≥0) (hD : ∀ l, HasLaw (D l) (gaussianReal 0 δ) P)
    (hind : iIndepFun D P) (c : ℕ → ℝ) (n : ℕ) :
    HasLaw (fun ω => ∑ l ∈ Finset.range n, c l * D l ω)
      (gaussianReal 0 (Real.toNNReal (∑ l ∈ Finset.range n, c l ^ 2 * δ))) P := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Real.toNNReal_zero, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (ae_of_all _ fun _ => rfl)
  | succ n ih =>
    have hE : iIndepFun (fun l ω => c l * D l ω) P :=
      hind.comp (fun l x => c l * x) (fun l => measurable_const_mul _)
    have hmeas : ∀ l, AEMeasurable (fun ω => c l * D l ω) P :=
      fun l => (hD l).aemeasurable.const_mul _
    have hindep := hE.indepFun_finsetSum_of_notMem₀ hmeas (s := Finset.range n) (i := n) (by simp)
    have h1 : P.map (∑ j ∈ Finset.range n, fun ω => c j * D j ω) =
        gaussianReal 0 (Real.toNNReal (∑ l ∈ Finset.range n, c l ^ 2 * δ)) := by
      have : (∑ j ∈ Finset.range n, fun ω => c j * D j ω) =
          fun ω => ∑ l ∈ Finset.range n, c l * D l ω := by
        ext ω; simp [Finset.sum_apply]
      rw [this]; exact ih.map_eq
    have h2 := (gaussianReal_const_mul (hD n) (c n)).map_eq
    rw [mul_zero] at h2
    have h3 := gaussianReal_add_gaussianReal_of_indepFun hindep h1 h2
    have hfun : (∑ j ∈ Finset.range n, fun ω => c j * D j ω) + (fun ω => c n * D n ω) =
        fun ω => ∑ l ∈ Finset.range (n + 1), c l * D l ω := by
      ext ω; simp [Finset.sum_apply, Finset.sum_range_succ]
    rw [hfun] at h3
    refine ⟨?_, ?_⟩
    · exact Finset.aemeasurable_fun_sum _ (fun l _ => hmeas l)
    · rw [h3]
      congr 1
      · simp
      · rw [Finset.sum_range_succ, Real.toNNReal_add (Finset.sum_nonneg fun _ _ => by positivity)
          (by positivity)]
        congr 1
        ext
        rw [Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ c n ^ 2 * δ), NNReal.coe_mul,
          NNReal.coe_mk]

noncomputable def gridSum {Ω : Type*} (c : ℕ → ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (M : ℕ)
    (ω : Ω) : ℝ :=
  ∑ l ∈ Finset.range M, c l * (B (((l : ℝ≥0) + 1) * t / M) ω - B ((l : ℝ≥0) * t / M) ω)

lemma gridSum_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (c : ℕ → ℝ) (t : ℝ≥0) (M : ℕ) :
    HasLaw (gridSum c B t M)
      (gaussianReal 0 (Real.toNNReal (∑ l ∈ Finset.range M, c l ^ 2 * ((t / M : ℝ≥0) : ℝ)))) P := by
  let τ : ℕ → ℝ≥0 := fun l => (l : ℝ≥0) * t / M
  have hτ : Monotone τ := by
    intro a b hab
    simp only [τ]
    gcongr
  have hind := (hasIndepIncrements_iff_nat.mp hB.hasIndepIncrements) τ hτ
  have hD : ∀ l, HasLaw (fun ω => B (τ (l + 1)) ω - B (τ l) ω) (gaussianReal 0 (t / M)) P := by
    intro l
    have h := hB.hasLaw_sub (τ (l + 1)) (τ l)
    have e : nndist ((τ (l + 1) : ℝ≥0) : ℝ) ((τ l : ℝ≥0) : ℝ) = t / M := by
      apply NNReal.eq
      rw [coe_nndist, Real.dist_eq]
      simp only [τ, Nat.cast_add, Nat.cast_one, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add,
        NNReal.coe_natCast, NNReal.coe_one]
      rw [show ((l : ℝ) + 1) * t / M - l * t / M = t / M by ring]
      exact abs_of_nonneg (by positivity)
    convert h using 2 <;> first | rfl | exact e.symm
  have := hasLaw_sum_gaussian _ (t / M) hD hind c M
  have hfun : (fun ω => ∑ l ∈ Finset.range M, c l * (B (τ (l + 1)) ω - B (τ l) ω)) =
      gridSum c B t M := by
    ext ω
    simp only [gridSum, τ, Nat.cast_add, Nat.cast_one]
  rw [hfun] at this
  exact this

lemma hasLaw_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : ℕ → Ω → ℝ) (Y : Ω → ℝ) (v : ℕ → ℝ≥0) (w : ℝ≥0)
    (hS : ∀ N, HasLaw (S N) (gaussianReal 0 (v N)) P)
    (hv : Tendsto (fun N => (v N : ℝ)) atTop (nhds (w : ℝ)))
    (hY : TendstoInMeasure P S atTop Y) : HasLaw Y (gaussianReal 0 w) P := by
  have hYm : AEMeasurable Y P := hY.aemeasurable (fun N => (hS N).aemeasurable)
  obtain ⟨ns, hns, hae⟩ := hY.exists_seq_tendsto_ae
  refine ⟨hYm, Measure.ext_of_charFun (funext fun ξ => ?_)⟩
  have hc : ∀ (X : Ω → ℝ), AEMeasurable X P →
      charFun (P.map X) ξ = ∫ ω, Complex.exp (ξ * X ω * Complex.I) ∂P := by
    intro X hX
    rw [charFun_apply_real, integral_map hX (by fun_prop)]
  have h1 : Tendsto (fun j => ∫ ω, Complex.exp (ξ * S (ns j) ω * Complex.I) ∂P) atTop
      (nhds (∫ ω, Complex.exp (ξ * Y ω * Complex.I) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const _) ?_ ?_
    · intro j
      exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (ξ * x * Complex.I)).comp_aestronglyMeasurable
        (hS (ns j)).aemeasurable.aestronglyMeasurable
    · intro j
      refine ae_of_all _ fun ω => ?_
      rw [show (ξ : ℂ) * S (ns j) ω = ((ξ * S (ns j) ω : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hae] with ω hω
      exact ((by fun_prop : Continuous fun x : ℝ => Complex.exp (ξ * x * Complex.I)).tendsto _).comp hω
  have h2 : Tendsto (fun j => ∫ ω, Complex.exp (ξ * S (ns j) ω * Complex.I) ∂P) atTop
      (nhds (charFun (gaussianReal 0 w) ξ)) := by
    have e : ∀ j, ∫ ω, Complex.exp (ξ * S (ns j) ω * Complex.I) ∂P =
        Complex.exp (ξ * ((0:ℝ) : ℂ) * Complex.I - ((v (ns j) : ℝ) : ℂ) * ξ ^ 2 / 2) := by
      intro j
      rw [← hc _ (hS (ns j)).aemeasurable, (hS (ns j)).map_eq, charFun_gaussianReal]
    simp_rw [e]
    rw [charFun_gaussianReal]
    refine ((Complex.continuous_exp).tendsto _).comp ?_
    refine tendsto_const_nhds.sub ?_
    refine Tendsto.div_const (Tendsto.mul_const _ ?_) _
    exact (Complex.continuous_ofReal.tendsto _).comp (hv.comp hns.tendsto_atTop)
  rw [hc Y hYm]
  exact tendsto_nhds_unique h1 h2

lemma exists_measurable_rep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (c : ℕ → ℕ → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (Y : Ω → ℝ)
    (hY : TendstoInMeasure P (fun N => gridSum (c N) B t N) atTop Y) :
    ∃ g : (ℝ≥0 → ℝ) → ℝ, Measurable g ∧ Y =ᵐ[P] fun ω => g (fun s => B s ω) := by
  obtain ⟨ns, -, hae⟩ := hY.exists_seq_tendsto_ae
  let R : ℕ → (ℝ≥0 → ℝ) → ℝ := fun N γ => ∑ l ∈ Finset.range N,
    c N l * (γ (((l : ℝ≥0) + 1) * t / N) - γ ((l : ℝ≥0) * t / N))
  have hR : ∀ N, Measurable (R N) := by
    intro N
    simp only [R]
    fun_prop
  refine ⟨fun γ => limUnder atTop (fun j => R (ns j) γ), ?_, ?_⟩
  · exact (StronglyMeasurable.limUnder (fun j => (hR (ns j)).stronglyMeasurable)).measurable
  · filter_upwards [hae] with ω hω
    exact hω.limUnder_eq.symm

lemma sum_range_mul_reindex (F : ℕ → ℝ) (N K : ℕ) :
    ∑ l ∈ Finset.range (N * K), F l = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range K, F (i * K + j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma gridSum_refine {Ω : Type*} (c : ℕ → ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (N K : ℕ) (hK : 0 < K)
    (ω : Ω) : gridSum c B t N ω = gridSum (fun l => c (l / K)) B t (N * K) ω := by
  unfold gridSum
  rw [sum_range_mul_reindex]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hK' : (K : ℝ≥0) ≠ 0 := by exact_mod_cast hK.ne'
  let G : ℕ → ℝ := fun j => B (((i * K + j : ℕ) : ℝ≥0) * t / ((N * K : ℕ) : ℝ≥0)) ω
  have htel := Finset.sum_range_sub G K
  have hterm : ∀ j ∈ Finset.range K, (fun l => c (l / K)) (i * K + j) *
      (B ((((i * K + j : ℕ) : ℝ≥0) + 1) * t / ((N * K : ℕ) : ℝ≥0)) ω -
        B (((i * K + j : ℕ) : ℝ≥0) * t / ((N * K : ℕ) : ℝ≥0)) ω) = c i * (G (j + 1) - G j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hdiv : (i * K + j) / K = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hj, zero_add]
    simp only [G, hdiv]
    congr 3
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, htel]
  congr 1
  simp only [G]
  congr 2
  · push_cast
    rw [show ((i : ℝ≥0) * K + K) * t / (N * K) = (((i : ℝ≥0) + 1) * t) * K / (N * K) by ring,
      mul_div_mul_right _ _ hK']
  · push_cast
    rw [show ((i : ℝ≥0) * K + 0) * t / (N * K) = ((i : ℝ≥0) * t) * K / (N * K) by ring,
      mul_div_mul_right _ _ hK']

lemma gridSum_sub {Ω : Type*} (c c' : ℕ → ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (M : ℕ) (ω : Ω) :
    gridSum c B t M ω - gridSum c' B t M ω = gridSum (fun l => c l - c' l) B t M ω := by
  unfold gridSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => by ring

lemma eLpNorm_two_of_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {V : ℝ≥0} (h : HasLaw X (gaussianReal 0 V) P) :
    eLpNorm X 2 P = ENNReal.ofReal (Real.sqrt V) := by
  have hX := h.aemeasurable
  rw [show X = id ∘ X from rfl, ← eLpNorm_map_measure aestronglyMeasurable_id hX, h.map_eq]
  have hm : MemLp id 2 (gaussianReal 0 V) := by
    have := memLp_id_gaussianReal (μ := 0) (v := V) 2
    exact_mod_cast this
  rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  have hvar := variance_id_gaussianReal (μ := 0) (v := V)
  rw [variance_eq_integral aemeasurable_id] at hvar
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at hvar
  have e : ∀ x : ℝ, ‖x‖ ^ (ENNReal.toReal 2) = x ^ 2 := by
    intro x
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  simp only [id_eq]
  rw [show (∫ a : ℝ, ‖a‖ ^ ENNReal.toReal 2 ∂gaussianReal 0 V) = V by simp_rw [e]; exact hvar]
  rw [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]

lemma nat_div_bounds (l n : ℕ) (hn : 0 < n) :
    ((l / n : ℕ) : ℝ) ≤ (l : ℝ) / n ∧ (l : ℝ) / n < ((l / n : ℕ) : ℝ) + 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [le_div_iff₀ hn']; exact_mod_cast Nat.div_mul_le_self l n
  · rw [div_lt_iff₀ hn', add_mul, one_mul]; exact_mod_cast Nat.lt_div_mul_add hn

lemma grid_point_close (l m n : ℕ) (hm : 0 < m) (hn : 0 < n) (T : ℝ) (hT : 0 ≤ T) :
    |((l / n : ℕ) : ℝ) * T / m - (l : ℝ) * T / (m * n)| ≤ T / m := by
  obtain ⟨h1, h2⟩ := nat_div_bounds l n hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : ((l / n : ℕ) : ℝ) * T / m - (l : ℝ) * T / (m * n) =
      (((l / n : ℕ) : ℝ) - l / n) * (T / m) := by
    field_simp
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ T / m)]
  have : |((l / n : ℕ) : ℝ) - l / n| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  calc _ ≤ 1 * (T / m) := by gcongr
    _ = T / m := one_mul _

lemma grid_point_mem (l m n : ℕ) (hm : 0 < m) (hl : l < m * n) (T : ℝ) (hT : 0 ≤ T) :
    ((l / n : ℕ) : ℝ) * T / m ∈ Set.Icc 0 T := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hq : l / n < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hl)
  have hq' : ((l / n : ℕ) : ℝ) ≤ m := by exact_mod_cast hq.le
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hm']
  calc ((l / n : ℕ) : ℝ) * T ≤ m * T := by gcongr
    _ = T * m := mul_comm _ _

lemma exists_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (f : ℝ → ℝ) (t : ℝ≥0)
    (hf : ContinuousOn f (Set.Icc 0 t)) :
    ∃ Y : Ω → ℝ, TendstoInMeasure P
      (fun N : ℕ => gridSum (fun i => f ((i : ℝ) * t / (N : ℝ))) B t N) atTop Y := by
  set S : ℕ → Ω → ℝ := fun N => gridSum (fun i => f ((i : ℝ) * t / (N : ℝ))) B t N with hS
  have hmem : ∀ N, MemLp (S N) 2 P := fun N => (gridSum_law hB _ t N).hasGaussianLaw.memLp_two
  let F : ℕ → Lp ℝ 2 P := fun N => (hmem N).toLp (S N)
  have hdist : ∀ m n, 0 < m → 0 < n → dist (F m) (F n) = Real.sqrt (∑ l ∈ Finset.range (m * n),
      (f (((l / n : ℕ) : ℝ) * t / m) - f (((l / m : ℕ) : ℝ) * t / n)) ^ 2 *
        ((t / (m * n : ℕ) : ℝ≥0) : ℝ)) := by
    intro m n hm hn
    have hsub : S m - S n = gridSum (fun l => f (((l / n : ℕ) : ℝ) * t / m) -
        f (((l / m : ℕ) : ℝ) * t / n)) B t (m * n) := by
      funext ω
      simp only [Pi.sub_apply, S]
      rw [gridSum_refine _ B t m n hn ω, gridSum_refine _ B t n m hm ω, Nat.mul_comm n m,
        gridSum_sub]
    rw [dist_eq_norm]
    simp only [F]
    rw [← MemLp.toLp_sub, Lp.norm_toLp, hsub, eLpNorm_two_of_gaussian (gridSum_law hB _ t _)]
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => by positivity)]
  have hcauchy : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
    rw [Metric.uniformContinuousOn_iff] at huc
    set η := ε / (Real.sqrt t + 1) with hη
    have hηpos : 0 < η := by positivity
    obtain ⟨δ, hδ, hδf⟩ := huc η hηpos
    obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * t / δ)
    refine ⟨N0 + 1, fun m hm n hn => ?_⟩
    have hm0 : 0 < m := by omega
    have hn0 : 0 < n := by omega
    have hmR : (N0 : ℝ) ≤ m := by exact_mod_cast (by omega : N0 ≤ m)
    have hnR : (N0 : ℝ) ≤ n := by exact_mod_cast (by omega : N0 ≤ n)
    have hN0pos : (0 : ℝ) < N0 := lt_of_le_of_lt (by positivity) hN0
    rw [hdist m n hm0 hn0]
    have ht0 : (0 : ℝ) ≤ t := t.2
    set Δ : ℝ := ((t / (m * n : ℕ) : ℝ≥0) : ℝ) with hΔ
    have hbound : ∀ l ∈ Finset.range (m * n),
        (f (((l / n : ℕ) : ℝ) * t / m) - f (((l / m : ℕ) : ℝ) * t / n)) ^ 2 * Δ ≤ η ^ 2 * Δ := by
      intro l hl
      rw [Finset.mem_range] at hl
      have hΔ0 : 0 ≤ Δ := by positivity
      refine mul_le_mul_of_nonneg_right ?_ hΔ0
      have ha := grid_point_mem l m n hm0 hl t ht0
      have hb := grid_point_mem l n m hn0 (by rwa [Nat.mul_comm]) t ht0
      have hca := grid_point_close l m n hm0 hn0 t ht0
      have hcb := grid_point_close l n m hn0 hm0 t ht0
      have hclose : dist (((l / n : ℕ) : ℝ) * t / m) (((l / m : ℕ) : ℝ) * t / n) < δ := by
        rw [Real.dist_eq]
        have e : (l : ℝ) * t / (n * m) = (l : ℝ) * t / (m * n) := by rw [mul_comm (n : ℝ)]
        rw [e] at hcb
        have h1 : t / (m : ℝ) ≤ t / N0 := div_le_div_of_nonneg_left ht0 hN0pos hmR
        have h2 : t / (n : ℝ) ≤ t / N0 := div_le_div_of_nonneg_left ht0 hN0pos hnR
        have h3 : 2 * (t / (N0 : ℝ)) < δ := by
          rw [div_lt_iff₀ hδ] at hN0
          rw [mul_div_assoc', div_lt_iff₀ hN0pos]
          linarith
        calc |((l / n : ℕ) : ℝ) * t / m - ((l / m : ℕ) : ℝ) * t / n|
            ≤ |((l / n : ℕ) : ℝ) * t / m - (l : ℝ) * t / (m * n)| +
              |(l : ℝ) * t / (m * n) - ((l / m : ℕ) : ℝ) * t / n| := abs_sub_le _ _ _
          _ = |((l / n : ℕ) : ℝ) * t / m - (l : ℝ) * t / (m * n)| +
              |((l / m : ℕ) : ℝ) * t / n - (l : ℝ) * t / (m * n)| := by
                rw [abs_sub_comm ((l : ℝ) * t / (m * n))]
          _ < δ := by linarith
      have := hδf _ ha _ hb hclose
      rw [Real.dist_eq] at this
      exact sq_le_sq' (by linarith [(abs_lt.mp this).1]) (by linarith [(abs_lt.mp this).2])
    have hsum := Finset.sum_le_sum hbound
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hΔe : ((m * n : ℕ) : ℝ) * (η ^ 2 * Δ) = η ^ 2 * t := by
      have hmn : ((m * n : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [hΔ, NNReal.coe_div, NNReal.coe_natCast]
      field_simp
    calc Real.sqrt _ ≤ Real.sqrt (η ^ 2 * t) := Real.sqrt_le_sqrt (hsum.trans hΔe.le)
      _ = η * Real.sqrt t := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hηpos.le]
      _ < ε := by
        rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg (t : ℝ)]
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨G, ?_⟩
  exact (tendstoInMeasure_of_tendsto_Lp hG).congr_left (fun N => (hmem N).coeFn_toLp)

lemma riemann_deriv (h h' : ℝ → ℝ) (T : ℝ) (hT : 0 < T) (hd : ∀ s, HasDerivAt h (h' s) s)
    (hc : ContinuousOn h' (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, h' ((i : ℝ) * T / N) * (T / N)) atTop
      (nhds (h T - h 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff] at huc
  set η := ε / (T + 1) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδf⟩ := huc η hη
  obtain ⟨N0, hN0⟩ := exists_nat_gt (T / δ)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hNR : (0:ℝ) < N := by exact_mod_cast hNpos
  have hN0pos : (0:ℝ) < N0 := lt_of_le_of_lt (by positivity) hN0
  have hNN0 : (N0 : ℝ) ≤ N := by exact_mod_cast (by omega : N0 ≤ N)
  set Δ := T / N with hΔdef
  have hΔ : 0 < Δ := by positivity
  have hΔδ : Δ < δ := by
    calc Δ = T / N := rfl
      _ ≤ T / N0 := div_le_div_of_nonneg_left hT.le hN0pos hNN0
      _ < δ := by
        rw [div_lt_iff₀ hN0pos]
        rw [div_lt_iff₀ hδ] at hN0
        linarith
  have htel : h T - h 0 = ∑ i ∈ Finset.range N,
      (h (((i + 1 : ℕ) : ℝ) * T / N) - h ((i : ℝ) * T / N)) := by
    rw [Finset.sum_range_sub (fun i : ℕ => h ((i : ℝ) * T / N))]
    simp only [Nat.cast_zero, zero_mul, zero_div]
    rw [mul_div_cancel_left₀ T hNR.ne']
  have hstep : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) * T / N = (i : ℝ) * T / N + Δ := by
    intro i
    simp only [hΔdef]
    push_cast
    ring
  rw [Real.dist_eq, htel, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ Finset.range N, (h' ((i : ℝ) * T / N) * (T / N) -
        (h (((i + 1 : ℕ) : ℝ) * T / N) - h ((i : ℝ) * T / N)))|
      ≤ ∑ i ∈ Finset.range N, |h' ((i : ℝ) * T / N) * (T / N) -
        (h (((i + 1 : ℕ) : ℝ) * T / N) - h ((i : ℝ) * T / N))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range N, η * Δ := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast (Finset.mem_range.mp hi)
        have hlt : (i : ℝ) * T / N < ((i + 1 : ℕ) : ℝ) * T / N := by
          rw [hstep]; linarith
        obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope h h' hlt
          (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
        rw [hstep i] at e hξ
        rw [hstep i]
        have he : h ((i : ℝ) * T / N + Δ) - h ((i : ℝ) * T / N) = h' ξ * Δ := by
          rw [e]
          field_simp
          ring
        rw [he, ← hΔdef, ← sub_mul, abs_mul, abs_of_pos hΔ]
        refine mul_le_mul_of_nonneg_right ?_ hΔ.le
        have hiT : (i : ℝ) * T / N + Δ ≤ T := by
          rw [← hstep, div_le_iff₀ hNR]
          push_cast
          nlinarith
        have hmem1 : (i : ℝ) * T / N ∈ Set.Icc 0 T := ⟨by positivity, by linarith⟩
        have hmem2 : ξ ∈ Set.Icc 0 T :=
          ⟨le_trans (by positivity) hξ.1.le, le_trans hξ.2.le hiT⟩
        have hdξ : dist ((i : ℝ) * T / N) ξ < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hξ.1])]
          linarith [hξ.2]
        have := hδf _ hmem1 _ hmem2 hdξ
        rw [Real.dist_eq] at this
        exact this.le
    _ = N * (η * Δ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = η * T := by
        simp only [hΔdef]
        field_simp
    _ < ε := by
        rw [hηdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

lemma rho_facts {d : ℕ} (ρ : ℝ → ℝ) (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (Set.Ici 0))
    (R : ℝ) (hR : ∀ r, R ≤ r → ρ r = 0) (hρ0 : ρ 0 = 1)
    (hσ : ∀ s : ℝ, 0 < s → ∀ x : Fin d → ℝ, 0 ≤ 2 * rhoDot ρ s x * rhoT ρ s x)
    (x : Fin d → ℝ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ 1 h ∧ h 0 = 0 ∧
      (∀ s, 0 < s → h s = (rhoT ρ s x) ^ 2 / (bracket x) ^ 2) ∧
      ∀ s, 0 ≤ s → ((bracket x)⁻¹ * sigmaT ρ s x) ^ 2 = deriv h s := by
  set a := bracket x with ha_def
  have ha1 : 1 ≤ a := by
    have h1 : (1:ℝ) ≤ 1 + ∑ i, x i ^ 2 := by
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (x i))
      linarith
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  have ha : 0 < a := by linarith
  have hRpos : 0 < R := by
    by_contra hneg
    have := hR 0 (not_lt.mp hneg)
    rw [hρ0] at this
    exact one_ne_zero this
  set s0 := a / R with hs0
  have hs0pos : 0 < s0 := by positivity
  have hzero : ∀ s, 0 < s → s < s0 → ρ (a / s) = 0 := by
    intro s hs hss
    apply hR
    rw [le_div_iff₀ hs]
    rw [hs0, lt_div_iff₀ hRpos] at hss
    linarith
  let g : ℝ → ℝ := fun s => ρ (a / s)
  have hg_eq : ∀ s, rhoT ρ s x = g s := fun s => rfl
  let h : ℝ → ℝ := fun s => if 0 < s then (g s) ^ 2 / a ^ 2 else 0
  have hρs : ∀ s, 0 < s → ContDiffAt ℝ 1 ρ (a / s) := by
    intro s hs
    exact (hρ.contDiffAt (Ici_mem_nhds (by positivity))).of_le (by exact_mod_cast le_top)
  have hgs : ∀ s, 0 < s → ContDiffAt ℝ 1 g s := by
    intro s hs
    exact (hρs s hs).comp s (contDiffAt_const.div contDiffAt_id hs.ne')
  have hnear0 : ∀ s, s < s0 → h =ᶠ[nhds s] fun _ => 0 := by
    intro s hs
    filter_upwards [Iio_mem_nhds hs] with u hu
    by_cases hu0 : 0 < u
    · simp only [h, g, if_pos hu0, hzero u hu0 hu]
      ring
    · simp only [h, if_neg hu0]
  have hpos_ev : ∀ s, 0 < s → h =ᶠ[nhds s] fun u => (g u) ^ 2 / a ^ 2 := by
    intro s hs
    filter_upwards [Ioi_mem_nhds hs] with u hu
    simp only [h, if_pos (show 0 < u from hu)]
  have hcd : ContDiff ℝ 1 h := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : 0 < s
    · exact (((hgs s hs).pow 2).div_const _).congr_of_eventuallyEq (hpos_ev s hs)
    · exact contDiffAt_const.congr_of_eventuallyEq (hnear0 s (by linarith))
  refine ⟨h, hcd, by simp [h], fun s hs => by simp [h, hs, hg_eq], fun s hs => ?_⟩
  rcases hs.lt_or_eq with hs | hs
  · have hgd : DifferentiableAt ℝ g s := (hgs s hs).differentiableAt one_ne_zero
    rw [(hpos_ev s hs).deriv_eq]
    have h2 : deriv (fun u => g u ^ 2 / a ^ 2) s = (deriv g s * g s + g s * deriv g s) / a ^ 2 := by
      have h3 := ((hgd.hasDerivAt.mul hgd.hasDerivAt).div_const (a ^ 2)).deriv
      have e : (fun u => g u ^ 2 / a ^ 2) = fun u => (g * g) u / a ^ 2 := by
        funext u
        simp only [Pi.mul_apply, sq]
      rw [e]
      exact h3
    rw [h2]
    have hQ := hσ s hs x
    simp only [sigmaT, rhoDot, hg_eq] at hQ ⊢
    rw [mul_pow, Real.sq_sqrt hQ]
    field_simp
    ring
  · subst hs
    rw [(hnear0 0 hs0pos).deriv_eq, deriv_const]
    have hnd : ¬ DifferentiableAt ℝ g 0 := by
      intro hd
      have hc : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
        hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hg0 : g 0 = 1 := by simp only [g, div_zero, hρ0]
      rw [hg0] at hc
      have hev : g =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhdsGT hs0pos] with u hu
        exact hzero u hu.1 hu.2
      have := tendsto_nhds_unique (hc.congr' hev) tendsto_const_nhds
      exact one_ne_zero this
    have hd0 : rhoDot ρ 0 x = 0 := by
      simp only [rhoDot, hg_eq]
      exact deriv_zero_of_not_differentiableAt hnd
    simp only [sigmaT, hd0, mul_zero, zero_mul, Real.sqrt_zero]
    ring

lemma mode_facts {d : ℕ} (L : ℝ) (ρ : ℝ → ℝ) (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (Set.Ici 0))
    (R : ℝ) (hR : ∀ r, R ≤ r → ρ r = 0) (hρ0 : ρ 0 = 1)
    (hσ : ∀ s : ℝ, 0 < s → ∀ x : Fin d → ℝ, 0 ≤ 2 * rhoDot ρ s x * rhoT ρ s x)
    (t : ℝ≥0) (ht : 0 < t) (k : Fin d → ℤ) :
    ContinuousOn (integrand L ρ k) (Set.Icc 0 t) ∧
      Tendsto (fun N : ℕ => ∑ l ∈ Finset.range N,
        (integrand L ρ k ((l : ℝ) * t / (N : ℝ))) ^ 2 * ((t / N : ℝ≥0) : ℝ)) atTop
        (nhds ((rhoT ρ t (freq L k)) ^ 2 / (bracket (freq L k)) ^ 2)) := by
  obtain ⟨h, hh, h0, hpos, hsq⟩ := rho_facts ρ hρ R hR hρ0 hσ (freq L k)
  have hbr : 0 < bracket (freq L k) := by
    unfold bracket
    apply Real.sqrt_pos.mpr
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (freq L k i))
    linarith
  have hint : ∀ s, 0 ≤ s → integrand L ρ k s = Real.sqrt (deriv h s) := by
    intro s hs
    rw [← hsq s hs, Real.sqrt_sq]
    · rfl
    · exact mul_nonneg (inv_nonneg.mpr hbr.le) (Real.sqrt_nonneg _)
  have hcont : Continuous (deriv h) := hh.continuous_deriv le_rfl
  refine ⟨?_, ?_⟩
  · refine (hcont.sqrt.continuousOn).congr fun s hs => hint s hs.1
  · have htR : (0 : ℝ) < t := by exact_mod_cast ht
    have hR' := riemann_deriv h (deriv h) t htR
      (fun s => ((hh.differentiable one_ne_zero) s).hasDerivAt) hcont.continuousOn
    rw [h0, sub_zero, hpos t htR] at hR'
    refine hR'.congr fun N => Finset.sum_congr rfl fun l _ => ?_
    have hnn : (0 : ℝ) ≤ (l : ℝ) * t / (N : ℝ) := by positivity
    rw [← hsq _ hnn, NNReal.coe_div, NNReal.coe_natCast]
    rfl

end OMAProof479441

open OMAProof479441

theorem OMA.solution : type_of% @OMA.S_mo_479441.main := by
  intro d L hL ρ hρ hρpos hR hρ0 hσ t ht Ω _ P _ β hβ hind
  obtain ⟨R, hR⟩ := hR
  have hmode := fun k => mode_facts L ρ hρ R hR hρ0 hσ t ht k
  refine ⟨?_, ?_⟩
  · choose Y hY using fun k =>
      exists_limit (hβ k).toIsPreBrownianReal (OMA.S_mo_479441.integrand L ρ k) t (hmode k).1
    exact ⟨Y, fun k => hY k⟩
  · intro Y hY
    set w : (Fin d → ℤ) → ℝ≥0 := fun k =>
      Real.toNNReal ((OMA.S_mo_479441.rhoT ρ t (OMA.S_mo_479441.freq L k)) ^ 2 /
        (OMA.S_mo_479441.bracket (OMA.S_mo_479441.freq L k)) ^ 2) with hw_def
    have hw : ∀ k, (w k : ℝ) = (OMA.S_mo_479441.rhoT ρ t (OMA.S_mo_479441.freq L k)) ^ 2 /
        (OMA.S_mo_479441.bracket (OMA.S_mo_479441.freq L k)) ^ 2 := by
      intro k
      simp only [hw_def]
      exact Real.coe_toNNReal _ (by positivity)
    have hlaw : ∀ k, HasLaw (Y k) (gaussianReal 0 (w k)) P := by
      intro k
      refine hasLaw_of_tendstoInMeasure _ (Y k) _ (w k)
        (fun N => gridSum_law (hβ k).toIsPreBrownianReal _ t N) ?_ (hY k)
      rw [hw k]
      refine (hmode k).2.congr fun N => ?_
      rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => by positivity)]
    choose g hg hYg using fun k => exists_measurable_rep
      (fun N i => OMA.S_mo_479441.integrand L ρ k ((i : ℝ) * t / (N : ℝ))) (β k) t (Y k) (hY k)
    have hindY : iIndepFun Y P := by
      have h1 := hind.comp (fun k => g k) hg
      exact (iIndepFun_congr (fun k => (hYg k).symm)).1 h1
    have hmeas : AEMeasurable (fun ω k => Y k ω) P :=
      aemeasurable_pi_lambda _ (fun k => (hlaw k).aemeasurable)
    have H := hindY.hasLaw_infinitePi hlaw hmeas
    convert H using 1
    unfold OMA.S_mo_479441.theta OMA.S_mo_479441.fourierMultiplier
    rw [Measure.infinitePi_map_pi _ (fun k => measurable_const_mul _)]
    congr 1
    funext k
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    have hnn : (0 : ℝ) ≤ 1 + ∑ i, OMA.S_mo_479441.freq L k i ^ 2 := by
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
        sq_nonneg (OMA.S_mo_479441.freq L k i))
      linarith
    rw [hw k, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (inv_nonneg.mpr hnn),
      OMA.S_mo_479441.bracket, Real.sq_sqrt hnn, div_eq_mul_inv]
