import OMAStatements.S_mo_39888

open InnerProductSpace Complex MeasureTheory Metric Real Set Filter
open scoped ComplexConjugate Topology ENNReal
open OMA.S_mo_39888

noncomputable section

namespace Profile39888

/-! Some elementary facts about disks and locally uniform convergence. -/

lemma inDisk {z : ℂ} : z ∈ disk ↔ ‖z‖ < 1 := by simp [disk, mem_ball]

lemma dopen : IsOpen disk := isOpen_ball

lemma center : (0 : ℂ) ∈ disk := inDisk.mpr (by simp)

lemma inner {r : ℝ} (hr : r < 1) : closedBall (0 : ℂ) r ⊆ disk :=
  closedBall_subset_ball hr

lemma circle_mem (t : ℝ) : circleMap 0 (1 / 2) t ∈ disk :=
  inDisk.mpr (by rw [norm_circleMap_zero]; norm_num)

lemma sample_mem (j : ℕ) : sample j ∈ disk := circle_mem _

lemma radius_bounds (j : ℕ) : radius j ∈ Ioo (0 : ℝ) 1 := by
  unfold radius
  have h : (1 : ℝ) < (j : ℝ) + 2 := by linarith [(Nat.cast_nonneg (α := ℝ) j)]
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr h), sub_lt_self _ (by positivity)⟩

lemma larger_radius {r : ℝ} (hr : r < 1) : ∃ m, r < radius m := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - r))
  have he : 1 / ((m : ℝ) + 2) < 1 - r := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by linarith : 0 < 1 - r)] at hm
    linarith
  exact ⟨m, by unfold radius; linarith⟩

def anchored (u : ℕ → ℂ → ℝ) (j n : ℕ) (z : ℂ) : ℝ :=
  u n z / u n (sample j)

lemma hdiv {f : ℂ → ℝ} (hf : HarmonicOnNhd f disk) (a : ℝ) :
    HarmonicOnNhd (fun z => f z / a) disk := by
  simpa only [Pi.smul_def, smul_eq_mul, div_eq_inv_mul] using hf.const_smul (c := a⁻¹)

lemma lo_subseq {X : Type*} [UniformSpace X] {u : ℕ → ℂ → X} {v : ℂ → X}
    (hu : TendstoLocallyUniformlyOn u v atTop disk) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoLocallyUniformlyOn (u ∘ φ) v atTop disk := by
  intro U hU x hx
  obtain ⟨S, hS, h⟩ := hu U hU x hx
  exact ⟨S, hS, hφ.eventually h⟩

lemma joint {X : Type*} [MetricSpace X] {u : ℕ → ℂ → X} {v : ℂ → X}
    (hu : TendstoLocallyUniformlyOn u v atTop disk) (hc : ContinuousOn v disk)
    (x : ℂ) (hx : x ∈ disk) :
    Tendsto (fun y : ℕ × ℂ => u y.1 y.2) (atTop ×ˢ 𝓝 x) (𝓝 (v x)) := by
  have ha := tendsto_uniformity_iff_dist_tendsto_zero.mp
    ((dopen.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hu) x hx)
  have hb : Tendsto (fun y : ℕ × ℂ => v y.2) (atTop ×ˢ 𝓝 x) (𝓝 (v x)) :=
    (hc.continuousAt (dopen.mem_nhds hx)).tendsto.comp tendsto_snd
  exact hb.congr_dist ha

lemma locally_of_joint {X : Type*} [MetricSpace X] {u : ℕ → ℂ → X} {v : ℂ → X}
    (hc : ContinuousOn v disk) (h : ∀ x ∈ disk,
      Tendsto (fun y : ℕ × ℂ => u y.1 y.2) (atTop ×ˢ 𝓝 x) (𝓝 (v x))) :
    TendstoLocallyUniformlyOn u v atTop disk := by
  apply dopen.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  have hb : Tendsto (fun y : ℕ × ℂ => v y.2) (atTop ×ˢ 𝓝 x) (𝓝 (v x)) :=
    (hc.continuousAt (dopen.mem_nhds hx)).tendsto.comp tendsto_snd
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  simpa only [dist_self] using hb.dist (h x hx)

lemma compact_bound {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hu : TendstoLocallyUniformlyOn u v atTop disk) (hc : ContinuousOn v disk)
    {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ disk) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ z ∈ K, |u n z| ≤ C := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono hs)
  have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact dopen).mp hu K hs hK
  refine ⟨|M| + 1, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one] with n hn
  intro z hz
  have e := hn z hz
  rw [dist_eq_norm, norm_sub_rev] at e
  rw [← Real.norm_eq_abs]
  linarith [hM z hz, le_abs_self M, norm_sub_norm_le (u n z) (v z)]

/-! A countable uniqueness set contained in an arc of an interior circle. -/

lemma analytic_trace {u : ℂ → ℝ} (hu : HarmonicOnNhd u disk) :
    AnalyticOnNhd ℝ (u ∘ circleMap 0 (1 / 2)) univ := by
  intro t _
  apply (HarmonicAt.analyticAt (hu _ (circle_mem t))).comp
  change AnalyticAt ℝ (fun t => circleMap 0 (1 / 2) t) t
  simp only [circleMap, zero_add]
  have ha : AnalyticAt ℝ (fun x : ℝ => (x : ℂ) * I) t :=
    (Complex.ofRealCLM.analyticAt t).mul analyticAt_const
  exact analyticAt_const.mul (((analyticAt_cexp (z := t * I)).restrictScalars (𝕜 := ℝ)).comp
    (f := fun x : ℝ => (x : ℂ) * I) ha)

lemma trace_unique {u v : ℂ → ℝ} (hu : HarmonicOnNhd u disk) (hv : HarmonicOnNhd v disk)
    (he : ∀ k, u (sample k) = v (sample k)) : EqOn u v disk := by
  have ht : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun k => (show 1 / ((k : ℝ) + 1) ≠ 0 by positivity)
  have htrace : u ∘ circleMap 0 (1 / 2) = v ∘ circleMap 0 (1 / 2) :=
    (analytic_trace hu).eq_of_frequently_eq (analytic_trace hv)
      (ht.frequently (Frequently.of_forall he))
  have h₁ : AnalyticOnNhd ℝ u disk := fun x hx => HarmonicAt.analyticAt (hu x hx)
  have h₂ : AnalyticOnNhd ℝ v disk := fun x hx => HarmonicAt.analyticAt (hv x hx)
  apply h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (convex_ball (0 : ℂ) 1).isPreconnected center
  filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
  have hs := inner (by norm_num : (1 / 2 : ℝ) < 1)
  rw [← (hu.mono hs).circleAverage_poissonKernel_smul hz,
    ← (hv.mono hs).circleAverage_poissonKernel_smul hz]
  apply Real.circleAverage_congr_sphere
  intro y hy
  rw [← range_circleMap] at hy
  obtain ⟨t, rfl⟩ := hy
  have eq := congrFun htrace t
  simp only [Function.comp_apply] at eq
  exact congrArg (fun a : ℝ => poissonKernel 0 z (circleMap 0 (1 / 2) t) • a) eq

lemma hit {v : ℂ → ℝ} (hv : HarmonicOnNhd v disk) (hn : ∃ z ∈ disk, v z ≠ 0) :
    ∃ j, v (sample j) ≠ 0 := by
  by_contra! h
  obtain ⟨z, hz, hne⟩ := hn
  exact hne (trace_unique hv (harmonicOnNhd_const 0) h hz)

/-! Circular averages control all smaller compact disks. -/

lemma weight_bound {R r : ℝ} (h : r < R) {w y : ℂ} (hw : ‖w‖ ≤ r) (hy : ‖y‖ = R) :
    |poissonKernel 0 w y| ≤ R ^ 2 / (R - r) ^ 2 := by
  have hs : R - r ≤ ‖y - w‖ := by linarith [norm_sub_norm_le y w]
  have hd : 0 < R - r := sub_pos.mpr h
  have hn : 0 ≤ R ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  simp only [poissonKernel, sub_zero, hy, abs_div, abs_of_nonneg hn, abs_of_nonneg (sq_nonneg ‖y - w‖)]
  exact div_le_div₀ (sq_nonneg _) (by linarith [sq_nonneg ‖w‖]) (pow_pos hd _)
    (pow_le_pow_left₀ hd.le hs 2)

lemma inside_average {R r : ℝ} (h : r < R) (hR : R < 1) {w : ℂ} (hw : ‖w‖ ≤ r)
    {u : ℂ → ℝ} (hu : HarmonicOnNhd u disk) :
    |u w| ≤ R ^ 2 / (R - r) ^ 2 * Real.circleAverage |u| 0 R := by
  have hr := lt_of_le_of_lt (norm_nonneg w) (hw.trans_lt h)
  have hc : ContinuousOn u (sphere 0 R) :=
    hu.continuousOn.mono (sphere_subset_closedBall.trans (inner hR))
  have e : ContinuousOn (poissonKernel 0 w) (sphere 0 R) := by
    simp only [poissonKernel_eq_re_herglotzRieszKernel, herglotzRieszKernel_fun_def, sub_zero]
    have hd : ∀ y ∈ sphere (0 : ℂ) R, y - w ≠ 0 := by
      intro y hy hzero
      rw [sub_eq_zero.mp hzero, mem_sphere, dist_zero_right] at hy
      linarith
    fun_prop (disch := exact hd)
  have hmem : w ∈ ball (0 : ℂ) R := by simpa [mem_ball] using hw.trans_lt h
  rw [← (hu.mono (inner hR)).circleAverage_poissonKernel_smul hmem]
  apply le_trans Real.abs_circleAverage_le_circleAverage_abs
  change _ ≤ (R ^ 2 / (R - r) ^ 2) • Real.circleAverage |u| 0 R
  rw [← Real.circleAverage_smul]
  apply Real.circleAverage_mono
  · exact ContinuousOn.circleIntegrable hr.le (e.smul hc).abs
  · exact ContinuousOn.circleIntegrable hr.le (continuousOn_const.smul hc.abs)
  intro y hy
  rw [abs_of_pos hr, mem_sphere, dist_zero_right] at hy
  change |poissonKernel 0 w y * u y| ≤ _ * |u y|
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (weight_bound h hw hy) (abs_nonneg _)

def DiskBound (U : ℕ → ℂ → ℝ) : Prop :=
  ∀ r : ℝ, r < 1 → ∃ C : ℝ, ∀ n, ∀ z : ℂ, ‖z‖ ≤ r → |U n z| ≤ C

lemma anchor_harm {u : ℕ → ℂ → ℝ} (hu : ∀ n, HarmonicOnNhd (u n) disk) (j n : ℕ) :
    HarmonicOnNhd (anchored u j n) disk := hdiv (hu n) _

lemma disk_bound {u : ℕ → ℂ → ℝ} (hu : ∀ n, HarmonicOnNhd (u n) disk) {j : ℕ}
    (hb : ScaleBound u j) : DiskBound (anchored u j) := by
  intro r hr
  obtain ⟨m, hm⟩ := larger_radius hr
  obtain ⟨C,hC⟩ := hb.2 m
  refine ⟨radius m ^ 2 / (radius m - r) ^ 2 * C, ?_⟩
  intro n z hz
  exact (inside_average hm (radius_bounds m).2 hz (anchor_harm hu j n)).trans
    (mul_le_mul_of_nonneg_left (hC n) (by positivity))

lemma means_bounded {U : ℕ → ℂ → ℝ} (hu : ∀ n, HarmonicOnNhd (U n) disk)
    {v : ℂ → ℝ} (hv : ContinuousOn v disk) (h : TendstoLocallyUniformlyOn U v atTop disk)
    (m : ℕ) : ∃ B : ℝ, ∀ n, Real.circleAverage (fun z => |U n z|) 0 (radius m) ≤ B := by
  obtain ⟨hp, hm⟩ := radius_bounds m
  have hs : sphere (0 : ℂ) (radius m) ⊆ disk :=
    sphere_subset_closedBall.trans (inner hm)
  obtain ⟨C, _, hC⟩ := compact_bound h hv (isCompact_sphere 0 (radius m)) hs
  have hbd : IsBoundedUnder (· ≤ ·) atTop
      (fun n => Real.circleAverage (fun z => |U n z|) 0 (radius m)) := by
    refine ⟨C, ?_⟩
    change ∀ᶠ n in atTop, Real.circleAverage (fun z => |U n z|) 0 (radius m) ≤ C
    filter_upwards [hC] with n hn
    apply Real.circleAverage_mono_on_of_le_circle
    · exact ContinuousOn.circleIntegrable hp.le ((hu n).continuousOn.mono hs).abs
    · rw [abs_of_pos hp]
      exact hn
  obtain ⟨B, hB⟩ := hbd.bddAbove_range
  exact ⟨B, fun n => hB (mem_range_self n)⟩

/-! Compactness of the normalized family.
Exponentiation of a holomorphic lift allows direct use of Schwarz estimates.
The logarithms of the moduli recover the original harmonic functions.

For the classical harmonic compactness theorem see also the lecture notes
Harmonic functions, https://math.mcgill.ca/gantumur/math580f12/harmonic.pdf.
The proof here uses exponentials and takes a diagonal subsequence on a dense set. -/

def LocBound (F : ℕ → ℂ → ℂ) : Prop := ∀ z ∈ disk,
  ∃ R B : ℝ, 0 < R ∧ 0 < B ∧ ball z R ⊆ disk ∧ ∀ n, ∀ y ∈ ball z R, ‖F n y‖ ≤ B

lemma equi {F : ℕ → ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (F n) disk)
    (hb : LocBound F) {x : ℂ} (hx : x ∈ disk) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ball x δ ⊆ disk ∧
      ∀ n, ∀ y ∈ ball x δ, dist (F n y) (F n x) < ε := by
  obtain ⟨R, B, hr, hp, hs, hB⟩ := hb x hx
  have hk : 0 < (B + B) / R := by positivity
  refine ⟨min R (ε / ((B + B) / R)), lt_min hr (div_pos he hk),
    (ball_subset_ball (min_le_left _ _)).trans hs, ?_⟩
  intro n y hy
  obtain ⟨hy₁, hy₂⟩ := lt_min_iff.mp (mem_ball.mp hy)
  have hmap : MapsTo (F n) (ball x R) (closedBall (F n x) (B + B)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact le_trans (norm_sub_le _ _) (add_le_add (hB n z hz) (hB n x (mem_ball_self hr)))
  exact lt_of_le_of_lt (Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((hd n).mono hs) hmap (mem_ball.mpr hy₁)) ((lt_div_iff₀' hk).mp hy₂)

lemma dense_subseq {F : ℕ → ℂ → ℂ} (hb : LocBound F) :
    ∃ (a : ℕ → disk) (φ : ℕ → ℕ), DenseRange a ∧ StrictMono φ ∧
      ∀ j, CauchySeq (fun n => F (φ n) (a j)) := by
  let : Nonempty disk := ⟨⟨0, center⟩⟩
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq disk
  have b (j : ℕ) : ∃ B : ℝ, ∀ n, ‖F n (a j)‖ ≤ B := by
    obtain ⟨R, B, hr, _, _, hB⟩ := hb (a j) (a j).property
    exact ⟨B, fun n => hB n _ (mem_ball_self hr)⟩
  choose B hB using b
  let f := fun n j : ℕ => F n (a j)
  have hK := isCompact_univ_pi (fun j => isCompact_closedBall (0 : ℂ) (B j))
  obtain ⟨l, _, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := f)
    (fun n j _ => by simpa [mem_closedBall, f] using hB j n)
  exact ⟨a, φ, ha, hφ, fun j => (tendsto_pi_nhds.mp hlim j).cauchySeq⟩

lemma local_cauchy {F : ℕ → ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (F n) disk)
    (hb : LocBound F) {a : ℕ → disk} {φ : ℕ → ℕ} (ha : DenseRange a)
    (hc : ∀ j, CauchySeq (fun n => F (φ n) (a j))) {x : ℂ} (hx : x ∈ disk)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ball x δ ⊆ disk ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ∀ y ∈ ball x δ, dist (F (φ n) y) (F (φ m) y) < ε := by
  have hε : 0 < ε / 5 := by positivity
  obtain ⟨δ, hp, hs, hu⟩ := equi hd hb hx hε
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp ha ⟨x, hx⟩ δ hp
  have hj' : (a j : ℂ) ∈ ball x δ := by
    rw [mem_ball, dist_comm]
    exact hj
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hc j) (ε / 5) hε
  refine ⟨δ, hp, hs, N, ?_⟩
  intro n hn m hm y hy
  have pair (k : ℕ) : dist (F k y) (F k (a j)) < ε / 5 + ε / 5 :=
    lt_of_le_of_lt (dist_triangle_right _ _ (F k x)) (add_lt_add (hu k y hy) (hu k _ hj'))
  have hn' := pair (φ n)
  have hm' := pair (φ m)
  have hjn := hN n hn m hm
  rw [dist_comm] at hm'
  linarith [dist_triangle (F (φ n) y) (F (φ n) (a j)) (F (φ m) y),
    dist_triangle (F (φ n) (a j)) (F (φ m) (a j)) (F (φ m) y)]

lemma normal {F : ℕ → ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (F n) disk) (hb : LocBound F) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ AnalyticOnNhd ℂ g disk ∧
      TendstoLocallyUniformlyOn (F ∘ φ) g atTop disk := by
  obtain ⟨a, φ, ha, hφ, hc⟩ := dense_subseq hb
  let g (x : ℂ) := limUnder atTop (fun n => F (φ n) x)
  have pt (x : ℂ) (hx : x ∈ disk) : Tendsto (fun n => F (φ n) x) atTop (𝓝 (g x)) := by
    apply tendsto_nhds_limUnder
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε he
    obtain ⟨δ, hp, _, N, hN⟩ := local_cauchy hd hb ha hc hx he
    exact ⟨N, fun n hn m hm => hN n hn m hm _ (mem_ball_self hp)⟩
  have hl : TendstoLocallyUniformlyOn (F ∘ φ) g atTop disk := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε he x hx
    obtain ⟨δ, hp, hs, N, hN⟩ := local_cauchy hd hb ha hc hx (half_pos he)
    refine ⟨ball x δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hp), ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    intro y hy
    apply lt_of_le_of_lt _ (half_lt_self he)
    exact le_of_tendsto ((pt y (hs hy)).dist tendsto_const_nhds)
      ((eventually_ge_atTop N).mono fun m hm => (hN m hm n hn y hy).le)
  refine ⟨φ, g, hφ, ?_, hl⟩
  exact (hl.differentiableOn (Eventually.of_forall fun n => hd (φ n)) dopen).analyticOnNhd dopen

lemma loc_exp {U : ℕ → ℂ → ℝ} (hb : DiskBound U)
    {F : ℕ → ℂ → ℂ} (he : ∀ n, ∀ z ∈ disk, ‖F n z‖ = Real.exp (U n z)) :
    LocBound F := by
  intro z hz
  obtain ⟨r, hr, hr'⟩ := exists_between (inDisk.mp hz)
  obtain ⟨C, hC⟩ := hb r hr'
  have bound (y : ℂ) (hy : y ∈ ball z (r - ‖z‖)) : ‖y‖ ≤ r := by
    rw [mem_ball, dist_eq_norm] at hy
    linarith [norm_sub_norm_le y z]
  have hs : ball z (r - ‖z‖) ⊆ disk :=
    fun y hy => inDisk.mpr ((bound y hy).trans_lt hr')
  refine ⟨r - ‖z‖, Real.exp C, sub_pos.mpr hr, Real.exp_pos _, hs, ?_⟩
  intro n y hy
  rw [he n y (hs hy)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC n y (bound y hy)))

lemma compact_harmonic {U : ℕ → ℂ → ℝ} (hu : ∀ n, HarmonicOnNhd (U n) disk)
    (hb : DiskBound U) : ∃ (φ : ℕ → ℕ) (v : ℂ → ℝ), StrictMono φ ∧
      HarmonicOnNhd v disk ∧ TendstoLocallyUniformlyOn (U ∘ φ) v atTop disk := by
  have lifts (n : ℕ) : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F disk ∧
      ∀ z ∈ disk, ‖F z‖ = Real.exp (U n z) := by
    obtain ⟨f, hf, hre⟩ := (hu n).exists_analyticOnNhd_ball_re_eq
    refine ⟨fun z => Complex.exp (f z), fun z hz => (hf z hz).cexp.differentiableAt.differentiableWithinAt, ?_⟩
    intro z hz
    rw [Complex.norm_exp]
    exact congrArg Real.exp (hre hz)
  choose F hd he using lifts
  obtain ⟨φ, g, hφ, hg, hl⟩ := normal hd (loc_exp hb he)
  have hn (z : ℂ) (hz : z ∈ disk) : ‖g z‖ ≠ 0 := by
    obtain ⟨M, hM⟩ := hb ‖z‖ (inDisk.mp hz)
    apply ne_of_gt (lt_of_lt_of_le (Real.exp_pos (-M)) _)
    apply ge_of_tendsto (hl.tendsto_at hz).norm
    filter_upwards with n
    rw [Function.comp_apply, he (φ n) z hz]
    exact Real.exp_le_exp.mpr (abs_le.mp (hM (φ n) z le_rfl)).1
  let v := fun z => Real.log ‖g z‖
  have hv : HarmonicOnNhd v disk :=
    fun z hz => (hg z hz).harmonicAt_log_norm (norm_ne_zero_iff.mp (hn z hz))
  refine ⟨φ, v, hφ, hv, locally_of_joint hv.continuousOn ?_⟩
  intro x hx
  have hx' := (joint hl hg.continuousOn x hx).norm.log (hn x hx)
  apply hx'.congr'
  filter_upwards [tendsto_snd.eventually (dopen.eventually_mem hx)] with y hy
  simp only [Function.comp_apply, he _ _ hy, Real.log_exp]

/-! The sample criterion in both directions. -/

lemma necessary {u : ℕ → ℂ → ℝ} (hu : ∀ n, HarmonicOnNhd (u n) disk)
    (hm : HasModel u) : ∃ j, ScaleBound u j ∧ RatioLimits u j := by
  obtain ⟨a, v, _, ha, hv, hne, hlim⟩ := hm
  obtain ⟨j, hj⟩ := hit hv hne
  have hval := hlim.tendsto_at (sample_mem j)
  have nonzero : ∀ᶠ n in atTop, u n (sample j) ≠ 0 := by
    filter_upwards [hval.eventually_ne hj] with n hn
    exact fun e => hn (by rw [e, zero_div])
  let w := fun z => v z / v (sample j)
  have hw : HarmonicOnNhd w disk := hdiv hv _
  have hratio : TendstoLocallyUniformlyOn (anchored u j) w atTop disk := by
    refine locally_of_joint hw.continuousOn ?_
    intro x hx
    have h := (joint hlim hv.continuousOn x hx).div (hval.comp tendsto_fst) hj
    apply h.congr'
    filter_upwards [tendsto_fst.eventually ha] with y hy
    exact div_div_div_cancel_right₀ hy _ _
  exact ⟨j, ⟨nonzero, means_bounded (anchor_harm hu j) hw.continuousOn hratio⟩,
    fun k => ⟨w (sample k), hratio.tendsto_at (sample_mem k)⟩⟩

lemma from_limit {u : ℕ → ℂ → ℝ} {j : ℕ}
    (hz : TendstoLocallyUniformlyOn u (fun _ => 0) atTop disk)
    (hne : ∀ᶠ n in atTop, u n (sample j) ≠ 0)
    {v : ℂ → ℝ} (hv : HarmonicOnNhd v disk)
    (hl : TendstoLocallyUniformlyOn (anchored u j) v atTop disk) :
    Profile u (fun n => u n (sample j)) v ∧ v (sample j) = 1 := by
  have hh : Tendsto (fun n => anchored u j n (sample j)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hne] with n hn using (div_self hn).symm
  have he := tendsto_nhds_unique (hl.tendsto_at (sample_mem j)) hh
  exact ⟨⟨hz.tendsto_at (sample_mem j), hne, hv, ⟨sample j, sample_mem j, he ▸ one_ne_zero⟩, hl⟩, he⟩

lemma extract_subseq {u : ℕ → ℂ → ℝ} (hu : ∀ n, HarmonicOnNhd (u n) disk)
    (hz : TendstoLocallyUniformlyOn u (fun _ => 0) atTop disk) (j : ℕ) (hb : ScaleBound u j) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → ℝ), StrictMono φ ∧
      Profile (u ∘ φ) (fun n => u (φ n) (sample j)) v ∧ v (sample j) = 1 := by
  obtain ⟨φ, v, hφ, hv, hl⟩ := compact_harmonic (anchor_harm hu j) (disk_bound hu hb)
  exact ⟨φ, v, hφ, from_limit (j := j) (lo_subseq hz hφ.tendsto_atTop)
    (hφ.tendsto_atTop.eventually hb.1) hv hl⟩

lemma unique_cluster {U : ℕ → ℂ → ℝ} {u v : ℂ → ℝ} (hu : HarmonicOnNhd u disk)
    (hv : HarmonicOnNhd v disk)
    (ht : ∀ k, ∃ b : ℝ, Tendsto (fun n => U n (sample k)) atTop (𝓝 b))
    {φ ψ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hψ : Tendsto ψ atTop atTop)
    (h₁ : TendstoLocallyUniformlyOn (U ∘ φ) u atTop disk)
    (h₂ : TendstoLocallyUniformlyOn (U ∘ ψ) v atTop disk) : EqOn u v disk := by
  apply trace_unique hu hv
  intro k
  obtain ⟨b, hb⟩ := ht k
  exact (tendsto_nhds_unique (h₁.tendsto_at (sample_mem k)) (hb.comp hφ)).trans
    (tendsto_nhds_unique (h₂.tendsto_at (sample_mem k)) (hb.comp hψ)).symm

lemma full_of_samples {U : ℕ → ℂ → ℝ} (hu : ∀ n, HarmonicOnNhd (U n) disk)
    (hb : DiskBound U)
    (ht : ∀ k, ∃ b : ℝ, Tendsto (fun n => U n (sample k)) atTop (𝓝 b)) :
    ∃ v : ℂ → ℝ, HarmonicOnNhd v disk ∧ TendstoLocallyUniformlyOn U v atTop disk := by
  obtain ⟨φ, v, hφ, hv, hlim⟩ := compact_harmonic hu hb
  refine ⟨v, hv, (tendstoLocallyUniformlyOn_iff_forall_isCompact dopen).mpr ?_⟩
  intro K hs hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  by_contra hbad
  have hfreq : ∃ᶠ n in atTop, ¬ ∀ z ∈ K, dist (v z) (U n z) < ε := by
    exact not_eventually.mp hbad
  obtain ⟨ψ, hψ, hfail⟩ := extraction_of_frequently_atTop hfreq
  have hbd : DiskBound (U ∘ ψ) := by
    intro r hr
    obtain ⟨C, hC⟩ := hb r hr
    exact ⟨C, fun n => hC (ψ n)⟩
  obtain ⟨χ, w, hχ, hw, hwlim⟩ := compact_harmonic (fun n => hu (ψ n)) hbd
  have eq : EqOn v w disk := unique_cluster hv hw ht hφ.tendsto_atTop
    (hψ.tendsto_atTop.comp hχ.tendsto_atTop) hlim hwlim
  have hwK := (tendstoLocallyUniformlyOn_iff_forall_isCompact dopen).mp hwlim K hs hK
  obtain ⟨m, hm⟩ := (Metric.tendstoUniformlyOn_iff.mp hwK ε he).exists
  apply hfail (χ m)
  intro z hz
  rw [eq (hs hz)]
  exact hm z hz

lemma extract_all {u : ℕ → ℂ → ℝ} (hu : ∀ n, HarmonicOnNhd (u n) disk)
    (hz : TendstoLocallyUniformlyOn u (fun _ => 0) atTop disk) (j : ℕ)
    (hb : ScaleBound u j) (ht : RatioLimits u j) :
    ∃ v, Profile u (fun n => u n (sample j)) v ∧ v (sample j) = 1 := by
  obtain ⟨v, hv, hl⟩ := full_of_samples (anchor_harm hu j) (disk_bound hu hb) ht
  exact ⟨v, from_limit hz hb.1 hv hl⟩

/-! Homogeneity with growing degrees kills all interior differences.
A negligible constant term also kills the only remaining candidate profile. -/

lemma const_limit {u : ℕ → ℂ → ℝ} {a : ℕ → ℝ} {v : ℂ → ℝ} {d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop)
    (hh : ∀ n, ∀ z ∈ disk, ∀ t ∈ Ioo (0 : ℝ) 1,
      u n (t • z) - u n 0 = t ^ (d n) * (u n z - u n 0))
    (hl : TendstoLocallyUniformlyOn (fun n z => u n z / a n) v atTop disk) :
    ∀ z ∈ disk, v z = v 0 := by
  intro z hz
  obtain ⟨t, ht, ht'⟩ := exists_between (inDisk.mp hz)
  have hp : 0 < t := lt_of_le_of_lt (norm_nonneg _) ht
  let w := t⁻¹ • z
  have hw : w ∈ disk := by
    rw [inDisk]
    unfold w
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_lt_iff₀ hp, mul_one]
    exact ht
  have e (n : ℕ) : u n z / a n - u n 0 / a n =
      t ^ (d n) * (u n w / a n - u n 0 / a n) := by
    have he := hh n w hw t ⟨hp, ht'⟩
    rw [show t • w = z from smul_inv_smul₀ hp.ne' z] at he
    rw [← sub_div, ← sub_div, he, mul_div_assoc]
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le ht').comp hd
  have hlim := hpow.mul ((hl.tendsto_at hw).sub (hl.tendsto_at center))
  have hzero : Tendsto (fun n => u n z / a n - u n 0 / a n) atTop (𝓝 0) := by
    rw [zero_mul] at hlim
    exact hlim.congr' (Eventually.of_forall fun n => (e n).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hl.tendsto_at hz).sub (hl.tendsto_at center)) hzero)

lemma no_model {u : ℕ → ℂ → ℝ} (h : EscapingDegrees u) : ¬ HasModel u := by
  obtain ⟨⟨d, hd, hh⟩, r, hr, hb⟩ := h
  rintro ⟨a, v, _, _, hv, ⟨z, hz, hn⟩, hl⟩
  have hne : v 0 ≠ 0 := (const_limit hd hh hl z hz) ▸ hn
  obtain ⟨C, hp, hC⟩ := compact_bound hl hv.continuousOn (isCompact_closedBall 0 r) (inner hr.2)
  have hpos := abs_pos.mpr hne
  let ε := |v 0| / 2 / C
  have he : 0 < ε := by unfold ε; positivity
  have hlarge := (hl.tendsto_at center).abs.eventually (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨n, ⟨y, hy, hsmall⟩, hbound, hbig⟩ := ((hb ε he).and (hC.and hlarge)).exists
  apply (show |v 0| / 2 < |u n 0 / a n| from hbig).not_ge
  calc
    |u n 0 / a n| ≤ ε * |u n y / a n| := by
      rw [abs_div, abs_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsmall (abs_nonneg _)
    _ ≤ ε * C := mul_le_mul_of_nonneg_left (hbound y hy) he.le
    _ = |v 0| / 2 := div_mul_cancel₀ _ hp.ne'

lemma no_subseq {u : ℕ → ℂ → ℝ} (h : EscapingDegrees u) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ¬ HasModel (u ∘ φ) := by
  obtain ⟨⟨d, hd, hh⟩, r, hr, hb⟩ := h
  exact no_model ⟨⟨d ∘ φ, hd.comp hφ.tendsto_atTop, fun n => hh (φ n)⟩, r, hr,
    fun ε he => hφ.tendsto_atTop.eventually (hb ε he)⟩


end Profile39888
end

open Profile39888

theorem OMA.solution : type_of% @OMA.S_mo_39888.main := by
  intro u hu hz
  refine ⟨⟨necessary hu, ?_⟩, extract_all hu hz, extract_subseq hu hz, no_subseq⟩
  rintro ⟨j, hb, ht⟩
  obtain ⟨v, hv, _⟩ := extract_all hu hz j hb ht
  exact ⟨_, v, hv⟩
