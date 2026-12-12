import OMAStatements.S_mo_117674

/-!
# A convergent determinant and eigenspaces for polygon kernels

Source: https://mathoverflow.net/questions/117674
Credit: @asieke. Question of John Mangual. We use the Neumann series
for the residual operator at each spectral parameter and Mathlib's
von Neumann mean ergodic theorem for the nullspace.

The primitive is 1/2-Hölder in its endpoint, uniformly on the L² ball.
Rounding the endpoints costs little in operator norm and leaves a finite
factorization. In the example the bottom half of the triangle alone
forces any primitive in the nullspace to be constant, by iteration of
a contraction fixing -1.
-/

open Set Filter Topology MeasureTheory
open OMA.S_mo_117674

noncomputable section
namespace PolygonSpectrum

variable {d N : ℕ} {x y : ℝ}

lemma mass : μ.real univ = 2 := by
  norm_num [μ, measureReal_restrict_apply_univ, Real.volume_real_Icc]

lemma eval (f : H) (x : ℝ) : inner ℝ (cut x) f = primitive f x :=
  L2.inner_indicatorConstLp_one _ _ _

lemma sample (f : H) (j : Fin (N+1)) :
    U N f j = primitive f (node N j) := eval f _

lemma cut_inner (x y : ℝ) : inner ℝ (cut x) (cut y) = μ.real (Iic (min x y)) := by
  unfold cut
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Iic_inter_Iic]

lemma cut_sq (x : ℝ) : ‖cut x‖^2 = μ.real (Iic x) := by
  rw [← real_inner_self_eq_norm_sq, cut_inner, min_self]

lemma cut_size (x : ℝ) : ‖cut x‖ ≤ 2 := by
  have h : μ.real (Iic x) ≤ 2 :=
    (measureReal_mono (subset_univ _)).trans_eq mass
  nlinarith [cut_sq x]

lemma cut_change (h : x ≤ y) : ‖cut x - cut y‖^2 ≤ y - x := by
  have hset : Iic y \ Iic x = Ioc x y := by
    ext z
    simp [and_comm]
  have hid : μ.real (Iic y) - μ.real (Iic x) = μ.real (Ioc x y) := by
    rw [← measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic, hset]
  rw [norm_sub_sq_real, cut_inner, min_eq_left h, cut_sq, cut_sq]
  calc
    _ = μ.real (Ioc x y) := by linarith
    _ ≤ volume.real (Ioc x y) := by
      rw [μ, measureReal_restrict_apply measurableSet_Ioc]
      exact measureReal_mono inter_subset_left (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    _ = _ := by rw [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr h)]

lemma cut_estimate (x y : ℝ) : ‖cut x - cut y‖ ≤ Real.sqrt |x-y| := by
  apply Real.le_sqrt_of_sq_le
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact cut_change h
  · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr h)]
    exact cut_change h

lemma cut_cont : Continuous cut := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have h : Tendsto (fun y : ℝ => Real.sqrt |y-x|) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (fun y : ℝ => Real.sqrt |y-x|) by fun_prop).tendsto x
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => by
    rw [dist_eq_norm]; exact cut_estimate y x) h

lemma primitive_cont (f : H) : Continuous (primitive f) := by
  simp_rw [show primitive f = fun x => inner ℝ (cut x) f from funext fun x => (eval f x).symm]
  exact cut_cont.inner continuous_const

lemma primitive_size (f : H) (x : ℝ) : ‖primitive f x‖ ≤ 2 * ‖f‖ := by
  rw [← eval]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (cut_size x) (norm_nonneg _))

lemma primitive_error (f : H) {η : ℝ} (h : |x-y| ≤ η) :
    ‖primitive f x - primitive f y‖ ≤ Real.sqrt η * ‖f‖ := by
  rw [← eval, ← eval, ← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((cut_estimate x y).trans (Real.sqrt_le_sqrt h)) (norm_nonneg _))

lemma domain : ∀ᵐ x ∂μ, x ∈ Icc (-1 : ℝ) 1 := ae_restrict_mem measurableSet_Icc

lemma primitive_left (f : H) (hx : x ≤ -1) : primitive f x = 0 := by
  have h : μ (Iic x) = 0 := by
    rw [μ, Measure.restrict_apply measurableSet_Iic]
    exact measure_mono_null (show Iic x ∩ Icc (-1 : ℝ) 1 ⊆ {(-1 : ℝ)} from
      fun y hy => le_antisymm (hy.1.trans hx) hy.2.1) (measure_singleton _)
  rw [primitive, Measure.restrict_eq_zero.mpr h, integral_zero_measure]

lemma primitive_right (f : H) (hx : 1 ≤ x) :
    primitive f x = ∫ t, f t ∂μ := by
  rw [primitive, Measure.restrict_eq_self_of_ae_mem
    (show ∀ᵐ t ∂μ, t ∈ Iic x from domain.mono fun t ht => ht.2.trans hx)]

lemma total (f : H) (h : ∀ x ∈ Icc (-1 : ℝ) 1, primitive f x = 0) : f = 0 := by
  have hwhole := (primitive_right f (le_refl 1)).symm.trans (h 1 ⟨by norm_num, le_rfl⟩)
  have hall : ∀ x : ℝ, primitive f x = 0 := by
    intro x
    rcases le_total x (-1) with hx|hx
    · exact primitive_left f hx
    rcases le_total 1 x with hy|hy
    · exact (primitive_right f hy).trans hwhole
    exact h x ⟨hx,hy⟩
  have hf := (Lp.memLp f).integrable (by norm_num)
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 μ).symm
  refine hf.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs _ => ?_)
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => ∫ x in s, f x ∂μ = 0)
    (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic ?_ ?_ ?_ ?_ s hs
  · simp
  · rintro _ ⟨x, rfl⟩
    exact hall x
  · intro t ht ih
    rw [setIntegral_compl ht hf, ih, hwhole, sub_zero]
  · intro g hd hm ih
    rw [integral_iUnion hm hd hf.integrableOn]
    simp [ih]

lemma total_rat (f : H) (h : ∀ q : ℚ, inner ℝ (cut q) f = 0) : f = 0 := by
  have e : primitive f = fun _ => (0 : ℝ) := by
    apply Rat.denseRange_cast.equalizer (primitive_cont f) continuous_const
    exact funext fun q => (eval f q).symm.trans (h q)
  exact total f fun x _ => congrFun e x

lemma norm_from_bound (f : H) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖f‖ ≤ 2 * C := by
  refine (Lp.norm_le_of_ae_bound hC hf).trans (mul_le_mul_of_nonneg_right ?_ hC)
  change μ.real univ ^ (ENNReal.toReal 2)⁻¹ ≤ 2
  rw [mass, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

lemma sum_bound (a b : Fin d → ℝ) (C : ℝ) (ha : ∀ i, ‖a i‖ ≤ C)
    (hb : ∀ i, ‖b i‖ ≤ C) :
    ‖∑ i, (b i - a i)‖ ≤ 2 * d * C := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, (C+C) := Finset.sum_le_sum fun i _ =>
      (norm_sub_le _ _).trans (add_le_add (hb i) (ha i))
    _ = _ := by simp; ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rows (s : Slices d) (F : ℝ → E →L[ℝ] ℝ) (y : ℝ) : E →L[ℝ] ℝ :=
  ∑ i, (F (s.b i y) - F (s.a i y))

lemma rows_eq (s : Slices d) (F : ℝ → E →L[ℝ] ℝ) (y : ℝ) (f : E) :
    rows s F y f = ∑ i, (F (s.b i y) f - F (s.a i y) f) := by
  simp [rows]

lemma assemble (s : Slices d) (F : ℝ → E →L[ℝ] ℝ)
    (hm : ∀ f, Measurable fun x => F x f)
    (hb : ∀ x f, ‖F x f‖ ≤ 2 * ‖f‖) :
    ∃ T : E →L[ℝ] H, (∀ f, ∀ᵐ y ∂μ, T f y = rows s F y f) ∧ ‖T‖ ≤ 8 * d := by
  have hsize (f : E) (y : ℝ) : ‖rows s F y f‖ ≤ 2 * d * (2 * ‖f‖) := by
    rw [rows_eq]
    exact sum_bound _ _ _ (fun _ => hb _ _) (fun _ => hb _ _)
  have hmem (f : E) : MemLp (fun y => rows s F y f) 2 μ := by
    have hmeas : Measurable fun y => rows s F y f := by
      simp_rw [rows_eq]
      exact Finset.measurable_fun_sum _ fun i _ =>
        ((hm f).comp (s.mb i)).sub ((hm f).comp (s.ma i))
    exact MemLp.of_bound hmeas.aestronglyMeasurable _ (Eventually.of_forall (hsize f))
  let A : E →ₗ[ℝ] H := {
    toFun := fun f => (hmem f).toLp _
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [(hmem (f+g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
        Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)] with y hy hf hg ha
      rw [hy, ha, Pi.add_apply, hf, hg, map_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
        Lp.coeFn_smul c ((hmem f).toLp _)] with y hy hf ha
      rw [hy, RingHom.id_apply, ha, Pi.smul_apply, hf, map_smul] }
  have hA (f : E) : ∀ᵐ y ∂μ, A f y = rows s F y f := (hmem f).coeFn_toLp
  have hbound (f : E) : ‖A f‖ ≤ 8 * d * ‖f‖ := by
    rw [show 8 * (d:ℝ) * ‖f‖ = 2 * (2 * d * (2 * ‖f‖)) by ring]
    apply norm_from_bound _ _ (by positivity)
    exact (hA f).mono fun y h => h ▸ hsize f y
  exact ⟨A.mkContinuous _ hbound, hA,
    LinearMap.mkContinuous_norm_le _ (by positivity) _⟩

lemma exact_operator (s : Slices d) :
    ∃ T : H →L[ℝ] H, represents s T ∧ ‖T‖ ≤ 8 * d := by
  let F : ℝ → H →L[ℝ] ℝ := fun x => innerSL ℝ (cut x)
  have he (x : ℝ) (f : H) : F x f = primitive f x := eval _ _
  obtain ⟨T,h,hb⟩ := assemble s F
    (fun f => by simp_rw [he]; exact (primitive_cont f).measurable)
    (fun x f => by rw [he]; exact primitive_size f x)
  refine ⟨T,fun f => ?_,hb⟩
  filter_upwards [h f] with y hy
  simp_rw [hy, rows_eq, he]

lemma grid_width (hN : 0 < N) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |x - node N (idx N x)| ≤ 2 / N := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have h1 : 0 ≤ x+1 := by linarith [hx.1]
  have h2 : (x+1)*N/2 ≤ (N : ℝ) := by nlinarith [hx.2]
  have h3 := Nat.floor_le (show 0 ≤ (x+1)*N/2 by positivity)
  have h4 := Nat.lt_floor_add_one ((x+1)*N/2)
  simp only [node, idx, min_eq_left (Nat.floor_le_of_le h2)]
  generalize ⌊(x+1)*N/2⌋₊ = k at h3 h4 ⊢
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith

lemma idx_meas (N : ℕ) : Measurable (idx N) := by
  let e : ℕ → Fin (N+1) := fun k => ⟨min k N, Nat.lt_succ_of_le (min_le_right _ _)⟩
  exact (measurable_of_countable e).comp
    (show Measurable fun t : ℝ => (t+1)*N/2 by fun_prop).nat_floor

lemma grid_operator (s : Slices d) (N : ℕ) :
    ∃ V : Vec N →L[ℝ] H, reconstructs s V := by
  let F : ℝ → Vec N →L[ℝ] ℝ := fun x => ContinuousLinearMap.proj (idx N x)
  obtain ⟨V,hV,_⟩ := assemble s F
    (fun u => (measurable_of_countable u).comp (idx_meas N))
    (fun x u => (norm_le_pi_norm u (idx N x)).trans (by linarith [norm_nonneg u]))
  refine ⟨V,fun u => ?_⟩
  filter_upwards [hV u] with y hy
  rw [hy,rows_eq]
  rfl

lemma enough_nodes (d : ℕ) (r : ℝ) (hr : r ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ 8 * d * Real.sqrt (2/N) ≤ |r| := by
  have h : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n : ℕ => 8 * d * Real.sqrt (2/n)) atTop (𝓝 0) := by
    simpa using h.sqrt.const_mul (8*(d:ℝ))
  exact ((eventually_gt_atTop (0:ℕ)).and (h'.eventually (ge_mem_nhds (abs_pos.mpr hr)))).exists

lemma approximation {s : Slices d} {T : H →L[ℝ] H} {V : Vec N →L[ℝ] H}
    (hT : represents s T) (hV : reconstructs s V) (hN : 0 < N) :
    ‖T - V.comp (U N)‖ ≤ 4 * d * Real.sqrt (2/N) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let C := Real.sqrt (2/N) * ‖f‖
  let diff (x : ℝ) := primitive f x - U N f (idx N x)
  have hb (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : ‖diff x‖ ≤ C := by
    unfold diff
    rw [sample]
    exact primitive_error f (grid_width hN hx)
  rw [show 4 * (d:ℝ) * Real.sqrt (2/N) * ‖f‖ = 2 * (2 * d * C) by unfold C; ring]
  apply norm_from_bound _ _ (by unfold C; positivity)
  filter_upwards [domain, hT f, hV (U N f), Lp.coeFn_sub (T f) (V (U N f))] with y hy h₁ h₂ he
  rw [sub_apply, ContinuousLinearMap.comp_apply, he, Pi.sub_apply, h₁, h₂,
    ← Finset.sum_sub_distrib]
  have hid : ∀ i : Fin d, primitive f (s.b i y) - primitive f (s.a i y) -
      (U N f (idx N (s.b i y)) - U N f (idx N (s.a i y))) =
      diff (s.b i y) - diff (s.a i y) := by intro i; unfold diff; ring
  simp_rw [hid]
  exact sum_bound _ _ C (fun i => hb _ (s.ha i hy)) (fun i => hb _ (s.hb i hy))

variable {T : H →L[ℝ] H} {V : Vec N →L[ℝ] H} {r : ℝ}

lemma small_remainder (hr : r ≠ 0) (h : 8 * d * Real.sqrt (2/N) ≤ |r|)
    (e : ‖T - V.comp (U N)‖ ≤ 4 * d * Real.sqrt (2/N)) :
    ‖remainderMap T V r‖ ≤ 1/2 := by
  rw [remainderMap, norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hr)]
  linarith

lemma term_zero : term T V r 0 = r⁻¹ • V := by
  unfold term
  rw [pow_zero]
  rfl

lemma term_succ (m : ℕ) :
    term T V r (m+1) = (remainderMap T V r).comp (term T V r m) := by
  unfold term
  rw [pow_succ']
  rfl

lemma neumann (h : ‖remainderMap T V r‖ ≤ 1/2) :
    HasSum (term T V r) (liftMap T V r) ∧
    (∀ n : ℕ, ‖liftMap T V r - ∑ m ∈ Finset.range n, term T V r m‖ ≤
      2 * (1/2 : ℝ)^n * ‖r⁻¹ • V‖) ∧
    liftMap T V r = (remainderMap T V r).comp (liftMap T V r) + r⁻¹ • V := by
  have hb (m : ℕ) : ‖term T V r m‖ ≤ (1/2 : ℝ)^m * ‖r⁻¹ • V‖ := by
    induction m with
    | zero => simp [term_zero]
    | succ m ih =>
      rw [term_succ, pow_succ', mul_assoc]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h ih (norm_nonneg _) (by norm_num))
  have hg : HasSum (fun m : ℕ => (1/2 : ℝ)^m) 2 := by
    convert hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  have hs : HasSum (term T V r) (liftMap T V r) :=
    (Summable.of_norm_bounded (hg.mul_right ‖r⁻¹ • V‖).summable hb).hasSum
  have htail (n : ℕ) : HasSum (fun m => term T V r (m+n))
      (liftMap T V r - ∑ m ∈ Finset.range n, term T V r m) := by
    rw [hasSum_nat_add_iff, sub_add_cancel]
    exact hs
  refine ⟨hs, fun n => ?_, ?_⟩
  · apply (htail n).norm_le_of_bounded ((hg.mul_right ((1/2 : ℝ)^n)).mul_right ‖r⁻¹ • V‖)
    intro m
    simpa only [pow_add] using hb (m+n)
  · have hshift : HasSum (fun m => term T V r (m+1))
        ((remainderMap T V r).comp (liftMap T V r)) := by
      simp_rw [term_succ]
      exact (ContinuousLinearMap.compL ℝ (Vec N) H H (remainderMap T V r)).hasSum hs
    have he := (htail 1).unique hshift
    rw [Finset.sum_range_one, term_zero] at he
    exact sub_eq_iff_eq_add.mp he

lemma unique_fixed {B : H →L[ℝ] H} (h : ‖B‖ ≤ 1/2) {f g y : H}
    (hf : f = B f + y) (hg : g = B g + y) : f = g := by
  have he : B (f-g) = f-g := by
    rw [map_sub, ← sub_eq_iff_eq_add.mpr hf, ← sub_eq_iff_eq_add.mpr hg, sub_sub_sub_cancel_right]
  have hle := B.le_of_opNorm_le h (f-g)
  rw [he] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

lemma scaled_eq {T : H →L[ℝ] H} {V : Vec N →L[ℝ] H} {r : ℝ}
    (hr : r ≠ 0) (f : H) :
    T f = r • f ↔ f = remainderMap T V r f + r⁻¹ • V (U N f) := by
  rw [remainderMap, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ← smul_add, sub_add_cancel]
  constructor
  · intro he
    rw [he, inv_smul_smul₀ hr]
  · intro he
    exact (smul_inv_smul₀ hr (T f)).symm.trans (congrArg (fun g : H => r • g) he.symm)

lemma parameter_identity {W : Vec N →L[ℝ] H} (u : Vec N) (hu : difference W u = 0) :
    U N (W u) = u := by
  change u - U N (W u) = 0 at hu
  exact (sub_eq_zero.mp hu).symm

lemma determinant {W : Vec N →L[ℝ] H} (T : H →L[ℝ] H) (r : ℝ)
    (he : ∀ f : H, T f = r • f ↔ ∃ u : Vec N, difference W u = 0 ∧ W u = f) :
    (∃ f : H, f ≠ 0 ∧ T f = r • f) ↔
      (LinearMap.toMatrix' (difference W).toLinearMap).det = 0 := by
  rw [LinearMap.det_toMatrix', LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨f,hf,ef⟩
    obtain ⟨u,hu,rfl⟩ := (he f).mp ef
    exact ⟨u,hu,fun h => hf (by rw [h, map_zero])⟩
  · rintro ⟨u,hu,hne⟩
    refine ⟨W u, fun h => hne ?_, (he _).mpr ⟨u,hu,rfl⟩⟩
    exact (parameter_identity (W := W) u hu).symm.trans (by rw [h, map_zero])

lemma reduce_matrix {T : H →L[ℝ] H} {V : Vec N →L[ℝ] H}
    (e : ‖T - V.comp (U N)‖ ≤ 4 * d * Real.sqrt (2/N)) :
    nonzeroRule d T N V := by
  intro r hr h
  let W := liftMap T V r
  have hs := small_remainder hr h e
  obtain ⟨hseries,htail,hfix⟩ := neumann hs
  have hf (u : Vec N) : W u = remainderMap T V r (W u) + r⁻¹ • V u :=
    congrArg (fun g : Vec N →L[ℝ] H => g u) hfix
  have he (f : H) : T f = r • f ↔ ∃ u : Vec N, difference W u = 0 ∧ W u = f := by
    rw [scaled_eq (V := V) hr f]
    constructor
    · intro h₁
      have h₂ := unique_fixed hs (hf (U N f)) h₁
      refine ⟨U N f, ?_, h₂⟩
      change U N f - U N (W (U N f)) = 0
      rw [h₂, sub_self]
    · rintro ⟨u,hu,rfl⟩
      rw [parameter_identity u hu]
      exact hf u
  exact ⟨hseries,htail,determinant T r he,he,parameter_identity⟩

lemma scalar_decay {a b c : ℝ} (ha : 0 ≤ a) (h : a ≤ b*c) :
    ((1+b^2)⁻¹*a)^2 ≤ (1+b^2)⁻¹*c^2 := by
  have hs := pow_le_pow_left₀ ha h 2
  have hp : 0 < 1+b^2 := by positivity
  field_simp
  nlinarith [sq_nonneg c]

lemma general_decay {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {T : X →L[ℝ] X} {C : ℝ} (hT : ‖T‖ ≤ C) (x : X) :
    ‖x - (1+C^2)⁻¹ • ContinuousLinearMap.adjoint T (T x)‖^2 ≤
      ‖x‖^2 - (1+C^2)⁻¹ * ‖T x‖^2 := by
  have ha : ‖ContinuousLinearMap.adjoint T‖ ≤ C := by rwa [LinearIsometryEquiv.norm_map]
  have h := scalar_decay (norm_nonneg _) ((ContinuousLinearMap.adjoint T).le_of_opNorm_le ha (T x))
  rw [norm_sub_sq_real, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  linarith

lemma step_decay {T : H →L[ℝ] H} (hT : ‖T‖ ≤ 8*d) (x : H) :
    ‖step d T x‖ ^ 2 ≤ ‖x‖ ^ 2 - (1 + (8*(d:ℝ))^2)⁻¹ * ‖T x‖ ^ 2 :=
  general_decay hT x

lemma step_bound {T : H →L[ℝ] H} (hT : ‖T‖ ≤ 8*d) : ‖step d T‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have h := step_decay hT x
  have hp : 0 ≤ (1 + (8*(d:ℝ))^2)⁻¹ * ‖T x‖ ^ 2 := by positivity
  nlinarith [norm_nonneg (step d T x), norm_nonneg x]

lemma fixed_iff {T : H →L[ℝ] H} (hT : ‖T‖ ≤ 8*d) (f : H) :
    T f = 0 ↔ step d T f = f := by
  constructor
  · intro h
    change f - (1 + (8*(d:ℝ))^2)⁻¹ • ContinuousLinearMap.adjoint T (T f) = f
    rw [h, map_zero, smul_zero, sub_zero]
  · intro h
    have hd := step_decay hT f
    rw [h] at hd
    by_contra hn
    have hpos := norm_pos_iff.mpr hn
    have hp : 0 < (1 + (8*(d:ℝ))^2)⁻¹ * ‖T f‖ ^ 2 := by positivity
    linarith

lemma null_projection {T : H →L[ℝ] H} (hT : ‖T‖ ≤ 8*d) : zeroRule d T := by
  let K := (step d T).eqLocus (1 : H →L[ℝ] H)
  have hK (f : H) : T f = 0 ↔ f ∈ K := fixed_iff hT f
  have hr (f : H) : T (K.starProjection f) = 0 :=
    (hK _).mpr (K.starProjection_apply_mem f)
  refine ⟨K.starProjection, fun f => ?_, fun f => ?_, hr, ?_⟩
  · exact (step d T).tendsto_birkhoffAverage_orthogonalProjection (step_bound hT) f
  · exact (hK f).trans Submodule.starProjection_eq_self_iff.symm
  · constructor
    · rintro ⟨f,hf,he⟩
      by_contra! ha
      apply hf
      apply total_rat
      intro q
      have hi := Submodule.starProjection_inner_eq_zero (cut q) f ((hK f).mp he)
      rwa [ha q, sub_zero] at hi
    · rintro ⟨q,hq⟩
      exact ⟨_,hq,hr (cut q)⟩

lemma triangle_recurrence {T : H →L[ℝ] H} (hT : represents triangle T)
    (f : H) (hf : T f = 0) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    primitive f x = primitive f ((x-3)/4) := by
  have hae : (fun y => primitive f (min (2*y+1) (1-y))) =ᵐ[μ]
      (fun y => primitive f ((y-1)/2)) := by
    filter_upwards [hT f, Lp.coeFn_zero ℝ 2 μ] with y hy h0
    rw [hf, h0] at hy
    simpa [triangle, sub_eq_zero] using hy.symm
  have he := Measure.eqOn_Icc_of_ae_eq (μ := volume) (by norm_num : (-1:ℝ) ≠ 1) hae
    ((primitive_cont f).comp (show Continuous (fun y : ℝ => min (2*y+1) (1-y)) by
      fun_prop)).continuousOn
    ((primitive_cont f).comp (show Continuous (fun y : ℝ => (y-1)/2) by fun_prop)).continuousOn
  have hy : (x-1)/2 ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [hx.1, hx.2]
  have hid := he hy
  dsimp at hid
  rwa [min_eq_left (by linarith [hx.2]), show (2:ℝ)*((x-1)/2)+1 = x by ring,
    show ((x-1)/2-1)/2 = (x-3)/4 by ring] at hid

lemma triangle_injective (T : H →L[ℝ] H) (hT : represents triangle T) (f : H)
    (hf : T f = 0) : f = 0 := by
  apply total
  intro x hx
  let v : ℕ → ℝ := fun n => -1 + (1/4 : ℝ)^n * (x+1)
  have hv (n : ℕ) : v n ∈ Icc (-1 : ℝ) 1 ∧ primitive f (v n) = primitive f x := by
    induction n with
    | zero =>
      rw [show v 0 = x by simp [v]]
      exact ⟨hx,rfl⟩
    | succ n ih =>
      rw [show v (n+1) = (v n-3)/4 by unfold v; rw [pow_succ]; ring]
      refine ⟨⟨by linarith [ih.1.1], by linarith [ih.1.2]⟩, ?_⟩
      exact (triangle_recurrence hT f hf _ ih.1).symm.trans ih.2
  have hl : Tendsto v atTop (𝓝 (-1)) := by
    simpa [v] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_const (x+1)).const_add (-1)
  have hc := ((primitive_cont f).tendsto _).comp hl
  have hz : Tendsto (primitive f ∘ v) atTop (𝓝 (primitive f x)) :=
    tendsto_const_nhds.congr fun n => (hv n).2.symm
  exact (tendsto_nhds_unique hz hc).trans (primitive_left f le_rfl)


end PolygonSpectrum
end

open PolygonSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_117674.main := by
  refine ⟨?_, triangle_injective⟩
  intro d s
  obtain ⟨T,hT,hb⟩ := exact_operator s
  refine ⟨T,hT,hb,null_projection hb,enough_nodes d,?_⟩
  intro N hN
  obtain ⟨V,hV⟩ := grid_operator s N
  have ha := approximation hT hV hN
  exact ⟨V,hV,ha,reduce_matrix ha⟩
