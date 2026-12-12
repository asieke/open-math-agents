import OMAStatements.S_mo_347414

open Set Filter MeasureTheory Real
open scoped RealInnerProductSpace ENNReal ContDiff Topology

namespace OMA.S_mo_347414

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma metric_pointwise {η : ℝ} (hp : 0 ≤ η) (hu : η ≤ 1)
    {A : Frame E} (ha : ‖A - 1‖ ≤ η) (v : E) :
    (1-η)*‖v‖ ≤ √⟪v,A v⟫ ∧ √⟪v,A v⟫ ≤ (1+η)*‖v‖ := by
  have h := (abs_real_inner_le_norm v ((A-1) v)).trans (mul_le_mul_of_nonneg_left
    (((A-1).le_opNorm v).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg v))) (norm_nonneg v))
  rw [sub_apply,one_apply_eq_self,inner_sub_right,
      real_inner_self_eq_norm_sq,abs_le] at h
  constructor
  · apply Real.le_sqrt_of_sq_le
    linarith [h.1,mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hu)) (sq_nonneg ‖v‖)]
  · rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith [h.2,mul_nonneg (add_nonneg hp (sq_nonneg η)) (sq_nonneg ‖v‖)]⟩

end

section

variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma path_comparison {η : ℝ} (hp : 0 ≤ η) (hu : η ≤ 1)
    {A : X → Frame E} (hA : Measurable A) (ha : ∀ x, ‖A x - 1‖ ≤ η)
    {q : ℝ → X × E} (hq : Measurable q)
    (hi : IntegrableOn (fun t => ‖(q t).2‖) (Icc (0:ℝ) 1)) :
    (1-η)*lengthIn (fun _ => 1) q ≤ lengthIn A q ∧
    lengthIn A q ≤ (1+η)*lengthIn (fun _ => 1) q := by
  have hm : Continuous (fun v : E × Frame E => √⟪v.1,v.2 v.1⟫) :=
    (continuous_fst.inner (𝕜:=ℝ) (continuous_snd.clm_apply continuous_fst)).sqrt
  have hm' := hm.measurable.comp (hq.snd.prodMk (hA.comp hq.fst))
  change Integrable _ (volume.restrict (Icc (0:ℝ) 1)) at hi
  have hi' : Integrable (fun t => √⟪(q t).2,A (q t).1 (q t).2⟫)
      (volume.restrict (Icc (0:ℝ) 1)) := by
    apply (hi.const_mul (1+η)).mono' hm'.aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (metric_pointwise hp hu (ha (q t).1) _).2
  simp only [lengthIn,one_apply_eq_self,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  rw [← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono (hi.const_mul (1-η)) hi' fun t =>
           (metric_pointwise hp hu (ha (q t).1) _).1,
         integral_mono hi' (hi.const_mul (1+η)) fun t =>
           (metric_pointwise hp hu (ha (q t).1) _).2⟩

end

section

variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace X] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma dist_le_length {P : Family X E} {x y : X} (A : X → Frame E)
    {q} (hq : q ∈ P x y) : distanceIn P A x y ≤ lengthIn A q := by
  refine csInf_le ⟨0,?_⟩ (mem_image_of_mem _ hq)
  rintro _ ⟨p,_,rfl⟩
  exact integral_nonneg fun t => Real.sqrt_nonneg _

omit [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma dist_comparison_aux {P : Family X E} (hne : ∀ x y, (P x y).Nonempty)
    {A B : X → Frame E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x y, ∀ q ∈ P x y, r * lengthIn A q ≤ lengthIn B q) (x y : X) :
    r * distanceIn P A x y ≤ distanceIn P B x y := by
  refine le_csInf ((hne x y).image _) ?_
  rintro _ ⟨p,hp,rfl⟩
  exact (mul_le_mul_of_nonneg_left (dist_le_length A hp) hr).trans (h x y p hp)

lemma distance_comparison {η : ℝ} (hp : 0 ≤ η) (hu : η ≤ 1)
    {A : X → Frame E} (hA : Measurable A) (ha : ∀ x, ‖A x - 1‖ ≤ η)
    {P : Family X E} (hP : Paths P) (x y : X) :
    |distanceIn P A x y - distanceIn P (fun _ => 1) x y| ≤
      η * distanceIn P (fun _ => 1) x y := by
  have hc := fun x y q hq => path_comparison hp hu hA ha
    ((hP.1 x y).2 q hq).1 ((hP.1 x y).2 q hq).2
  have hne := fun x y => (hP.1 x y).1
  have h1 := dist_comparison_aux hne (sub_nonneg.mpr hu)
    (fun x y q hq => (hc x y q hq).1) x y
  have h2 : distanceIn P A x y ≤ (1+η)*distanceIn P (fun _ => 1) x y := by
    rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < 1+η)]
    refine le_csInf ((hne x y).image _) ?_
    rintro _ ⟨p,hq,rfl⟩
    rw [div_le_iff₀ (by positivity : 0 < 1+η),mul_comm]
    exact (dist_le_length A hq).trans (hc x y p hq).2
  rw [abs_le]
  constructor <;> linarith

end

section

lemma density_control (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ M : Frame E,
      ‖M - 1‖ ≤ δ → |√(M.det) - 1| ≤ η := by
  have hc : Continuous (fun M : Frame E => √(M.det)) :=
    ContinuousLinearMap.continuous_det.sqrt
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := 1)) η hη
  refine ⟨δ/2,by positivity,fun M hM => ?_⟩
  have ht := h (x:=M) (by rw [dist_eq_norm]; linarith)
  have hone : (1 : Frame E).det = 1 := by
    change LinearMap.det (1 : E →ₗ[ℝ] E) = 1
    exact map_one _
  simpa [Real.dist_eq,hone] using ht.le

end

section

variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma measure_comparison (μ : Measure X) [IsFiniteMeasure μ]
    {A : X → Frame E} (hA : Measurable A) {η : ℝ} (hp : 0 ≤ η)
    (ha : ∀ x, |√((A x).det) - 1| ≤ η) :
    IsFiniteMeasure (volumeIn μ A) ∧ ∀ s : Set X, MeasurableSet s →
      |(volumeIn μ A).real s - μ.real s| ≤ η * μ.real univ := by
  let d := fun x => √((A x).det)
  have hd : ∀ x, 0 ≤ d x := fun x => Real.sqrt_nonneg _
  have hi : Integrable d μ := by
    have hm : Measurable d := ContinuousLinearMap.continuous_det.sqrt.measurable.comp hA
    apply (integrable_const (μ:=μ) (1+η)).mono' hm.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (hd x)]
    change ∀ x, |d x - 1| ≤ η at ha
    linarith [(abs_le.mp (ha x)).2]
  have he : ∀ s : Set X, MeasurableSet s →
      volumeIn μ A s = ENNReal.ofReal (∫ x in s, d x ∂μ) := by
    intro s hs
    rw [volumeIn,withDensity_apply _ hs,
      ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall hd)]
  refine ⟨⟨by rw [he univ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩,fun s hs => ?_⟩
  have h1 : Integrable (fun _ : X => (1:ℝ)) (μ.restrict s) := integrable_const _
  have h2 : Integrable d (μ.restrict s) := hi.integrableOn
  have h3 := norm_integral_le_integral_norm (μ:=μ.restrict s) (fun x => d x - 1)
  have h4 : ∫ x in s, ‖d x - 1‖ ∂μ ≤ ∫ _ in s, η ∂μ :=
    integral_mono (h2.sub h1).norm (integrable_const _) (fun x => by
      change ‖d x - 1‖ ≤ η
      rw [Real.norm_eq_abs]
      exact ha x)
  rw [integral_sub h2 h1,setIntegral_const,smul_eq_mul,mul_one,Real.norm_eq_abs] at h3
  rw [setIntegral_const,smul_eq_mul,mul_comm] at h4
  rw [measureReal_def,he s hs,ENNReal.toReal_ofReal (integral_nonneg hd)]
  exact (h3.trans h4).trans (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hp)

end

section

variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma simultaneous_convergence (P : Family X E) (μ : Measure X) [IsFiniteMeasure μ]
    (A : ℕ → X → Frame E) (hP : Paths P) (hA : ∀ n, Measurable (A n))
    (hc : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x, ‖A n x - 1‖ ≤ η) :
    UniformLimit P μ A := by
  intro ε hε
  obtain ⟨D,hD,hd⟩ := hP.2
  let C := D + μ.real univ + 1
  have hμ : 0 ≤ μ.real univ := measureReal_nonneg
  have hC : 0 < C := by unfold C; positivity
  let η := min (1:ℝ) (ε/C)
  have hp : 0 < η := by unfold η; positivity
  have hb : η * C ≤ ε := (le_div_iff₀ hC).mp (min_le_right _ _)
  obtain ⟨δ,hδ,h⟩ := density_control E hp
  filter_upwards [hc (min η δ) (lt_min hp hδ)] with n hn
  have hm := measure_comparison μ (hA n) hp.le (fun x => h _ ((le_min_iff.mp (hn x)).2))
  refine ⟨fun x y => ?_,hm.1,fun s hs => ?_⟩
  · have ht := distance_comparison hp.le (show η ≤ 1 from min_le_left _ _) (hA n)
      (fun z => (le_min_iff.mp (hn z)).1) hP x y
    exact ht.trans ((mul_le_mul_of_nonneg_left (show distanceIn P (fun _ => 1) x y ≤ C from by
      unfold C; linarith [hd x y]) hp.le).trans hb)
  · exact (hm.2 s hs).trans ((mul_le_mul_of_nonneg_left (show μ.real univ ≤ C by
      unfold C; linarith) hp.le).trans hb)

end

section

noncomputable def wave (a b x : ℝ) := 1+a*cos (b*x)

lemma wave_rate (a b x : ℝ) :
    HasDerivAt (wave a b) (-a*b*sin (b*x)) x := by
  have h := ((((hasDerivAt_id' x).const_mul b).cos).const_mul a).const_add 1
  unfold wave
  convert h using 1 <;> first | rfl | ring

lemma wave_curvature (a b x : ℝ) :
    gaussian (wave a b) x = a*b^2/2 * cos (b*x) := by
  have h : deriv (wave a b) = fun x => -a*b*sin (b*x) := funext fun x =>
    (wave_rate a b x).deriv
  rw [gaussian,h,((((hasDerivAt_id' x).const_mul b).sin).const_mul (-a*b)).deriv]
  ring

lemma jacobi_solution {β : ℝ} (hp : 0 < β) :
    ∃ j : ℝ → ℝ, ContDiff ℝ ∞ j ∧ j 0 = 0 ∧ deriv j 0 = 1 ∧ j (π/β) = 0 ∧
      (∀ t ∈ Ioo (0:ℝ) (π/β), 0 < j t) ∧ ∀ t, deriv (deriv j) t + β^2 * j t = 0 := by
  let j : ℝ → ℝ := fun t => sin (β*t)/β
  have h : deriv j = fun t => cos (β*t) := by
    funext t
    unfold j
    rw [((((hasDerivAt_id' t).const_mul β).sin).div_const β).deriv]
    field_simp
  refine ⟨j,by unfold j; fun_prop,by simp [j],by simp [h],?_,?_,?_⟩
  · simp [j,mul_div_cancel₀ π hp.ne']
  · intro t ht
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hp ht.1)
      (by rw [mul_comm]; exact (lt_div_iff₀ hp).mp ht.2)) hp
  · intro t
    rw [h,(((hasDerivAt_id' t).const_mul β).cos).deriv]
    unfold j
    field_simp
    ring

end

section

lemma wave_small (a : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    (h : a ≤ min δ 1 / 8) (h' : a*n ≤ min δ 1 / 8) :
    Torus (wave a n) δ := by
  have h1 : a ≤ 1/8 := h.trans (by gcongr; exact min_le_right _ _)
  have h2 : a ≤ δ/8 := h.trans (by gcongr; exact min_le_left _ _)
  have h3 : a*n ≤ δ/8 := h'.trans (by gcongr; exact min_le_left _ _)
  refine ⟨by unfold wave; fun_prop,fun x => ?_,fun x => ?_⟩
  · simp [wave,mul_add,Real.cos_add_nat_mul_two_pi]
  · have hx : |wave a n x - 1| ≤ a := by
      simp only [wave,add_sub_cancel_left,abs_mul,abs_of_pos ha]
      exact mul_le_of_le_one_right ha.le (Real.abs_cos_le_one _)
    have hx' : 1/2 ≤ wave a n x := by linarith [(abs_le.mp hx).1]
    have hp : 0 < wave a n x := by linarith
    have hd : |-a*n*sin (n*x)| ≤ δ/8 := by
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos ha,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans h3
    refine ⟨hp,inv_mul_cancel₀ hp.ne',by linarith,?_,?_,?_⟩
    · rw [show (wave a n x)⁻¹ - 1 = (1-wave a n x)/wave a n x by field_simp,
        abs_div,abs_sub_comm,abs_of_pos hp,div_le_iff₀ hp]
      nlinarith
    · rw [(wave_rate _ _ _).deriv]
      linarith
    · change |deriv (wave a n)⁻¹ x| ≤ δ
      rw [((wave_rate _ _ _).inv hp.ne').deriv,abs_div,abs_neg,abs_of_pos (sq_pos_of_pos hp),
        div_le_iff₀ (sq_pos_of_pos hp)]
      have hb : 1/4 ≤ (wave a n x)^2 := by nlinarith
      nlinarith

end

section

lemma choose_wave {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) :
    ∃ F, Torus F δ ∧ deriv F 0 = 0 ∧
    (∀ x, |gaussian F x| ≤ β^2) ∧ gaussian F 0 = β^2 ∧
    ∃ x, gaussian F x = -β^2 := by
  let r := min δ 1 / 8
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (2*β^2/r))
  rw [max_lt_iff,div_lt_iff₀ hr] at hn
  have hn' : 0 < (n:ℝ) := by linarith [hn.1]
  let a := 2*β^2/(n:ℝ)^2
  have ha : 0 < a := by unfold a; positivity
  have he : a*(n:ℝ)^2/2 = β^2 := by unfold a; field_simp
  have hb : a*(n:ℝ) ≤ r := by
    apply le_of_mul_le_mul_right _ hn'
    linarith [hn.2]
  have hc : a ≤ r := (le_mul_of_one_le_right ha.le hn.1.le).trans hb
  have hk : ∀ x, gaussian (wave a n) x = β^2*cos (n*x) :=
    fun x => by rw [wave_curvature,he]
  refine ⟨wave a n,wave_small a n hδ ha hc hb,?_,?_,?_,π/n,?_⟩
  · rw [(wave_rate _ _ _).deriv]
    simp
  · intro x
    rw [hk,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  · simp [hk]
  · simp [hk,mul_div_cancel₀ π hn'.ne']

end

end OMA.S_mo_347414

open OMA.S_mo_347414

theorem OMA.solution : type_of% @OMA.S_mo_347414.main := by
  constructor
  · intro X E _ _ _ _ _ _ P μ _ A hP hA hc
    exact simultaneous_convergence P μ A hP hA hc
  · intro δ β hδ hβ
    obtain ⟨F,hF,h0,hk,hk0,hx⟩ := choose_wave hδ hβ
    obtain ⟨j,hj,hj0,hj1,hjt,hpos,he⟩ := jacobi_solution hβ
    exact ⟨F,j,hF,h0,hk,hk0,hx,hj,hj0,hj1,hjt,hpos,fun t => by rw [hk0]; exact he t⟩
