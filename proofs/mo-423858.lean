import OMAStatements.S_mo_423858

namespace OMA.S_mo_423858

open Set Filter Topology Metric

variable {X : Type}

noncomputable def tail (f : ℝ → ℝ) (k : ℕ) := (Function.swap dslope (0:ℝ))^[k] f

lemma tail_cont {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    ContinuousAt (tail f k) 0 := by
  obtain ⟨p,hp⟩ := hf
  exact (hp.has_fpower_series_iterate_dslope_fslope k).continuousAt

lemma tail_step (f : ℝ → ℝ) (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    tail f (k+1) t = (tail f k t - tail f k 0) / t := by
  unfold tail
  rw [Function.iterate_succ_apply']
  exact (dslope_of_ne _ ht).trans (by rw [slope_def_field, sub_zero])

lemma tail_bound {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ N : ℕ, ∀ k : ℕ, |tail f k 0| ≤ (N+1:ℝ)^(k+1) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨r,hs,hr⟩ := (((hasFPowerSeriesAt_iff.mp hp).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  change 0 < r at hr
  have h := hs.summable.norm
  let C := ∑' i, ‖r^i • p.coeff i‖
  obtain ⟨N,hN⟩ := exists_nat_gt (max C r⁻¹)
  have hC : C ≤ (N+1:ℝ) := by linarith [le_max_left C r⁻¹]
  have hi : r⁻¹ ≤ (N+1:ℝ) := by linarith [le_max_right C r⁻¹]
  refine ⟨N,fun k => ?_⟩
  have he : tail f k 0 = p.coeff k := by
    have h0 : (FormalMultilinearSeries.fslope^[k] p).coeff 0 = tail f k 0 :=
      (hp.has_fpower_series_iterate_dslope_fslope k).coeff_zero 1
    rw [FormalMultilinearSeries.coeff_iterate_fslope,zero_add] at h0
    exact h0.symm
  have hk : ‖r^k • p.coeff k‖ ≤ C := h.le_tsum k (fun i _ => norm_nonneg _)
  rw [norm_smul, norm_pow, Real.norm_of_nonneg hr.le,Real.norm_eq_abs] at hk
  rw [he,pow_succ]
  calc
    _ = (r⁻¹)^k * (r^k * |p.coeff k|) := by
      rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ hr.ne',one_pow,one_mul]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hi k) (hk.trans hC)
      (by positivity) (by positivity)

lemma tail_measurable [MeasurableSpace X] (f : X → ℝ → ℝ)
    (hf : ∀ x, AnalyticAt ℝ (f x) 0)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hne : ∀ n, r n ≠ 0)
    (hm : ∀ n, Measurable (fun x => f x (r n))) (k : ℕ) :
    Measurable (fun x => tail (f x) k 0) := by
  have h (j : ℕ) (hj : ∀ n, Measurable (fun x => tail (f x) j (r n))) :
      Measurable (fun x => tail (f x) j 0) :=
    measurable_of_tendsto_metrizable hj (tendsto_pi_nhds.mpr fun x =>
      (tail_cont (hf x) j).tendsto.comp hr)
  apply h
  induction k with
  | zero => exact hm
  | succ k ih =>
    intro n
    simp_rw [tail_step _ k (hne n)]
    exact ((ih n).sub (h k ih)).div_const _

/-- A directionwise form of the category argument for measurable sets. -/
lemma thick_member [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [MeasurableSpace X]
    [BorelSpace X] [BaireSpace X] (S : ℕ → Set X) (hS : ∀ n, MeasurableSet (S n))
    (h : ∀ x, ∃ n, x ∈ S n) :
    ∃ n, ∀ y : X, ∃ c : ℝ, 0 < c ∧ ∃ x ∈ S n, x + c • y ∈ S n := by
  choose U hu he using fun n => (hS n).residualEq_isOpen
  have hr : ∀ᶠ x in residual X, ∀ n, S n x = U n x :=
    eventually_countable_forall.mpr fun n => he n
  obtain ⟨p,_,hp⟩ := (dense_of_mem_residual hr).inter_open_nonempty univ isOpen_univ univ_nonempty
  obtain ⟨n,hn⟩ := h p
  have hpu : p ∈ U n := Eq.mp (hp n) hn
  refine ⟨n,fun y => ?_⟩
  have ht : Tendsto (fun c : ℝ => p + c • y) (𝓝[>] 0) (𝓝 p) := by
    have h' : Continuous (fun c : ℝ => p + c • y) := by fun_prop
    simpa using (h'.continuousWithinAt (x := (0:ℝ)) (s := Ioi (0:ℝ))).tendsto
  obtain ⟨c,hpc,hc⟩ := ((ht.eventually ((hu n).mem_nhds hpu)).and self_mem_nhdsWithin).exists
  have hc' : Continuous (fun x : X => x + c • y) := by fun_prop
  have hr' : ∀ᶠ x in residual X, ∀ k, S k (x + c • y) = U k (x + c • y) :=
    (tendsto_residual_of_isOpenMap hc' (isOpenMap_add_right _)).eventually hr
  let W := U n ∩ (fun x : X => x + c • y) ⁻¹' U n
  obtain ⟨x,⟨hx,hx'⟩,he1,he2⟩ := (dense_of_mem_residual (hr.and hr')).inter_open_nonempty W
    ((hu n).inter ((hu n).preimage hc')) ⟨p,hpu,hpc⟩
  exact ⟨c,hc,x,Eq.mpr (he1 n) hx,Eq.mpr (he2 n) hx'⟩

lemma diff_step {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (k : ℕ) (a b : ℝ → ℝ) (hb : ContinuousAt b 0)
    (h : ∀ᶠ t in 𝓝 0, tail f k t - tail g k t = a t)
    (he : ∀ t : ℝ, t ≠ 0 → (a t - a 0)/t = b t) :
    ∀ᶠ t in 𝓝 0, tail f (k+1) t - tail g (k+1) t = b t := by
  have hr : ∀ᶠ t in 𝓝[≠] (0:ℝ), tail f (k+1) t - tail g (k+1) t = b t := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
    rw [tail_step _ _ hn,tail_step _ _ hn,←sub_div,←he t hn,←ht,←h.self_of_nhds]
    ring
  have h0 : tail f (k+1) 0 - tail g (k+1) 0 = b 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      (((tail_cont hf _).sub (tail_cont hg _)).tendsto.mono_left nhdsWithin_le_nhds)
      (hb.tendsto.mono_left nhdsWithin_le_nhds) hr
  exact eventually_nhdsWithin_iff.mp hr |>.mono fun t ht => by
    by_cases h' : t = 0
    · exact h' ▸ h0
    exact ht h'

lemma pole_coeff {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (q c : ℝ) (hq : 0 < q) (h : ∀ᶠ t in 𝓝 (0:ℝ), f t - g t = c/(1+q*t^2)) (k : ℕ) :
    tail f (2*k) 0 - tail g (2*k) 0 = c * (-q)^k := by
  have hp (t : ℝ) : 0 < 1+q*t^2 := by positivity
  suffices ∀ᶠ t in 𝓝 (0:ℝ), tail f (2*k) t - tail g (2*k) t = c * (-q)^k / (1+q*t^2) by
    simpa using this.self_of_nhds
  induction k with
  | zero => simpa [tail] using h
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    have h₁ := diff_step hf hg (2*k) (fun t => c*(-q)^k/(1+q*t^2))
      (fun t => c*(-q)^(k+1)*t/(1+q*t^2)) (by fun_prop (disch := positivity)) ih (by
        intro t ht
        rw [pow_succ]
        have := (hp t).ne'
        field_simp
        ring)
    apply diff_step hf hg (2*k+1) (fun t => c*(-q)^(k+1)*t/(1+q*t^2))
      (fun t => c*(-q)^(k+1)/(1+q*t^2)) (by fun_prop (disch := positivity)) h₁
    intro t ht
    have := (hp t).ne'
    field_simp
    ring

lemma trace_obstruction [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [MeasurableSpace X]
    [BorelSpace X] [BaireSpace X] (f : X → ℝ → ℝ)
    (hf : ∀ x, AnalyticAt ℝ (f x) 0)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hne : ∀ n, r n ≠ 0)
    (hm : ∀ n, Measurable (fun x => f x (r n)))
    (hp : ∀ q : ℝ, 0 < q → ∃ y : X, ∀ (x : X) (c : ℝ),
      ∀ᶠ t in 𝓝 (0:ℝ), f (x + c • y) t - f x t = c / (1 + q*t^2)) : False := by
  let S (n : ℕ) := {x | ∀ k : ℕ, |tail (f x) k 0| ≤ (n+1:ℝ)^(k+1)}
  have hmS (n : ℕ) : MeasurableSet (S n) := by
    unfold S
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le (tail_measurable f hf r hr hne hm k).abs measurable_const
  obtain ⟨n,hn⟩ := thick_member S hmS fun x => tail_bound (hf x)
  let B := (n+1:ℝ)
  have hB : 0 < B := by unfold B; positivity
  let q := 2*B^2
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨y,hy⟩ := hp q hq
  obtain ⟨c,hc,x,hx,hz⟩ := hn y
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℝ) by norm_num)).eventually
    (eventually_gt_atTop (2*B/c))).exists
  have he := pole_coeff (hf (x+c•y)) (hf x) q c hq (hy x c) k
  have hu : c*q^k ≤ 2*B^(2*k+1) := by
    have he' : |tail (f (x+c•y)) (2*k) 0 - tail (f x) (2*k) 0| = c*q^k := by
      rw [he,abs_mul,abs_of_pos hc,abs_pow,abs_neg,abs_of_pos hq]
    rw [← he',two_mul (B^(2*k+1))]
    exact (abs_sub _ _).trans (add_le_add (hz _) (hx _))
  have hl : 2*B^(2*k+1) < c*q^k := by
    calc
      _ = (2*B)*(B^2)^k := by rw [pow_succ,pow_mul]; ring
      _ < (2^k*c)*(B^2)^k :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hk) (by positivity)
      _ = _ := by unfold q; rw [mul_pow]; ring
  exact (not_lt.mpr hu) hl

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E}

lemma along_arc {γ : ℝ → E} (hγ : AnalyticAt ℝ γ 0)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ S) {g : E → F} (hg : LocalAnalytic S g)
    (w : F →L[ℝ] ℝ) : AnalyticAt ℝ (fun t => w (g (γ t))) 0 := by
  obtain ⟨h,ha,he⟩ := hg _ hs.self_of_nhds
  have ht : Tendsto γ (𝓝 0) (𝓝[S] γ 0) := tendsto_nhdsWithin_iff.mpr ⟨hγ.continuousAt,hs⟩
  exact (w.analyticAt _).fun_comp ((ha.comp hγ).congr (he.comp_tendsto ht))

lemma pole_section {P : E → F →L[ℝ] F}
    (hP : ∀ p ∈ S, ∀ u, P p (P p u) = P p u)
    (v : F) (hp : LocalAnalytic S (fun p => P p v))
    (L : E →L[ℝ] ℝ) (b q : ℝ) (hq : 0 < q) :
    SectionOf S P (fun p => (1+q*(L p-b)^2)⁻¹ • P p v) := by
  constructor
  · intro p h
    obtain ⟨g,hg,he⟩ := hp p h
    have ha : AnalyticAt ℝ (fun x => 1 + q*(L x - b)^2) p :=
      analyticAt_const.fun_add
        (analyticAt_const.fun_mul (((L.analyticAt p).fun_sub analyticAt_const).fun_pow _))
    refine ⟨_,(ha.fun_inv (by dsimp; positivity)).fun_smul hg,?_⟩
    filter_upwards [he] with x hx
    rw [hx]
  · intro p h
    rw [map_smul,hP p h]

end OMA.S_mo_423858

open OMA.S_mo_423858 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_423858.main := by
  intro E F X _ _ _ _ _ _ _ _ _ _ _ _ S P J γ L v w r hP hp hJ hsur hγ ht hw hr hne _ hm
  have hs := ht.mono fun t h => h.1
  let d (t : ℝ) := w (P (γ t) v)
  have hd : AnalyticAt ℝ d 0 := along_arc hγ hs (hp v) w
  let f (x : X) (t : ℝ) := w (J x (γ t)) / d t
  have hf (x : X) : AnalyticAt ℝ (f x) 0 :=
    (along_arc hγ hs (hJ x).1 w).div hd hw
  apply trace_obstruction f hf r hr hne (fun n => (hm n).div_const _)
  intro q hq
  obtain ⟨y,hy⟩ := hsur _ (pole_section hP v (hp v) L (L (γ 0)) q hq)
  refine ⟨y,fun x c => ?_⟩
  filter_upwards [ht,hd.continuousAt.eventually_ne hw] with t ht' hdt
  have he : w (J y (γ t)) = (1 + q*t^2)⁻¹ * d t := by
    rw [hy ht'.1]
    dsimp only
    rw [ht'.2,map_smul]
    rfl
  unfold f
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,map_add,map_smul,he,smul_eq_mul]
  have hden : 0 < 1 + q*t^2 := by positivity
  field_simp
  ring
