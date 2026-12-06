import OMAStatements.S_mo_181460

open MeasureTheory Filter Topology

namespace MO181460

lemma contDiff_one_of_remainder {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (N : X → Y) (A : X → X →L[ℝ] Y) (C θ : ℝ) (hθ : 0 < θ) (hC : 0 ≤ C)
    (h : ∀ v k, ‖N (v + k) - N v - A v k‖ ≤ C * ‖k‖ ^ (1 + θ)) : ContDiff ℝ 1 N := by
  have hsplit : ∀ t : ℝ, 0 ≤ t → t ^ (1 + θ) = t ^ θ * t := by
    intro t ht
    rw [add_comm, Real.rpow_add_one' ht (by linarith)]
  have hd : ∀ v, HasFDerivAt N (A v) v := by
    intro v
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hcont : Tendsto (fun k : X => C * ‖k‖ ^ θ) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun k : X => C * ‖k‖ ^ θ) :=
        continuous_const.mul (continuous_norm.rpow_const (fun _ => Or.inr hθ.le))
      have h0 := this.tendsto 0
      simpa [Real.zero_rpow hθ.ne'] using h0
    have hev := hcont.eventually (gt_mem_nhds hc)
    filter_upwards [hev] with k hk
    calc ‖N (v + k) - N v - A v k‖ ≤ C * ‖k‖ ^ (1 + θ) := h v k
      _ = (C * ‖k‖ ^ θ) * ‖k‖ := by rw [hsplit _ (norm_nonneg _)]; ring
      _ ≤ c * ‖k‖ := by gcongr
  have hA : ∀ v w, ‖A v - A w‖ ≤ C * (2 + 2 ^ (1 + θ)) * ‖v - w‖ ^ θ := by
    intro v w
    have hK : 0 ≤ C * (2 + 2 ^ (1 + θ)) * ‖v - w‖ ^ θ := by positivity
    rcases eq_or_lt_of_le (norm_nonneg (v - w)) with h0 | hpos
    · have : v = w := by
        have := h0.symm
        rwa [norm_eq_zero, sub_eq_zero] at this
      subst this
      simpa using hK
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hK ?_
    intro x hx
    set δ := ‖v - w‖ with hδ
    set d := v - w with hd'
    set k := δ • x with hk
    have hkn : ‖k‖ = δ := by
      rw [hk, norm_smul, hx, mul_one, Real.norm_of_nonneg hpos.le]
    have e1 := h v k
    have e2 := h w (d + k)
    have e3 := h w d
    have hw1 : w + (d + k) = v + k := by rw [hd']; abel
    have hw2 : w + d = v := by rw [hd']; abel
    rw [hw1] at e2
    rw [hw2] at e3
    have hdk : ‖d + k‖ ≤ 2 * δ := by
      calc ‖d + k‖ ≤ ‖d‖ + ‖k‖ := norm_add_le _ _
        _ = 2 * δ := by rw [hkn]; ring
    have e2' : ‖N (v + k) - N w - A w (d + k)‖ ≤ C * (2 ^ (1 + θ) * δ ^ (1 + θ)) := by
      refine e2.trans ?_
      rw [← Real.mul_rpow (by norm_num) hpos.le]
      gcongr
    rw [hkn] at e1
    have key : (A v - A w) k = -(N (v + k) - N v - A v k) + (N (v + k) - N w - A w (d + k))
        - (N v - N w - A w d) := by
      simp only [sub_apply, map_add]
      abel
    have hb : ‖(A v - A w) k‖ ≤ C * (2 + 2 ^ (1 + θ)) * δ ^ θ * δ := by
      rw [key]
      calc _ ≤ ‖-(N (v + k) - N v - A v k) + (N (v + k) - N w - A w (d + k))‖
              + ‖N v - N w - A w d‖ := norm_sub_le _ _
        _ ≤ ‖-(N (v + k) - N v - A v k)‖ + ‖N (v + k) - N w - A w (d + k)‖
              + ‖N v - N w - A w d‖ := by gcongr; exact norm_add_le _ _
        _ ≤ C * δ ^ (1 + θ) + C * (2 ^ (1 + θ) * δ ^ (1 + θ)) + C * δ ^ (1 + θ) := by
            rw [norm_neg]; gcongr
        _ = C * (2 + 2 ^ (1 + θ)) * δ ^ θ * δ := by rw [hsplit _ hpos.le]; ring
    have hk2 : ‖(A v - A w) k‖ = δ * ‖(A v - A w) x‖ := by
      rw [hk, map_smul, norm_smul, Real.norm_of_nonneg hpos.le]
    rw [hk2] at hb
    have hb' : δ * ‖(A v - A w) x‖ ≤ δ * (C * (2 + 2 ^ (1 + θ)) * δ ^ θ) := by linarith
    exact le_of_mul_le_mul_left hb' hpos
  have hcA : Continuous A := by
    rw [continuous_iff_continuousAt]
    intro w
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have hcont : Tendsto (fun v : X => C * (2 + 2 ^ (1 + θ)) * ‖v - w‖ ^ θ) (𝓝 w) (𝓝 0) := by
      have : Continuous (fun v : X => C * (2 + 2 ^ (1 + θ)) * ‖v - w‖ ^ θ) :=
        continuous_const.mul
          ((continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const
            (fun _ => Or.inr hθ.le))
      have h0 := this.tendsto w
      simpa [Real.zero_rpow hθ.ne'] using h0
    exact squeeze_zero (fun _ => norm_nonneg _) (fun v => hA v w) hcont
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun v => (hd v).differentiableAt, ?_⟩
  have : fderiv ℝ N = A := funext fun v => (hd v).fderiv
  rw [this]
  exact hcA

lemma remainder_bound (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (M : ℝ) (hM : ∀ x, |deriv g x| ≤ M)
    (K : NNReal) (hK : LipschitzWith K (deriv g)) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∀ a b : ℝ, |g (a + b) - g a - deriv g a * b| ≤ ((K : ℝ) + 2 * M) * |b| ^ (1 + θ) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hH : ∀ x y : ℝ, |deriv g x - deriv g y| ≤ ((K : ℝ) + 2 * M) * |x - y| ^ θ := by
    intro x y
    have h1 : |deriv g x - deriv g y| ≤ K * |x - y| := by
      have := hK.dist_le_mul x y
      simpa [Real.dist_eq] using this
    have h2 : |deriv g x - deriv g y| ≤ 2 * M := by
      calc |deriv g x - deriv g y| ≤ |deriv g x| + |deriv g y| := abs_sub _ _
        _ ≤ 2 * M := by linarith [hM x, hM y]
    rcases le_total |x - y| 1 with h | h
    · have : |x - y| ≤ |x - y| ^ θ := by
        have := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x - y)) h hθ0.le hθ1
        simpa using this
      calc |deriv g x - deriv g y| ≤ K * |x - y| := h1
        _ ≤ K * |x - y| ^ θ := by gcongr
        _ ≤ ((K : ℝ) + 2 * M) * |x - y| ^ θ := by
            have : 0 ≤ |x - y| ^ θ := by positivity
            nlinarith
    · have : 1 ≤ |x - y| ^ θ := Real.one_le_rpow h hθ0.le
      calc |deriv g x - deriv g y| ≤ 2 * M := h2
        _ ≤ ((K : ℝ) + 2 * M) * |x - y| ^ θ := by
            have hK0 : (0 : ℝ) ≤ K := K.2
            nlinarith
  intro a b
  have hdiff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) b,
      HasDerivWithinAt (fun t => g (a + t) - g a - deriv g a * t)
        (deriv g (a + t) - deriv g a) (Set.uIcc 0 b) t := by
    intro t _
    have h1 : HasDerivAt (fun t => g (a + t)) (deriv g (a + t)) t :=
      HasDerivAt.comp_const_add a t (hdiff (a + t)).hasDerivAt
    have h2 : HasDerivAt (fun t => deriv g a * t) (deriv g a) t := by
      simpa using (hasDerivAt_id t).const_mul (deriv g a)
    exact ((h1.sub_const (g a)).sub h2).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.uIcc (0 : ℝ) b,
      ‖deriv g (a + t) - deriv g a‖ ≤ ((K : ℝ) + 2 * M) * |b| ^ θ := by
    intro t ht
    have htb : |t| ≤ |b| := by
      rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
    have := hH (a + t) a
    rw [Real.norm_eq_abs]
    refine this.trans ?_
    have hK0 : (0 : ℝ) ≤ K := K.2
    have : |a + t - a| ^ θ ≤ |b| ^ θ := by
      rw [add_sub_cancel_left]
      exact Real.rpow_le_rpow (abs_nonneg _) htb hθ0.le
    gcongr
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_uIcc 0 b)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [add_zero, sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [add_comm 1 θ, Real.rpow_add_one' (abs_nonneg b) (by linarith)]
  ring

lemma exists_mul_clm {α : Type*} [MeasurableSpace α] (μ : Measure α) (a : α → ℝ)
    (ha : AEStronglyMeasurable a μ) (M : ℝ) (hM : ∀ x, |a x| ≤ M) :
    ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ∀ k : Lp ℝ 2 μ, (T k : α → ℝ) =ᵐ[μ] fun x => a x * k x := by
  have hmem : ∀ k : Lp ℝ 2 μ, MemLp (fun x => a x * k x) 2 μ := fun k =>
    MemLp.of_le_mul (Lp.memLp k) (ha.mul (Lp.aestronglyMeasurable k))
      (Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  let T₀ : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun k => (hmem k).toLp _
      map_add' := by
        intro k l
        apply Lp.ext
        filter_upwards [(hmem (k + l)).coeFn_toLp, (hmem k).coeFn_toLp, (hmem l).coeFn_toLp,
          Lp.coeFn_add k l, Lp.coeFn_add ((hmem k).toLp _) ((hmem l).toLp _)] with x e1 e2 e3 e4 e5
        rw [e1, e5, Pi.add_apply, e2, e3, e4, Pi.add_apply, mul_add]
      map_smul' := by
        intro c k
        apply Lp.ext
        filter_upwards [(hmem (c • k)).coeFn_toLp, (hmem k).coeFn_toLp, Lp.coeFn_smul c k,
          Lp.coeFn_smul c ((hmem k).toLp _)] with x e1 e2 e3 e4
        simp only [RingHom.id_apply]
        rw [e1, e4, Pi.smul_apply, e2, e3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
  refine ⟨T₀.mkContinuous M ?_, fun k => (hmem k).coeFn_toLp⟩
  intro k
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(hmem k).coeFn_toLp] with x e
  rw [show (T₀ k) = (hmem k).toLp _ from rfl, e, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

lemma nemytskii_contDiff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Submodule ℝ (Lp ℝ 2 μ × Lp F 2 μ)) (q C : ℝ) (hq2 : 2 < q) (hq4 : q ≤ 4) (hC : 0 ≤ C)
    (hS : ∀ v : V, eLpNorm (v.1.1 : α → ℝ) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C * ‖v‖))
    (g : ℝ → ℝ) (hg : OMA.S_mo_181460.InW2Inf g)
    (N : V → Lp ℝ 2 μ) (hN : ∀ v : V, (N v : α → ℝ) =ᵐ[μ] fun x => g ((v.1.1 : α → ℝ) x)) :
    ContDiff ℝ 1 N := by
  obtain ⟨hg1, -, ⟨M, hM⟩, K, hK⟩ := hg
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hK0 : (0 : ℝ) ≤ K := K.2
  set θ : ℝ := q / 2 - 1 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith
  have hR := remainder_bound g hg1 M hM K hK θ hθ0 hθ1
  have hgc : Continuous (deriv g) := hg1.continuous_deriv (le_refl _)
  have hex : ∀ v : V, ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ∀ k : Lp ℝ 2 μ,
      (T k : α → ℝ) =ᵐ[μ] fun x => deriv g ((v.1.1 : α → ℝ) x) * k x := fun v =>
    exists_mul_clm μ (fun x => deriv g ((v.1.1 : α → ℝ) x))
      (hgc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) M (fun x => hM _)
  choose T hT using hex
  let A : V → V →L[ℝ] Lp ℝ 2 μ := fun v =>
    (T v).comp ((ContinuousLinearMap.fst ℝ (Lp ℝ 2 μ) (Lp F 2 μ)).comp V.subtypeL)
  refine contDiff_one_of_remainder N A (((K : ℝ) + 2 * M) * C ^ (1 + θ)) θ hθ0 (by positivity) ?_
  intro v k
  have hAk : A v k = T v k.1.1 := rfl
  have h1 : (((v + k : V).1.1 : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ]
      (v.1.1 : α → ℝ) + (k.1.1 : α → ℝ) := Lp.coeFn_add v.1.1 k.1.1
  have hae : ∀ᵐ x ∂μ, ‖(N (v + k) - N v - A v k : Lp ℝ 2 μ) x‖
      ≤ ((K : ℝ) + 2 * M) * ‖‖(k.1.1 : α → ℝ) x‖ ^ (1 + θ)‖ := by
    filter_upwards [Lp.coeFn_sub (N (v + k) - N v) (A v k), Lp.coeFn_sub (N (v + k)) (N v),
      hN (v + k), hN v, hT v k.1.1, h1] with x e1 e2 e3 e4 e5 e6
    rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, e4, hAk, e5, e6, Pi.add_apply]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hR _ _
  have hq : (2 : ENNReal) * ENNReal.ofReal (1 + θ) = ENNReal.ofReal q := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [hθ]; ring
  have hE : eLpNorm (N (v + k) - N v - A v k : Lp ℝ 2 μ) 2 μ
      ≤ ENNReal.ofReal (((K : ℝ) + 2 * M) * C ^ (1 + θ) * ‖k‖ ^ (1 + θ)) := by
    calc eLpNorm (N (v + k) - N v - A v k : Lp ℝ 2 μ) 2 μ
        ≤ ENNReal.ofReal ((K : ℝ) + 2 * M)
            * eLpNorm (fun x => ‖(k.1.1 : α → ℝ) x‖ ^ (1 + θ)) 2 μ :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul hae 2
      _ = ENNReal.ofReal ((K : ℝ) + 2 * M)
            * eLpNorm (k.1.1 : α → ℝ) (ENNReal.ofReal q) μ ^ (1 + θ) := by
          rw [eLpNorm_norm_rpow _ (by linarith), hq]
      _ ≤ ENNReal.ofReal ((K : ℝ) + 2 * M) * ENNReal.ofReal (C * ‖k‖) ^ (1 + θ) := by
          gcongr
          exact hS k
      _ = ENNReal.ofReal (((K : ℝ) + 2 * M) * C ^ (1 + θ) * ‖k‖ ^ (1 + θ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
            ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hC (norm_nonneg _), mul_assoc]
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hE

lemma span_testPairs (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ∀ v ∈ Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω), v ∈ OMA.S_mo_181460.testPairs Ω := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, ?_, ?_, ?_⟩
    · have : tsupport (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) = ∅ := by
        rw [tsupport_eq_empty_iff]; rfl
      rw [this]; exact Set.empty_subset _
    · exact Lp.coeFn_zero _ _ _
    · have h0 := Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
      filter_upwards [h0] with x hx
      rw [show ((0 : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) ×
        Lp (EuclideanSpace ℝ (Fin n)) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)).2) = 0 from rfl, hx]
      simp [gradient]
  | add x y _ _ hx hy =>
    obtain ⟨φ, hφ1, hφ2, hφ3, hφ4, hφ5⟩ := hx
    obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5⟩ := hy
    refine ⟨φ + ψ, hφ1.add hψ1, hφ2.add hψ2, ?_, ?_, ?_⟩
    · exact (tsupport_add φ ψ).trans (Set.union_subset hφ3 hψ3)
    · filter_upwards [Lp.coeFn_add x.1 y.1, hφ4, hψ4] with z e1 e2 e3
      rw [show (x + y).1 = x.1 + y.1 from rfl, e1, Pi.add_apply, e2, e3, Pi.add_apply]
    · filter_upwards [Lp.coeFn_add x.2 y.2, hφ5, hψ5] with z e1 e2 e3
      rw [show (x + y).2 = x.2 + y.2 from rfl, e1, Pi.add_apply, e2, e3]
      have d1 : DifferentiableAt ℝ φ z := (hφ1.differentiable (by simp)).differentiableAt
      have d2 : DifferentiableAt ℝ ψ z := (hψ1.differentiable (by simp)).differentiableAt
      simp only [gradient]
      rw [fderiv_add d1 d2, map_add]
  | smul a x _ hx =>
    obtain ⟨φ, hφ1, hφ2, hφ3, hφ4, hφ5⟩ := hx
    refine ⟨a • φ, contDiff_const.smul hφ1, hφ2.smul_left, ?_, ?_, ?_⟩
    · exact (tsupport_smul_subset_right (fun _ => a) φ).trans hφ3
    · filter_upwards [Lp.coeFn_smul a x.1, hφ4] with z e1 e2
      rw [show (a • x).1 = a • x.1 from rfl, e1, Pi.smul_apply, e2, Pi.smul_apply]
    · filter_upwards [Lp.coeFn_smul a x.2, hφ5] with z e1 e2
      rw [show (a • x).2 = a • x.2 from rfl, e1, Pi.smul_apply, e2]
      have d1 : DifferentiableAt ℝ φ z := (hφ1.differentiable (by simp)).differentiableAt
      simp only [gradient]
      rw [fderiv_const_smul d1, map_smul]

lemma sobolev_closure (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (q : ℝ)
    (C : ENNReal) (hC : C ≠ ⊤)
    (h1 : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ω →
      eLpNorm φ (ENNReal.ofReal q) (volume.restrict Ω) ≤
        C * (eLpNorm φ 2 (volume.restrict Ω) + eLpNorm (fderiv ℝ φ) 2 (volume.restrict Ω))) :
    ∀ v ∈ (Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω)).topologicalClosure,
      eLpNorm (v.1 : EuclideanSpace ℝ (Fin n) → ℝ) (ENNReal.ofReal q) (volume.restrict Ω)
        ≤ ENNReal.ofReal ((C.toReal * 2) * ‖v‖) := by
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω with hμ
  -- the bound on the span
  have hspan : ∀ v ∈ Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω),
      eLpNorm (v.1 : EuclideanSpace ℝ (Fin n) → ℝ) (ENNReal.ofReal q) μ
        ≤ ENNReal.ofReal ((C.toReal * 2) * ‖v‖) := by
    intro v hv
    obtain ⟨φ, hφ1, hφ2, hφ3, hφ4, hφ5⟩ := span_testPairs n Ω v hv
    have e1 : eLpNorm φ 2 μ = ENNReal.ofReal ‖v.1‖ := by
      rw [← eLpNorm_congr_ae hφ4, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    have e2 : eLpNorm (fderiv ℝ φ) 2 μ = ENNReal.ofReal ‖v.2‖ := by
      have : eLpNorm (fderiv ℝ φ) 2 μ = eLpNorm (fun x => gradient φ x) 2 μ := by
        refine eLpNorm_congr_norm_ae (Eventually.of_forall fun x => ?_)
        simp only [gradient]
        rw [LinearIsometryEquiv.norm_map]
      rw [this, ← eLpNorm_congr_ae hφ5, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    calc eLpNorm (v.1 : EuclideanSpace ℝ (Fin n) → ℝ) (ENNReal.ofReal q) μ
        = eLpNorm φ (ENNReal.ofReal q) μ := eLpNorm_congr_ae hφ4
      _ ≤ C * (eLpNorm φ 2 μ + eLpNorm (fderiv ℝ φ) 2 μ) := h1 φ hφ1 hφ2 hφ3
      _ = ENNReal.ofReal C.toReal * ENNReal.ofReal (‖v.1‖ + ‖v.2‖) := by
          rw [e1, e2, ENNReal.ofReal_toReal hC,
            ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      _ = ENNReal.ofReal (C.toReal * (‖v.1‖ + ‖v.2‖)) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      _ ≤ ENNReal.ofReal ((C.toReal * 2) * ‖v‖) := by
          apply ENNReal.ofReal_le_ofReal
          have := norm_fst_le v
          have := norm_snd_le v
          have : 0 ≤ C.toReal := ENNReal.toReal_nonneg
          nlinarith
  -- closedness
  have hclosed : IsClosed {v : Lp ℝ 2 μ × Lp (EuclideanSpace ℝ (Fin n)) 2 μ |
      eLpNorm (v.1 : EuclideanSpace ℝ (Fin n) → ℝ) (ENNReal.ofReal q) μ
        ≤ ENNReal.ofReal ((C.toReal * 2) * ‖v‖)} := by
    apply IsSeqClosed.isClosed
    intro vs v hvs hlim
    have hlim1 : Tendsto (fun k => (vs k).1) atTop (𝓝 v.1) :=
      (continuous_fst.tendsto v).comp hlim
    have hmeas := tendstoInMeasure_of_tendsto_Lp hlim1
    obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
    have hle := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal q)
      (f := fun i => ((vs (ns i)).1 : EuclideanSpace ℝ (Fin n) → ℝ))
      (fun i => Lp.aestronglyMeasurable _) (v.1 : EuclideanSpace ℝ (Fin n) → ℝ) hae
    have hlim2 : Tendsto (fun i => ENNReal.ofReal ((C.toReal * 2) * ‖vs (ns i)‖)) atTop
        (𝓝 (ENNReal.ofReal ((C.toReal * 2) * ‖v‖))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      exact ((continuous_const.mul continuous_norm).tendsto v).comp
        (hlim.comp hns.tendsto_atTop)
    refine hle.trans ?_
    rw [← hlim2.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun i => hvs (ns i))
  intro v hv
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hv
  exact closure_minimal (fun v hv => hspan v hv) hclosed hv

lemma eLpNorm_fderiv_restrict (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (p : ENNReal)
    (hfd : Function.support (fderiv ℝ φ) ⊆ Ω) :
    eLpNorm (fderiv ℝ φ) p volume = eLpNorm (fderiv ℝ φ) p (volume.restrict Ω) := by
  rw [← eLpNorm_norm (fderiv ℝ φ), ← eLpNorm_norm (fderiv ℝ φ)]
  refine (eLpNorm_restrict_eq_of_support_subset ?_).symm
  intro y hy
  apply hfd
  rw [Function.mem_support] at hy ⊢
  exact fun h => hy (by rw [h, norm_zero])

lemma sobolev_test_ge_two (m : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (m + 2))))
    (hb : Bornology.IsBounded Ω) :
    ∃ q : ℝ, 2 < q ∧ q ≤ 4 ∧ ∃ C : ENNReal, C ≠ ⊤ ∧
      ∀ φ : EuclideanSpace ℝ (Fin (m + 2)) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ω →
      eLpNorm φ (ENNReal.ofReal q) (volume.restrict Ω) ≤
        C * (eLpNorm φ 2 (volume.restrict Ω) + eLpNorm (fderiv ℝ φ) 2 (volume.restrict Ω)) := by
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).restrict Ω with hμ
  have hfin : μ Set.univ ≠ ⊤ := by
    rw [hμ, Measure.restrict_apply_univ]; exact hb.measure_lt_top.ne
  set p : NNReal := (2 * m + 4) / (m + 3) with hp
  set q : NNReal := (2 * m + 4) / (m + 1) with hq
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpR : (p : ℝ) = (2 * m + 4) / (m + 3) := by rw [hp]; push_cast; rfl
  have hqR : (q : ℝ) = (2 * m + 4) / (m + 1) := by rw [hq]; push_cast; rfl
  have hp1 : (1 : NNReal) ≤ p := by
    rw [← NNReal.coe_le_coe, hpR, NNReal.coe_one, le_div_iff₀ (by positivity)]; linarith
  have hp2 : (p : ℝ) ≤ 2 := by
    rw [hpR, div_le_iff₀ (by positivity)]; linarith
  have hp0 : (0 : ℝ) < p := by rw [hpR]; positivity
  have hexp : 0 ≤ 1 / (p : ENNReal).toReal - 1 / (2 : ENNReal).toReal := by
    rw [ENNReal.coe_toReal, ENNReal.toReal_ofNat, sub_nonneg]
    exact one_div_le_one_div_of_le hp0 hp2
  refine ⟨(q : ℝ), ?_, ?_, eLpNormLESNormFDerivOfLeConst ℝ volume Ω p q
    * μ Set.univ ^ (1 / (p : ENNReal).toReal - 1 / (2 : ENNReal).toReal), ?_, ?_⟩
  · rw [hqR, lt_div_iff₀ (by positivity)]; linarith
  · rw [hqR, div_le_iff₀ (by positivity)]; linarith
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp hfin)
  · intro φ h1 h2 h3
    have hsupp : Function.support φ ⊆ Ω := (subset_tsupport φ).trans h3
    have hpn : p < Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) := by
      rw [finrank_euclideanSpace_fin, ← NNReal.coe_lt_coe, hpR]
      push_cast
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hpq : (p : ℝ)⁻¹ - (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) : ℝ)⁻¹
        ≤ (q : ℝ)⁻¹ := by
      rw [finrank_euclideanSpace_fin, hpR, hqR]
      push_cast
      apply le_of_eq
      field_simp
      ring
    have key := eLpNorm_le_eLpNorm_fderiv_of_le (F := ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))) (h1.of_le (by simp)) hsupp hp1 hpn hpq hb
    have hfd : Function.support (fderiv ℝ φ) ⊆ Ω := fun y hy => h3 (support_fderiv_subset ℝ hy)
    have e1 : eLpNorm (fderiv ℝ φ) p volume = eLpNorm (fderiv ℝ φ) p μ :=
      eLpNorm_fderiv_restrict _ Ω φ p hfd
    have e2 : eLpNorm (fderiv ℝ φ) p μ ≤ eLpNorm (fderiv ℝ φ) 2 μ
        * μ Set.univ ^ (1 / (p : ENNReal).toReal - 1 / (2 : ENNReal).toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (by
          rw [show (2 : ENNReal) = ((2 : NNReal) : ENNReal) by simp, ENNReal.coe_le_coe,
            ← NNReal.coe_le_coe]
          simpa using hp2)
        (h1.continuous_fderiv (by simp)).aestronglyMeasurable
    rw [ENNReal.ofReal_coe_nnreal]
    calc eLpNorm φ q μ ≤ eLpNorm φ q volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNormLESNormFDerivOfLeConst ℝ volume Ω p q * eLpNorm (fderiv ℝ φ) p volume := key
      _ ≤ eLpNormLESNormFDerivOfLeConst ℝ volume Ω p q * (eLpNorm (fderiv ℝ φ) 2 μ
            * μ Set.univ ^ (1 / (p : ENNReal).toReal - 1 / (2 : ENNReal).toReal)) := by
          rw [e1]; gcongr
      _ ≤ (eLpNormLESNormFDerivOfLeConst ℝ volume Ω p q
            * μ Set.univ ^ (1 / (p : ENNReal).toReal - 1 / (2 : ENNReal).toReal))
            * (eLpNorm φ 2 μ + eLpNorm (fderiv ℝ φ) 2 μ) := by
          rw [mul_comm (eLpNorm (fderiv ℝ φ) 2 μ), ← mul_assoc]
          gcongr
          exact le_add_self

lemma sup_bound_one (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (h1 : ContDiff ℝ 1 φ)
    (h2 : HasCompactSupport φ) (x : EuclideanSpace ℝ (Fin 1)) :
    ‖φ x‖ₑ ≤ eLpNorm (fderiv ℝ φ) 1 volume := by
  let L : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  let ψ : ℝ → ℝ := φ ∘ L
  have hψ1 : ContDiff ℝ 1 ψ := h1.comp L.contDiff
  have hψ2 : HasCompactSupport ψ := h2.comp_isClosedEmbedding L.toHomeomorph.isClosedEmbedding
  have hder : ∀ t, ‖deriv ψ t‖ₑ ≤ ‖fderiv ℝ φ (L t)‖ₑ := by
    intro t
    have hφd : HasFDerivAt φ (fderiv ℝ φ (L t)) (L t) :=
      (h1.differentiable (by norm_num) (L t)).hasFDerivAt
    have hL : HasDerivAt (fun s : ℝ => L s) (L 1) t :=
      (L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).hasDerivAt
    have hcomp := hφd.comp_hasDerivAt t hL
    rw [show deriv ψ t = fderiv ℝ φ (L t) (L 1) from hcomp.deriv, ← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    calc ‖fderiv ℝ φ (L t) (L 1)‖ ≤ ‖fderiv ℝ φ (L t)‖ * ‖L 1‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ φ (L t)‖ := by rw [L.norm_map]; simp
  have hx : φ x = ψ (L.symm x) := by simp [ψ]
  rw [hx, ← HasCompactSupport.integral_Iic_deriv_eq hψ1 hψ2 (L.symm x)]
  calc ‖∫ t in Set.Iic (L.symm x), deriv ψ t‖ₑ
      ≤ ∫⁻ t in Set.Iic (L.symm x), ‖deriv ψ t‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ t, ‖deriv ψ t‖ₑ := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ t, ‖fderiv ℝ φ (L t)‖ₑ := lintegral_mono hder
    _ = ∫⁻ y, ‖fderiv ℝ φ y‖ₑ :=
        L.measurePreserving.lintegral_comp_emb L.toHomeomorph.measurableEmbedding
          (fun y => ‖fderiv ℝ φ y‖ₑ)
    _ = eLpNorm (fderiv ℝ φ) 1 volume := eLpNorm_one_eq_lintegral_enorm.symm

lemma sobolev_test_one (Ω : Set (EuclideanSpace ℝ (Fin 1))) (hb : Bornology.IsBounded Ω) :
    ∃ q : ℝ, 2 < q ∧ q ≤ 4 ∧ ∃ C : ENNReal, C ≠ ⊤ ∧
      ∀ φ : EuclideanSpace ℝ (Fin 1) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ω →
      eLpNorm φ (ENNReal.ofReal q) (volume.restrict Ω) ≤
        C * (eLpNorm φ 2 (volume.restrict Ω) + eLpNorm (fderiv ℝ φ) 2 (volume.restrict Ω)) := by
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Ω with hμ
  have hfin : μ Set.univ ≠ ⊤ := by
    rw [hμ, Measure.restrict_apply_univ]; exact hb.measure_lt_top.ne
  have hexp : 0 ≤ 1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal := by
    rw [ENNReal.toReal_one, ENNReal.toReal_ofNat]; norm_num
  refine ⟨4, by norm_num, le_refl _,
    μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal)
      * μ Set.univ ^ (ENNReal.ofReal 4).toReal⁻¹, ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp hfin)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin)
  · intro φ h1 h2 h3
    have hfd : Function.support (fderiv ℝ φ) ⊆ Ω := fun y hy => h3 (support_fderiv_subset ℝ hy)
    have e1 : eLpNorm (fderiv ℝ φ) 1 volume = eLpNorm (fderiv ℝ φ) 1 μ :=
      eLpNorm_fderiv_restrict _ Ω φ 1 hfd
    have e2 : eLpNorm (fderiv ℝ φ) 1 μ ≤ eLpNorm (fderiv ℝ φ) 2 μ
        * μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
        (h1.continuous_fderiv (by simp)).aestronglyMeasurable
    have hb' : ∀ᵐ x ∂μ, ‖φ x‖ₑ ≤ eLpNorm (fderiv ℝ φ) 1 volume :=
      Eventually.of_forall (sup_bound_one φ (h1.of_le (by simp)) h2)
    calc eLpNorm φ (ENNReal.ofReal 4) μ
        ≤ eLpNorm (fderiv ℝ φ) 1 volume • μ Set.univ ^ (ENNReal.ofReal 4).toReal⁻¹ :=
          eLpNorm_le_of_ae_enorm_bound hb'
      _ ≤ (eLpNorm (fderiv ℝ φ) 2 μ
            * μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal))
            * μ Set.univ ^ (ENNReal.ofReal 4).toReal⁻¹ := by
          rw [smul_eq_mul, e1]; gcongr
      _ ≤ (μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal)
            * μ Set.univ ^ (ENNReal.ofReal 4).toReal⁻¹)
            * (eLpNorm φ 2 μ + eLpNorm (fderiv ℝ φ) 2 μ) := by
          rw [mul_assoc, mul_comm (eLpNorm (fderiv ℝ φ) 2 μ)]
          gcongr
          exact le_add_self

lemma sobolev_test_zero (Ω : Set (EuclideanSpace ℝ (Fin 0))) (hb : Bornology.IsBounded Ω) :
    ∃ q : ℝ, 2 < q ∧ q ≤ 4 ∧ ∃ C : ENNReal, C ≠ ⊤ ∧
      ∀ φ : EuclideanSpace ℝ (Fin 0) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ω →
      eLpNorm φ (ENNReal.ofReal q) (volume.restrict Ω) ≤
        C * (eLpNorm φ 2 (volume.restrict Ω) + eLpNorm (fderiv ℝ φ) 2 (volume.restrict Ω)) := by
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin 0))).restrict Ω with hμ
  have hfin : μ Set.univ ≠ ⊤ := by
    rw [hμ, Measure.restrict_apply_univ]; exact hb.measure_lt_top.ne
  by_cases hμ0 : μ = 0
  · refine ⟨4, by norm_num, le_refl _, 0, by simp, ?_⟩
    intro φ _ _ _
    rw [hμ0]; simp
  · have hm0 : μ Set.univ ≠ 0 := by
      simpa using hμ0
    have h40 : ENNReal.ofReal 4 ≠ 0 := by simp
    have hA0 : μ Set.univ ^ (1 / (2 : ENNReal).toReal) ≠ 0 := by
      simp [hm0]
    have hAt : μ Set.univ ^ (1 / (2 : ENNReal).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
    refine ⟨4, by norm_num, le_refl _, μ Set.univ ^ (1 / (ENNReal.ofReal 4).toReal)
      * (μ Set.univ ^ (1 / (2 : ENNReal).toReal))⁻¹, ?_, ?_⟩
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin)
        (ENNReal.inv_ne_top.2 hA0)
    · intro φ _ _ _
      have hφ : φ = fun _ => φ 0 := by
        funext x
        congr 1
        ext i
        exact Fin.elim0 i
      have e4 : eLpNorm φ (ENNReal.ofReal 4) μ
          = ‖φ 0‖ₑ * μ Set.univ ^ (1 / (ENNReal.ofReal 4).toReal) := by
        conv_lhs => rw [hφ]
        exact eLpNorm_const _ h40 hμ0
      have e2 : eLpNorm φ 2 μ = ‖φ 0‖ₑ * μ Set.univ ^ (1 / (2 : ENNReal).toReal) := by
        conv_lhs => rw [hφ]
        exact eLpNorm_const _ (by norm_num) hμ0
      rw [e4, e2]
      calc ‖φ 0‖ₑ * μ Set.univ ^ (1 / (ENNReal.ofReal 4).toReal)
          = μ Set.univ ^ (1 / (ENNReal.ofReal 4).toReal)
              * (μ Set.univ ^ (1 / (2 : ENNReal).toReal))⁻¹
              * (‖φ 0‖ₑ * μ Set.univ ^ (1 / (2 : ENNReal).toReal)) := by
            rw [mul_assoc, ← mul_assoc _ ‖φ 0‖ₑ, mul_comm _ ‖φ 0‖ₑ, mul_assoc ‖φ 0‖ₑ,
              ENNReal.inv_mul_cancel hA0 hAt, mul_one, mul_comm]
        _ ≤ _ := by
            gcongr
            exact le_self_add

lemma sobolev_test (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded Ω) :
    ∃ q : ℝ, 2 < q ∧ q ≤ 4 ∧ ∃ C : ENNReal, C ≠ ⊤ ∧
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ω →
      eLpNorm φ (ENNReal.ofReal q) (volume.restrict Ω) ≤
        C * (eLpNorm φ 2 (volume.restrict Ω) + eLpNorm (fderiv ℝ φ) 2 (volume.restrict Ω)) := by
  match n, Ω, hb with
  | 0, Ω, hb => exact sobolev_test_zero Ω hb
  | 1, Ω, hb => exact sobolev_test_one Ω hb
  | m + 2, Ω, hb => exact sobolev_test_ge_two m Ω hb

end MO181460

theorem OMA.solution : type_of% @OMA.S_mo_181460.main := by
  intro n Ω _ hb g _ hg V hV N hN
  obtain ⟨q, hq2, hq4, C, hC, h1⟩ := MO181460.sobolev_test n Ω hb
  have hS := MO181460.sobolev_closure n Ω q C hC h1
  refine MO181460.nemytskii_contDiff _ V q (C.toReal * 2) hq2 hq4
    (mul_nonneg ENNReal.toReal_nonneg (by norm_num)) ?_ g hg N hN
  intro v
  have hv : v.1 ∈ (Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω)).topologicalClosure := by
    rw [← hV]; exact v.2
  exact hS v.1 hv
