import OMAStatements.S_mo_175747

/-!
First upgrade separate holomorphy plus continuity to Fréchet
differentiability. For each coordinate use Schwarz on the difference
between two parallel slices. Uniform continuity gives an arbitrarily
small Lipschitz bound from the center for this difference.
-/

open Set MeasureTheory Complex Metric Filter Topology Asymptotics
open scoped Interval

namespace OMA.S_mo_175747

variable {d n : ℕ} {G : Set (Vec d)} {x : Vec d} {f : Vec d → ℂ}
    {ν : Measure (Vec d)} {ρ : Vec d → ℂ} {F : Vec d → Vec n}

theorem axis_diff (x : Vec d) (i : Fin d) : Differentiable ℂ (axis x i) :=
  (differentiable_const x).add (ContinuousLinearMap.single ℂ (fun _ => ℂ) i).differentiable

def Slices (G : Set (Vec d)) (f : Vec d → ℂ) : Prop :=
  ∀ (x : Vec d) (i : Fin d), DifferentiableOn ℂ (f ∘ axis x i) (axis x i ⁻¹' G)

theorem parallel_bound (hG : IsOpen G) (hf : ContinuousOn f G) (hd : Slices G f)
    (hx : x ∈ G) (i : Fin d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : Vec d, ‖h‖ < δ → ∀ z : ℂ, ‖z‖ < δ →
      ‖f (axis (x + h) i z) - f (axis x i z) - (f (x + h) - f x)‖ ≤ ε * ‖z‖ := by
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hG.mem_nhds hx)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hu := (isCompact_closedBall x R).uniformContinuousOn_of_continuous (hf.mono hsub)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hu (ε * r / 2) (by positivity)
  refine ⟨min r δ, lt_min hr hδ, fun h hh z hz => ?_⟩
  obtain ⟨hh₁, hh₂⟩ := lt_min_iff.mp hh
  have hb (y : Vec d) (hy : ‖y‖ < r) (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) :
      axis (x + y) i w ∈ closedBall x R := by
    rw [mem_ball, dist_zero_right] at hw
    rw [mem_closedBall, axis, add_assoc, dist_self_add_left]
    refine (norm_add_le _ _).trans ?_
    rw [Pi.norm_single]
    dsimp [r] at hy hw
    linarith
  have hb' (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) : axis x i w ∈ closedBall x R := by
    simpa using hb 0 (by simpa using hr) w hw
  let g := fun w => f (axis (x + h) i w) - f (axis x i w)
  have hg (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) : ‖g w‖ < ε * r / 2 := by
    rw [show g w = _ from rfl, ← dist_eq_norm]
    refine hδ' _ (hb h hh₁ w hw) _ (hb' w hw) ?_
    simpa [axis, dist_eq_norm] using hh₂
  have hmap : MapsTo g (ball 0 r) (closedBall (g 0) (ε * r)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hg w hw, hg 0 (mem_ball_self hr)])
  have hdiff : DifferentiableOn ℂ g (ball 0 r) :=
    ((hd (x+h) i).mono (fun w hw => hsub (hb h hh₁ w hw))).sub
      ((hd x i).mono (fun w hw => hsub (hb' w hw)))
  have hz' : z ∈ ball (0 : ℂ) r := by simpa using (lt_min_iff.mp hz).1
  have hle := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmap hz'
  rw [mul_div_cancel_right₀ _ hr.ne', dist_zero_right, dist_eq_norm] at hle
  simpa [g, axis] using hle

theorem shift_diff (hG : IsOpen G) (hf : ContinuousOn f G) (hd : Slices G f)
    (hx : x ∈ G) (i : Fin d) (A : Vec d → Vec d) (hA : Continuous A) (h0 : A 0 = 0) :
    DifferentiableAt ℂ (fun y => f (axis (x + A y) i (y i)) -
      f (axis x i (y i)) - (f (x + A y) - f x)) 0 := by
  apply HasFDerivAt.differentiableAt (f' := 0)
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := parallel_bound hG hf hd hx i hε
  have ht : Tendsto A (𝓝 0) (𝓝 0) := by simpa only [h0] using hA.tendsto 0
  filter_upwards [ht.eventually (ball_mem_nhds 0 hδ), ball_mem_nhds 0 hδ] with y hy hy'
  simp only [mem_ball, dist_zero_right] at hy hy'
  have h := (hδ' (A y) hy (y i) ((norm_le_pi_norm y i).trans_lt hy')).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) hε.le)
  simpa [h0, axis] using h

theorem slice_differentiable (hG : IsOpen G) (hf : ContinuousOn f G) (hd : Slices G f) :
    DifferentiableOn ℂ f G := by
  intro x hx
  let A := fun (s : Finset (Fin d)) (y : Vec d) => ∑ i ∈ s, (Pi.single i (y i) : Vec d)
  have hall (s : Finset (Fin d)) : DifferentiableAt ℂ (fun y => f (x + A s y)) 0 := by
    induction s using Finset.induction_on with
    | empty => simp [A]
    | insert i s hi ih =>
      have ha : Continuous (A s) := by
        refine continuous_finsetSum _ fun j _ => ?_
        exact (ContinuousLinearMap.single ℂ (fun _ => ℂ) j).continuous.comp (continuous_apply j)
      have e := shift_diff hG hf hd hx i _ ha (by simp [A])
      have h : DifferentiableAt ℂ (f ∘ axis x i) 0 :=
        (hd x i).differentiableAt ((hG.preimage (axis_diff x i).continuous).mem_nhds
          (by simpa [axis] using hx))
      have hp : DifferentiableAt ℂ (fun y : Vec d => f (axis x i (y i))) 0 :=
        h.comp (f := fun y : Vec d => y i) 0 (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).differentiableAt
      refine ((e.add hp).add (ih.sub_const (f x))).congr_of_eventuallyEq ?_
      filter_upwards with y
      dsimp [A, axis]
      rw [Finset.sum_insert hi, add_comm (Pi.single i (y i) : Vec d), ← add_assoc]
      abel
  have h : DifferentiableAt ℂ (fun y => f (x + y)) 0 := by
    simpa [A, Finset.univ_sum_single] using hall Finset.univ
  exact (show DifferentiableAt ℂ f x by
    simpa using (differentiableAt_comp_add_left x).mp h).differentiableWithinAt

theorem wedge_map (l : Vec n →L[ℂ] ℂ) {g : ℂ → Vec n} {z w : ℂ}
    (hg : ContinuousOn g (Rectangle z w)) :
    wedgeIntegral z w (l ∘ g) = l (wedgeIntegral z w g) := by
  have hr : IntervalIntegrable (fun x : ℝ => g (x + z.im * I)) volume z.re w.re := by
    apply ContinuousOn.intervalIntegrable
    exact hg.comp (f := fun x : ℝ => (x : ℂ) + z.im * I)
      (by fun_prop) fun x hx => by simp [Rectangle, mem_reProdIm, hx]
  have hi : IntervalIntegrable (fun y : ℝ => g (w.re + y * I)) volume z.im w.im := by
    apply ContinuousOn.intervalIntegrable
    exact hg.comp (f := fun y : ℝ => w.re + y * I)
      (by fun_prop) fun y hy => by simp [Rectangle, mem_reProdIm, hy]
  unfold wedgeIntegral
  rw [map_add, map_smul, ← l.intervalIntegral_comp_comm hr,
    ← l.intervalIntegral_comp_comm hi]
  rfl

theorem annihilator (hG : IsOpen G) (hF : ContinuousOn F G) (l : Vec n →L[ℂ] ℂ)
    (h : ∀ v ∈ W G F, l v = 0) : DifferentiableOn ℂ (l ∘ F) G := by
  have hc := l.continuous.comp_continuousOn hF
  apply slice_differentiable hG hc
  intro a i
  have hax := (axis_diff a i).continuous
  rw [← isConservativeOn_and_continuousOn_iff_isDifferentiableOn (hG.preimage hax)]
  refine ⟨?_, hc.comp hax.continuousOn (fun _ hx => hx)⟩
  intro z w hzw
  have hf : ContinuousOn (F ∘ axis a i) (Rectangle z w) :=
    hF.comp hax.continuousOn (fun _ hx => hzw hx)
  have hf' : ContinuousOn (F ∘ axis a i) (Rectangle w z) := by
    rwa [Rectangle, uIcc_comm w.re z.re, uIcc_comm w.im z.im]
  have hh := h _ (Submodule.subset_span (s := contours G F)
    ⟨a, i, z, w, hzw, rfl⟩)
  rw [map_add, ← wedge_map l hf, ← wedge_map l hf'] at hh
  exact eq_neg_of_add_eq_zero_left hh

theorem projection (p : Submodule ℂ (Vec n)) :
    ∃ P : Vec n →L[ℂ] Vec n, LinearMap.ker P.toLinearMap = p ∧ (∀ v, v - P v ∈ p) := by
  obtain ⟨q, hq⟩ := p.exists_isCompl
  let A := p.projection q hq
  have ha (v) : A v ∈ p := (p.projectionOnto q hq v).property
  let P := LinearMap.toContinuousLinearMap (LinearMap.id - A)
  have he (v) : P v = v - A v := rfl
  refine ⟨P, ?_, fun v => by rw [he, sub_sub_cancel]; exact ha v⟩
  ext v
  change P v = 0 ↔ v ∈ p
  rw [he, sub_eq_zero]
  constructor
  · exact fun hv => hv.symm ▸ ha v
  · exact fun hv => (Submodule.projection_apply_left hq ⟨v, hv⟩).symm

theorem projected_test (hG : IsOpen G) (hμ : Annihilates G ν ρ) (hF : ContinuousOn F G) :
    Test G ν ρ F := by
  obtain ⟨P, hP, hres⟩ := projection (W G F)
  have h (i : Fin n) : IntegrableOn (fun x => ρ x * P (F x) i) G ν ∧
      (∫ x in G, ρ x * P (F x) i ∂ν) = 0 := by
    let l := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).comp P
    refine hμ (l ∘ F) (annihilator hG hF l fun v hv => ?_)
    rw [← hP] at hv
    have he : P v = 0 := hv
    exact congrFun he i
  have hi : Integrable (fun x => ρ x • P (F x)) (ν.restrict G) :=
    Integrable.of_eval fun i => (h i).1
  refine ⟨P, hP, hres, hi, ?_⟩
  ext i
  let L : Vec n →L[ℂ] ℂ := ContinuousLinearMap.proj i
  change L _ = 0
  rw [← L.integral_comp_comm hi]
  exact (h i).2

theorem holomorphic_span (hf : DifferentiableOn ℂ F G) : W G F = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨a, i, z, w, hzw, rfl⟩
  have h : DifferentiableOn ℂ (F ∘ axis a i) (axis a i ⁻¹' G) :=
    hf.comp (axis_diff _ _).differentiableOn fun _ hp => hp
  exact add_eq_zero_iff_eq_neg.mpr (h.isConservativeOn z w hzw)

theorem from_test (h : ∀ (n : ℕ) (F : Vec d → Vec n), ContinuousOn F G → Test G ν ρ F) :
    Annihilates G ν ρ := by
  intro f hf
  let F := fun x => fun _ : Fin 1 => f x
  have hF : DifferentiableOn ℂ F G := differentiableOn_pi.mpr fun _ => hf
  obtain ⟨P, _, hres, hi, he⟩ := h _ F hF.continuousOn
  rw [holomorphic_span hF] at hres
  have hP (v) : P v = v := (sub_eq_zero.mp (show v - P v = 0 from hres v)).symm
  simp_rw [hP] at hi he
  let L : Vec 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have h' : Integrable (fun x => ρ x • F x) (ν.restrict G) := hi
  exact ⟨L.integrable_comp h', (L.integral_comp_comm h').trans
    ((congrArg L he).trans (map_zero L))⟩

theorem interpolation (hi : IntegrableOn (fun x => ρ x • F x) G ν) :
    Test G ν ρ F ↔ (∫ x in G, ρ x • F x ∂ν) ∈ W G F := by
  have h' : Integrable (fun x => ρ x • F x) (ν.restrict G) := hi
  have he (P : Vec n →L[ℂ] Vec n) :
      (∫ x in G, ρ x • P (F x) ∂ν) = P (∫ x in G, ρ x • F x ∂ν) := by
    simp_rw [← map_smul]
    exact P.integral_comp_comm h'
  constructor
  · rintro ⟨P, hP, _, _, h⟩
    rw [← hP]
    exact (he P).symm.trans h
  · intro h
    obtain ⟨P, hP, hres⟩ := projection (W G F)
    rw [← hP] at h
    refine ⟨P, hP, hres, ?_, (he P).trans h⟩
    simp_rw [← map_smul]
    exact P.integrable_comp h'

end OMA.S_mo_175747

open OMA.S_mo_175747

theorem OMA.solution : type_of% @OMA.S_mo_175747.main := by
  intro d G hG ν ρ
  exact ⟨⟨fun h _ _ => projected_test hG h, from_test⟩, fun _ _ => interpolation⟩
