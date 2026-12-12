import OMAStatements.S_mo_219695

/-!
The disk in the forward direction is the image of a sufficiently large
ball in the intervening space. In the converse, give its algebraic span
the gauge norm. The tested maps include arbitrary algebraic extensions
of restrictions of bounded operators on the completion of this span.
-/

open OMA.S_mo_219695 Metric Set Bornology Filter Topology UniformSpace

namespace OperatorDisk

universe u
variable {K : Type} [RCLike K]
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace K X]
  [NormedAddCommGroup Y] [NormedSpace K Y]
variable {p : ENNReal} [Fact (1 ≤ p)] {T : X →L[K] Y}

private theorem necessary (h : Factors p T) : DiskTest p T := by
  obtain ⟨Z, _, _, _, A, B, hT, hZ⟩ := h
  let R := ‖A‖ + 1
  have hR : 0 < R := by unfold R; positivity
  refine ⟨B '' closedBall 0 R, ⟨B.lipschitz.isBounded_image isBounded_closedBall, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b hab
    refine ⟨a • x + b • y, mem_closedBall_zero_iff.mpr ?_, by simp⟩
    calc
      _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = ‖a‖ * ‖x‖ + ‖b‖ * ‖y‖ := by rw [norm_smul, norm_smul]
      _ ≤ ‖a‖ * R + ‖b‖ * R := add_le_add
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) (norm_nonneg _))
      _ ≤ R := by rw [← add_mul]; exact mul_le_of_le_one_left hR.le hab
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨A x, mem_closedBall_zero_iff.mpr ?_, DFunLike.congr_fun hT x⟩
    exact (A.le_opNorm x).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (mem_closedBall_zero_iff.mp hx)).trans (le_add_of_nonneg_right zero_le_one))
  · intro L hL
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hL
    let F := L.comp B.toLinearMap
    have hb := F.bound_of_ball_bound hR C
      (fun z hz => hC (L (B z)) ⟨B z, ⟨z, ball_subset_closedBall hz, rfl⟩, rfl⟩)
    let G := F.mkContinuousOfExistsBound hb
    rw [image_image]
    exact (IsCompactOperator.isCompact_closure_image_closedBall
      (f := G.toLinearMap) (hZ G) R)

private lemma contraction {S : Set Y} (hS : Disk K S) {y : Y} (hy : y ∈ S)
    {a : K} (ha : ‖a‖ ≤ 1) : a • y ∈ S := by
  simpa using hS.2 y hy y hy a 0 (by simpa using ha)

/-- In every direction in the span, a small interval lies in S. -/
private lemma small {S : Set Y} (hS : Disk K S) (h0 : 0 ∈ S) {y : Y}
    (hy : y ∈ Submodule.span K S) : ∀ᶠ a : K in 𝓝 0, a • y ∈ S := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    filter_upwards [ball_mem_nhds (0 : K) (by norm_num : (0:ℝ) < 1)] with a ha
    exact contraction hS hy (mem_ball_zero_iff.mp ha).le
  | zero => exact Eventually.of_forall fun a => by simpa using h0
  | add x y _ _ hx hy =>
    have ht : Tendsto (fun a : K => 2 * a) (𝓝 0) (𝓝 0) := by
      simpa using! (continuous_const.mul continuous_id : Continuous (fun a : K => 2 * a)).tendsto 0
    filter_upwards [ht.eventually hx, ht.eventually hy] with a ax ay
    have hhalf : ‖((1/2 : ℝ) : K)‖ + ‖((1/2 : ℝ) : K)‖ ≤ 1 := by
      rw [RCLike.norm_ofReal]; norm_num
    have ha := hS.2 _ ax _ ay _ _ hhalf
    have hc : ((1/2 : ℝ) : K) * 2 = 1 := by
      rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat]
      norm_num
    simp only [smul_smul, ← mul_assoc, hc, one_mul] at ha
    rwa [smul_add]
  | smul c x _ hx =>
    have ht : Tendsto (fun a : K => a * c) (𝓝 0) (𝓝 0) := by
      simpa using! (continuous_id.mul continuous_const : Continuous (fun a : K => a * c)).tendsto 0
    simpa only [smul_smul] using ht.eventually hx

private lemma gauge_on_span {S : Set Y} (hS : Disk K S) (h0 : 0 ∈ S) :
    ∃ N : (Submodule.span K S) → ℝ,
      (letI : Norm (Submodule.span K S) := ⟨N⟩
       NormedSpace.Core K (Submodule.span K S)) ∧
      (∀ x, N x < 1 → (x : Y) ∈ S) ∧ (∀ x : Submodule.span K S, (x : Y) ∈ S → N x ≤ 1) := by
  let E := Submodule.span K S
  let W : Set E := {x | (x : Y) ∈ S}
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ K E
  let : IsScalarTower ℝ K E := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hzero : (0 : E) ∈ W := h0
  have hbal : Balanced K W := by
    intro a ha
    rintro _ ⟨x, hx, rfl⟩
    exact contraction hS hx ha
  have hconv : Convex ℝ W := by
    intro x hx y hy a b ha hb hab
    rw [RCLike.real_smul_eq_coe_smul (K := K), RCLike.real_smul_eq_coe_smul (K := K)]
    exact hS.2 x hx y hy (a : K) (b : K) (by
      rw [RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg ha, abs_of_nonneg hb, hab])
  have habs : Absorbent ℝ W := by
    refine absorbent_iff_eventually_nhdsNE_zero.mpr fun x => ?_
    have ht : Tendsto (RCLike.ofReal : ℝ → K) (𝓝[≠] 0) (𝓝 0) :=
      (by simpa only [RCLike.ofReal_zero] using (RCLike.continuous_ofReal (K := K)).tendsto (0 : ℝ) :
        Tendsto (RCLike.ofReal : ℝ → K) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually (small hS h0 x.property)] with a ha
    rw [RCLike.real_smul_eq_coe_smul (K := K)]
    exact ha
  have hb : IsVonNBounded ℝ W := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hS.1
    exact (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨C, fun x hx => hC x hx⟩
  refine ⟨gauge W, ?_, fun _ h => setOfPred_gauge_lt_one_subset_self hconv hzero habs h,
    fun _ h => gauge_le_one_of_mem (s := W) h⟩
  let : Norm E := ⟨gauge W⟩
  exact ⟨⟨gauge_nonneg, gauge_smul hbal, gauge_add_le hconv habs⟩, fun _ => gauge_eq_zero habs hb⟩

private lemma through_completion [CompleteSpace Y] {S : Set Y} {D : Type u}
    [AddCommGroup D] [Module K D] (j : D →ₗ[K] Y) (hj : LinearMap.ker j = ⊥)
    (hS : IsBounded S) (htest : ∀ L : Y →ₗ[K] lp (fun _ : ℕ => K) p,
      IsBounded (L '' S) → IsCompact (closure (L '' S)))
    (hsub : S ⊆ range j) (hT : T '' closedBall 0 1 ⊆ S)
    (u : X →ₗ[K] D) (hu : ∀ x, j (u x) = T x)
    (N : D → ℝ) (hN : letI : Norm D := ⟨N⟩; NormedSpace.Core K D)
    (hi : ∀ x, N x < 1 → j x ∈ S)
    (ho : ∀ x : D, j x ∈ S → N x ≤ 1) : Factors p T := by
  let : Norm D := ⟨N⟩
  let : NormedAddCommGroup D := NormedAddCommGroup.ofCore hN
  let : NormedSpace K D := NormedSpace.ofCore hN
  let A := u.mkContinuousOfExistsBound (LinearMap.bound_of_ball_bound (by norm_num : (0:ℝ) < 1) 1 u
    (by
      intro x hx
      apply ho (u x)
      rw [hu]
      exact hT ⟨x, ball_subset_closedBall hx, rfl⟩))
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hS
  let B := j.mkContinuousOfExistsBound
    (LinearMap.bound_of_ball_bound (by norm_num : (0:ℝ) < 1) C j
      (fun z hz => hC (j z) (hi z (mem_ball_zero_iff.mp hz))))
  let e : D →L[K] Completion D := Completion.toComplL
  have hd : DenseRange e := Completion.denseRange_coe
  have he : IsUniformInducing e := Completion.isUniformInducing_coe _
  refine ⟨Completion D, inferInstance, inferInstance, inferInstance,
    e.comp A, B.extend e, ?_, ?_⟩
  · ext x
    exact (B.extend_eq hd he (A x)).trans (hu x)
  intro L
  obtain ⟨R, hR⟩ := j.exists_leftInverse_of_injective hj
  let P := (L.comp e).toLinearMap.comp R
  have hp : ∀ x : D, P (j x) = L (e x) := by
    intro x
    change L (e (R (j x))) = _
    rw [show R (j x) = x from DFunLike.congr_fun hR x]
  have hbound : IsBounded (P '' S) := by
    apply ((L.comp e).lipschitz.isBounded_image
      (isBounded_closedBall (x := (0 : D)) (r := 1))).subset
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := hsub hy
    exact ⟨x, mem_closedBall_zero_iff.mpr (ho x hy), (hp x).symm⟩
  have hc := htest P hbound
  apply (isCompactOperator_iff_isCompact_closure_image_ball L.toLinearMap
    (by norm_num : (0 : ℝ) < 1)).mpr
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨z, hz, rfl⟩
  change z ∈ L ⁻¹' closure (P '' S)
  have hzc : z ∈ closure (ball 0 1 ∩ range e) := isOpen_ball.inter_closure ⟨hz, hd z⟩
  refine closure_minimal ?_ (isClosed_closure.preimage L.continuous) hzc
  rintro _ ⟨hx, x, rfl⟩
  have hn : ‖x‖ < 1 := by
    rw [← Completion.norm_coe x]
    exact mem_ball_zero_iff.mp hx
  exact subset_closure ⟨j x, hi x hn, hp x⟩

private lemma sufficient [CompleteSpace Y] (h : DiskTest p T) : Factors p T := by
  obtain ⟨S, hS, hT, htest⟩ := h
  have hzero : 0 ∈ S := hT ⟨0, by simp, map_zero _⟩
  let D := Submodule.span K S
  have hmem (x : X) : T x ∈ D := by
    obtain ⟨a, ha⟩ := NormedField.exists_lt_norm K ‖x‖
    have ha' := lt_of_le_of_lt (norm_nonneg x) ha
    have hball : a⁻¹ • x ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, inv_mul_le_iff₀ ha', mul_one]
      exact ha.le
    have h' : T (a⁻¹ • x) ∈ D := Submodule.subset_span (hT ⟨_, hball, rfl⟩)
    have ha0 : a ≠ 0 := norm_pos_iff.mp ha'
    simpa [map_smul, smul_inv_smul₀ ha0] using D.smul_mem a h'
  obtain ⟨N, hN, hi, ho⟩ := gauge_on_span hS hzero
  exact through_completion D.subtype D.ker_subtype hS.1 htest
    (fun y hy => ⟨⟨y, Submodule.subset_span hy⟩, rfl⟩) hT
    (T.toLinearMap.codRestrict D hmem) (fun _ => rfl) N hN hi ho

end OperatorDisk

theorem OMA.solution : type_of% @OMA.S_mo_219695.main := by
  intro K _ X Y _ _ _ _ _ _ T p hp _
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  exact ⟨OperatorDisk.necessary, OperatorDisk.sufficient⟩
