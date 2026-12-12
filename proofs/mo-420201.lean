import OMAStatements.S_mo_420201

/-!
We use the bidual only in the proof. A limit outside the free space
provides, for each finite carrier, a convex neighborhood separated
from bounded packets on that carrier. Iterating this choice witnesses
failure of the criterion. In the other direction, a weak cluster point
can be approximated using convex combinations from every tail.
-/

open Set Filter Topology NormedSpace Bornology
open scoped Pointwise

namespace OMA.S_mo_420201

section

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : X → E} {K : Set E}

theorem packets_mono {S T : Finset X} (h : S ⊆ T) : packets δ S ≤ packets δ T :=
  Submodule.span_mono (image_mono h)

theorem bounded_of_compact (h : IsCompact (closure (toWeakSpace ℝ E '' K))) :
    IsBounded K := by
  let g := fun x : K => inclusionInDoubleDual ℝ E x.val
  have hp (f : StrongDual ℝ E) : ∃ C, ∀ i, ‖g i f‖ ≤ C := by
    let v := fun y : WeakSpace ℝ E => f ((toWeakSpace ℝ E).symm y)
    have hv : Continuous v := WeakBilin.eval_continuous (topDualPairing ℝ E).flip f
    obtain ⟨C, hC⟩ := (h.image hv).isBounded.exists_norm_le
    exact ⟨C, fun i => hC (v (toWeakSpace ℝ E i.val))
      (mem_image_of_mem _ (subset_closure (mem_image_of_mem _ i.property)))⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) hp
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  intro x hx
  rw [← (inclusionInDoubleDualLi (E := E) ℝ).norm_map x]
  exact hC ⟨x, hx⟩

theorem cluster_near_tail {p x : ℕ → E} {w : E} {ε : ℝ}
    (he : 0 < ε) (h : MapClusterPt (toWeakSpace ℝ E w) atTop
      (fun j => toWeakSpace ℝ E (x j))) (hp : ∀ j, dist (p j) (x j) < ε / 4) (k : ℕ) :
    ∃ z ∈ convexHull ℝ (p '' Ioi k), dist w z < ε / 2 := by
  let S := convexHull ℝ (p '' Ioi k) + Metric.ball (0 : E) (ε / 4)
  have hc : Convex ℝ S := (convex_convexHull ℝ _).add (convex_ball _ _)
  have hw : toWeakSpace ℝ E w ∈ closure (toWeakSpace ℝ E '' S) := by
    apply mem_closure_iff.mpr
    intro U hU hw
    obtain ⟨j, hj, hkj⟩ := ((h.frequently (hU.mem_nhds hw)).and_eventually (eventually_gt_atTop k)).exists
    refine ⟨_, hj, mem_image_of_mem _ ?_⟩
    refine mem_add.mpr ⟨p j, subset_convexHull ℝ _ (mem_image_of_mem p hkj),
      x j - p j, ?_, by abel⟩
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact hp j
  rw [← hc.toWeakSpace_closure ℝ] at hw
  obtain ⟨u, hw, hu⟩ := hw
  have := (toWeakSpace ℝ E).injective hu
  subst u
  obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.mp hw (ε / 4) (by positivity)
  obtain ⟨z, hz, a, ha, rfl⟩ := mem_add.mp hu
  have hb : dist (z + a) z < ε / 4 := by simpa [Metric.mem_ball] using ha
  exact ⟨z, hz, by linarith [dist_triangle w (z + a) z]⟩

theorem test_of_compact (h : IsCompact (closure (toWeakSpace ℝ E '' K))) :
    CarrierTest δ K := by
  intro ε he S p hs hp hk
  choose x hx hd using hk
  have hh : map (fun j => toWeakSpace ℝ E (x j)) atTop ≤
      𝓟 (closure (toWeakSpace ℝ E '' K)) :=
    le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall
      fun j => subset_closure (mem_image_of_mem _ (hx j))))
  obtain ⟨w, _, hw⟩ := h.exists_mapClusterPt hh
  obtain ⟨v, rfl⟩ := (toWeakSpace ℝ E).surjective w
  obtain ⟨y, hy, dy⟩ := cluster_near_tail he hw hd 0
  let U := fun i => (packets δ (S i) : Set E)
  have hm : Monotone U := fun _ _ h => packets_mono (hs h)
  have hc : Convex ℝ (⋃ i, U i) := hm.directed_le.convex_iUnion fun _ => Submodule.convex _
  have hsub : p '' Ioi 0 ⊆ ⋃ i, U i := by
    rintro _ ⟨j, _, rfl⟩
    exact mem_iUnion.mpr ⟨j, hp j⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (convexHull_min hsub hc hy)
  obtain ⟨z, hz, dz⟩ := cluster_near_tail he hw hd i
  exact ⟨i, z, hz, y, hi, by linarith [dist_triangle z v y, dist_comm v z]⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev WD (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  WeakDual ℝ (StrongDual ℝ E)

noncomputable def intoWD (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] WD E :=
  (inclusionInDoubleDualWeak ℝ E).comp (toWeakSpaceCLM ℝ E)

theorem intoWD_dist (x y : E) :
    dist (WeakDual.toStrongDual (intoWD E x)) (WeakDual.toStrongDual (intoWD E y)) =
      dist x y :=
  (inclusionInDoubleDualLi ℝ).isometry.dist_eq x y

theorem outside_gap [CompleteSpace E] {w : WD E} (hw : w ∉ range (intoWD E)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : E,
      ε < dist (WeakDual.toStrongDual w) (WeakDual.toStrongDual (intoWD E x)) := by
  let J : E →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E) := inclusionInDoubleDualLi ℝ
  have hc := (Isometry.isClosedEmbedding (α := E) (γ := StrongDual ℝ (StrongDual ℝ E))
    (f := J) J.isometry).isClosed_range
  have hn : WeakDual.toStrongDual w ∈ (range J)ᶜ := by
    rintro ⟨x, hx⟩
    exact hw ⟨x, WeakDual.toStrongDual.injective hx⟩
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hc.isOpen_compl _ hn
  refine ⟨r / 2, by positivity, fun x => ?_⟩
  change r / 2 < dist (WeakDual.toStrongDual w) (J x)
  by_contra! h
  exact hs (Metric.mem_ball.mpr (by rw [dist_comm]; linarith : dist (J x)
    (WeakDual.toStrongDual w) < r)) (mem_range_self _)

theorem shift_dist {F : Type*} [NormedAddCommGroup F] (x y : F) :
    dist (x + y) x = dist y 0 := by
  rw [dist_eq_norm, add_sub_cancel_left, dist_zero_right]

theorem diff_dist {F : Type*} [NormedAddCommGroup F] (x y : F) :
    dist (x - y) 0 = dist x y := by rw [dist_zero_right, dist_eq_norm]

theorem weakDual_locally_convex (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    LocallyConvexSpace ℝ (WeakDual ℝ F) :=
  WeakBilin.locallyConvexSpace (𝕜 := ℝ) (E := F →L[ℝ] ℝ) (F := F) (B := topDualPairing ℝ F)

set_option maxHeartbeats 600000 in
/-- A finite-dimensional carrier has compact bounded pieces. Adding
a closed bidual ball gives a weak-star compact forbidden region. -/
theorem avoid_carrier (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    {w : WD E} {ε : ℝ} (hg : ∀ x : E,
      ε < dist (WeakDual.toStrongDual w) (WeakDual.toStrongDual (intoWD E x))) (M : ℝ) :
    ∃ U : Set (WD E), IsOpen U ∧ w ∈ U ∧ Convex ℝ U ∧
      ∀ z : E, intoWD E z ∈ U → ‖z‖ ≤ M → ∀ y ∈ V, ε ≤ dist z y := by
  have := FiniteDimensional.proper_real V
  let A := (fun v : V => intoWD E v.val) '' Metric.closedBall (0 : V) (M + ε)
  let B := (WeakDual.toStrongDual : WD E → _) ⁻¹' Metric.closedBall 0 ε
  have ha : IsCompact A := (isCompact_closedBall _ _).image
    ((intoWD E).continuous.comp continuous_subtype_val)
  have hb : IsCompact B := WeakDual.isCompact_closedBall _ _
  have hn : w ∈ (A + B)ᶜ := by
    intro hw
    obtain ⟨_, ⟨v, _, rfl⟩, b, hb', e⟩ := mem_add.mp hw
    have hy : dist (WeakDual.toStrongDual w) (WeakDual.toStrongDual (intoWD E v.val)) ≤ ε := by
      rw [← e, map_add]
      exact (shift_dist (F := StrongDual ℝ (StrongDual ℝ E))
        (WeakDual.toStrongDual (intoWD E v.val)) (WeakDual.toStrongDual b)).trans_le hb'

    exact (hg v.val).not_ge hy
  have : LocallyConvexSpace ℝ (WD E) :=
    weakDual_locally_convex (StrongDual ℝ E)
  obtain ⟨U, ⟨hu, hc⟩, hsub⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) w).mem_iff.mp
    ((ha.add hb).isClosed.isOpen_compl.mem_nhds hn)
  refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hu,
    Convex.interior (𝕜 := ℝ) (E := WD E) (s := U) hc,
    fun z hz hz' y hy => ?_⟩
  by_contra! h
  apply hsub (interior_subset hz)
  refine mem_add.mpr ⟨intoWD E y, ⟨⟨y, hy⟩, ?_, rfl⟩,
    intoWD E z - intoWD E y, ?_, by abel⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    change ‖y‖ ≤ M + ε
    have := dist_triangle y z 0
    rw [dist_zero_right, dist_zero_right, dist_comm y z] at this
    linarith
  · change dist (WeakDual.toStrongDual (intoWD E z - intoWD E y)) 0 ≤ ε
    rw [map_sub]
    exact (diff_dist (F := StrongDual ℝ (StrongDual ℝ E))
      (WeakDual.toStrongDual (intoWD E z)) (WeakDual.toStrongDual (intoWD E y))).trans_le
        ((intoWD_dist z y).trans_le h.le)

end

section

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : X → E} {K : Set E}

theorem finite_carrier {p : E} (hp : p ∈ Submodule.span ℝ (range δ)) :
    ∃ S : Finset X, p ∈ packets δ S := by
  classical
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    exact ⟨{u}, Submodule.subset_span (mem_image_of_mem _ (by simp))⟩
  | zero => exact ⟨∅, Submodule.zero_mem _⟩
  | add x y _ _ ih ik =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := ik
    exact ⟨s ∪ t, Submodule.add_mem _ (packets_mono Finset.subset_union_left hs)
      (packets_mono Finset.subset_union_right ht)⟩
  | smul c x _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, Submodule.smul_mem _ _ hs⟩

variable [MetricSpace X]

theorem free_complete (o : X) : CompleteSpace (Free o) := by
  have : IsClosed (freeSpan o : Set (BoundedContinuousFunction (Tests o) ℝ)) :=
    isClosed_closure
  exact IsClosed.completeSpace_coe

theorem free_dense (o : X) :
    Dense (Submodule.span ℝ (range (delta o)) : Set (Free o)) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro r hr
  have h : x.val ∈ closure (Submodule.span ℝ (range (eval o)) :
      Set (BoundedContinuousFunction (Tests o) ℝ)) := x.property
  obtain ⟨p, hp, hpx⟩ := Metric.mem_closure_iff.mp h r hr
  have he : range (eval o) = (freeSpan o).subtype '' range (delta o) := by
    rw [← Set.range_comp]
    rfl
  rw [he, ← Submodule.map_span] at hp
  obtain ⟨u, hu, rfl⟩ := hp
  exact ⟨u, hu, hpx⟩

end

section

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : X → E} {K : Set E}

/-- Follow an exterior weak-star limit by finite packets. Every later packet
lies in the open convex neighborhoods chosen at all previous stages. -/
theorem choose_sequence (hd : Dense (Submodule.span ℝ (range δ) : Set E))
    {w : WD E} (hw : w ∈ closure (intoWD E '' K)) {r : ℝ} (hr : 0 < r)
    (U : Finset X → Set (WD E)) (hu : ∀ S, IsOpen (U S)) (hv : ∀ S, w ∈ U S) :
    ∃ (S : ℕ → Finset X) (p : ℕ → E), Monotone S ∧ (∀ j, p j ∈ packets δ (S j)) ∧
      (∀ j, ∃ x ∈ K, dist (p j) x < r) ∧
      ∀ i j, i < j → intoWD E (p j) ∈ U (S i) := by
  classical
  let P := fun a : Finset X × E => a.2 ∈ packets δ a.1 ∧ ∃ x ∈ K, dist a.2 x < r
  let R := fun a b : Finset X × E => a.1 ⊆ b.1 ∧ intoWD E b.2 ∈ U a.1
  have aux : ∀ s : Finset (Finset X × E), (∀ a ∈ s, P a) → ∃ b, P b ∧ ∀ a ∈ s, R a b := by
    intro s _
    let V := ⋂ a ∈ s, U a.1
    have ho : IsOpen V := isOpen_biInter_finset fun _ _ => hu _
    have hm : w ∈ V := mem_iInter₂.mpr fun _ _ => hv _
    obtain ⟨_, hx, x, hxK, rfl⟩ := mem_closure_iff.mp hw V ho hm
    let W := Metric.ball x r ∩ (intoWD E ⁻¹' V)
    have how : IsOpen W := Metric.isOpen_ball.inter (ho.preimage (intoWD E).continuous)
    have hxw : x ∈ W := ⟨Metric.mem_ball_self hr, hx⟩
    obtain ⟨p, ⟨hpx, hpv⟩, hp⟩ := mem_closure_iff.mp (hd x) W how hxw
    obtain ⟨T, ht⟩ := finite_carrier hp
    refine ⟨(T ∪ s.biUnion Prod.fst, p), ⟨packets_mono Finset.subset_union_left ht,
      x, hxK, hpx⟩, fun a ha => ⟨?_, mem_iInter₂.mp hpv a ha⟩⟩
    intro u hu'
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, hu'⟩)
  obtain ⟨f, hf, hg⟩ := exists_seq_of_forall_finset_exists P R aux
  refine ⟨fun j => (f j).1, fun j => (f j).2, ?_, fun j => (hf j).1, fun j => (hf j).2,
    fun i j h => (hg i j h).2⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (hg i j h).1

theorem test_range (hd : Dense (Submodule.span ℝ (range δ) : Set E))
    [CompleteSpace E] (hb : IsBounded K) (ht : CarrierTest δ K) :
    closure (intoWD E '' K) ⊆ range (intoWD E) := by
  intro w hw
  by_contra h
  obtain ⟨ε, he, hg⟩ := outside_gap h
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have aux (S : Finset X) : ∃ U : Set (WD E), IsOpen U ∧ w ∈ U ∧ Convex ℝ U ∧
      ∀ z : E, intoWD E z ∈ U → ‖z‖ ≤ C + ε → ∀ y ∈ packets δ S, ε ≤ dist z y := by
    have : FiniteDimensional ℝ (packets δ S) :=
      FiniteDimensional.span_of_finite ℝ (S.finite_toSet.image δ)
    exact avoid_carrier _ hg _
  choose U hu hv hc ha using aux
  obtain ⟨S, p, hs, hp, hk, hm⟩ :=
    choose_sequence hd hw (show 0 < ε / 4 by positivity) U hu hv
  obtain ⟨i, z, hz, y, hy, hzy⟩ := ht ε he S p hs hp hk
  have h1 : intoWD E z ∈ U (S i) := by
    refine convexHull_min ?_ ((hc (S i)).linear_preimage (intoWD E).toLinearMap) hz
    rintro _ ⟨j, hj, rfl⟩
    exact hm i j hj
  have h2 : ‖z‖ ≤ C + ε := by
    rw [← dist_zero_right]
    change z ∈ Metric.closedBall (0 : E) (C + ε)
    refine convexHull_min ?_ (convex_closedBall _ _) hz
    rintro _ ⟨j, _, rfl⟩
    obtain ⟨x, hx, hpx⟩ := hk j
    rw [Metric.mem_closedBall]
    exact (dist_triangle (p j) x 0).trans (by rw [dist_zero_right]; linarith [hC x hx])
  exact (ha _ z h1 h2 y hy).not_gt hzy

end

section

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : X → E} {K : Set E}

theorem compact_of_test [CompleteSpace E] (hd : Dense (Submodule.span ℝ (range δ) : Set E))
    (hb : IsBounded K) (ht : CarrierTest δ K) :
    IsCompact (closure (toWeakSpace ℝ E '' K)) := by
  apply NormedSpace.isCompact_closure_of_isBounded
  · rwa [Set.preimage_image_eq _ (toWeakSpace ℝ E).injective]
  · rw [Set.image_image]
    intro w hw
    obtain ⟨x, hx⟩ := test_range hd hb ht hw
    exact ⟨toWeakSpace ℝ E x, hx⟩

theorem both_tests [CompleteSpace E] (hd : Dense (Submodule.span ℝ (range δ) : Set E))
    (K : Set E) :
    (IsCompact (closure (toWeakSpace ℝ E '' K)) ↔ IsBounded K ∧ CarrierTest δ K) ∧
    (IsCompact (toWeakSpace ℝ E '' K) ↔
      IsClosed (toWeakSpace ℝ E '' K) ∧ IsBounded K ∧ CarrierTest δ K) := by
  have e : IsCompact (closure (toWeakSpace ℝ E '' K)) ↔ IsBounded K ∧ CarrierTest δ K :=
    ⟨fun h => ⟨bounded_of_compact h, test_of_compact h⟩,
      fun h => compact_of_test hd h.1 h.2⟩
  refine ⟨e, fun h => ⟨h.isClosed, e.mp ?_⟩, ?_⟩
  · rwa [h.isClosed.closure_eq]
  · rintro ⟨hc, h⟩
    simpa only [hc.closure_eq] using e.mpr h

end

end OMA.S_mo_420201

open OMA.S_mo_420201

theorem OMA.solution : type_of% @OMA.S_mo_420201.main := by
  intro X inst o K
  have := free_complete o
  exact both_tests (free_dense o) K
