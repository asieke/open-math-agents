import OMAStatements.S_mo_237387

namespace OMA.S_mo_237387

open Set Topology TopologicalSpace NormedSpace Filter Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma db_mem (f : WeakDual ℝ E) : f ∈ DB E ↔ ‖f.toStrongDual‖ ≤ 1 := by
  simp [DB,mem_closedBall]

lemma support_bound {x : E} {f : WeakDual ℝ E}
    (hf : ∀ z ∈ closedBall (0:E) 1, f z ≤ f x) : ‖f.toStrongDual‖ ≤ f x := by
  refine le_of_not_gt fun h => ?_
  obtain ⟨z,hz,hz'⟩ := f.toStrongDual.exists_lt_apply_of_lt_opNorm h
  rw [WeakDual.toStrongDual_apply,Real.norm_eq_abs] at hz'
  have hz₁ := hf z (by simpa [mem_closedBall] using hz.le)
  have hz₂ := hf (-z) (by simpa [mem_closedBall] using hz.le)
  rw [map_neg] at hz₂
  exact hz'.not_ge (abs_le.mpr ⟨neg_le.mp hz₂,hz₁⟩)

lemma large_dual (hd : ¬ FiniteDimensional ℝ E) {V : Set (WeakDual ℝ E)}
    {g : WeakDual ℝ E} (hv : V ∈ 𝓝 g) : ∃ f ∈ V, 1 < ‖f.toStrongDual‖ := by
  by_contra! h
  have hB : DB E ∈ 𝓝 g := mem_of_superset hv fun f hf => (db_mem _).mpr (h f hf)
  have := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1
    ).locallyCompactSpace_of_mem_nhds_of_addGroup hB
  have : FiniteDimensional ℝ (WeakDual ℝ E) := .of_locallyCompactSpace ℝ
  have : FiniteDimensional ℝ (StrongDual ℝ E) := WeakDual.toStrongDual.finiteDimensional
  exact hd (.of_injective (inclusionInDoubleDualLi ℝ (E := E)).toLinearMap
    (inclusionInDoubleDualLi ℝ).injective)

lemma dual_boundary (hd : ¬ FiniteDimensional ℝ E) (U : Set (WeakDual ℝ E)) (hU : IsOpen U)
    (f : DB E) (hf : f.val ∈ U) (x : E) (hx : x ∈ closedBall (0:E) 1) :
    ∃ g ∈ U, ‖g.toStrongDual‖ = 1 ∧ g x < 1 := by
  have hl : ∀ᶠ t : ℝ in 𝓝 1, 0 < t ∧ t • f.val ∈ U :=
    (lt_mem_nhds zero_lt_one).and
      ((show Continuous (fun t : ℝ => t • f.val) by fun_prop).continuousAt
        (hU.mem_nhds (by simpa using hf)))
  obtain ⟨t,ht,ht',htU⟩ := ((frequently_lt_nhds (1:ℝ)).and_eventually hl).exists
  let a := t • f.val
  have ha : ‖a.toStrongDual‖ < 1 := by
    simp only [a,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht']
    exact (mul_le_of_le_one_right ht'.le ((db_mem _).mp f.property)).trans_lt ht
  have hax : a x < 1 := (le_abs_self _).trans_lt <| (a.toStrongDual.unit_le_opNorm x
    (by simpa [mem_closedBall] using hx)).trans_lt ha
  have : LocallyConvexSpace ℝ (WeakDual ℝ E) :=
    (WeakDual.withSeminorms ℝ E).toLocallyConvexSpace
  obtain ⟨V,⟨hv,hc⟩,hs⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) a).mem_iff.mp
    (inter_mem (hU.mem_nhds htU) (isOpen_lt (WeakDual.eval_continuous x)
      continuous_const |>.mem_nhds hax))
  obtain ⟨b,hb,hb'⟩ := large_dual hd hv
  have hh := (hc.linear_preimage StrongDual.toWeakDual.toLinearMap).isPreconnected
  obtain ⟨c,hc,hc'⟩ := hh.intermediate_value
    (a := a.toStrongDual) (b := b.toStrongDual) (show a ∈ V from mem_of_mem_nhds hv) hb
    continuous_norm.continuousOn (show (1:ℝ) ∈ Icc _ _ from ⟨ha.le,hb'.le⟩)
  exact ⟨c.toWeakDual,(hs hc).1,hc',(hs hc).2⟩

lemma small_face (hd : ¬ FiniteDimensional ℝ E) (x : E) (hx : x ∈ closedBall (0:E) 1) :
    IsMeagre {f : DB E | ∀ z ∈ closedBall (0:E) 1, f.val z ≤ f.val x} := by
  let A := {f : DB E | ∀ z ∈ closedBall (0:E) 1, f.val z ≤ f.val x}
  have hA : IsClosed A := by
    simp only [A,ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le ((WeakDual.eval_continuous z).comp continuous_subtype_val)
        ((WeakDual.eval_continuous x).comp continuous_subtype_val)
  apply IsNowhereDense.isMeagre
  rw [hA.isNowhereDense_iff,Set.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨U,hU,he⟩ := isOpen_induced_iff.mp (show IsOpen (interior A) from isOpen_interior)
  obtain ⟨g,hg,hg',hg''⟩ := dual_boundary hd U hU f
    (show f ∈ Subtype.val ⁻¹' U from he.symm ▸ hf) x hx
  let u : DB E := ⟨g,(db_mem _).mpr hg'.le⟩
  have hu : u ∈ interior A := he ▸ (show u ∈ Subtype.val ⁻¹' U from hg)
  exact hg''.not_ge (hg' ▸ support_bound (f := g) (x := x) (interior_subset hu))

/-- A projection of the excluded segments can be exhausted by closed sets. -/
lemma complement_image {X Y : Type} [TopologicalSpace X] [RegularSpace X]
    [TopologicalSpace Y] [T2Space Y] {F : X → Y} {C U : Set X}
    (hF : Continuous F) (hC : IsCompact C) (hU : IsOpen U)
    (hL : IsLindelof U) : IsGδ (F '' (C ∩ U))ᶜ := by
  choose! V h₁ h₂ h₃ using fun x hx => exists_mem_nhds_isClosed_subset (hU.mem_nhds
    (show x ∈ U from hx))
  obtain ⟨D,hD,hsub,hcov⟩ := hL.elim_nhds_subcover V h₁
  have he : (F '' (C ∩ U))ᶜ = ⋂ x ∈ D, (F '' (C ∩ V x))ᶜ := by
    ext y
    simp only [mem_compl_iff,mem_iInter]
    constructor
    · intro hy x hx
      exact fun ⟨a,⟨ha,ha'⟩,h⟩ => hy ⟨a,⟨ha,h₃ x (hsub x hx) ha'⟩,h⟩
    · rintro hy ⟨a,⟨ha,ha'⟩,h⟩
      obtain ⟨x,hx,hax⟩ := mem_iUnion₂.mp (hcov ha')
      exact hy x hx ⟨a,⟨ha,hax⟩,h⟩
  rw [he]
  exact .biInter hD fun x hx =>
    ((hC.inter_right (h₂ x (hsub x hx))).image hF).isClosed.isOpen_compl.isGδ

lemma extreme_gdelta [SecondCountableTopology E]
    (hK : IsCompact (toWeakSpace ℝ E '' closedBall (0:E) 1)) :
    IsGδ ((closedBall (0:E) 1).extremePoints ℝ) := by
  let W := WeakSpace ℝ E
  let K := toWeakSpace ℝ E '' closedBall (0:E) 1
  let P := W × W × ℝ × ℝ
  let F (p : P) : W := p.2.2.1 • p.1 + p.2.2.2 • p.2.1
  let C : Set P := (K ×ˢ K ×ˢ Icc 0 1 ×ˢ Icc 0 1) ∩ {p | p.2.2.1 + p.2.2.2 = 1}
  let U : Set P := {p | 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧ p.1 ≠ F p}
  have hf : Continuous F := by unfold F; fun_prop
  have hc : IsCompact C := (hK.prod (hK.prod (isCompact_Icc.prod isCompact_Icc))).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have hu : IsOpen U := by
    simp only [U,ofPred_and]
    exact (isOpen_lt continuous_const (by fun_prop)).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_ne_fun continuous_fst hf))
  let j (p : E × E × ℝ × ℝ) : P := (toWeakSpaceCLM ℝ E p.1,toWeakSpaceCLM ℝ E p.2.1,p.2.2)
  have hj : Continuous j := by unfold j; fun_prop
  have hl : IsLindelof U := by
    have h : U ⊆ range j := fun p _ => ⟨((toWeakSpace ℝ E).symm p.1,
      (toWeakSpace ℝ E).symm p.2.1,p.2.2),rfl⟩
    exact image_preimage_eq_of_subset h ▸ (IsLindelof.of_coe (s := j ⁻¹' U)).image hj
  have he : (closedBall (0:E) 1).extremePoints ℝ =
      closedBall (0:E) 1 ∩ (toWeakSpace ℝ E) ⁻¹' (F '' (C ∩ U))ᶜ := by
    ext x
    rw [mem_extremePoints_iff_left]
    constructor
    · rintro ⟨hx,he⟩
      refine ⟨hx,?_⟩
      rintro ⟨⟨u,v,a,b⟩,⟨⟨⟨⟨y,hy,rfl⟩,⟨z,hz,rfl⟩,_⟩,hab⟩,ha,hb,hne⟩,h⟩
      exact hne ((congrArg (toWeakSpace ℝ E) (he y hy z hz ⟨a,b,ha,hb,hab,h⟩)).trans h.symm)
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      rintro u hu v hv ⟨a,b,ha,hb,hab,hab'⟩
      apply of_not_not
      intro hne
      refine h ⟨j (u,v,a,b),⟨⟨⟨mem_image_of_mem _ hu,mem_image_of_mem _ hv,
        ⟨ha.le,?_⟩,⟨hb.le,?_⟩⟩,hab⟩,ha,hb,?_⟩,hab'⟩
      · change a ≤ 1
        linarith
      · change b ≤ 1
        linarith
      · exact fun h => hne ((show u = a • u + b • v from h).trans hab')
  rw [he]
  exact isClosed_closedBall.isGδ.inter ((complement_image hf hc hu hl).preimage
    (toWeakSpaceCLM ℝ E).continuous)

lemma supporting_extreme (hK : IsCompact (toWeakSpace ℝ E '' closedBall (0:E) 1)) (f : DB E) :
    ∃ x ∈ (closedBall (0:E) 1).extremePoints ℝ,
      ∀ z ∈ closedBall (0:E) 1, f.val z ≤ f.val x := by
  have : LocallyConvexSpace ℝ (WeakSpace ℝ E) :=
    (topDualPairing ℝ E).flip.weakBilin_withSeminorms.toLocallyConvexSpace
  let K := toWeakSpace ℝ E '' closedBall (0:E) 1
  let g : StrongDual ℝ (WeakSpace ℝ E) :=
    WeakBilin.eval (topDualPairing ℝ E).flip f.val.toStrongDual
  have hex : IsExposed ℝ K {x ∈ K | ∀ y ∈ K, g y ≤ g x} := fun _ => ⟨g,rfl⟩
  obtain ⟨z,hz,hz'⟩ := hK.exists_isMaxOn ⟨_,mem_image_of_mem _ (mem_closedBall_self
    (by norm_num : (0:ℝ) ≤ 1))⟩ g.continuous.continuousOn
  obtain ⟨x,hx⟩ := (hex.isCompact hK).extremePoints_nonempty ⟨z,hz,hz'⟩
  have ha := hex.isExtreme.extremePoints_subset_extremePoints hx
  obtain ⟨u,hu,rfl⟩ := ha.1
  refine ⟨u,⟨hu,?_⟩,fun y hy => hx.1.2 _ (mem_image_of_mem _ hy)⟩
  intro a h₁ b h₂ h
  exact ha.2 (mem_image_of_mem _ h₁) (mem_image_of_mem _ h₂) h

/-- Prune off all open sets with meagre support. The remainder has no
isolated points, and every functional outside a meagre set is still covered.
The library Cantor scheme recursively chooses disjoint closed pieces
of shrinking diameter in this remainder. -/
lemma generate {X Y : Type} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [BaireSpace Y] [Nonempty Y]
    (A : Set X) (hA : IsClosed A) (R : X → Set Y)
    (cover : ∀ y, ∃ x ∈ A, y ∈ R x) (small : ∀ x ∈ A, IsMeagre (R x)) :
    ∃ b : (ℕ → Bool) → X, Continuous b ∧ Function.Injective b ∧
      ∀ s, b s ∈ A ∧ ∀ U ∈ 𝓝 (b s), ¬ IsMeagre {y | ∃ x ∈ U ∩ A, y ∈ R x} := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  let S (U : Set X) := {y | ∃ x ∈ U ∩ A, y ∈ R x}
  let Bad := {U : Set X | IsOpen U ∧ IsMeagre (S U)}
  let N := ⋃ U : Bad, U.val
  have hN : IsOpen N := isOpen_iUnion fun U => U.property.1
  obtain ⟨D,hD,hsub⟩ := (IsLindelof.of_coe (s := N)).elim_countable_subcover
    (fun U : Bad => U.val) (fun U => U.property.1) (Subset.rfl)
  have hm : IsMeagre (S N) := by
    apply (isMeagre_biUnion hD (fun U _ => U.property.2)).mono
    rintro y ⟨x,⟨hx,ha⟩,hy⟩
    obtain ⟨U,hu,h⟩ := mem_iUnion₂.mp (hsub hx)
    exact mem_iUnion₂.mpr ⟨U,hu,x,⟨h,ha⟩,hy⟩
  let K := A ∩ Nᶜ
  have hlarge (x) (hx : x ∈ K) (U) (hu : U ∈ 𝓝 x) : ¬ IsMeagre (S U) := by
    intro h
    obtain ⟨V,hv,hv',hx'⟩ := _root_.mem_nhds_iff.mp hu
    have hV : IsMeagre (S V) := by
      apply IsMeagre.mono _ h
      rintro y ⟨z,⟨hz,ha⟩,hy⟩
      exact ⟨z,⟨hv hz,ha⟩,hy⟩
    exact hx.2 (mem_iUnion.mpr ⟨(⟨V,hv',hV⟩ : Bad),hx'⟩)
  have hne : K.Nonempty := by
    obtain ⟨y,_,hy⟩ := not_subset.mp (show ¬ (univ : Set Y) ⊆ S N from fun h =>
      not_isMeagre_of_isGδ_of_dense IsGδ.univ dense_univ (hm.mono h))
    obtain ⟨x,hx,h⟩ := cover y
    exact ⟨x,hx,fun hn => hy ⟨x,⟨hn,hx⟩,h⟩⟩
  have hp : Perfect K := by
    refine ⟨hA.inter hN.isClosed_compl,fun x hx => ?_⟩
    rw [accPt_principal_iff_clusterPt,clusterPt_principal_iff]
    intro U hu
    obtain ⟨y,⟨z,⟨hz,ha⟩,hy⟩,hy'⟩ := not_subset.mp
      (show ¬ S U ⊆ S N ∪ R x from fun h =>
        hlarge x hx U hu ((hm.union (small x hx.1)).mono h))
    exact ⟨z,hz,⟨ha,fun hn => hy' (.inl ⟨z,⟨hn,ha⟩,hy⟩)⟩,
      fun he => hy' (.inr ((show z = x from he) ▸ hy))⟩
  obtain ⟨b,hb,hc,hi⟩ := hp.exists_nat_bool_injection hne
  exact ⟨b,hc,hi,fun s => ⟨(hb (mem_range_self s)).1,hlarge _ (hb (mem_range_self s))⟩⟩

lemma generate_borel {X Y : Type} [t : TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [BaireSpace Y] [Nonempty Y]
    (A : Set X) (hA : IsGδ A) (R : X → Set Y)
    (cover : ∀ y, ∃ x ∈ A, y ∈ R x) (small : ∀ x ∈ A, IsMeagre (R x)) :
    ∃ b : (ℕ → Bool) → X, Continuous b ∧ Function.Injective b ∧
      ∀ s, b s ∈ A ∧ ∀ U ∈ 𝓝 (b s), ¬ IsMeagre {y | ∃ x ∈ U ∩ A, y ∈ R x} := by
  let := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨t',htt,hpol,hA',_⟩ :
      ∃ t' : TopologicalSpace X, t' ≤ t ∧ @PolishSpace X t' ∧ IsClosed[t'] A ∧ IsOpen[t'] A :=
    hA.measurableSet.isClopenable
  obtain ⟨b,hc,hi,hb⟩ := @generate X Y t' hpol _ _ _ A hA' R cover small
  have hc' : Continuous[_, t] b := by
    apply continuous_def.mpr
    exact fun s hs => (continuous_def.mp hc) s (htt s hs)
  exact ⟨b,hc',hi,fun s => ⟨(hb s).1,fun U hu =>
    (hb s).2 U (nhds_mono htt hu)⟩⟩

end OMA.S_mo_237387

open OMA.S_mo_237387 Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_237387.main := by
  intro E _ _ _ _ hd hK
  have : CompactSpace (DB E) := isCompact_iff_compactSpace.mp
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1)
  have : Nonempty (DB E) := ⟨0,(db_mem _).mpr (by simp)⟩
  exact generate_borel _ (extreme_gdelta hK)
    (fun x => {f : DB E | ∀ z ∈ closedBall (0:E) 1, f.val z ≤ f.val x})
    (supporting_extreme hK) (fun x hx => small_face hd x hx.1)
