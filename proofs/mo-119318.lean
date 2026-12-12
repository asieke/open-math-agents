import OMAStatements.S_mo_119318

/-!
Open supersets retain strict feasibility. Exhausting them by finite unions
of cubes therefore recovers the full supremum. At any actual maximum,
the slack in the false alarm constraint forces the omitted signal mass
onto finitely many heavy atoms of the competing law.
-/

open Set MeasureTheory TopologicalSpace
open scoped ENNReal

namespace OMA.S_mo_119318

variable {n : ℕ} {P Q : Measure (Space n)} {ε η : ℝ≥0∞} {C D : Set (Space n)}

theorem region_measurable (s : Finset Code) : MeasurableSet (region n s) :=
  (isOpen_biUnion fun _ _ => Metric.isOpen_ball).measurableSet

theorem cube_basis {x : Space n} {U : Set (Space n)} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ i, x ∈ cube n i ∧ cube n i ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (Space n)) x (r / 3)
    (by positivity)
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show r / 3 < 2 * r / 3 by linarith)
  refine ⟨(i, q), Metric.mem_ball.mpr (hi.trans hq), ?_⟩
  intro y hy
  have h : dist y (denseSeq (Space n) i) < q := Metric.mem_ball.mp hy
  apply hsub
  rw [Metric.mem_ball]
  linarith [dist_triangle y (denseSeq (Space n) i) x, dist_comm x (denseSeq (Space n) i)]

theorem box_bound [IsProbabilityMeasure Q] {v : ℝ≥0∞}
    (h : ∀ s, Q (region n s) < ε → P (region n s) ≤ v) (hd : Q D < ε) : P D ≤ v := by
  classical
  obtain ⟨U, hdu, ho, hq⟩ := D.exists_isOpen_lt_of_lt ε hd
  let J := {s : Finset Code // region n s ⊆ U}
  let A : J → Set (Space n) := fun s => region n s.val
  have hsub : D ⊆ ⋃ s, A s := by
    intro x hx
    obtain ⟨i, hi, hi'⟩ := cube_basis ho (hdu hx)
    have eq : region n {i} = cube n i := by simp [region]
    exact mem_iUnion.mpr ⟨⟨{i}, by rw [eq]; exact hi'⟩, eq.symm ▸ hi⟩
  have hdir : Directed (· ⊆ ·) A := by
    intro s t
    have eq : region n (s.val ∪ t.val) = A s ∪ A t := by
      ext x
      simp only [A, region, Finset.mem_union, mem_iUnion, mem_union]
      grind
    refine ⟨⟨s.val ∪ t.val, by rw [eq]; exact union_subset s.property t.property⟩, ?_, ?_⟩
    · exact (subset_union_left (s := A s) (t := A t)).trans eq.ge
    · exact (subset_union_right (s := A s) (t := A t)).trans eq.ge
  refine (measure_mono hsub).trans ?_
  rw [hdir.measure_iUnion]
  exact iSup_le fun s => h s.val ((measure_mono s.property).trans_lt hq)

theorem approximate_boxes [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hε : 0 < ε) (hη : 0 < η) : ∃ s : Finset Code, Feasible Q ε (region n s) ∧
      ∀ D, Feasible Q ε D → P D ≤ P (region n s) + η := by
  let J := {s : Finset Code // Q (region n s) < ε}
  have : Nonempty J := ⟨⟨∅, by simpa [region] using hε⟩⟩
  let v := ⨆ s : J, P (region n s.val)
  have hv : v ≠ ∞ := ne_of_lt (lt_of_le_of_lt
    (show v ≤ 1 from iSup_le fun _ => prob_le_one) ENNReal.one_lt_top)
  have hv' := ENNReal.lt_add_right hv hη.ne'
  unfold v at hv'
  rw [ENNReal.iSup_add] at hv'
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp hv'
  refine ⟨s.val, ⟨region_measurable _, s.property⟩, fun D hD => ?_⟩
  refine (box_bound (P := P) (v := v) ?_ hD.2).trans hs.le
  exact fun t ht => le_iSup (fun s : J => P (region n s.val)) ⟨t, ht⟩

theorem heavy_finite [IsProbabilityMeasure Q] (hη : 0 < η)
    (h : ∀ x ∈ C, η ≤ Q {x}) : C.Finite := by
  by_contra hi
  let f := Set.Infinite.natEmbedding C hi
  let a := fun j => ({(f j).val} : Set (Space n))
  have hd : Pairwise (Function.onFun Disjoint a) := by
    intro i j hij
    exact disjoint_singleton.mpr fun he => hij (f.injective (Subtype.ext he))
  have ht : (∞ : ℝ≥0∞) ≤ Q (⋃ j, a j) := by
    rw [measure_iUnion hd (fun _ => measurableSet_singleton _),
      ← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hη.ne']
    exact ENNReal.tsum_le_tsum fun j => h _ (f j).property
  exact (measure_lt_top _ _).not_ge ht

theorem omitted_null [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hd : Optimal P Q ε D) {U : Set (Space n)} (hu : MeasurableSet U)
    (hq : Q U < ε - Q D) : P (U \ D) = 0 := by
  have hf : Feasible Q ε (D ∪ (U \ D)) := by
    refine ⟨hd.1.1.union (hu.diff hd.1.1), ?_⟩
    have hh := ENNReal.add_lt_add_left (measure_ne_top Q D)
      ((measure_mono (sdiff_subset : U \ D ⊆ U)).trans_lt hq)
    rw [add_tsub_cancel_of_le hd.1.2.le] at hh
    exact (measure_union_le _ _).trans_lt hh
  have h := hd.2 _ hf
  rw [measure_union disjoint_sdiff_right (hu.diff hd.1.1)] at h
  exact of_not_not fun e => (ENNReal.lt_add_right (measure_ne_top P D) e).not_ge h

/-- Every point with sufficiently small Q atom has a whole neighborhood
whose missing signal mass vanishes. Countably many such cubes suffice. -/
theorem finite_omission [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hd : Optimal P Q ε D) :
    ∃ F : Finset (Space n), (∀ x ∈ F, 0 < Q {x}) ∧ D =ᵐ[P] ((F : Set (Space n))ᶜ : Set (Space n)) := by
  classical
  let δ := ε - Q D
  have hδ : 0 < δ := tsub_pos_iff_lt.mpr hd.1.2
  let S := {x | x ∉ D ∧ δ ≤ Q {x}}
  have hs : S.Finite := heavy_finite hδ fun _ h => h.2
  refine ⟨hs.toFinset, fun x hx => hδ.trans_le ((hs.mem_toFinset.mp hx).2), ?_⟩
  rw [hs.coe_toFinset]
  apply ae_eq_set.mpr
  constructor
  · have h : D ⊆ Sᶜ := fun _ hx hx' => hx'.1 hx
    rw [sdiff_eq_empty.mpr h, measure_empty]
  · let J := {i : Code // Q (cube n i) < δ}
    let B := fun j : J => cube n j.val \ D
    have hb : P (⋃ j, B j) = 0 := measure_iUnion_null fun j =>
      omitted_null hd Metric.isOpen_ball.measurableSet j.property
    refine measure_mono_null ?_ hb
    rintro x ⟨hx, hd'⟩
    have hq : Q {x} < δ := lt_of_not_ge fun h => hx ⟨hd', h⟩
    obtain ⟨U, hxU, ho, hU⟩ := ({x} : Set (Space n)).exists_isOpen_lt_of_lt δ hq
    obtain ⟨i, hi, his⟩ := cube_basis ho (hxU (mem_singleton x))
    exact mem_iUnion.mpr ⟨⟨i, (measure_mono his).trans_lt hU⟩, hi, hd'⟩

theorem carrier_exists (P Q : Measure (Space n)) : ∃ C, Carrier P Q C := by
  obtain ⟨C, hc, hq, hp⟩ := Measure.mutuallySingular_singularPart Q P
  exact ⟨C, hc, hp, hq⟩

theorem carrier_null [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hc : Carrier P Q C) {B : Set (Space n)} (h : B ⊆ C) (hp : P B = 0) : Q B = 0 := by
  have hs := measure_mono_null h hc.2.2
  have hQP : Q.HaveLebesgueDecomposition P := Measure.haveLebesgueDecomposition_of_finiteMeasure (μ := Q) (ν := P)
  have ha := withDensity_absolutelyContinuous P (Q.rnDeriv P) hp
  calc
    Q B = (Q.singularPart P + P.withDensity (Q.rnDeriv P)) B := by
      rw [Measure.singularPart_add_rnDeriv Q P]
    _ = 0 := by rw [Measure.add_apply, hs, ha, add_zero]

theorem trim_carrier [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hd : Optimal P Q ε D) (hc : Carrier P Q C) :
    ∃ F : Finset (Space n), Passes P Q ε C F ∧ D =ᵐ[P] C \ (F : Set (Space n)) := by
  obtain ⟨F, hf, he⟩ := finite_omission hd
  have he' : D =ᵐ[P] C \ (F : Set (Space n)) := by
    have hfull : ∀ᵐ x ∂P, x ∈ C := ae_iff.mpr hc.2.1
    filter_upwards [he, hfull] with x h h'
    exact propext ⟨fun hx => ⟨h', h.mp hx⟩, fun hx => h.mpr hx.2⟩
  have sub : Q (C \ (F : Set (Space n))) ≤ Q D := by
    apply measure_mono_ae
    exact ae_le_set.mpr (carrier_null hc (sdiff_subset.trans sdiff_subset)
      (ae_eq_set.mp he').2)
  refine ⟨F, ⟨hf, sub.trans_lt hd.1.2, fun s hs => ?_⟩, he'⟩
  exact (hd.2 _ ⟨region_measurable _, hs⟩).trans_eq (measure_congr he')

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem characterize (hc : Carrier P Q C) :
    Optimal P Q ε D ↔ Feasible Q ε D ∧
      ∃ F : Finset (Space n), Passes P Q ε C F ∧ D =ᵐ[P] C \ (F : Set (Space n)) := by
  constructor
  · intro h
    exact ⟨h.1, trim_carrier h hc⟩
  · rintro ⟨hd, F, hF, he⟩
    exact ⟨hd, fun B hb => (box_bound hF.2.2 hb.2).trans_eq (measure_congr he.symm)⟩

theorem existence_test (hc : Carrier P Q C) :
    (∃ D, Optimal P Q ε D) ↔ ∃ F, Passes P Q ε C F := by
  constructor
  · rintro ⟨D, hD⟩
    obtain ⟨F, hF, _⟩ := trim_carrier hD hc
    exact ⟨F, hF⟩
  · rintro ⟨F, hF⟩
    exact ⟨C \ F, (characterize hc).mpr
      ⟨⟨hc.1.diff F.measurableSet, hF.2.1⟩, F, hF, Filter.EventuallyEq.rfl⟩⟩

theorem no_maximum (ha : Q ≪ P) [NullSingletonClass Q] (hε : ε ≤ 1) :
    ¬ ∃ D, Optimal P Q ε D := by
  rintro ⟨D, hD⟩
  obtain ⟨F, _, he⟩ := finite_omission hD
  have hf : Q (F : Set (Space n)) = 0 := F.finite_toSet.measure_zero _
  have he' : Q D = 1 := by
    rw [measure_congr (he.filter_mono ha.ae_le), measure_compl F.measurableSet
      (measure_ne_top _ _), hf, tsub_zero, measure_univ]
  exact (hD.1.2.trans_le hε).ne he'

end OMA.S_mo_119318

open OMA.S_mo_119318

theorem OMA.solution : type_of% @OMA.S_mo_119318.main := by
  intro n P Q _ _ ε hε
  exact ⟨carrier_exists P Q, fun _ hc => ⟨fun _ => characterize hc, existence_test hc⟩,
    fun _ hη => approximate_boxes hε hη, fun ha _ h => no_maximum ha h⟩
