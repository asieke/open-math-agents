import OMAStatements.S_mo_224086

/-!
# Repeated word collisions and the transfinite derived series

Source https://mathoverflow.net/questions/224086 by user82740.

The finite soluble-group test of Abért and of Nikolov and Segal in
the question motivates the uniform quantifier on experiments. For
arbitrary groups we use a different experiment with a shared random
letter and independent random commutator words. Its optimal bound is
a support defect, obtained by dominated convergence. The countable
witness construction and ordinal reflection below use ordinary choice.
-/

namespace WordTrial
open OMA.S_mo_224086 Filter ProbabilityTheory
open scoped commutatorElement Topology
noncomputable section
universe u
variable {G : Type u} [Group G]

def generated (S : Set G) :=
  Subgroup.closure {g | ∃ x ∈ S, ∃ y ∈ S, ⁅x,y⁆ = g}

theorem gen_mono {S T : Set G} (h : S ⊆ T) : generated S ≤ generated T := by
  apply Subgroup.closure_mono
  rintro g ⟨x,hx,y,hy,rfl⟩
  exact ⟨x,h hx,y,h hy,rfl⟩

theorem gen_group (H : Subgroup G) : generated (H : Set G) = ⁅H,H⁆ :=
  (Subgroup.commutator_def H H).symm

theorem lengths_full (n : ℕ) : n ∈ lengths.support := by
  let p : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  have h₀ : p ≠ 0 := by intro he; have := congrArg Subtype.val he; norm_num [p] at this
  have h₁ : p ≠ 1 := by intro he; have := congrArg Subtype.val he; norm_num [p] at this
  rw [← PMF.apply_pos_iff]
  change 0 < (geometricMeasure p).toPMF n
  rw [MeasureTheory.Measure.toPMF_apply,geometricMeasure_singleton h₀]
  exact ENNReal.ofReal_pos.mpr (geometricMeasure_pos h₀ h₁ _)

omit [Group G] in
theorem law_of_countable {S : Set G} (h : S.Countable) (he : S.Nonempty) :
    ∃ μ : PMF G, μ.support = S := by
  obtain ⟨f,rfl⟩ := h.exists_eq_range he
  refine ⟨lengths.map f,?_⟩
  rw [PMF.support_map,show lengths.support = Set.univ from Set.eq_univ_of_forall lengths_full,
    Set.image_univ]

variable (μ : PMF G)

theorem step (k : ℕ) (z : G) :
    z ∈ (blocks μ (k+1)).support ↔
      ∃ x ∈ μ.support, ∃ y ∈ μ.support, ∃ w ∈ (blocks μ k).support, ⁅x,y⁆ * w = z := by
  simp only [blocks,PMF.mem_support_bind_iff,PMF.mem_support_map_iff]

theorem product_mem {m n : ℕ} {x y : G} (hx : x ∈ (blocks μ m).support)
    (hy : y ∈ (blocks μ n).support) : x*y ∈ (blocks μ (m+n)).support := by
  induction m generalizing x with
  | zero =>
    rw [blocks,PMF.mem_support_pure_iff] at hx
    rwa [hx,one_mul,zero_add]
  | succ m ih =>
    obtain ⟨u,hu,v,hv,z,hz,rfl⟩ := (step μ m _).mp hx
    rw [Nat.succ_add,step,mul_assoc]
    exact ⟨u,hu,v,hv,z*y,ih hz,rfl⟩

theorem trial_le (ν : PMF ℕ) : (trial μ ν).support ⊆ generated μ.support := by
  intro z hz
  obtain ⟨n,-,hn⟩ := (PMF.mem_support_bind_iff ν (blocks μ) z).mp hz
  clear hz
  induction n generalizing z with
  | zero =>
    rw [blocks,PMF.mem_support_pure_iff] at hn
    exact hn.symm ▸ (generated μ.support).one_mem
  | succ n ih =>
    obtain ⟨x,hx,y,hy,w,hw,rfl⟩ := (step μ n _).mp hn
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨x,hx,y,hy,rfl⟩) (ih hw)

theorem trial_support : (trial μ lengths).support = (generated μ.support : Set G) := by
  let R := fun g : G => ∃ k, g ∈ (blocks μ k).support
  have mul {g t : G} : R g → R t → R (g*t) := by
    rintro ⟨k,hk⟩ ⟨l,hl⟩
    exact ⟨_,product_mem μ hk hl⟩
  have one : R 1 := ⟨0,by rw [blocks,PMF.mem_support_pure_iff]⟩
  have single (x y : G) (hx : x ∈ μ.support) (hy : y ∈ μ.support) : R ⁅x,y⁆ :=
    ⟨1,(step μ 0 _).mpr ⟨x,hx,y,hy,1,by rw [blocks,PMF.mem_support_pure_iff],mul_one _⟩⟩
  refine Set.Subset.antisymm (trial_le μ lengths) ?_
  intro z hz
  change z ∈ Subgroup.closure _ at hz
  have hr : R z ∧ R z⁻¹ := by
    induction hz using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨x,hx,y,hy,rfl⟩ := hg
      exact ⟨single x y hx hy,by rw [commutatorElement_inv]; exact single y x hy hx⟩
    | one => exact ⟨one,by rwa [inv_one]⟩
    | mul _ _ _ _ a b => exact ⟨mul a.1 b.1,by rw [mul_inv_rev]; exact mul b.2 a.2⟩
    | inv _ _ a => exact ⟨a.2,by rw [inv_inv]; exact a.1⟩
  obtain ⟨k,hk⟩ := hr.1
  exact (PMF.mem_support_bind_iff lengths (blocks μ) _).mpr ⟨k,lengths_full _,hk⟩

end

/-! ## The optimal uniform bound -/

noncomputable section
universe u
variable {G : Type u} [Group G]

variable (μ : PMF G) (ν : PMF ℕ) (n : ℕ) (g : G)

def cost := (μ g).toReal * (1 - (trial μ ν g).toReal)^n
def rest := (generated μ.support : Set G)ᶜ.indicator (fun x => (μ x).toReal) g

omit [Group G] in
theorem base_nonneg : 0 ≤ 1 - (μ g).toReal := by
  apply sub_nonneg.mpr
  simpa using (ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one g))

omit [Group G] in
theorem prob_pos {μ : PMF G} {g : G} (hg : g ∈ μ.support) : 0 < (μ g).toReal :=
  ENNReal.toReal_pos ((μ.mem_support_iff g).mp hg) (μ.apply_ne_top g)

omit [Group G] in
theorem pow_zero_iff :
    Tendsto (fun m : ℕ => (1 - (μ g).toReal)^m) atTop (𝓝 0) ↔ g ∈ μ.support := by
  constructor
  · intro h
    by_contra hg
    have he := (μ.apply_eq_zero_iff g).mpr hg
    simp only [he,ENNReal.toReal_zero,sub_zero,one_pow] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  · intro h
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (base_nonneg μ g)
      (sub_lt_self _ (prob_pos h))

theorem cost_nonneg : 0 ≤ cost μ ν n g :=
  mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (base_nonneg _ _) _)

theorem cost_le : cost μ ν n g ≤ (μ g).toReal :=
  mul_le_of_le_one_right ENNReal.toReal_nonneg
    (pow_le_one₀ (base_nonneg _ _) (sub_le_self _ ENNReal.toReal_nonneg))

theorem cost_sum : Summable (cost μ ν n) :=
  Summable.of_nonneg_of_le (cost_nonneg μ ν n) (cost_le μ ν n)
    (ENNReal.summable_toReal μ.tsum_coe_ne_top)

theorem rest_nonneg : 0 ≤ rest μ g :=
  Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _

theorem rest_le : rest μ g ≤ cost μ ν n g := by
  by_cases h : g ∈ generated μ.support
  · simpa [rest,h] using cost_nonneg μ ν n g
  · have he := ((trial μ ν).apply_eq_zero_iff g).mpr (fun hg => h (trial_le μ ν hg))
    simp [rest,cost,h,he]

theorem rest_sum : Summable (rest μ) :=
  Summable.of_nonneg_of_le (rest_nonneg μ) (rest_le μ lengths 0) (cost_sum μ lengths 0)

theorem bound : defect μ ≤ miss μ ν n :=
  (rest_sum μ).tsum_le_tsum (rest_le μ ν n) (cost_sum μ ν n)

theorem convergence : Tendsto (miss μ lengths) atTop (𝓝 (defect μ)) := by
  refine tendsto_tsum_of_dominated_convergence (f := cost μ lengths) (g := rest μ)
    (ENNReal.summable_toReal μ.tsum_coe_ne_top) ?_ ?_
  · intro x
    by_cases h : x ∈ generated μ.support
    · have hi := (pow_zero_iff (trial μ lengths) x).mpr (by rw [trial_support]; exact h)
      simpa [cost,rest,h] using hi.const_mul (μ x).toReal
    · have he := ((trial μ lengths).apply_eq_zero_iff x).mpr (fun hg => h (trial_le μ lengths hg))
      simp [cost,rest,h,he]
  · exact Eventually.of_forall fun m x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (cost_nonneg _ _ _ _)]
      exact cost_le _ _ _ _

end

/-! ## Finite witnesses and a countable obstruction -/

noncomputable section
universe u
variable {G : Type u} [Group G]

theorem finite_letters {S : Set G} {z : G} (hz : z ∈ generated S) :
    ∃ T : Set G, T.Finite ∧ T ⊆ S ∧ z ∈ generated T := by
  unfold generated at hz
  induction hz using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hg
    exact ⟨{x,y},by simp,Set.insert_subset hx (Set.singleton_subset_iff.mpr hy),
      Subgroup.subset_closure ⟨x,by simp,y,by simp,rfl⟩⟩
  | one => exact ⟨∅,Set.finite_empty,Set.empty_subset _,(generated _).one_mem⟩
  | mul g f _ _ a b =>
    obtain ⟨U,hU,h₁,hu⟩ := a
    obtain ⟨V,hV,h₂,hv⟩ := b
    exact ⟨U ∪ V,hU.union hV,Set.union_subset h₁ h₂,(generated _).mul_mem
      (gen_mono (Set.subset_union_left) hu) (gen_mono (Set.subset_union_right) hv)⟩
  | inv g _ a =>
    obtain ⟨U,hU,h₁,hu⟩ := a
    exact ⟨U,hU,h₁,(generated _).inv_mem hu⟩

theorem countable_witness (H : Subgroup G) (h : H = ⁅H,H⁆) (g : G) (hg : g ∈ H) :
    ∃ S : Set G, S.Countable ∧ g ∈ S ∧ S ⊆ generated S := by
  have ha (x : G) (hx : x ∈ H) : ∃ T : Set G, T.Finite ∧ T ⊆ H ∧ x ∈ generated T :=
    finite_letters (show x ∈ generated (H : Set G) by rw [gen_group,← h]; exact hx)
  choose F hF using ha
  let grow := fun S : Set G => ⋃ x ∈ S, ⋃ hx : x ∈ H, F x hx
  let level := fun n : ℕ => grow^[n] {g}
  have step (n : ℕ) : level (n+1) = grow (level n) := Function.iterate_succ_apply' _ _ _
  have hl (n : ℕ) : (level n).Countable ∧ level n ⊆ H := by
    induction n with
    | zero => exact ⟨Set.countable_singleton _,Set.singleton_subset_iff.mpr hg⟩
    | succ n ih =>
      rw [step]
      refine ⟨ih.1.biUnion (fun x _ => Set.countable_iUnion fun hx => (hF x hx).1.countable),?_⟩
      exact Set.iUnion_subset fun x => Set.iUnion_subset fun _ => Set.iUnion_subset fun hx =>
        (hF x hx).2.1
  refine ⟨⋃ n, level n,Set.countable_iUnion (fun n => (hl n).1),
    Set.mem_iUnion.mpr ⟨0,Set.mem_singleton g⟩,?_⟩
  intro x hx
  obtain ⟨n,hx⟩ := Set.mem_iUnion.mp hx
  have hx' := (hl n).2 hx
  have hs : F x hx' ⊆ ⋃ n, level n := by
    intro y hy
    apply Set.mem_iUnion.mpr
    refine ⟨n+1,?_⟩
    rw [step]
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,Set.mem_iUnion.mpr ⟨hx',hy⟩⟩⟩
  exact gen_mono hs (hF x hx').2.2

theorem comm_le (H : Subgroup G) : ⁅H,H⁆ ≤ H :=
  (Subgroup.commutator_le_sup (H₁ := H) (H₂ := H)).trans (sup_le le_rfl le_rfl)

theorem defect_positive (h : Hypo G) (μ : PMF G) (hn : ∃ g ∈ μ.support, g ≠ 1) :
    0 < defect μ := by
  have ha : ¬ μ.support ⊆ generated μ.support := by
    intro hs
    let H := Subgroup.closure μ.support
    have hh : H ≤ ⁅H,H⁆ := by
      rw [← gen_group]
      exact (Subgroup.closure_le _).mpr (hs.trans (gen_mono (Subgroup.subset_closure : μ.support ⊆ H)))
    obtain ⟨x,hx,hx'⟩ := hn
    have hi : x ∈ H := Subgroup.subset_closure hx
    rw [h H (le_antisymm hh (comm_le H))] at hi
    exact hx' hi
  obtain ⟨x,hx,hy⟩ := Set.not_subset.mp ha
  have hr : 0 < rest μ x := by simpa [rest,hy] using prob_pos hx
  exact hr.trans_le ((rest_sum μ).le_tsum x (fun y _ => rest_nonneg μ y))

theorem no_defect {μ : PMF G} (h : μ.support ⊆ generated μ.support) : defect μ = 0 := by
  change ∑' g, rest μ g = 0
  rw [← tsum_zero (α := ℝ) (β := G)]
  apply tsum_congr
  intro g
  by_cases hg : g ∈ μ.support
  · simp [rest,h hg]
  · simp [rest,(μ.apply_eq_zero_iff _).mpr hg]

end

/-! ## The collision test and its ordinal iteration -/

noncomputable section
universe u
variable {G : Type u} [Group G]

theorem characterization :
    Hypo G ↔ ∀ μ : PMF G, (∃ g ∈ μ.support, g ≠ 1) →
      ∃ c : ℝ, 0 < c ∧ ∀ (ν : PMF ℕ) (n : ℕ), c ≤ miss μ ν n := by
  constructor
  · exact fun h μ hn => ⟨_,defect_positive h μ hn,bound μ⟩
  intro h H hh
  apply eq_bot_iff.mpr
  intro g hg
  change g = 1
  by_contra hn
  obtain ⟨S,hS,hg,hs⟩ := countable_witness H hh g hg
  obtain ⟨μ,hμ⟩ := law_of_countable hS ⟨_,hg⟩
  obtain ⟨c,hc,hm⟩ := h μ ⟨g,by rwa [hμ],hn⟩
  have hi := convergence μ
  rw [no_defect (μ := μ) (by rwa [hμ])] at hi
  exact hc.not_ge (ge_of_tendsto hi (Eventually.of_forall (hm lengths)))

theorem observed_eq {μ : PMF G} {S : Set G} (hs : S ⊆ μ.support) :
    observed μ S = (generated S : Set G) := by
  classical
  let f : G → G := fun x => if x ∈ S then x else 1
  have he : observed μ S = (trial (μ.map f) lengths).support := by
    ext g
    exact pow_zero_iff _ _
  rw [he,trial_support,PMF.support_map]
  apply SetLike.coe_set_eq.mpr
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro g ⟨_,⟨x,_,rfl⟩,_,⟨y,_,rfl⟩,rfl⟩
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · rw [show f x = x from if_pos hx,show f y = y from if_pos hy]
        exact Subgroup.subset_closure ⟨x,hx,y,hy,rfl⟩
      · rw [show f y = 1 from if_neg hy,commutatorElement_one_right]
        exact (generated S).one_mem
    · rw [show f x = 1 from if_neg hx,commutatorElement_one_left]
      exact (generated S).one_mem
  · exact gen_mono fun x hx => ⟨x,hs hx,if_pos hx⟩

theorem survives_iff {μ : PMF G} {α : Ordinal.{u}} {x : G} :
    x ∈ survivors μ α ↔ x ∈ μ.support ∧
      ∀ β : Set.Iio α, x ∈ generated (survivors μ β.val) := by
  have hm (β : Ordinal.{u}) : survivors μ β ⊆ μ.support := by rw [survivors]; exact Set.inter_subset_left
  rw [survivors,Set.mem_inter_iff,Set.mem_iInter]
  simp only [observed_eq (hm _),SetLike.mem_coe]

theorem series_iff {H : Subgroup G} {α : Ordinal.{u}} {x : G} :
    x ∈ series H α ↔ x ∈ H ∧
      ∀ β : Set.Iio α, x ∈ generated (series H β.val : Set G) := by
  rw [series,Subgroup.mem_inf,Subgroup.mem_iInf]
  simp only [gen_group]

theorem survivors_mono {μ ν : PMF G} (hs : μ.support ⊆ ν.support) (α : Ordinal.{u}) :
    survivors μ α ⊆ survivors ν α := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro x hx
    obtain ⟨h₁,h₂⟩ := survives_iff.mp hx
    exact survives_iff.mpr ⟨hs h₁,fun β => gen_mono (ih _ β.prop) (h₂ β)⟩

theorem realization {μ : PMF G} {H : Subgroup G} (hs : μ.support = (H : Set G))
    (α : Ordinal.{u}) : survivors μ α = (series H α : Set G) := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    ext x
    rw [survives_iff,SetLike.mem_coe,series_iff,hs]
    exact and_congr Iff.rfl (forall_congr' fun β => by rw [ih _ β.prop])

theorem subset_series (μ : PMF G) (α : Ordinal.{u}) :
    survivors μ α ⊆ (series (⊤ : Subgroup G) α : Set G) := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro x hx
    exact series_iff.mpr ⟨Subgroup.mem_top _,fun β =>
      gen_mono (ih _ β.prop) ((survives_iff.mp hx).2 β)⟩

end

/-! ## Recovery of countable stages by discrete laws -/

noncomputable section
universe u
variable {G : Type u} [Group G]

theorem capture {α : Ordinal.{u}} (hc : Countable (Set.Iio α)) {x : G}
    (hx : x ∈ series (⊤ : Subgroup G) α) :
    ∃ μ : PMF G, x ∈ survivors μ α := by
  classical
  induction α using WellFoundedLT.induction generalizing x with
  | _ α ih =>
    obtain ⟨_,ha⟩ := series_iff.mp hx
    have aux (β : Set.Iio α) :
        ∃ S : Set G, S.Countable ∧
          ∀ μ : PMF G, S ⊆ μ.support → x ∈ generated (survivors μ β.val) := by
      have hb : Countable (Set.Iio β.val) :=
        Set.countable_coe_iff.mpr ((Set.countable_coe_iff.mp hc).mono (Set.Iio_subset_Iio β.prop.le))
      obtain ⟨T,hT,ht,hm⟩ := finite_letters (ha β)
      have hw (y : T) := ih β.val β.prop hb (ht y.prop)
      choose ν hν using hw
      have := hT.countable.to_subtype
      refine ⟨⋃ y, (ν y).support,Set.countable_iUnion fun y => (ν y).support_countable,?_⟩
      intro μ hμ
      refine gen_mono ?_ hm
      intro y hy
      exact survivors_mono ((Set.subset_iUnion (fun t => (ν t).support) ⟨y,hy⟩).trans hμ)
        β.val (hν ⟨y,hy⟩)
    choose S hS hs using aux
    have hU := (Set.countable_iUnion hS).insert x
    obtain ⟨μ,hμ⟩ := law_of_countable hU ⟨x,Set.mem_insert _ _⟩
    refine ⟨μ,survives_iff.mpr ⟨by rw [hμ]; exact Set.mem_insert _ _,fun β => hs β μ ?_⟩⟩
    rw [hμ]
    exact (Set.subset_iUnion S β).trans (Set.subset_insert _ _)

theorem recover (α : Ordinal.{u}) (hc : Countable (Set.Iio α)) :
    (series (⊤ : Subgroup G) α : Set G) = ⋃ μ : PMF G, survivors μ α := by
  refine Set.Subset.antisymm (fun _ hx => Set.mem_iUnion.mpr (capture hc hx)) ?_
  exact Set.iUnion_subset fun μ => subset_series μ α

end

/-! ## Termination at countable stages for individual laws -/

noncomputable section
universe u
variable {G : Type u} [Group G]

theorem ordinal_termination : Hypo G ↔ ∃ α : Ordinal.{u}, series (⊤ : Subgroup G) α = ⊥ := by
  constructor
  · intro h
    have hn := not_injective_of_ordinal (series (⊤ : Subgroup G))
    obtain ⟨α,β,he,hne⟩ := Function.not_injective_iff.mp hn
    have hc (i j : Ordinal.{u}) (hi : i < j)
        (he : series (⊤ : Subgroup G) i = series ⊤ j) :
        series (⊤ : Subgroup G) i = ⊥ := by
      apply h
      apply le_antisymm _ (comm_le _)
      intro x hx
      rw [he] at hx
      have hm := (series_iff.mp hx).2 ⟨i,hi⟩
      rw [gen_group] at hm
      exact hm
    rcases hne.lt_or_gt with hlt|hgt
    · exact ⟨α,hc α β hlt he⟩
    · exact ⟨β,hc β α hgt he.symm⟩
  · rintro ⟨α,ha⟩ H h
    have hp (β : Ordinal.{u}) : H ≤ series (⊤ : Subgroup G) β := by
      induction β using WellFoundedLT.induction with
      | _ β ih =>
        intro x hx
        refine series_iff.mpr ⟨Subgroup.mem_top _,?_⟩
        intro γ
        rw [gen_group]
        rw [h] at hx
        exact Subgroup.commutator_mono (ih _ γ.prop) (ih _ γ.prop) hx
    exact eq_bot_iff.mpr ((hp α).trans ha.le)

theorem survivor_anti (μ : PMF G) : Antitone (survivors μ) := by
  intro α β hab x hx
  obtain ⟨hs,hh⟩ := survives_iff.mp hx
  exact survives_iff.mpr ⟨hs,fun γ => hh ⟨γ.val,lt_of_lt_of_le γ.prop hab⟩⟩

theorem stage_bound (μ : PMF G) : ∃ α : Ordinal.{u}, Countable (Set.Iio α) ∧
    survivors μ α ⊆ generated (survivors μ α) := by
  classical
  let T := {x ∈ μ.support | ∃ α : Ordinal.{u}, Countable (Set.Iio α) ∧ x ∉ survivors μ α}
  have : Countable T := (μ.support_countable.mono (show T ⊆ μ.support from fun _ h => h.1)).to_subtype
  choose d hd hx using fun x : T => x.prop.2
  let α : Ordinal.{u} := ⨆ x, d x
  have hc : Countable (Set.Iio α) := by
    have he : Set.Iio α = ⋃ x, Set.Iio (d x) := by
      ext z
      simp only [Set.mem_Iio,α,Ordinal.lt_iSup_iff,Set.mem_iUnion]
    rw [he,Set.countable_coe_iff]
    exact Set.countable_iUnion fun x => Set.countable_coe_iff.mp (hd x)
  refine ⟨α,hc,?_⟩
  intro x h
  have hs : Countable (Set.Iio (Order.succ α)) := by
    have heq : Set.Iio (Order.succ α) = insert α (Set.Iio α) := by
      ext β
      simp only [Set.mem_Iio,Set.mem_insert_iff,Order.lt_succ_iff,le_iff_eq_or_lt]
    rw [heq,Set.countable_coe_iff]
    exact (Set.countable_coe_iff.mp hc).insert α
  have hl : x ∈ survivors μ (Order.succ α) := by
    by_contra hl
    let t : T := ⟨x,(survives_iff.mp h).1,_,hs,hl⟩
    exact hx t (survivor_anti μ (Ordinal.le_iSup d t) h)
  exact (survives_iff.mp hl).2 ⟨α,Order.lt_succ α⟩

theorem stochastic_termination :
    Hypo G ↔ ∀ μ : PMF G, ∃ α : Ordinal.{u}, Countable (Set.Iio α) ∧ survivors μ α ⊆ {1} := by
  constructor
  · intro h μ
    obtain ⟨α,hc,hs⟩ := stage_bound μ
    refine ⟨α,hc,?_⟩
    let H := Subgroup.closure (survivors μ α)
    have hi : H ≤ ⁅H,H⁆ := by
      rw [← gen_group]
      exact (Subgroup.closure_le _).mpr
        (hs.trans (gen_mono (Subgroup.subset_closure : survivors μ α ⊆ H)))
    intro x hx
    have hm : x ∈ H := Subgroup.subset_closure hx
    rw [h H (le_antisymm hi (comm_le H))] at hm
    exact hm
  · intro h H he
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨S,hc,hx,hs⟩ := countable_witness H he x hx
    obtain ⟨μ,hμ⟩ := law_of_countable hc ⟨x,hx⟩
    have hm (β : Ordinal.{u}) : S ⊆ survivors μ β := by
      induction β using WellFoundedLT.induction with
      | _ β ih =>
        intro y hy
        exact survives_iff.mpr ⟨hμ.symm ▸ hy,fun γ => gen_mono (ih _ γ.prop) (hs hy)⟩
    obtain ⟨α,_,ha⟩ := h μ
    exact ha (hm α hx)

end
end WordTrial

open WordTrial in
theorem OMA.solution : type_of% @OMA.S_mo_224086.main := by
  intro G _
  exact ⟨fun μ => ⟨bound μ,convergence μ⟩,ordinal_termination,stochastic_termination,
    characterization,
    fun _ _ h => realization h,recover⟩
