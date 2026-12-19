import OMAStatements.S_mo_282111

/-!
# A square-filling curve without retracing

Source https://mathoverflow.net/questions/282111

A comment on the question suggests space-filling curves. We prescribe
at least two visits to every point of the square on a Cantor set of times.
We then apply the Baire category theorem to extensions of the first
coordinate. The generic extension has peaks in every open interval, each
of which, off the Cantor set, has a height distinct from every other local
maximum. These peaks obstruct retracing, even with pauses.
-/

open Set Filter Topology TopologicalSpace OMA.S_mo_282111
open scoped unitInterval

namespace SquarePath

noncomputable section

/-- Continuous first coordinates with prescribed values on K. -/
abbrev Extensions (K : Set I) (f₀ : C(I, I)) := {f : C(I, I) // EqOn f f₀ K}

variable {K : Set I} {f₀ : C(I, I)}

theorem complete_ext (K : Set I) (f₀ : C(I, I)) : CompleteSpace (Extensions K f₀) := by
  have hc : IsClosed {f : C(I, I) | EqOn f f₀ K} := by
    have he : {f : C(I, I) | EqOn f f₀ K} = ⋂ x ∈ K, {f : C(I, I) | f x = f₀ x} := by
      ext f
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h x hx => h hx, fun h _ hx => h _ hx⟩
    rw [he]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_eval_const x) continuous_const
  exact @IsClosed.completeSpace_coe _ _ _ _ hc

def ht (f : Extensions K f₀) (x : I) : ℝ := f.val x

theorem cont_ht (f : Extensions K f₀) : Continuous (ht f) :=
  continuous_subtype_val.comp f.val.continuous

theorem cont_eval (x : I) : Continuous (fun f : Extensions K f₀ => ht f x) :=
  continuous_subtype_val.comp
    ((continuous_eval_const (F := C(I, I)) x).comp continuous_subtype_val)

/-- A uniform perturbation towards 1 on A, towards 0 on B, fixing D. -/
theorem tilt (f : Extensions K f₀) {D A B : Set I}
    (hD : IsClosed D) (hA : IsClosed A) (hB : IsClosed B)
    (hK : K ⊆ D) (hDA : Disjoint D A) (hDB : Disjoint D B) (hAB : Disjoint A B)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    ∃ g : Extensions K f₀, dist g f ≤ δ ∧ EqOn (ht g) (ht f) D ∧
      (∀ x ∈ A, ht g x = (1 - δ) * ht f x + δ) ∧
      ∀ x ∈ B, ht g x = (1 - δ) * ht f x := by
  obtain ⟨ψ, hψ₀, hψ₁, hψ⟩ := exists_continuous_zero_one_of_isClosed hD (hA.union hB)
    (Set.disjoint_union_right.mpr ⟨hDA, hDB⟩)
  obtain ⟨χ, hχ₀, hχ₁, hχ⟩ := exists_continuous_zero_one_of_isClosed hB hA hAB.symm
  let w : I → ℝ := fun x => δ * ψ x
  have hw (x : I) : 0 ≤ w x ∧ w x ≤ δ :=
    ⟨mul_nonneg hδ (hψ x).1, mul_le_of_le_one_right hδ (hψ x).2⟩
  have hw' (x : I) : 0 ≤ 1 - w x := sub_nonneg.mpr ((hw x).2.trans hδ')
  let q : I → ℝ := fun x => (1 - w x) * ht f x + w x * χ x
  have cw : Continuous w := continuous_const.mul ψ.continuous
  have cq : Continuous q := ((continuous_const.sub cw).mul (cont_ht f)).add (cw.mul χ.continuous)
  have hq (x : I) : q x ∈ Icc (0 : ℝ) 1 := by
    have hx : ht f x ∈ Icc (0 : ℝ) 1 := (f.val x).2
    refine ⟨add_nonneg (mul_nonneg (hw' x) hx.1) (mul_nonneg (hw x).1 (hχ x).1), ?_⟩
    exact (add_le_add (mul_le_of_le_one_right (hw' x) hx.2)
      (mul_le_of_le_one_right (hw x).1 (hχ x).2)).trans (by linarith)
  have hfix : EqOn q (ht f) D := by
    intro x hx
    have hz : ψ x = 0 := hψ₀ hx
    simp [q, w, hz]
  let g : C(I, I) := ⟨fun x => ⟨q x, hq x⟩, cq.subtype_mk _⟩
  have hg : EqOn g f₀ K := by
    intro x hx
    exact (Subtype.ext (hfix (hK hx)) : g x = f.val x).trans (f.property hx)
  refine ⟨⟨g, hg⟩, ?_, hfix, ?_, ?_⟩
  · change dist g f.val ≤ δ
    apply (ContinuousMap.dist_le hδ).mpr
    intro x
    change dist (q x) (ht f x) ≤ δ
    rw [Real.dist_eq, abs_le]
    have hx : ht f x ∈ Icc (0 : ℝ) 1 := (f.val x).2
    dsimp only [q]
    constructor
    · linarith [mul_le_of_le_one_right (hw x).1 hx.2, mul_nonneg (hw x).1 (hχ x).1, (hw x).2]
    · linarith [mul_le_of_le_one_right (hw x).1 (hχ x).2, mul_nonneg (hw x).1 hx.1, (hw x).2]
  · intro x hx
    have ho : ψ x = 1 := hψ₁ (.inl hx)
    have ho' : χ x = 1 := hχ₁ hx
    change q x = _
    simp [q, w, ho, ho']
  · intro x hx
    have ho : ψ x = 1 := hψ₁ (.inr hx)
    have hz : χ x = 0 := hχ₀ hx
    change q x = _
    simp [q, w, ho, hz]

/-- An interior value above both endpoint values. -/
def Peak (U : Set I) (f : Extensions K f₀) : Prop :=
  ∃ a p b : I, a < p ∧ p < b ∧ Icc a b ⊆ U ∧ ht f a < ht f p ∧ ht f b < ht f p

theorem open_peak (U : Set I) : IsOpen {f : Extensions K f₀ | Peak U f} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro f ⟨a, p, b, ha, hb, hs, hl, hr⟩
  have h₁ := (isOpen_lt (cont_eval a) (cont_eval p)).mem_nhds (x := f) hl
  have h₂ := (isOpen_lt (cont_eval b) (cont_eval p)).mem_nhds (x := f) hr
  exact mem_of_superset (inter_mem h₁ h₂) fun g hg => ⟨a, p, b, ha, hb, hs, hg.1, hg.2⟩

theorem outside (hK : IsTotallyDisconnected K) {U : Set I} (ho : IsOpen U)
    (hne : U.Nonempty) : (U \ K).Nonempty := by
  obtain ⟨a, b, hab, hsub⟩ := ho.exists_Ioo_subset hne
  obtain ⟨x, hax, hxb⟩ := exists_between hab
  obtain ⟨y, hxy, hyb⟩ := exists_between hxb
  by_contra hem
  have hk : Ioo a b ⊆ K := fun t ht => by_contra fun hn => hem ⟨t, hsub ht, hn⟩
  exact hxy.ne (hK _ hk isPreconnected_Ioo ⟨hax, hxb⟩ ⟨hax.trans hxy, hyb⟩)

theorem dense_peak (hc : IsClosed K) (hd : IsTotallyDisconnected K) {U : Set I}
    (ho : IsOpen U) (hne : U.Nonempty) : Dense {f : Extensions K f₀ | Peak U f} := by
  apply Metric.dense_iff.mpr
  intro f ε hε
  let δ := min (ε / 2) (1 / 2 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨x, hx⟩ := outside hd ho hne
  let V := {t | |ht f t - ht f x| < δ / 3}
  have hv : IsOpen V := isOpen_lt ((cont_ht f).sub continuous_const).abs continuous_const
  have hxv : x ∈ V := by simp [V, hδ]
  obtain ⟨l, r, hlr, hs⟩ := ((ho.sdiff hc).inter hv).exists_Ioo_subset ⟨x, hx, hxv⟩
  obtain ⟨p, hlp, hpr⟩ := exists_between hlr
  obtain ⟨a, hla, hap⟩ := exists_between hlp
  obtain ⟨b, hpb, hbr⟩ := exists_between hpr
  have ha := hs ⟨hla, hap.trans hpr⟩
  have hp := hs ⟨hlp, hpr⟩
  have hb := hs ⟨hlp.trans hpb, hbr⟩
  have hd₁ : Disjoint K {p} := Set.disjoint_singleton_right.mpr hp.1.2
  have hd₂ : Disjoint K {a, b} :=
    Set.disjoint_insert_right.mpr ⟨ha.1.2, Set.disjoint_singleton_right.mpr hb.1.2⟩
  have hd₃ : Disjoint ({p} : Set I) {a, b} :=
    Set.disjoint_singleton_left.mpr (by simp [hap.ne', hpb.ne])
  obtain ⟨g, hgf, -, hg₁, hg₂⟩ :=
    tilt f hc isClosed_singleton (isClosed_singleton.union isClosed_singleton : IsClosed ({a, b} : Set I)) Subset.rfl hd₁ hd₂ hd₃ hδ.le hδ'
  have hgt (t : I) (ht₁ : t ∈ ({a, b} : Set I)) (ht₂ : t ∈ V) : ht g t < ht g p := by
    rw [hg₁ p rfl, hg₂ t ht₁]
    have hsmall : ht f t - ht f p < δ := by
      have hp' : |ht f p - ht f x| < δ / 3 := hp.2
      change |ht f t - ht f x| < δ / 3 at ht₂
      linarith [(abs_lt.mp ht₂).2, (abs_lt.mp hp').1]
    linarith [mul_le_mul_of_nonneg_left hsmall.le (sub_nonneg.mpr hδ'), sq_pos_of_pos hδ]
  exact ⟨g, Metric.mem_ball.mpr (hgf.trans_lt hδε), a, p, b, hap, hpb,
    fun y hy => (hs ⟨hla.trans_le hy.1, hy.2.trans_lt hbr⟩).1.1,
    hgt a (by simp) ha.2, hgt b (by simp) hb.2⟩

/-- The maximum on A is strictly higher than the maximum on B. -/
def Higher (A B : Set I) (f : Extensions K f₀) : Prop :=
  ∃ x ∈ A, ∀ y ∈ B, ht f y < ht f x

theorem open_higher (A : Set I) {B : Set I} (hB : IsCompact B) (hb : B.Nonempty) :
    IsOpen {f : Extensions K f₀ | Higher A B f} := by
  apply Metric.isOpen_iff.mpr
  rintro f ⟨x, hx, hm⟩
  obtain ⟨y, hy, hmax⟩ := hB.exists_isMaxOn hb (cont_ht f).continuousOn
  let δ := (ht f x - ht f y) / 3
  have hδ : 0 < δ := by unfold δ; linarith [hm y hy]
  refine ⟨δ, hδ, ?_⟩
  intro g hg
  have hdist (z : I) : -δ < ht g z - ht f z ∧ ht g z - ht f z < δ := by
    have h : dist g.val f.val < δ := Metric.mem_ball.mp hg
    have hz : dist (ht g z) (ht f z) < δ :=
      (ContinuousMap.dist_apply_le_dist z).trans_lt h
    rwa [Real.dist_eq, abs_lt] at hz
  refine ⟨x, hx, ?_⟩
  intro z hz
  have hle := (isMaxOn_iff.mp hmax) z hz
  unfold δ at *
  linarith [(hdist z).2, (hdist x).1]

def Different (A B : Set I) (f : Extensions K f₀) : Prop := Higher A B f ∨ Higher B A f

theorem dense_different (hc : IsClosed K) {A B : Set I} (hA : IsCompact A) (ha : A.Nonempty)
    (hB : IsCompact B) (hb : B.Nonempty) (hK : Disjoint A K) (hAB : Disjoint A B) :
    Dense {f : Extensions K f₀ | Different A B f} := by
  apply Metric.dense_iff.mpr
  intro f ε hε
  obtain ⟨x, hx, hmax⟩ := hA.exists_isMaxOn ha (cont_ht f).continuousOn
  obtain ⟨y, hy, hmay⟩ := hB.exists_isMaxOn hb (cont_ht f).continuousOn
  have hmx := isMaxOn_iff.mp hmax
  have hmy := isMaxOn_iff.mp hmay
  rcases lt_trichotomy (ht f x) (ht f y) with hlt | heq | hgt
  · exact ⟨f, Metric.mem_ball_self hε, Or.inr ⟨y, hy, fun z hz => (hmx z hz).trans_lt hlt⟩⟩
  · let δ := min (ε / 2) (1 / 2 : ℝ)
    have hδ : 0 < δ := by unfold δ; positivity
    have hδ' : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    have hD := hc.union hB.isClosed
    have hDA : Disjoint (K ∪ B) A := (Set.disjoint_union_right.mpr ⟨hK, hAB⟩).symm
    by_cases hpos : 0 < ht f x
    · obtain ⟨g, hgf, hfix, -, hg⟩ := tilt f hD isClosed_empty hA.isClosed
        subset_union_left (by simp) hDA (by simp) hδ.le hδ'
      refine ⟨g, Metric.mem_ball.mpr (hgf.trans_lt hδε), Or.inr ⟨y, hy, ?_⟩⟩
      intro z hz
      rw [hg z hz, hfix (show y ∈ K ∪ B from Or.inr hy)]
      linarith [mul_le_mul_of_nonneg_left (hmx z hz) (sub_nonneg.mpr hδ'), mul_pos hδ hpos]
    · obtain ⟨g, hgf, hfix, hg, -⟩ := tilt f hD hA.isClosed isClosed_empty
        subset_union_left hDA (by simp) (by simp) hδ.le hδ'
      refine ⟨g, Metric.mem_ball.mpr (hgf.trans_lt hδε), Or.inl ⟨x, hx, ?_⟩⟩
      intro z hz
      rw [hg x hx, hfix (show z ∈ K ∪ B from Or.inr hz)]
      linarith [hmy z hz, mul_nonpos_of_nonneg_of_nonpos hδ.le (le_of_not_gt hpos)]
  · exact ⟨f, Metric.mem_ball_self hε, Or.inl ⟨x, hx, fun z hz => (hmy z hz).trans_lt hgt⟩⟩

/-- Shrink a neighborhood of a local maximum to a basic open set
whose closure is still in the neighborhood and contains no higher value. -/
theorem local_basis {b : Set (Set I)} (hb : IsTopologicalBasis b)
    {f : Extensions K f₀} {x : I} (h : IsLocalMax (ht f) x)
    {U : Set I} (hu : U ∈ 𝓝 x) :
    ∃ V : b, x ∈ closure V.val ∧ closure V.val ⊆ U ∧ IsMaxOn (ht f) (closure V.val) x := by
  have hm : {t | ht f t ≤ ht f x} ∈ 𝓝 x := h
  obtain ⟨s, hs, hc, hsub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hu hm)
  obtain ⟨V, hv, hx, hv'⟩ := hb.mem_nhds_iff.mp hs
  have hh := (closure_minimal hv' hc).trans hsub
  exact ⟨⟨V, hv⟩, subset_closure hx, fun _ ht => (hh ht).1,
    isMaxOn_iff.mpr fun _ ht => (hh ht).2⟩

/-- Dense peaks, with no two equal local maximum values when at least
one of their locations is outside the prescribed set. -/
def Good (f : Extensions K f₀) : Prop :=
  (∀ U : Set I, IsOpen U → U.Nonempty → Peak (U \ K) f) ∧
    ∀ x y, x ∉ K → x ≠ y → IsLocalMax (ht f) x → IsLocalMax (ht f) y → ht f x ≠ ht f y

theorem good_extension (hc : IsClosed K) (hd : IsTotallyDisconnected K) (f₀ : C(I, I)) :
    ∃ f : Extensions K f₀, Good f := by
  obtain ⟨b, hb, hn, hbase⟩ := exists_countable_basis I
  have : Countable b := hb.to_subtype
  have := complete_ext K f₀
  have : Nonempty (Extensions K f₀) := ⟨⟨f₀, fun _ _ => rfl⟩⟩
  have hne (V : b) : V.val.Nonempty := nonempty_iff_ne_empty.mpr fun e => hn (e ▸ V.property)
  have hco (V : b) : IsCompact (closure V.val) := isClosed_closure.isCompact
  have hcn (V : b) : (closure V.val).Nonempty := (hne V).mono subset_closure
  let Pairs := {p : b × b // Disjoint (closure p.1.val) K ∧
    Disjoint (closure p.1.val) (closure p.2.val)}
  let S : b ⊕ Pairs → Set (Extensions K f₀) :=
    Sum.elim (fun V => {f | Peak V.val f})
      (fun p => {f | Different (closure p.val.1.val) (closure p.val.2.val) f})
  have ho : ∀ i, IsOpen (S i) := by
    rintro (V | p)
    · exact open_peak V.val
    · exact (open_higher _ (hco p.val.2) (hcn p.val.2)).union
        (open_higher _ (hco p.val.1) (hcn p.val.1))
  have hden : ∀ i, Dense (S i) := by
    rintro (V | p)
    · exact dense_peak hc hd (hbase.isOpen V.property) (hne V)
    · exact dense_different hc (hco p.val.1) (hcn p.val.1) (hco p.val.2) (hcn p.val.2)
        p.property.1 p.property.2
  obtain ⟨f, hf⟩ := (dense_iInter_of_isOpen ho hden).nonempty
  have hs := mem_iInter.mp hf
  refine ⟨f, ?_, ?_⟩
  · intro U hu hu'
    obtain ⟨t, ht'⟩ := outside hd hu hu'
    obtain ⟨V, hv, -, hsub⟩ := hbase.exists_subset_of_mem_open ht' (hu.sdiff hc)
    have hp : Peak V f := hs (.inl ⟨V, hv⟩)
    obtain ⟨a, p, c, ha, hc', hi, hl, hr⟩ := hp
    exact ⟨a, p, c, ha, hc', hi.trans hsub, hl, hr⟩
  · intro x y hx hxy hmx hmy heq
    obtain ⟨U, V, hu, hv, hxu, hyv, hd'⟩ := t2_separation hxy
    obtain ⟨A, ha, ha', hma⟩ := local_basis hbase hmx
      (inter_mem (hu.mem_nhds hxu) (hc.isOpen_compl.mem_nhds hx))
    obtain ⟨B, hb', hb'', hmb⟩ := local_basis hbase hmy (hv.mem_nhds hyv)
    have haK : Disjoint (closure A.val) K := Set.disjoint_left.mpr fun _ ht => (ha' ht).2
    have haB : Disjoint (closure A.val) (closure B.val) :=
      hd'.mono (fun _ ht => (ha' ht).1) hb''
    have hh : Different (closure A.val) (closure B.val) f :=
      hs (.inr ⟨(A, B), haK, haB⟩)
    rcases hh with ⟨z, hz, hh⟩ | ⟨z, hz, hh⟩
    · exact (hh y hb').not_ge ((isMaxOn_iff.mp hma z hz).trans heq.le)
    · exact (hh x ha).not_ge ((isMaxOn_iff.mp hmb z hz).trans heq.ge)

theorem segment_image {u : C(I, I)} (hu : Traversal u) (s t : I) :
    u '' uIcc s t = uIcc (u s) (u t) := by
  rcases hu.1 with hm | hm
  · exact u.continuous.continuousOn.image_uIcc_of_monotoneOn (hm.monotoneOn (uIcc s t))
  · exact u.continuous.continuousOn.image_uIcc_of_antitoneOn (hm.antitoneOn (uIcc s t))

/-- A point missing from a closed second range leaves an open subinterval
of the first traversal missing from that range. -/
theorem missed {u v : C(I, I)} (hu : Traversal u) (hn : ¬range u ⊆ range v) :
    ∃ U : Set I, IsOpen U ∧ U.Nonempty ∧ U ⊆ range u \ range v := by
  obtain ⟨x, hx, hxv⟩ := Set.not_subset.mp hn
  obtain ⟨s, t, hst⟩ := hu.2
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ range u, x ≠ y := by
    by_cases h : x = u s
    · exact ⟨u t, mem_range_self t, h ▸ hst⟩
    · exact ⟨u s, mem_range_self s, h⟩
  obtain ⟨a, b, ha, hb, hab, hx'⟩ :
      ∃ a b, a ∈ range u ∧ b ∈ range u ∧ a < b ∧ x ∈ Icc a b := by
    rcases hxy.lt_or_gt with h | h
    · exact ⟨x, y, hx, hy, h, left_mem_Icc.mpr h.le⟩
    · exact ⟨y, x, hy, hx, h, right_mem_Icc.mpr h.le⟩
  have hv := (isCompact_range v.continuous).isClosed
  have hne : ¬ Ioo a b ⊆ range v := by
    intro hh
    apply hxv
    exact closure_minimal hh hv (by rwa [closure_Ioo hab.ne])
  obtain ⟨z, hz, hzv⟩ := Set.not_subset.mp hne
  have hsub := (isPreconnected_range u.continuous).Icc_subset ha hb
  exact ⟨Ioo a b \ range v, isOpen_Ioo.sdiff hv, ⟨z, hz, hzv⟩,
    fun _ hw => ⟨hsub (Ioo_subset_Icc_self hw.1), hw.2⟩⟩

theorem local_of_inner_max {h : I → ℝ} {x a b : I}
    (hx : x ∈ uIcc a b) (hm : IsMaxOn h (uIcc a b) x)
    (ha : h a < h x) (hb : h b < h x) : IsLocalMax h x := by
  have hax : a ≠ x := fun he => ha.ne (congrArg h he)
  have hbx : b ≠ x := fun he => hb.ne (congrArg h he)
  apply hm.isLocalMax
  rcases mem_uIcc.mp hx with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [uIcc_of_le (hl.trans hr)]
    exact Icc_mem_nhds (hl.lt_of_ne hax) (hr.lt_of_ne hbx.symm)
  · rw [uIcc_of_ge (hl.trans hr)]
    exact Icc_mem_nhds (hl.lt_of_ne hbx) (hr.lt_of_ne hax.symm)

/-- The common traversal would realize the missing interval's maximum
at two different local maxima, the first off K. -/
theorem range_subset {f : Extensions K f₀} (hf : Good f) {u v : C(I, I)}
    (hu : Traversal u) (hv : Traversal v) (he : ∀ t, ht f (u t) = ht f (v t)) :
    range u ⊆ range v := by
  by_contra hn
  obtain ⟨U, ho, hne, hs⟩ := missed hu hn
  obtain ⟨a, p, b, hap, hpb, hsub, ha, hb⟩ := hf.1 U ho hne
  have hab := hap.trans hpb
  obtain ⟨s, hs'⟩ := (hs (hsub (left_mem_Icc.mpr hab.le)).1).1
  obtain ⟨t, ht'⟩ := (hs (hsub (right_mem_Icc.mpr hab.le)).1).1
  have hi : u '' uIcc s t = Icc a b := by
    rw [segment_image hu, hs', ht', uIcc_of_le hab.le]
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a b).Nonempty from ⟨p, hap.le, hpb.le⟩) (cont_ht f).continuousOn
  have hp := isMaxOn_iff.mp hm p ⟨hap.le, hpb.le⟩
  have hax := ha.trans_le hp
  have hbx := hb.trans_le hp
  have hmx : IsLocalMax (ht f) x :=
    local_of_inner_max (by rwa [uIcc_of_le hab.le]) (by rwa [uIcc_of_le hab.le]) hax hbx
  obtain ⟨q, hq, hqx⟩ := (show x ∈ u '' uIcc s t by rwa [hi])
  have heq : ht f x = ht f (v q) := by rw [← hqx, he]
  have hvq : v q ∈ uIcc (v s) (v t) := by
    rw [← segment_image hv]
    exact mem_image_of_mem _ hq
  have hmv : IsMaxOn (ht f) (uIcc (v s) (v t)) (v q) := by
    rw [← segment_image hv]
    apply isMaxOn_iff.mpr
    rintro _ ⟨r, hr, rfl⟩
    rw [← he, ← heq]
    exact isMaxOn_iff.mp hm _ (by rw [← hi]; exact mem_image_of_mem _ hr)
  have hmy : IsLocalMax (ht f) (v q) := by
    apply local_of_inner_max hvq hmv
    · rwa [← he, hs', ← heq]
    · rwa [← he, ht', ← heq]
  have hxy : x ≠ v q := fun h => (hs (hsub hx).1).2 ⟨q, h.symm⟩
  exact hf.2 x (v q) (hsub hx).2 hxy hmx hmy heq

/-- In fact every point of the square is visited at continuum many times.
The last coordinate of a Cantor-space surjection labels distinct visits. -/
theorem square :
    ∃ (K : Set I) (f₀ : C(I, I)) (f : Extensions K f₀) (g : C(I, I)),
      Good f ∧ ∀ x y : I, ∃ q : I → I, Function.Injective q ∧
        ∀ t, f.val (q t) = x ∧ g (q t) = y := by
  let e (b : ℕ → Bool) : I :=
    ⟨(cantorSetHomeomorphNatToBool.symm b).val,
      cantorSet_subset_unitInterval (cantorSetHomeomorphNatToBool.symm b).property⟩
  have he : IsClosedEmbedding e := by
    have hcont : Continuous e :=
      (continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous).subtype_mk _
    exact hcont.isClosedEmbedding fun _ _ h =>
      cantorSetHomeomorphNatToBool.symm.injective (Subtype.ext (congrArg (fun t : I => (t : ℝ)) h))
  have hd : IsTotallyDisconnected (range e) :=
    he.isEmbedding.isTotallyDisconnected_range.mpr inferInstance
  obtain ⟨p, hp, hsurj⟩ := exists_nat_bool_continuous_surjective_of_compact (I × I × I)
  obtain ⟨f₀, hf₀⟩ := ContinuousMap.exists_extension' he
    (⟨fun b => (p b).1, hp.fst⟩ : C(ℕ → Bool, I))
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' he
    (⟨fun b => (p b).2.1, hp.snd.fst⟩ : C(ℕ → Bool, I))
  obtain ⟨f, hf⟩ := good_extension he.isClosed_range hd f₀
  refine ⟨range e, f₀, f, g, hf, ?_⟩
  intro x y
  choose r hr using fun t : I => hsurj (x, y, t)
  refine ⟨e ∘ r, ?_, ?_⟩
  · intro s t h
    have hst := congrArg p (he.injective (show e (r s) = e (r t) from h))
    rw [hr, hr] at hst
    exact congrArg (fun z : I × I × I => z.2.2) hst
  · intro t
    have h₁ : f₀ (e (r t)) = (p (r t)).1 := congrFun hf₀ _
    have h₂ : g (e (r t)) = (p (r t)).2.1 := congrFun hg _
    rw [hr] at h₁ h₂
    exact ⟨(f.property (mem_range_self (r t))).trans h₁, h₂⟩

end
end SquarePath

open SquarePath

theorem OMA.solution : type_of% @OMA.S_mo_282111.main := by
  obtain ⟨K, f₀, f, g, hf, hvis⟩ := square
  let γ : C(I, ℝ × ℝ) := ⟨fun t => (ht f t, (g t : ℝ)),
    (cont_ht f).prodMk (continuous_subtype_val.comp g.continuous)⟩
  refine ⟨γ, ?_, ?_⟩
  · intro t
    obtain ⟨q, hi, hq⟩ := hvis (f.val t) (g t)
    obtain ⟨s, hs⟩ : ∃ s, q s ≠ t := by
      by_cases h : q 0 = t
      · exact ⟨1, fun h' => one_ne_zero (hi (h'.trans h.symm))⟩
      · exact ⟨0, h⟩
    exact ⟨q s, hs, Prod.ext (congrArg Subtype.val (hq s).1) (congrArg Subtype.val (hq s).2)⟩
  · intro u v hu hv he
    have he' : ∀ t, ht f (u t) = ht f (v t) := fun t => congrArg Prod.fst (he t)
    exact Set.Subset.antisymm (SquarePath.range_subset hf hu hv he')
      (SquarePath.range_subset hf hv hu fun t => (he' t).symm)
