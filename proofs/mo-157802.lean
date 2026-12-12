import OMAStatements.S_mo_157802

/-!
# Separators and branches of the interval hyperspace adjunction

Source https://mathoverflow.net/questions/157802

For context, the Curtis–Schori hyperspace theorem identifies the
hyperspace of the interval with the Hilbert cube. The familiar
obstruction to separation by low-dimensional sets is related to
Mazurkiewicz's theorem. Here we prove the particular obstruction we
need directly, using a rectangular grid and marked compact sets.
We then use it to recover the attaching image and finite fiber
multiplicities from the topology of the quotient.
-/

open Set Filter Topology Metric TopologicalSpace unitInterval OMA.S_mo_157802
namespace Seam
noncomputable section
abbrev Sq := I × I

def chi (f : Sq → ℝ) (a : Sq) : ℤ := if f a < 0 then 0 else 1

open Classical in
def flux (f : Sq → ℝ) (K : Set Sq) (δ : ℝ) (a b : Sq) : ℤ :=
  if ∃ z ∈ K, dist a z < δ then chi f b - chi f a else 0

variable {f : Sq → ℝ} {K L R : Set Sq} {a b : Sq} {δ : ℝ}

theorem separated (hK : IsCompact K) (hL : IsCompact L) (h : Disjoint K L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ L, 2*δ ≤ dist x y := by
  by_cases he : (K ×ˢ L).Nonempty
  · obtain ⟨⟨x,y⟩,hxy,hm⟩ := (hK.prod hL).exists_isMinOn he
      (f := fun p => dist p.1 p.2) (continuous_fst.dist continuous_snd).continuousOn
    have hne : x ≠ y := by
      intro heq
      subst y
      exact disjoint_left.mp h hxy.1 hxy.2
    refine ⟨dist x y / 2,half_pos (dist_pos.mpr hne),fun u hu v hv => ?_⟩
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hm (show (u,v) ∈ K ×ˢ L from ⟨hu,hv⟩)
  · exact ⟨1,one_pos,fun u hu v hv => (he ⟨(u,v),hu,hv⟩).elim⟩

theorem edge_zero (hf : Continuous f) (hr : IsPreconnected R)
    (ha : a ∈ R) (hb : b ∈ R) (h : chi f b ≠ chi f a) :
    ∃ z ∈ R, f z = 0 := by
  by_cases he : f a < 0
  · have hb' : 0 ≤ f b := le_of_not_gt fun hn => h (by simp [chi,he,hn])
    exact hr.intermediate_value₂ ha hb hf.continuousOn continuousOn_const he.le hb'
  · have hb' : f b < 0 := by_contra fun hn => h (by simp [chi,he,hn])
    exact hr.intermediate_value₂ hb ha hf.continuousOn continuousOn_const hb'.le (le_of_not_gt he)

def small (δ : ℝ) (R : Set Sq) := ∀ a ∈ R, ∀ b ∈ R, dist a b < δ

theorem flux_full (hf : Continuous f) (hr : IsPreconnected R) (hs : small δ R)
    (hk : ∀ z ∈ R, f z = 0 → z ∈ K) (ha : a ∈ R) (hb : b ∈ R) :
    flux f K δ a b = chi f b - chi f a := by
  unfold flux
  by_cases h : chi f b = chi f a
  · simp [h]
  obtain ⟨z,hz,he⟩ := edge_zero hf hr ha hb h
  exact if_pos ⟨z,hk z hz he,hs a ha z hz⟩

theorem flux_empty (hf : Continuous f) (hr : IsPreconnected R) (hs : small δ R)
    (hsep : ∀ x ∈ K, ∀ y ∈ L, 2*δ ≤ dist x y)
    (hl : ∀ z ∈ R, f z = 0 → z ∈ L) (ha : a ∈ R) (hb : b ∈ R) :
    flux f K δ a b = 0 := by
  unfold flux
  by_cases h : chi f b = chi f a
  · simp [h]
  obtain ⟨z,hz,he⟩ := edge_zero hf hr ha hb h
  apply if_neg
  rintro ⟨x,hx,hd⟩
  rw [dist_comm] at hd
  linarith [hsep x hx z (hl z hz he),hs a ha z hz,dist_triangle x a z]

theorem square_zero (hf : Continuous f) (hr : IsPreconnected R) (hs : small δ R)
    (hsep : ∀ x ∈ K, ∀ y ∈ L, 2*δ ≤ dist x y)
    (h : ∀ z, f z = 0 → z ∈ K ∪ L)
    {c d : Sq} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R) :
    flux f K δ a b - flux f K δ c d = flux f K δ a c - flux f K δ b d := by
  by_cases hu : ∀ z ∈ R, f z = 0 → z ∈ K
  · rw [flux_full hf hr hs hu ha hb,flux_full hf hr hs hu hc hd,
      flux_full hf hr hs hu ha hc,flux_full hf hr hs hu hb hd]
    ring
  push Not at hu
  obtain ⟨y,hy,he,hn⟩ := hu
  have hL := (h y he).resolve_left hn
  have hv (z) (hz : z ∈ R) (hfz : f z = 0) : z ∈ L := by
    apply (h z hfz).resolve_left
    intro hm
    linarith [hsep z hm y hL,hs z hz y hy,dist_nonneg (x := z) (y := y)]
  rw [flux_empty hf hr hs hsep hv ha hb,flux_empty hf hr hs hsep hv hc hd,
    flux_empty hf hr hs hsep hv ha hc,flux_empty hf hr hs hsep hv hb hd]

end

/-! ## Telescoping on a grid -/

noncomputable section
variable {n i j : ℕ} {δ : ℝ} {f : Sq → ℝ} {K L : Set Sq}

def grid (n i : ℕ) : I := projIcc 0 1 zero_le_one ((i:ℝ) / n)

theorem grid_val (hn : 0 < n) (hi : i ≤ n) : (grid n i : ℝ) = (i:ℝ) / n := by
  have he : (i:ℝ) / n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast hi)⟩
  unfold grid
  rw [projIcc_of_mem _ he]

theorem grid_start (hn : 0 < n) : grid n 0 = 0 := by
  apply Subtype.ext
  rw [grid_val hn (Nat.zero_le _)]
  simp

theorem grid_end (hn : 0 < n) : grid n n = 1 := by
  apply Subtype.ext
  rw [grid_val hn le_rfl,div_self (by positivity : (n:ℝ) ≠ 0)]
  rfl

def band (n i : ℕ) := Icc (grid n i) (grid n (i+1))

theorem band_pair (hi : i < n) : grid n i ∈ band n i ∧ grid n (i+1) ∈ band n i := by
  have he : grid n i ≤ grid n (i+1) := by
    change (grid n i : ℝ) ≤ (grid n (i+1) : ℝ)
    have hn := Nat.zero_lt_of_lt hi
    rw [grid_val hn hi.le, grid_val hn hi]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by positivity)
  exact ⟨left_mem_Icc.mpr he,right_mem_Icc.mpr he⟩

theorem band_width (hi : i < n) (hδ : 1 / (n:ℝ) < δ) {x y : I}
    (hx : x ∈ band n i) (hy : y ∈ band n i) : dist x y < δ := by
  have hn := Nat.zero_lt_of_lt hi
  change (grid n i : ℝ) ≤ x ∧ (x:ℝ) ≤ grid n (i+1) at hx
  change (grid n i : ℝ) ≤ y ∧ (y:ℝ) ≤ grid n (i+1) at hy
  rw [grid_val hn hi.le, grid_val hn hi, Nat.cast_succ,add_div] at hx hy
  rw [Subtype.dist_eq,Real.dist_eq,abs_lt]
  constructor <;> linarith

def rowSum (f : Sq → ℝ) (K : Set Sq) (δ : ℝ) (n : ℕ) (v : I) :=
  ∑ i ∈ Finset.range n, flux f K δ (grid n i,v) (grid n (i+1),v)

theorem row_equal (hf : Continuous f) (hδ : 1 / (n:ℝ) < δ)
    (hsep : ∀ x ∈ K, ∀ y ∈ L, 2*δ ≤ dist x y) (h : ∀ z, f z = 0 → z ∈ K ∪ L)
    (hl : ∀ v, f (0,v) < 0) (hr : ∀ v, 0 < f (1,v)) (hj : j < n) :
    rowSum f K δ n (grid n j) = rowSum f K δ n (grid n (j+1)) := by
  let V (i : ℕ) := flux f K δ (grid n i,grid n j) (grid n i,grid n (j+1))
  have hn := Nat.zero_lt_of_lt hj
  have hz : V 0 = 0 := by simp [V,grid_start hn,flux,chi,hl]
  have he : V n = 0 := by
    have hp (v) : ¬ f (1,v) < 0 := (hr v).not_gt
    simp [V,grid_end hn,flux,chi,hp]
  apply sub_eq_zero.mp
  unfold rowSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range n, -(V (i+1) - V i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      obtain ⟨h₁,h₂⟩ := band_pair hi'
      obtain ⟨h₃,h₄⟩ := band_pair hj
      have hs : small δ (band n i ×ˢ band n j) := by
        rintro ⟨a,b⟩ ⟨ha,hb⟩ ⟨c,d⟩ ⟨hc,hd⟩
        rw [Prod.dist_eq]
        exact max_lt (band_width hi' hδ ha hc) (band_width hj hδ hb hd)
      rw [neg_sub]
      exact square_zero hf (isPreconnected_Icc.prod isPreconnected_Icc) hs hsep h
        ⟨h₁,h₃⟩ ⟨h₂,h₃⟩ ⟨h₁,h₄⟩ ⟨h₂,h₄⟩
    _ = 0 := by rw [Finset.sum_neg_distrib, Finset.sum_range_sub, he, hz, sub_self,neg_zero]

theorem strip_small (hi : i < n) (hδ : 1 / (n:ℝ) < δ) (v : I) :
    small δ (band n i ×ˢ ({v} : Set I)) := by
  rintro ⟨a,b⟩ ⟨ha,(hb : b = v)⟩ ⟨c,d⟩ ⟨hc,(hd : d = v)⟩
  subst b d
  rw [Prod.dist_eq]
  simpa using band_width hi hδ ha hc

end

/-! ## The crossing obstruction -/

noncomputable section
variable {n : ℕ} {δ : ℝ} {f : Sq → ℝ} {K L : Set Sq}

theorem row_start (hf : Continuous f) (hn : 0 < n) (hδ : 1 / (n:ℝ) < δ)
    (hl : ∀ v, f (0,v) < 0) (hr : ∀ v, 0 < f (1,v))
    (hk : ∀ z : Sq, z.2 = 0 → f z = 0 → z ∈ K) :
    rowSum f K δ n 0 = 1 := by
  let g (i : ℕ) := chi f (grid n i,0)
  calc
    _ = ∑ i ∈ Finset.range n, (g (i+1) - g i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      obtain ⟨ha,hb⟩ := band_pair hi'
      exact flux_full hf (isPreconnected_Icc.prod isPreconnected_singleton)
        (strip_small hi' hδ 0) (fun z hz => hk z hz.2) ⟨ha,rfl⟩ ⟨hb,rfl⟩
    _ = 1 := by
      rw [Finset.sum_range_sub]
      simp [g, grid_start hn, grid_end hn, chi, hl, (hr 0).not_gt]

theorem row_end (hf : Continuous f) (hδ : 1 / (n:ℝ) < δ)
    (hsep : ∀ x ∈ K, ∀ y ∈ L, 2*δ ≤ dist x y)
    (hl : ∀ z : Sq, z.2 = 1 → f z = 0 → z ∈ L) :
    rowSum f K δ n 1 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  obtain ⟨ha,hb⟩ := band_pair hi'
  exact flux_empty hf (isPreconnected_Icc.prod isPreconnected_singleton)
    (strip_small hi' hδ 1) hsep (fun z hz => hl z hz.2) ⟨ha,rfl⟩ ⟨hb,rfl⟩

theorem no_split (hf : Continuous f) (hl : ∀ v, f (0,v) < 0) (hr : ∀ v, 0 < f (1,v))
    (hK : IsCompact K) (hL : IsCompact L) (hd : Disjoint K L)
    (h : ∀ z, f z = 0 → z ∈ K ∪ L) (hk : ∀ z : Sq, z.2 = 0 → f z = 0 → z ∈ K)
    (ht : ∀ z : Sq, z.2 = 1 → f z = 0 → z ∈ L) : False := by
  obtain ⟨δ,hδ,hsep⟩ := separated hK hL hd
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  let n := m+1
  have hn : 0 < n := Nat.succ_pos _
  have hδ' : 1 / (n:ℝ) < δ := by simpa [n] using hm
  have he (i : ℕ) (hi : i ≤ n) : rowSum f K δ n (grid n i) = 1 := by
    induction i with
    | zero => rw [grid_start hn]; exact row_start hf hn hδ' hl hr hk
    | succ i ih => rw [← row_equal hf hδ' hsep h hl hr hi]; exact ih (by omega)
  have hh := he n le_rfl
  rw [grid_end hn, row_end hf hδ' hsep ht] at hh
  exact zero_ne_one hh

/-- Compact separated families of real labels can be separated with
finitely many rational cuts. -/
theorem rational_cut {A B : Set ℝ} (ha : IsCompact A) (hb : IsCompact B)
    (hd : Disjoint A B) :
    ∃ U V : Set ℝ, IsOpen U ∧ IsClosed V ∧ A ⊆ U ∧ U ⊆ V ∧ Disjoint U B ∧
      ∀ y ∈ V, (∀ q : ℚ, y ≠ q) → y ∈ U := by
  have hw (x : A) : ∃ q r : ℚ, (q:ℝ) < x.val ∧ x.val < r ∧ Icc (q:ℝ) r ⊆ Bᶜ := by
    have hx : x.val ∈ Bᶜ := disjoint_left.mp hd x.property
    obtain ⟨ε,he,hs⟩ := Metric.isOpen_iff.mp hb.isClosed.isOpen_compl _ hx
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x.val - ε < x.val by linarith)
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show x.val < x.val + ε by linarith)
    refine ⟨q,r,hq',hr,fun y hy => hs ?_⟩
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  choose q r hq hr hs using hw
  obtain ⟨s,hc⟩ := ha.elim_finite_subcover (fun x : A => Ioo (q x:ℝ) (r x))
    (fun _ => isOpen_Ioo) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hq ⟨x,hx⟩,hr ⟨x,hx⟩⟩)
  refine ⟨_,⋃ x ∈ s, Icc (q x:ℝ) (r x),isOpen_biUnion (fun _ _ => isOpen_Ioo),
    s.finite_toSet.isClosed_biUnion (fun _ _ => isClosed_Icc),hc,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,he⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨x,hx,Ioo_subset_Icc_self he⟩
  · rw [disjoint_left]
    intro y hy
    obtain ⟨x,_,he⟩ := mem_iUnion₂.mp hy
    exact hs x (Ioo_subset_Icc_self he)
  · intro y hy he
    obtain ⟨x,hx,h'⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨x,hx,lt_of_le_of_ne h'.1 (he _).symm,lt_of_le_of_ne h'.2 (he _)⟩

end

/-! ## Rational labels -/

noncomputable section

/-- A zero set with irrational labels has a label meeting both horizontal
edges. A separation of the label images would split the zero set itself. -/
theorem rectangle {f g : Sq → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hl : ∀ v, f (0,v) < 0) (hr : ∀ v, 0 < f (1,v))
    (hir : ∀ z, f z = 0 → ∀ q : ℚ, g z ≠ q) :
    ∃ x y : Sq, f x = 0 ∧ f y = 0 ∧ g x = g y ∧ x.2 = 0 ∧ y.2 = 1 := by
  let S (v : I) := {z : Sq | z.2 = v ∧ f z = 0}
  have hs (v) : IsCompact (g '' S v) :=
    ((isClosed_eq continuous_snd continuous_const).inter
      (isClosed_eq hf continuous_const)).isCompact.image hg
  by_contra h
  have hd : Disjoint (g '' S 0) (g '' S 1) := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact h ⟨x,y,hx.2,hy.2,he.symm,hx.1,hy.1⟩
  obtain ⟨U,V,hu,hv,ha,huv,hb,he⟩ := rational_cut (hs 0) (hs 1) hd
  let K := {z | f z = 0} ∩ (g ⁻¹' V)
  let L := {z | f z = 0} ∩ (g ⁻¹' Uᶜ)
  have hk : IsClosed K := (isClosed_eq hf continuous_const).inter (hv.preimage hg)
  have ht : IsClosed L := (isClosed_eq hf continuous_const).inter (hu.isClosed_compl.preimage hg)
  apply no_split hf hl hr hk.isCompact ht.isCompact
  · exact disjoint_left.mpr fun x hx hy => hy.2 (he (g x) hx.2 (hir x hx.1))
  · intro z hz
    by_cases hm : g z ∈ U
    · exact .inl ⟨hz,huv hm⟩
    · exact .inr ⟨hz,hm⟩
  · intro z hm hz
    exact ⟨hz,huv (ha ⟨z,⟨hm,hz⟩,rfl⟩)⟩
  · intro z hm hz
    exact ⟨hz,fun h' => disjoint_left.mp hb h' ⟨z,⟨hm,hz⟩,rfl⟩⟩

theorem many_rectangles {f g : I → Sq → ℝ}
    (hf : ∀ w, Continuous (f w)) (hg : ∀ w, Continuous (g w))
    (hl : ∀ w v, f w (0,v) < 0) (hr : ∀ w v, 0 < f w (1,v))
    (hinj : ∀ w x w' y, f w x = 0 → f w' y = 0 → g w x = g w' y →
      x.2 = y.2 ∧ w = w') : False := by
  let W (q : ℚ) := {w | ∃ x, f w x = 0 ∧ g w x = q}
  have hs (q : ℚ) : (W q).Subsingleton := by
    rintro w ⟨x,hx,h⟩ w' ⟨y,hy,h'⟩
    exact (hinj w x w' y hx hy (h.trans h'.symm)).2
  have hc := countable_iUnion fun q => (hs q).countable
  have : Uncountable I := by
    rw [← Cardinal.aleph0_lt_mk_iff, show Cardinal.mk I = Cardinal.continuum from
      Cardinal.mk_Icc_real (zero_lt_one' ℝ)]
    exact Cardinal.aleph0_lt_continuum
  have hs' : ¬ (univ : Set I) ⊆ ⋃ q, W q := fun h => not_countable_univ (hc.mono h)
  obtain ⟨w,_,hw⟩ := not_subset.mp hs'
  obtain ⟨x,y,hx,hy,he,h0,h1⟩ := rectangle (hf w) (hg w) (hl w) (hr w)
    (fun z hz q h => hw (mem_iUnion.mpr ⟨q,z,hz,h⟩))
  exact zero_ne_one (h0.symm.trans ((hinj _ _ _ _ hx hy he).1.trans h1))

end

/-! ## Interpolation of compact subsets -/

noncomputable section
variable {A B : H} {x y u : I}

def fat (A : H) := ∃ x ∈ A, ∃ y ∈ A, x ≠ y

theorem not_fat (x : I) : ¬ fat ({x} : H) := by
  rintro ⟨a,ha,b,hb,hn⟩
  exact hn (((NonemptyCompacts.mem_singleton _ _).mp ha).trans
    ((NonemptyCompacts.mem_singleton _ _).mp hb).symm)

def blend (u x y : I) : I :=
  ⟨(1-u.val)*x.val + u.val*y.val,by
    have ht := sub_nonneg.mpr u.2.2
    constructor
    · exact add_nonneg (mul_nonneg ht x.2.1) (mul_nonneg u.2.1 y.2.1)
    · linarith [mul_le_mul_of_nonneg_left x.2.2 ht, mul_le_mul_of_nonneg_left y.2.2 u.2.1]⟩

theorem blend_zero (x y : I) : blend 0 x y = x := by
  apply Subtype.ext
  simp [blend]

theorem blend_one (x y : I) : blend 1 x y = y := by
  apply Subtype.ext
  simp [blend]

theorem blend_ne (hu : u ≠ 1) (hne : x ≠ y) (z : I) : blend u x z ≠ blend u y z := by
  have hh : (1:ℝ) - u.val ≠ 0 := sub_ne_zero.mpr (fun h => hu (Subtype.ext h.symm))
  intro he
  have h := congrArg Subtype.val he
  simp only [blend, add_left_inj] at h
  exact hne (Subtype.ext (mul_left_cancel₀ hh h))

def chord (A B : H) (u : I) : H :=
  (A ×ˢ B).map (fun p => blend u p.1 p.2) (by unfold blend; fun_prop)

theorem chord_cont (A B : H) : Continuous (chord A B) := by
  unfold chord
  exact Continuous.nonemptyCompacts_map' (f := fun _ : I => A ×ˢ B)
    (g := fun u (p : Sq) => blend u p.1 p.2) continuous_const (by
      unfold Function.uncurry blend
      fun_prop)

theorem mem_chord {z : I} :
    z ∈ chord A B u ↔ ∃ x ∈ A, ∃ y ∈ B, blend u x y = z := by
  change (∃ p ∈ (A : Set I) ×ˢ (B : Set I), blend u p.1 p.2 = z) ↔ _
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,he⟩
    exact ⟨x,hx,y,hy,he⟩
  · rintro ⟨x,hx,y,hy,he⟩
    exact ⟨(x,y),⟨hx,hy⟩,he⟩

theorem chord_zero (A B : H) : chord A B 0 = A := by
  apply SetLike.ext
  intro z
  rw [mem_chord]
  obtain ⟨y,hy⟩ := B.nonempty
  constructor
  · rintro ⟨x,hx,y',_,he⟩
    rw [blend_zero] at he
    exact he ▸ hx
  · exact fun hz => ⟨z,hz,y,hy,blend_zero _ _⟩

theorem chord_one (A B : H) : chord A B 1 = B := by
  apply SetLike.ext
  intro z
  rw [mem_chord]
  obtain ⟨x,hx⟩ := A.nonempty
  constructor
  · rintro ⟨x',_,y,hy,he⟩
    rw [blend_one] at he
    exact he ▸ hy
  · exact fun hz => ⟨x,hx,z,hz,blend_one _ _⟩

theorem chord_fat (ha : fat A) (hb : fat B) (u : I) : fat (chord A B u) := by
  by_cases hu : u = 1
  · rwa [hu,chord_one]
  obtain ⟨x,hx,y,hy,hn⟩ := ha
  obtain ⟨z,hz⟩ := B.nonempty
  exact ⟨_,mem_chord.mpr ⟨x,hx,z,hz,rfl⟩,_,mem_chord.mpr ⟨y,hy,z,hz,rfl⟩,blend_ne hu hn z⟩

theorem dist_val (x : I) : dist (0 : I) x = x.val := by
  rw [Subtype.dist_eq,Real.dist_eq]
  change |(0:ℝ)-x.val| = _
  rw [zero_sub,abs_neg,abs_of_nonneg x.2.1]

def low (A : H) : ℝ := infDist (0 : I) (A : Set I)

theorem low_cont : Continuous low := (lipschitz_infDist_set _).continuous

theorem low_le (hx : x ∈ A) : low A ≤ x.val := by
  rw [← dist_val x]
  exact infDist_le_dist_of_mem hx

theorem low_attain (A : H) : ∃ x ∈ A, low A = x.val := by
  obtain ⟨x,hx,he⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty 0
  exact ⟨x,hx,he.trans (dist_val x)⟩

theorem low_single (x : I) : low ({x} : H) = x.val := by
  obtain ⟨y,hy,h⟩ := low_attain ({x} : H)
  rw [(NonemptyCompacts.mem_singleton _ _).mp hy] at h
  exact h

end

/-! ## Three markers -/

noncomputable section
variable {A B : H} {ε u v w : I}

def first (A : H) : I := projIcc 0 1 zero_le_one (low A)

theorem first_cont : Continuous first := continuous_projIcc.comp low_cont

theorem first_mem (A : H) : first A ∈ A := by
  obtain ⟨x,hx,he⟩ := low_attain A
  rwa [first,he,projIcc_val]

theorem first_le (hx : u ∈ A) : first A ≤ u := by
  have h := low_le hx
  obtain ⟨x,_,he⟩ := low_attain A
  rw [he] at h
  rw [first,he,projIcc_val]
  exact h

theorem first_single (x : I) : first ({x} : H) = x := by
  rw [first,low_single,projIcc_val]

def front (v : I) : I := ⟨(v.val+1)/6,by constructor <;> linarith [v.2.1,v.2.2]⟩
def back (w : I) : I := ⟨(w.val+4)/6,by constructor <;> linarith [w.2.1,w.2.2]⟩

theorem slot_order (v w : I) : 0 < front v ∧ front v < back w ∧ back w < 1 := by
  change (0:ℝ) < (v.val+1)/6 ∧ (v.val+1)/6 < (w.val+4)/6 ∧ (w.val+4)/6 < 1
  constructor
  · linarith [v.2.1]
  constructor <;> linarith [v.2.2,w.2.1,w.2.2]

theorem front_inj : Function.Injective front := by
  intro a b he
  apply Subtype.ext
  have hh := congrArg Subtype.val he
  simp only [front] at hh
  linarith

theorem back_inj : Function.Injective back := by
  intro a b he
  apply Subtype.ext
  have hh := congrArg Subtype.val he
  simp only [back] at hh
  linarith

/-- Compress a compact set slightly and adjoin three ordered markers near
its old minimum. The first gives the origin for reading the next two. -/
def markedSet (A : H) (ε v w : I) : H :=
  ({blend ε (first A) 0} : H) ⊔ ({blend ε (first A) (front v)} : H) ⊔
  ({blend ε (first A) (back w)} : H) ⊔
  A.map (fun x => blend ε x 1) (by unfold blend; fun_prop)

theorem mem_marked {x : I} : x ∈ markedSet A ε v w ↔ x = blend ε (first A) 0 ∨
    x = blend ε (first A) (front v) ∨ x = blend ε (first A) (back w) ∨
      ∃ y ∈ A, blend ε y 1 = x := by
  change (((x = _ ∨ x = _) ∨ x = _) ∨ ∃ y ∈ A, blend ε y 1 = x) ↔ _
  tauto

theorem marked_zero (A : H) (v w : I) : markedSet A 0 v w = A := by
  apply SetLike.ext
  intro x
  rw [mem_marked]
  simp only [blend_zero]
  constructor
  · rintro (rfl | rfl | rfl | ⟨y,h,rfl⟩)
    all_goals first | exact first_mem A | assumption
  · exact fun h => .inr (.inr (.inr ⟨x,h,rfl⟩))

theorem marked_cont {X : Type} [TopologicalSpace X] {K : X → H} {a b c : X → I}
    (hk : Continuous K) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => markedSet (K x) (a x) (b x) (c x)) := by
  have h0 := first_cont.comp hk
  have hf (r : X → I) (hr : Continuous r) :
      Continuous (fun x => ({blend (a x) (first (K x)) (r x)} : H)) := by
    apply NonemptyCompacts.continuous_singleton.comp
    unfold blend
    exact Continuous.subtype_mk (((continuous_const.sub ha.subtype_val).mul h0.subtype_val).add
      (ha.subtype_val.mul hr.subtype_val)) _
  have hm : Continuous (fun x => (K x).map (fun y => blend (a x) y 1)
      (by unfold blend; fun_prop)) := by
    apply Continuous.nonemptyCompacts_map' (g := fun x y => blend (a x) y 1) hk
    unfold Function.uncurry blend
    fun_prop
  exact (((hf _ continuous_const).sup (hf (fun x => front (b x))
    (by unfold front; fun_prop))).sup (hf (fun x => back (c x)) (by unfold back; fun_prop))).sup hm

end

/-! ## Recovering the marker parameters -/

noncomputable section
variable {A B : H} {ε v w v' w' : I}

theorem blend_lt {x y r s : I} (he : 0 < ε) (h : x ≤ y) (hs : r < s) :
    blend ε x r < blend ε y s := by
  have hp : 0 < ε.val := he
  have hh : x.val ≤ y.val := h
  have h' : r.val < s.val := hs
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ε.2.2))
    (mul_lt_mul_of_pos_left h' hp)

theorem marked_fat (A : H) (he : 0 < ε) (v w : I) : fat (markedSet A ε v w) :=
  ⟨blend ε (first A) 0,mem_marked.mpr (.inl rfl),
    blend ε (first A) (front v),mem_marked.mpr (.inr (.inl rfl)),
    (blend_lt he le_rfl (slot_order v w).1).ne⟩

theorem mark_min (he : 0 < ε) (A : H) (v w : I) :
    first (markedSet A ε v w) = blend ε (first A) 0 := by
  refine le_antisymm (first_le (mem_marked.mpr (.inl rfl))) ?_
  obtain ⟨h1,h2,_⟩ := slot_order v w
  rcases mem_marked.mp (first_mem (markedSet A ε v w)) with h | h | h | ⟨y,hy,h⟩
  · exact h.ge
  · exact (blend_lt he le_rfl h1).le.trans h.ge
  · exact (blend_lt he le_rfl (h1.trans h2)).le.trans h.ge
  · exact (blend_lt he (first_le hy) zero_lt_one).le.trans h.le

theorem mark_reader (he : 0 < ε) {r : I} (hr : 0 < r) (ht : r < 1)
    (hm : blend ε (first A) r ∈ markedSet A ε v w) : r = front v ∨ r = back w := by
  have hi : Function.Injective (blend ε (first A)) :=
    StrictMono.injective (fun _ _ h => blend_lt he le_rfl h)
  rcases mem_marked.mp hm with h | h | h | ⟨y,hy,h⟩
  · exact (hr.ne' (hi h)).elim
  · exact .inl (hi h)
  · exact .inr (hi h)
  · exact ((blend_lt he (first_le hy) ht).ne h.symm).elim

theorem mark_eq (he : 0 < ε) (h : markedSet A ε v w = markedSet B ε v' w') :
    v = v' ∧ w = w' := by
  have hh := congrArg first h
  rw [mark_min he,mark_min he] at hh
  have ht (r : I) : blend ε (first A) r = blend ε (first B) r := by
    apply Subtype.ext
    have heq := congrArg Subtype.val hh
    simp only [blend] at heq ⊢
    linarith
  obtain ⟨h0,h1,h2⟩ := slot_order v w
  have hf : blend ε (first B) (front v) ∈ markedSet B ε v' w' := by
    rw [← ht,← h]
    exact mem_marked.mpr (.inr (.inl rfl))
  have hb : blend ε (first B) (back w) ∈ markedSet B ε v' w' := by
    rw [← ht,← h]
    exact mem_marked.mpr (.inr (.inr (.inl rfl)))
  have hfi := (mark_reader he h0 (h1.trans h2) hf).resolve_right (slot_order v w').2.1.ne
  have hbi := (mark_reader he (h0.trans h1) h2 hb).resolve_left (slot_order v' w).2.1.ne'
  exact ⟨front_inj hfi,back_inj hbi⟩

theorem small_positive {U : Set I} (ho : IsOpen U) (h : (0:I) ∈ U) :
    ∃ ε ∈ U, 0 < ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ho _ h
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hδ zero_lt_one)
  let ε : I := ⟨r,hr.le,(lt_min_iff.mp hr').2.le⟩
  refine ⟨ε,hd ?_,hr⟩
  rw [mem_ball,dist_comm,dist_val]
  exact (lt_min_iff.mp hr').1

theorem fat_dense (A : H) {U : Set H} (hu : IsOpen U) (ha : A ∈ U) :
    ∃ B ∈ U, fat B := by
  have hm : Continuous (fun ε : I => markedSet A ε 0 0) :=
    marked_cont continuous_const continuous_id continuous_const continuous_const
  obtain ⟨ε,hε,he⟩ := small_positive (hu.preimage hm) (by
    simpa only [mem_preimage,marked_zero] using ha)
  exact ⟨_,hε,marked_fat A he 0 0⟩

end

/-! ## The hyperspace obstruction -/

noncomputable section

theorem obstruction {F G : H → ℝ} (hf : Continuous F) (hg : Continuous G)
    (hinj : ∀ A B, fat A → fat B → F A = 0 → F B = 0 → G A = G B → A = B)
    {A B : H} (ha : F A < 0) (hb : 0 < F B) : False := by
  let start (p : I × Sq) := markedSet A p.1 p.2.1 p.2.2
  let finish (p : I × Sq) := markedSet B p.1 p.2.1 p.2.2
  have hs : Continuous start :=
    marked_cont continuous_const continuous_fst continuous_snd.fst continuous_snd.snd
  have ht : Continuous finish :=
    marked_cont continuous_const continuous_fst continuous_snd.fst continuous_snd.snd
  let U := {p : I × Sq | F (start p) < 0 ∧ 0 < F (finish p)}
  have hu : IsOpen U :=
    (isOpen_lt (hf.comp hs) continuous_const).inter (isOpen_lt continuous_const (hf.comp ht))
  have hsub : ({0} : Set I) ×ˢ (univ : Set Sq) ⊆ U := by
    rintro ⟨ε,z⟩ ⟨(he : ε = 0),_⟩
    subst ε
    simpa only [U,mem_ofPred_eq,start,finish,marked_zero] using And.intro ha hb
  obtain ⟨V,W,hv,_,h0,hw,hvw⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hu hsub
  obtain ⟨ε,he,hε⟩ := small_positive hv (h0 rfl)
  let R (w : I) (z : Sq) := markedSet (chord A B z.1) ε z.2 w
  have hc (w : I) : Continuous (R w) := marked_cont ((chord_cont A B).comp continuous_fst)
    continuous_const continuous_snd continuous_const
  have hed (w v : I) : F (R w (0,v)) < 0 ∧ 0 < F (R w (1,v)) := by
    have h : (ε,v,w) ∈ U := hvw ⟨he,hw (mem_univ _)⟩
    simpa only [U,mem_ofPred_eq,start,finish,R,chord_zero,chord_one] using h
  refine many_rectangles (f := fun w z => F (R w z)) (g := fun w z => G (R w z))
    (fun w => hf.comp (hc w)) (fun w => hg.comp (hc w)) (fun w v => (hed w v).1)
    (fun w v => (hed w v).2) ?_
  intro w x w' y hx hy hh
  exact mark_eq hε (hinj (R w x) (R w' y) (marked_fat _ hε _ _) (marked_fat _ hε _ _) hx hy hh)

theorem no_thin (u : H → ℝ) : ¬ thin u := by
  rintro ⟨hu,⟨A,ha⟩,⟨B,hb⟩,g,hg,hi⟩
  exact obstruction hu hg (fun _ _ _ _ hx hy => hi hx hy) ha hb

theorem no_homeo {X : Type} [TopologicalSpace X] {u : X → ℝ}
    (h : thin u) : IsEmpty (X ≃ₜ H) := by
  obtain ⟨hu,⟨A,ha⟩,⟨B,hb⟩,g,hg,hi⟩ := h
  refine ⟨fun e => no_thin (u ∘ e.symm) ⟨hu.comp e.symm.continuous,⟨e A,by simpa using ha⟩,
    ⟨e B,by simpa using hb⟩,g ∘ e.symm,hg.comp e.symm.continuous,?_⟩⟩
  exact fun _ hx _ hy he => e.symm.injective (hi hx hy he)

end

/-! ## The attaching quotient -/

noncomputable section
variable {f : C(I,I)} {x y : Split} {s t : I}

def proj (f : C(I,I)) : Split → Glued f := Quotient.mk (glue f)

theorem proj_cont (f : C(I,I)) : Continuous (proj f) := continuous_quotient_mk'

theorem proj_onto (f : C(I,I)) : Function.Surjective (proj f) := Quotient.exists_rep

theorem proj_eq : proj f x = proj f y ↔ x = y ∨ ∃ t, marked f x t ∧ marked f y t :=
  Quotient.eq

theorem mark_unique (h : marked f x s) (h' : marked f x t) : s = t := by
  cases x with
  | inl K =>
    obtain ⟨a,rfl,rfl⟩ := h
    obtain ⟨b,hb,rfl⟩ := h'
    exact congrArg f (NonemptyCompacts.singleton_inj.mp hb)
  | inr K => exact NonemptyCompacts.singleton_inj.mp ((Eq.symm h).trans h')

theorem right_marked (f : C(I,I)) (t : I) : marked f (.inr ({t}:H)) t := rfl

theorem proj_point : proj f x = point f t ↔ marked f x t := by
  change proj f x = proj f (.inr ({t}:H)) ↔ _
  rw [proj_eq]
  constructor
  · rintro (rfl | ⟨a,ha,hb⟩)
    · exact right_marked _ _
    · exact mark_unique hb (right_marked _ _) ▸ ha
  · exact fun h => .inr ⟨t,h,right_marked _ _⟩

def tag (f : C(I,I)) : Split → I := Sum.elim (fun K => f (first K)) first

theorem tag_cont (f : C(I,I)) : Continuous (tag f) :=
  (f.continuous.comp first_cont).sumElim first_cont

theorem tag_marked (h : marked f x t) : tag f x = t := by
  cases x with
  | inl K =>
    obtain ⟨u,rfl,rfl⟩ := h
    exact congrArg f (first_single u)
  | inr K =>
    change K = ({t}:H) at h
    subst K
    exact first_single _

theorem tag_eq (h : proj f x = proj f y) : tag f x = tag f y := by
  rcases proj_eq.mp h with rfl | ⟨u,hu,hv⟩
  · rfl
  · exact (tag_marked hu).trans (tag_marked hv).symm

theorem point_inj (f : C(I,I)) : Function.Injective (point f) := by
  intro s t h
  exact mark_unique (right_marked _ s) (proj_point.mp h)

def joinSet (f : C(I,I)) := point f '' range f

theorem point_in_join : point f t ∈ joinSet f ↔ t ∈ range f :=
  (point_inj f).mem_set_image

theorem left_point (f : C(I,I)) (t : I) : proj f (.inl ({t} : H)) = point f (f t) :=
  proj_point.mpr ⟨t,rfl,rfl⟩

theorem marked_in_join {A : H} (h : marked f (.inl A) t) :
    proj f (.inl A) ∈ joinSet f := by
  obtain ⟨u,rfl,rfl⟩ := h
  rw [left_point,point_in_join]
  exact mem_range_self _

theorem away_unique (ha : proj f x ∉ joinSet f) (h : proj f x = proj f y) : x = y := by
  rcases proj_eq.mp h with he | ⟨u,hx,hy⟩
  · exact he
  · cases x with
    | inl A => exact (ha (marked_in_join hx)).elim
    | inr A =>
      cases y with
      | inl B => exact (ha (h.symm ▸ marked_in_join hy)).elim
      | inr B =>
        change A = ({u}:H) at hx
        change B = ({u}:H) at hy
        rw [hx,hy]

def singles : Set H := range fun t : I => ({t}:H)
def rightSingles (f : C(I,I)) : Set H := range fun t : I => ({f t}:H)

theorem left_join_iff (f : C(I,I)) (A : H) : proj f (.inl A) ∈ joinSet f ↔ A ∈ singles := by
  constructor
  · rintro ⟨t,_,ht⟩
    obtain ⟨u,hu,_⟩ := proj_point.mp ht.symm
    exact ⟨u,hu.symm⟩
  · rintro ⟨u,rfl⟩
    rw [left_point,point_in_join]
    exact mem_range_self _

theorem right_join_iff (f : C(I,I)) (A : H) :
    proj f (.inr A) ∈ joinSet f ↔ A ∈ rightSingles f := by
  constructor
  · rintro ⟨_,⟨u,rfl⟩,ht⟩
    have he : A = ({f u}:H) := proj_point.mp ht.symm
    exact ⟨u,he.symm⟩
  · rintro ⟨u,rfl⟩
    exact point_in_join.mpr (mem_range_self u)

theorem fat_away {A : H} (h : fat A) (f : C(I,I)) :
    proj f (.inl A) ∉ joinSet f ∧ proj f (.inr A) ∉ joinSet f := by
  rw [left_join_iff,right_join_iff]
  constructor <;> rintro ⟨t,rfl⟩ <;> exact not_fat _ h

end

/-! ## Closed projection and a thin zero set -/

noncomputable section
variable {f : C(I,I)} {x y : Split}

theorem singles_compact : IsCompact singles :=
  isCompact_range NonemptyCompacts.continuous_singleton

theorem right_compact (f : C(I,I)) : IsCompact (rightSingles f) :=
  isCompact_range (NonemptyCompacts.continuous_singleton.comp f.continuous)

theorem pre_closed (f : C(I,I)) : IsClosed (proj f ⁻¹' joinSet f) := by
  have he : proj f ⁻¹' joinSet f =
      Sum.inl '' singles ∪ Sum.inr '' rightSingles f := by
    ext p
    cases p <;> simp [left_join_iff,right_join_iff]
  rw [he]
  exact ((singles_compact.image continuous_inl).union
    ((right_compact f).image continuous_inr)).isClosed

theorem proj_tag (h : proj f x ∈ joinSet f) : proj f x = point f (tag f x) := by
  obtain ⟨t,_,he⟩ := h
  rw [tag_marked (proj_point.mp he.symm)]
  exact he.symm

theorem proj_closed (f : C(I,I)) : IsClosedMap (proj f) := by
  intro D hd
  let S := proj f ⁻¹' joinSet f
  have hs : IsClosed S := pre_closed f
  have he : proj f ⁻¹' (proj f '' D) = D ∪ (S ∩ tag f ⁻¹' (tag f '' (D ∩ S))) := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      by_cases ht : proj f x ∈ joinSet f
      · exact .inr ⟨ht,y,⟨hy,show proj f y ∈ joinSet f by rwa [he]⟩,tag_eq he⟩
      · exact .inl ((away_unique ht he.symm).symm ▸ hy)
    · rintro (hx | ⟨hx,y,⟨hy,hs'⟩,he⟩)
      · exact ⟨x,hx,rfl⟩
      · exact ⟨y,hy,(proj_tag hs').trans ((congrArg (point f) he).trans (proj_tag hx).symm)⟩
  have hc : IsClosed (proj f ⁻¹' (proj f '' D)) := by
    rw [he]
    exact hd.union (hs.inter ((((hd.inter hs).isCompact.image
      (tag_cont f)).isClosed).preimage (tag_cont f)))
  exact isClosed_coinduced.mpr hc

theorem proj_open_away {U : Set Split} (hu : IsOpen U) (ha : ∀ x ∈ U, proj f x ∉ joinSet f) :
    IsOpen (proj f '' U) := by
  have he : proj f ⁻¹' (proj f '' U) = U := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      exact away_unique (ha y hy) h ▸ hy
    · exact fun hx => ⟨x,hx,rfl⟩
  have hc : IsOpen (proj f ⁻¹' (proj f '' U)) := he.symm ▸ hu
  exact isOpen_coinduced.mpr hc

theorem dist_vanish {S : Set H} (hc : IsCompact S) (hn : S.Nonempty) (A : H) :
    infDist A S = 0 ↔ A ∈ S := by
  refine ⟨fun h => ?_,infDist_zero_of_mem⟩
  obtain ⟨B,hb,he⟩ := hc.exists_infDist_eq_dist hn A
  exact (dist_eq_zero.mp (he.symm.trans h)).symm ▸ hb

def signedDist (f : C(I,I)) : Split → ℝ := Sum.elim
  (fun A : H => infDist A singles) (fun A : H => -infDist A (rightSingles f))

theorem signed_cont (f : C(I,I)) : Continuous (signedDist f) :=
  (continuous_infDist_pt _).sumElim (continuous_infDist_pt _).neg

theorem signed_zero (f : C(I,I)) (x : Split) : signedDist f x = 0 ↔ proj f x ∈ joinSet f := by
  cases x with
  | inl A => rw [left_join_iff]; exact dist_vanish singles_compact (range_nonempty _) _
  | inr A =>
    rw [right_join_iff]
    exact neg_eq_zero.trans (dist_vanish (right_compact f) (range_nonempty _) _)

theorem signed_eq (h : proj f x = proj f y) : signedDist f x = signedDist f y := by
  by_cases ha : proj f x ∈ joinSet f
  · exact ((signed_zero _ _).mpr ha).trans ((signed_zero _ _).mpr (h ▸ ha)).symm
  · exact congrArg _ (away_unique ha h)

def height (f : C(I,I)) : Glued f → ℝ :=
  Quotient.lift (signedDist f) (fun _ _ h => signed_eq (Quotient.sound h))

def label (f : C(I,I)) : Glued f → I :=
  Quotient.lift (tag f) (fun _ _ h => tag_eq (Quotient.sound h))

theorem height_cont (f : C(I,I)) : Continuous (height f) :=
  (isQuotientMap_quotient_mk' (s := glue f)).continuous_iff.mpr (signed_cont f)

theorem label_cont (f : C(I,I)) : Continuous (label f) :=
  (isQuotientMap_quotient_mk' (s := glue f)).continuous_iff.mpr (tag_cont f)

theorem height_zero (z : Glued f) : height f z = 0 ↔ z ∈ joinSet f := by
  obtain ⟨p,rfl⟩ := proj_onto f z
  exact signed_zero _ _

theorem height_thin (f : C(I,I)) : thin (height f) := by
  let A := markedSet ({0} : H) 1 0 0
  have ha : fat A := marked_fat _ zero_lt_one _ _
  obtain ⟨hl,hr⟩ := fat_away ha f
  refine ⟨height_cont f,⟨proj f (.inr A),?_⟩,⟨proj f (.inl A),?_⟩,
    fun z => (label f z : ℝ), (label_cont f).subtype_val,?_⟩
  · exact lt_of_le_of_ne (neg_nonpos.mpr infDist_nonneg) (mt (signed_zero _ _).mp hr)
  · exact lt_of_le_of_ne infDist_nonneg (Ne.symm (mt (signed_zero _ _).mp hl))
  · rintro z hz z' hz' he
    obtain ⟨x,rfl⟩ := proj_onto f z
    obtain ⟨y,rfl⟩ := proj_onto f z'
    exact (proj_tag ((signed_zero _ _).mp hz)).trans
      ((congrArg (point f) (Subtype.ext he)).trans (proj_tag ((signed_zero _ _).mp hz')).symm)

end

/-! ## The intrinsic core -/

noncomputable section
variable {f : C(I,I)} {u : Glued f → ℝ}

theorem one_sign (h : thin u) {ι : H → Split} (hi : Continuous ι)
    (hinj : Function.Injective ι) (ha : ∀ A, fat A → proj f (ι A) ∉ joinSet f)
    (A B : H) (hl : u (proj f (ι A)) < 0) (hr : 0 < u (proj f (ι B))) : False := by
  obtain ⟨hu,_,_,g,hg,hg'⟩ := h
  have hc := (proj_cont f).comp hi
  exact obstruction (hu.comp hc) (hg.comp hc) (fun X _ hx _ h1 h2 he =>
    hinj (away_unique (ha _ hx) (hg' h1 h2 he))) (A := A) (B := B) hl hr

theorem join_zero (h : thin u) {z : Glued f} (hz : z ∈ joinSet f) : u z = 0 := by
  obtain ⟨_,⟨x,rfl⟩,rfl⟩ := hz
  have hl := one_sign h (ι := Sum.inl) continuous_inl Sum.inl_injective
    (fun _ ha => (fat_away ha f).1)
  have hr := one_sign h (ι := Sum.inr) continuous_inr Sum.inr_injective
    (fun _ ha => (fat_away ha f).2)
  rcases lt_trichotomy (u (point f (f x))) 0 with hm | hm | hm
  · obtain ⟨y,hy⟩ := h.2.2.1
    obtain ⟨p,rfl⟩ := proj_onto f y
    cases p with
    | inl A => exact (hl {x} A (by rwa [left_point]) hy).elim
    | inr A => exact (hr {f x} A hm hy).elim
  · exact hm
  · obtain ⟨y,hy⟩ := h.2.1
    obtain ⟨p,rfl⟩ := proj_onto f y
    cases p with
    | inl A => exact (hl A {x} hy (by rwa [left_point])).elim
    | inr A => exact (hr A {f x} hy hm).elim

theorem core_eq (f : C(I,I)) : core (Glued f) = joinSet f := by
  ext z
  exact ⟨fun h => (height_zero z).mp (h _ (height_thin f)),
    fun h _ hu => join_zero hu h⟩

end

/-! ## Local paths off the core -/

noncomputable section
variable {A B : H} {r : I} {ρ : ℝ} {m : ℕ} {i j : Fin m}

theorem near_element (ha : A ∈ ball ({r}:H) ρ) {x : I} (hx : x ∈ A) : dist x r < ρ := by
  obtain ⟨y,hy,he⟩ := exists_dist_lt_of_hausdorffDist_lt
    (s := (A : Set I)) (t := (({r}:H):Set I)) hx
    (show dist A ({r}:H) < ρ from ha) (edist_ne_top A ({r}:H))
  have h : y = r := hy
  rwa [h] at he

theorem blend_bound {x y : I} (hx : dist x r < ρ) (hy : dist y r < ρ) (u : I) :
    dist (blend u x y) r ≤ ρ := by
  rw [Subtype.dist_eq,Real.dist_eq,abs_lt] at hx hy
  rw [Subtype.dist_eq,Real.dist_eq,abs_le]
  have hu := sub_nonneg.mpr u.2.2
  simp only [blend]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx.1.le hu, mul_le_mul_of_nonneg_left hy.1.le u.2.1]
  · linarith [mul_le_mul_of_nonneg_left hx.2.le hu, mul_le_mul_of_nonneg_left hy.2.le u.2.1]

theorem chord_bound (hρ : 0 < ρ) (ha : A ∈ ball ({r}:H) ρ) (hb : B ∈ ball ({r}:H) ρ)
    (u : I) : dist (chord A B u) ({r}:H) ≤ ρ := by
  have he (z : I) (hz : z ∈ chord A B u) : dist z r ≤ ρ := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_chord.mp hz
    exact blend_bound (near_element ha hx) (near_element hb hy) _
  rw [NonemptyCompacts.dist_eq]
  refine hausdorffDist_le_of_mem_dist hρ.le (fun z hz => ⟨r,rfl,he z hz⟩) ?_
  intro x hx
  have hx' : x = r := hx
  subst x
  obtain ⟨z,hz⟩ := (chord A B u).nonempty
  exact ⟨z,hz,by rw [dist_comm]; exact he z hz⟩

theorem arm_sample {U : Set H} (ho : IsOpen U) (h : ({r}:H) ∈ closure U)
    (hρ : 0 < ρ) : ∃ A ∈ U, A ∈ ball ({r}:H) ρ ∧ fat A := by
  obtain ⟨A,hA⟩ := mem_closure_iff_nhds.mp h _ (ball_mem_nhds _ hρ)
  obtain ⟨B,hB,h'⟩ := fat_dense A (isOpen_ball.inter ho) hA
  exact ⟨B,hB.2,hB.1,h'⟩

theorem connected_color {X : Type} [TopologicalSpace X] {U : Fin m → Set X} {S : Set X}
    (ho : ∀ i, IsOpen (U i)) (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hs : IsPreconnected S) (hc : S ⊆ ⋃ i, U i)
    (hi : (S ∩ U i).Nonempty) (hj : (S ∩ U j).Nonempty) : i = j := by
  let V := ⋃ l ∈ ({i} : Set (Fin m))ᶜ, U l
  have hv : IsOpen V := isOpen_biUnion (fun l _ => ho l)
  have hn : Disjoint V (U i) := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨l,hl,he⟩ := mem_iUnion₂.mp hx
    exact disjoint_left.mp (hd (show l ≠ i from hl)) he h
  have hsub : S ⊆ V ∪ U i := by
    intro x hx
    obtain ⟨l,hl⟩ := mem_iUnion.mp (hc hx)
    by_cases he : l = i
    · exact .inr (he ▸ hl)
    · exact .inl (mem_iUnion₂.mpr ⟨l,he,hl⟩)
  have hh := hs.subset_right_of_subset_union hv (ho i) hn hsub hi
  obtain ⟨x,hx,hj'⟩ := hj
  exact by_contra fun he => disjoint_left.mp (hd he) (hh hx) hj'

/-- At a singleton, only one of a finite disjoint family of open
branches covering the nearby nonsingletons can accumulate. -/
theorem arm_unique {U : Fin m → Set H} (ho : ∀ i, IsOpen (U i))
    (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hc : ∀ᶠ A in 𝓝 ({r}:H), fat A → A ∈ ⋃ i, U i)
    (hi : ({r}:H) ∈ closure (U i)) (hj : ({r}:H) ∈ closure (U j)) : i = j := by
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp hc
  obtain ⟨A,ha,hA,hA'⟩ := arm_sample (ho i) hi (half_pos hδ)
  obtain ⟨B,hb,hB,hB'⟩ := arm_sample (ho j) hj (half_pos hδ)
  apply connected_color ho hd (isPreconnected_range (chord_cont A B))
  · rintro _ ⟨u,rfl⟩
    exact he (mem_ball.mpr ((chord_bound (half_pos hδ) hA hB u).trans_lt
      (half_lt_self hδ))) (chord_fat hA' hB' u)
  · exact ⟨A,⟨0,chord_zero _ _⟩,ha⟩
  · exact ⟨B,⟨1,chord_one _ _⟩,hb⟩

end

/-! ## The branch bound -/

noncomputable section
variable {f : C(I,I)} {t r : I} {m n : ℕ} {U : Fin m → Set (Glued f)} {i j : Fin m}

def sheet (t : I) (f : C(I,I)) : Option {x | f x = t} → Split
  | none => .inr ({t}:H)
  | some x => .inl ({x.val}:H)

theorem sheet_inj (f : C(I,I)) (t : I) : Function.Injective (sheet t f) := by
  rintro (_ | a) (_ | b) h
  · rfl
  · contradiction
  · contradiction
  · exact congrArg some (Subtype.ext (NonemptyCompacts.singleton_inj.mp (Sum.inl.inj h)))

theorem sheet_range (x : Split) :
    x ∈ range (sheet t f) ↔ proj f x = point f t := by
  rw [proj_point]
  constructor
  · rintro ⟨_ | a,rfl⟩
    · exact right_marked _ _
    · exact ⟨a.val,rfl,a.property⟩
  · cases x with
    | inl A =>
      rintro ⟨u,rfl,hu⟩
      exact ⟨some ⟨u,hu⟩,rfl⟩
    | inr A =>
      intro h
      change A = ({t}:H) at h
      rw [h]
      exact ⟨none,rfl⟩

theorem enumerate (ht : {x | f x = t}.Finite) :
    ∃ e : Fin ({x | f x = t}.ncard + 1) → Split,
      Function.Injective e ∧ ∀ x, x ∈ range e ↔ proj f x = point f t := by
  let S := {x | f x = t}
  let _ : Fintype S := ht.fintype
  have hh : Fintype.card (Option S) = S.ncard + 1 := by
    rw [Fintype.card_option,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  let E := (Fintype.equivFinOfCardEq hh).symm
  refine ⟨sheet t f ∘ E, (sheet_inj _ _).comp E.injective,fun x => ?_⟩
  rw [E.surjective.range_comp]
  exact sheet_range _

theorem lift_unique {ι : H → Split} (hi : Continuous ι) (hoi : IsOpenMap ι)
    (ha : ∀ A, fat A → proj f (ι A) ∉ joinSet f)
    (ho : ∀ i, IsOpen (U i)) (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hc : (joinSet f ∪ ⋃ i, U i) ∈ 𝓝 (proj f (ι ({r} : H))))
    (hu : ι ({r} : H) ∈ closure (proj f ⁻¹' U i))
    (hv : ι ({r} : H) ∈ closure (proj f ⁻¹' U j)) : i = j := by
  let V := fun i => (proj f ∘ ι) ⁻¹' U i
  have hp := (proj_cont f).comp hi
  refine arm_unique (U := V) (fun i => (ho i).preimage hp) (fun _ _ hij =>
    (hd hij).preimage _) ?_ (hoi.preimage_closure_subset_closure_preimage hu)
      (hoi.preimage_closure_subset_closure_preimage hv)
  have h : ∀ᶠ A in 𝓝 ({r}:H), proj f (ι A) ∈ joinSet f ∪ ⋃ i, U i := hp.continuousAt hc
  filter_upwards [h] with A hA hfat
  obtain ⟨l,hl⟩ := mem_iUnion.mp (hA.resolve_left (ha A hfat))
  exact mem_iUnion.mpr ⟨l,hl⟩

theorem arm_bound {e : Fin n → Split}
    (he : ∀ x, x ∈ range e ↔ proj f x = point f t)
    (h : arms (point f t) m) : m ≤ n := by
  obtain ⟨U,hu,hd,hc⟩ := h
  rw [core_eq] at hc
  have hs (i : Fin m) : ∃ l, e l ∈ closure (proj f ⁻¹' U i) := by
    have hh := (proj_closed f).closure_image_eq_of_continuous (proj_cont f) (proj f ⁻¹' U i)
    rw [(proj_onto f).image_preimage] at hh
    obtain ⟨x,hx,hp⟩ := hh ▸ (hu i).2.2
    obtain ⟨l,rfl⟩ := (he x).mpr hp
    exact ⟨l,hx⟩
  choose p hp using hs
  have hinj : Function.Injective p := by
    intro i j hij
    have hv := hp j
    rw [← hij] at hv
    have hx := (he _).mp (mem_range_self (p i))
    have ha := hp i
    have hc' : (joinSet f ∪ ⋃ i, U i) ∈ 𝓝 (proj f (e (p i))) := by rwa [hx]
    have hm := proj_point.mp hx
    generalize e (p i) = x at hv ha hc' hm
    cases x with
    | inl A =>
      obtain ⟨u,rfl,_⟩ := hm
      exact lift_unique continuous_inl isOpenMap_inl (fun _ h' => (fat_away h' f).1)
        (fun l => (hu l).1) hd hc' ha hv
    | inr A =>
      change A = ({t}:H) at hm
      subst A
      exact lift_unique continuous_inr isOpenMap_inr (fun _ h' => (fat_away h' f).2)
        (fun l => (hu l).1) hd hc' ha hv
  simpa using Fintype.card_le_of_injective p hinj

end

/-! ## Sharpness and conclusion -/

noncomputable section
variable {f : C(I,I)} {t : I} {n : ℕ}

theorem dense_split (f : C(I,I)) {x : Split} {V : Set Split} (ho : IsOpen V) (hv : x ∈ V) :
    ∃ y ∈ V, proj f y ∉ joinSet f := by
  cases x with
  | inl A =>
    obtain ⟨B,hB,ha⟩ := fat_dense A (ho.preimage continuous_inl) hv
    exact ⟨_,hB,(fat_away ha f).1⟩
  | inr A =>
    obtain ⟨B,hB,ha⟩ := fat_dense A (ho.preimage continuous_inr) hv
    exact ⟨_,hB,(fat_away ha f).2⟩

theorem approach (f : C(I,I)) {x : Split} {V : Set Split} (ho : IsOpen V) (hv : x ∈ V) :
    proj f x ∈ closure (proj f '' (V \ (proj f ⁻¹' joinSet f))) := by
  apply image_closure_subset_closure_image (proj_cont f)
  refine ⟨x,mem_closure_iff_nhds.mpr ?_,rfl⟩
  intro S hs
  obtain ⟨T,hT,ht,hx⟩ := mem_nhds_iff.mp hs
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := dense_split f (ht.inter ho) ⟨hx,hv⟩
  exact ⟨y,hT hy,hy',he⟩

theorem arm_witness {e : Fin n → Split} (hi : Function.Injective e)
    (he : ∀ x, x ∈ range e ↔ proj f x = point f t) :
    arms (point f t) n := by
  obtain ⟨V,hv,hd⟩ := (finite_range e).t2_separation
  let W (i : Fin n) := V (e i) \ (proj f ⁻¹' joinSet f)
  let U (i : Fin n) := proj f '' W i
  have ho (i) : IsOpen (W i) := (hv (e i)).2.sdiff (pre_closed f)
  unfold arms
  rw [core_eq]
  refine ⟨U,fun i => ⟨proj_open_away (ho i) (fun _ h => h.2),?_,?_⟩,?_,?_⟩
  · rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  · rw [← (he _).mp (mem_range_self i)]
    exact approach f (hv _).2 (hv _).1
  · intro i j hij
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    have heq := away_unique hy.2 hyx
    have hd' : Disjoint (V (e i)) (V (e j)) := hd (mem_range_self i) (mem_range_self j) (hi.ne hij)
    exact disjoint_left.mp hd' hx.1 (heq ▸ hy.1)
  · let O := ⋃ i, V (e i)
    have hc := proj_closed f Oᶜ (isOpen_iUnion (fun i => (hv (e i)).2)).isClosed_compl
    have hn : point f t ∉ proj f '' Oᶜ := by
      rintro ⟨x,hx,h⟩
      obtain ⟨j,rfl⟩ := (he x).mpr h
      exact hx (mem_iUnion.mpr ⟨j,(hv _).1⟩)
    apply mem_of_superset (hc.isOpen_compl.mem_nhds hn)
    intro z hz
    obtain ⟨x,rfl⟩ := proj_onto f z
    by_cases h : proj f x ∈ joinSet f
    · exact .inl h
    · have hx : x ∈ O := by_contra fun he' => hz ⟨x,he',rfl⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact .inr (mem_iUnion.mpr ⟨j,x,⟨hj,h⟩,rfl⟩)

theorem arm_number (ht : {x | f x = t}.Finite) :
    IsGreatest {m : ℕ | arms (point f t) m} ({x | f x = t}.ncard + 1) := by
  obtain ⟨e,he,hh⟩ := enumerate ht
  exact ⟨arm_witness he hh, fun _ h => arm_bound hh h⟩

end
end Seam

open Seam

theorem OMA.solution : type_of% @OMA.S_mo_157802.main := by
  exact ⟨no_thin, fun f => ⟨⟨height f,height_thin f⟩,no_homeo (height_thin f),
    core_eq f,fun _ _ ht => arm_number ht⟩⟩
