import OMAStatements.S_mo_47862

/-!
# Endpoint joining and rigidity for countably many iterates

Source: https://mathoverflow.net/questions/47862
Credit: @asieke. See Alex B. on joining whole graphs and AppliedSide
on a proposed switch at the first inner fold. We use a different
argument for arbitrary switches. In angular variables every iterate
scales distances to a fixed point by a power of b in a neighborhood
of that point. Baire category then controls a continuous function of
the tangent along a regular arc.
-/

open Set Filter Topology
open scoped Real
open OMA.S_mo_47862
noncomputable section
namespace TraceIterates

variable {f X Y : ℝ → ℝ} {p a b x t e : ℝ} {S : Set ℝ} {n : ℕ}

lemma path (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hm : MapsTo f (Icc a b) (Icc a b)) : IsPathConnected (graphs f a b) := by
  have hr : (0:ℝ) ∈ Icc (f b - b) (f a - a) :=
    ⟨sub_nonpos.mpr (hm (right_mem_Icc.mpr hab)).2, sub_nonneg.mpr (hm (left_mem_Icc.mpr hab)).1⟩
  obtain ⟨p, hp, h⟩ := intermediate_value_Icc' hab (hc.sub continuousOn_id) hr
  have hf : f p = p := sub_eq_zero.mp h
  refine ⟨(p,p), ⟨hp, 0, hf.symm⟩, ?_⟩
  rintro ⟨x,y⟩ ⟨hx,n,hy⟩
  let g := fun u => (u, f^[n+1] u)
  have hg : ContinuousOn g (Icc a b) := continuousOn_id.prodMk (hc.iterate hm _)
  have hs : IsPathConnected (g '' Icc a b) :=
    ((convex_Icc a b).isPathConnected ⟨p, hp⟩).image' hg
  have hi : g '' Icc a b ⊆ graphs f a b := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨hu,n,rfl⟩
  exact (hs.joinedIn (p,p) ⟨p,hp,Prod.ext rfl (Function.iterate_fixed hf (n+1))⟩
    (x,y) ⟨x,hx,Prod.ext rfl hy.symm⟩).mono hi

lemma ends_mem (he : e ∈ ends) : e ∈ Icc 0 π := by
  simp only [ends, mem_insert_iff, mem_singleton_iff] at he
  rcases he with rfl | rfl <;> simp [Real.pi_pos.le]

lemma arc_succ (f : ℝ → ℝ) (n : ℕ) : arc f (n+1) = f ∘ arc f n := by
  funext t
  exact Function.iterate_succ_apply' f (n+1) (Real.cos t)

lemma arc_inner (hm : MapsTo f (Icc (-1) 1) (Ioo (-1) 1)) (n : ℕ) :
    MapsTo (arc f n) (Icc 0 π) (Ioo (-1) 1) := by
  intro t _
  rw [arc, Function.iterate_succ_apply']
  exact hm ((hm.mono_right Ioo_subset_Icc_self).iterate n
    (show Real.cos t ∈ Icc (-1:ℝ) 1 from ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩))

lemma arc_smooth (hm : MapsTo f (Icc (-1) 1) (Ioo (-1) 1))
    (hf : ContDiffOn ℝ 1 f (Ioo (-1) 1))
    (hg : ContDiffOn ℝ 1 (arc f 0) (Icc 0 π)) (n : ℕ) :
    ContDiffOn ℝ 1 (arc f n) (Icc 0 π) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [arc_succ]
    exact hf.comp ih (arc_inner hm n)

lemma arc_fixed (hp : f p = p) (he : arc f 0 e = p) (n : ℕ) :
    arc f n e = p := by
  induction n with
  | zero => exact he
  | succ n ih => rw [arc_succ, Function.comp_apply, ih, hp]

lemma slope_step (hm : MapsTo f (Icc (-1) 1) (Ioo (-1) 1))
    (hf : ContDiffOn ℝ 1 f (Ioo (-1) 1)) (hp : f p = p)
    (hg : ContDiffOn ℝ 1 (arc f 0) (Icc 0 π)) (he : e ∈ ends) (h : arc f 0 e = p)
    (n : ℕ) : derivWithin (arc f (n+1)) (Icc 0 π) e =
      deriv f p * derivWithin (arc f n) (Icc 0 π) e := by
  have hi := ends_mem he
  have hd := (hf.contDiffAt (isOpen_Ioo.mem_nhds (arc_inner hm n hi))).differentiableAt one_ne_zero
  have hc := (arc_smooth hm hf hg n).differentiableOn one_ne_zero e hi
  rw [arc_succ, ← arc_fixed hp h n]
  exact (hd.hasDerivAt.comp_hasDerivWithinAt e hc.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc Real.pi_pos _ hi)

lemma criterion (hm : MapsTo f (Icc (-1) 1) (Ioo (-1) 1))
    (hf : ContDiffOn ℝ 1 f (Ioo (-1) 1)) (hp : f p = p)
    (hg : ContDiffOn ℝ 1 (arc f 0) (Icc 0 π))
    (h : ∀ e ∈ ends, arc f 0 e = p ∧ derivWithin (arc f 0) (Icc 0 π) e ≠ 0) :
    joins f ↔ deriv f p < 0 := by
  constructor
  · intro hj
    have h₀ : (0:ℝ) ∈ ends := by simp [ends]
    have ht := (hj.2 0 0 h₀).2
    rw [slope_step hm hf hp hg h₀ (h 0 h₀).1] at ht
    by_contra! hb
    nlinarith [mul_nonneg hb (sq_nonneg (derivWithin (arc f 0) (Icc 0 π) 0))]
  intro hs
  refine ⟨arc_smooth hm hf hg, ?_⟩
  intro n e he
  have hfix := (h e he).1
  have hd := slope_step hm hf hp hg he hfix
  have hn : derivWithin (arc f n) (Icc 0 π) e ≠ 0 := by
    induction n with
    | zero => exact (h e he).2
    | succ n ih => rw [hd]; exact mul_ne_zero hs.ne ih
  refine ⟨(arc_fixed hp hfix n).trans (arc_fixed hp hfix (n+1)).symm, ?_⟩
  rw [hd, mul_left_comm, ← sq]
  exact mul_neg_of_neg_of_pos hs (sq_pos_of_ne_zero hn)

lemma example_inner (ha : 0 < a) (ha' : a < 1) :
    MapsTo (exampleMap a) (Icc (-1) 1) (Ioo (-1) 1) := by
  intro x hx
  apply abs_lt.mp
  have hs : Real.sqrt (1-x^2) ≤ 1 := (Real.sqrt_le_iff).mpr
    ⟨zero_le_one, by nlinarith [sq_nonneg x]⟩
  rw [exampleMap, abs_mul, abs_mul, abs_neg, abs_of_pos ha, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact ((mul_le_of_le_one_right (by positivity) hs).trans
    (mul_le_of_le_one_right ha.le (abs_le.mpr hx))).trans_lt ha'

lemma example_smooth (a : ℝ) : ContDiffOn ℝ 1 (exampleMap a) (Ioo (-1) 1) := by
  intro x hx
  have hs : 1-x^2 ≠ 0 := by nlinarith [hx.1,hx.2]
  apply ContDiffAt.contDiffWithinAt
  unfold exampleMap
  exact (contDiffAt_const.mul contDiffAt_id).mul
    ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hs)

lemma example_slope (a : ℝ) : deriv (exampleMap a) 0 = -a := by
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul (-a)).mul
    ((((hasDerivAt_id' (0:ℝ)).pow 2).const_sub 1).sqrt (by norm_num))).deriv
  change deriv (exampleMap a) 0 = _ at h
  simpa using h

lemma example_arc (a : ℝ) :
    EqOn (arc (exampleMap a) 0) (fun t => -a*Real.cos t*Real.sin t) (Icc 0 π) := by
  intro t ht
  change -a*Real.cos t*Real.sqrt (1-Real.cos t^2) = _
  rw [show 1-Real.cos t^2 = Real.sin t^2 by linarith [Real.sin_sq_add_cos_sq t],
    Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc ht)]

lemma examples (ha : 0 < a) (ha' : a < 1) : joins (exampleMap a) := by
  have hc : ContDiffOn ℝ 1 (arc (exampleMap a) 0) (Icc 0 π) :=
    (show ContDiffOn ℝ 1 (fun t => -a*Real.cos t*Real.sin t) (Icc 0 π)
      by fun_prop).congr (example_arc a)
  have he (e : ℝ) (h : e ∈ ends) : arc (exampleMap a) 0 e = 0 ∧
      derivWithin (arc (exampleMap a) 0) (Icc 0 π) e ≠ 0 := by
    have ht := ends_mem h
    have hd := ((Real.hasDerivAt_cos e).const_mul (-a)).mul (Real.hasDerivAt_sin e)
    change HasDerivAt (fun t => -a*Real.cos t*Real.sin t) _ e at hd
    rw [derivWithin_congr (example_arc a) (example_arc a ht),
      hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc Real.pi_pos e ht), example_arc a ht]
    simp only [ends, mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl <;> simp [ha.ne']
  apply (criterion (example_inner ha ha') (example_smooth a)
    (show exampleMap a 0 = 0 by simp [exampleMap]) hc he).mpr
  rw [example_slope]
  exact neg_neg_of_pos ha

def tent (b t : ℝ) := |π - b*t|

lemma tent_cont (b : ℝ) : Continuous (tent b) := by unfold tent; fun_prop

lemma tent_maps (hb : 1 < b) (hb' : b < 2) : MapsTo (tent b) (Icc 0 π) (Icc 0 π) := by
  intro t ht
  refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith [ht.1, ht.2, Real.pi_pos]
  · nlinarith [ht.1]

lemma tent_distance (hb : 1 < b) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, |tent b y - tent b x| = b * |y-x| := by
  have h : Continuous (fun u : ℝ => π - b*u) := by fun_prop
  have he (y : ℝ) : |(π-b*y) - (π-b*x)| = b * |y-x| := by
    rw [show (π-b*y) - (π-b*x) = -(b*(y-x)) by ring, abs_neg, abs_mul,
      abs_of_pos (show 0 < b by linarith)]
  unfold tent
  rcases lt_trichotomy (π-b*x) 0 with hx | hx | hx
  · filter_upwards [h.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    rw [abs_of_neg hx, abs_of_neg (show π-b*y < 0 from hy), neg_sub_neg, abs_sub_comm]
    exact he y
  · exact Eventually.of_forall fun y => by simpa [hx] using he y
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  rw [abs_of_pos hx, abs_of_pos (show 0 < π-b*y from hy)]
  exact he y

lemma iterate_distance (hb : 1 < b) (x : ℝ) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, |(tent b)^[n] y - (tent b)^[n] x| = b^n * |y-x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc := (tent_cont b).iterate n
    filter_upwards [ih, hc.continuousAt.eventually (tent_distance hb ((tent b)^[n] x))]
      with y hy he
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he, hy, pow_succ]
    ring

lemma slope_rule (hb : 1 < b) (hx : DifferentiableAt ℝ X t) (hy : DifferentiableAt ℝ Y t)
    (h : ∀ᶠ u in 𝓝 t, Y u = (tent b)^[n] (X u)) :
    |deriv Y t| = b^n * |deriv X t| := by
  have hs := (hx.hasDerivAt.tendsto_slope.abs).const_mul (b^n)
  apply tendsto_nhds_unique hy.hasDerivAt.tendsto_slope.abs
  apply hs.congr'
  have he := hx.continuousAt.eventually (iterate_distance hb (X t) n)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, he.filter_mono nhdsWithin_le_nhds]
    with u hu heq
  rw [slope_def_field, slope_def_field, hu, h.self_of_nhds, abs_div, abs_div, heq, mul_div_assoc]

def code (b : ℝ) (n : ℕ) := (1 + b^(n+1))⁻¹
def speeds (b : ℝ) := insert (0:ℝ) (Set.range (code b))
def ratio (X Y : ℝ → ℝ) (t : ℝ) := |deriv X t| / (|deriv X t| + |deriv Y t|)

lemma speeds_closed (hb : 1 < b) : IsClosed (speeds b) := by
  have h : Tendsto (code b) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => b^(n+1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_add_atTop_nat 1)
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ ht)
  exact h.isCompact_insert_range.isClosed

lemma code_inj (hb : 1 < b) : Function.Injective (code b) := by
  intro m n h
  have hn : m + 1 = n + 1 := (pow_right_strictMono₀ hb).injective
    (add_left_cancel (inv_injective h))
  omega

lemma ratio_eq (hb : 1 < b) (hreg : deriv X t ≠ 0 ∨ deriv Y t ≠ 0)
    (he : |deriv Y t| = b^(n+1) * |deriv X t|) : ratio X Y t = code b n := by
  have hX : deriv X t ≠ 0 := by
    intro h
    simp [h] at he
    exact hreg.elim (fun h' => h' h) (fun h' => h' he)
  rw [ratio, he, code, ← one_add_mul]
  have h0 : 0 < b := by linarith
  field_simp

def onBranch (b : ℝ) (X Y : ℝ → ℝ) (S : Set ℝ) (n : ℕ) :=
  {t | t ∈ S → Y t = (tent b)^[n+1] (X t)}

lemma branch_closed (b : ℝ) (ho : IsOpen S) (hx : ContinuousOn X S)
    (hy : ContinuousOn Y S) (n : ℕ) : IsClosed (onBranch b X Y S n) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro t ht
  change ¬(t ∈ S → Y t = (tent b)^[n+1] (X t)) at ht
  push Not at ht
  have hs := ho.mem_nhds ht.1
  have he := ((hy.continuousAt hs).sub
    (((tent_cont b).iterate (n+1)).continuousAt.comp (hx.continuousAt hs))).eventually
    (isOpen_ne.mem_nhds (sub_ne_zero.mpr ht.2))
  filter_upwards [hs, he] with u hu h₀
  exact fun h => h₀ (sub_eq_zero.mpr (h hu))

lemma branch_dense (ho : IsOpen S) (hx : ContinuousOn X S) (hy : ContinuousOn Y S)
    (hg : ∀ t ∈ S, ∃ n : ℕ, Y t = (tent b)^[n+1] (X t)) :
    Dense (⋃ n, interior (onBranch b X Y S n)) := by
  apply dense_iUnion_interior_of_closed (branch_closed b ho hx hy)
  apply eq_univ_of_forall
  intro t
  by_cases ht : t ∈ S
  · obtain ⟨n,hn⟩ := hg t ht
    exact mem_iUnion.mpr ⟨n,fun _ => hn⟩
  exact mem_iUnion.mpr ⟨0,fun h => (ht h).elim⟩

lemma constant_of_countable {g : ℝ → ℝ} {V : Set ℝ} (hs : IsPreconnected S)
    (hc : ContinuousOn g S) (hv : V.Countable) (hg : MapsTo g S V)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : g x = g y := by
  have h {u v : ℝ} (hu : u ∈ S) (hv' : v ∈ S) : ¬g u < g v := by
    intro hlt
    obtain ⟨a, ha, ha'⟩ := (hv.dense_compl ℝ).exists_mem_open
      isOpen_Ioo (nonempty_Ioo.mpr hlt)
    obtain ⟨t, ht, rfl⟩ := hs.intermediate_value hu hv' hc (Ioo_subset_Icc_self ha')
    exact ha (hg ht)
  exact le_antisymm (not_lt.mp (h hy hx)) (not_lt.mp (h hx hy))

/-- The projectivized unsigned horizontal speed is a continuous function
with closed countable range. Each nonzero value singles out one iterate. -/
lemma rigid (hb : 1 < b) (ho : IsOpen S) (hs : IsPreconnected S)
    (hx : ContDiffOn ℝ 1 X S) (hy : ContDiffOn ℝ 1 Y S)
    (hr : ∀ t ∈ S, deriv X t ≠ 0 ∨ deriv Y t ≠ 0)
    (hg : ∀ t ∈ S, ∃ n : ℕ, Y t = (tent b)^[n+1] (X t)) :
    ∃ n : ℕ, ∀ t ∈ S, Y t = (tent b)^[n+1] (X t) := by
  let D := ⋃ n, interior (onBranch b X Y S n)
  have hd : Dense D := branch_dense ho hx.continuousOn hy.continuousOn hg
  have hc : ContinuousOn (ratio X Y) S := by
    have h₁ := (hx.continuousOn_deriv_of_isOpen ho le_rfl).abs
    have h₂ := (hy.continuousOn_deriv_of_isOpen ho le_rfl).abs
    refine h₁.div (h₁.add h₂) (fun t ht => ?_)
    rcases hr t ht with h | h
    · exact (add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg _)).ne'
    exact (add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr h)).ne'
  have hk (t : ℝ) (ht : t ∈ S) (n : ℕ) (hn : t ∈ interior (onBranch b X Y S n)) :
      ratio X Y t = code b n := by
    have hu := ho.mem_nhds ht
    apply ratio_eq hb (hr t ht)
    apply slope_rule hb ((hx.contDiffAt hu).differentiableAt one_ne_zero)
      ((hy.contDiffAt hu).differentiableAt one_ne_zero)
    filter_upwards [mem_interior_iff_mem_nhds.mp hn, hu] with u h₁ h₂
    exact h₁ h₂
  have hm : MapsTo (ratio X Y) S (speeds b) := by
    intro t ht
    by_contra h
    have hu := hc.isOpen_inter_preimage ho (speeds_closed hb).isOpen_compl
    obtain ⟨u, hu', hu₁, hu₂⟩ := hd.exists_mem_open hu ⟨t, ht, h⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hu'
    exact hu₂ (Or.inr ⟨n,(hk u hu₁ n hn).symm⟩)
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  obtain ⟨u,hu,hus⟩ := hd.exists_mem_open ho h
  obtain ⟨n,hn⟩ := mem_iUnion.mp hu
  refine ⟨n, ?_⟩
  have hv : (speeds b).Countable := (countable_range _).insert _
  intro t ht
  by_contra he
  have h₀ : t ∈ (onBranch b X Y S n)ᶜ := fun h => he (h ht)
  obtain ⟨v, hv', hvs, hvn⟩ := hd.exists_mem_open
    (ho.inter (branch_closed b ho hx.continuousOn hy.continuousOn n).isOpen_compl)
    ⟨t,ht,h₀⟩
  obtain ⟨m,hm'⟩ := mem_iUnion.mp hv'
  have heq := constant_of_countable hs hc hv hm hus hvs
  rw [hk u hus n hn, hk v hvs m hm'] at heq
  obtain rfl := code_inj hb heq
  exact hvn (interior_subset hm')

lemma abs_extr (hc : ContinuousAt X t) (he : IsLocalExtr X t) :
    IsLocalExtr (fun u => |X u|) t := by
  rcases lt_trichotomy (X t) 0 with h | h | h
  · have hn : IsLocalExtr (fun u => -X u) t := by
      rcases he with hl | hl
      · exact Or.inr (show ∀ᶠ u in 𝓝 t, -X u ≤ -X t from
          hl.mono fun u hu => neg_le_neg hu)
      exact Or.inl (show ∀ᶠ u in 𝓝 t, -X t ≤ -X u from
        hl.mono fun u hu => neg_le_neg hu)
    exact hn.congr ((hc.eventually (gt_mem_nhds h)).mono fun u hu => (abs_of_neg hu).symm)
  · left
    exact Eventually.of_forall fun u => by change |X t| ≤ |X u|; simp [h]
  exact he.congr ((hc.eventually (lt_mem_nhds h)).mono fun u hu => (abs_of_pos hu).symm)

lemma fold_extr (hb : 1 < b) (hX : ContinuousAt X t) (ht : X t = π/b) (n : ℕ) :
    IsLocalExtr (fun u => (tent b)^[n+1] (X u)) t := by
  have hb₀ : 0 < b := by linarith
  induction n with
  | zero =>
    left
    exact Eventually.of_forall fun u => by
      change |π-b*X t| ≤ |π-b*X u|
      rw [ht, mul_div_cancel₀ _ hb₀.ne', sub_self, abs_zero]
      exact abs_nonneg _
  | succ n ih =>
    let g := fun u => (tent b)^[n+1] (X u)
    have hc : ContinuousAt g t := ((tent_cont b).iterate _).continuousAt.comp hX
    have hf : IsLocalExtr (fun u => π - b*g u) t := by
      rcases ih with h | h
      · exact Or.inr (show ∀ᶠ u in 𝓝 t, π - b*g u ≤ π - b*g t from
          h.mono fun u hu => sub_le_sub_left (mul_le_mul_of_nonneg_left hu hb₀.le) _)
      exact Or.inl (show ∀ᶠ u in 𝓝 t, π - b*g t ≤ π - b*g u from
        h.mono fun u hu => sub_le_sub_left (mul_le_mul_of_nonneg_left hu hb₀.le) _)
    simp only [Function.iterate_succ_apply' (tent b) (n+1)]
    exact abs_extr (continuousAt_const.sub (continuousAt_const.mul hc)) hf

lemma no_fold (hb : 1 < b) (hx : DifferentiableAt ℝ X t) (hy : DifferentiableAt ℝ Y t)
    (hr : deriv X t ≠ 0 ∨ deriv Y t ≠ 0)
    (h : ∀ᶠ u in 𝓝 t, Y u = (tent b)^[n+1] (X u)) : X t ≠ π/b := by
  intro he
  have hv := ((fold_extr hb hx.continuousAt he n).congr (EventuallyEq.symm h)).deriv_eq_zero
  have hu := slope_rule hb hx hy h
  have hn : 0 < b := by linarith
  rw [hv, abs_zero] at hu
  have hz := (mul_eq_zero.mp hu.symm).resolve_left (pow_ne_zero _ hn.ne')
  exact hr.elim (fun h' => h' (abs_eq_zero.mp hz)) (fun h' => h' hv)

def angle (x : ℝ) := Real.arccos ((x-1)/2)
def coord (t : ℝ) := 1 + 2*Real.cos t

lemma angle_coord (ht : t ∈ Icc 0 π) : angle (coord t) = t := by
  unfold angle coord
  rw [show (1 + 2*Real.cos t - 1)/2 = Real.cos t by ring, Real.arccos_cos ht.1 ht.2]

lemma coord_angle (hx : x ∈ Icc (-1:ℝ) 3) : coord (angle x) = x := by
  unfold coord angle
  rw [Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])]
  ring

lemma coord_inner (ht : t ∈ Ioo 0 π) : coord t ∈ Ioo (-1:ℝ) 3 := by
  have h₁ := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
    (Ioo_subset_Icc_self ht) ht.1
  have h₂ := Real.strictAntiOn_cos (Ioo_subset_Icc_self ht)
    (right_mem_Icc.mpr Real.pi_pos.le) ht.2
  rw [Real.cos_zero] at h₁
  rw [Real.cos_pi] at h₂
  unfold coord
  constructor <;> linarith

lemma coord_tent (b t : ℝ) : coord (tent b t) = -2 * Real.cos (b*t) + 1 := by
  simp only [coord, tent, Real.cos_abs, Real.cos_pi_sub]
  ring

lemma cosine_coord (hb : 1 < b) (hb' : b < 2) (ht : t ∈ Icc 0 π) (n : ℕ) :
    (cosineMap b)^[n] (coord t) = coord ((tent b)^[n] t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    change -2*Real.cos (b*angle (coord ((tent b)^[n] t))) + 1 = _
    rw [angle_coord ((tent_maps hb hb').iterate n ht), coord_tent]

lemma angle_mem (x : ℝ) : angle x ∈ Icc 0 π :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

lemma angle_smooth (hx : x ∈ Ioo (-1:ℝ) 3) : ContDiffAt ℝ 1 angle x := by
  have hl : (x-1)/2 ≠ -1 := by linarith [hx.1]
  have hu : (x-1)/2 ≠ 1 := by linarith [hx.2]
  exact (Real.contDiffAt_arccos hl hu).comp x
    ((contDiffAt_id.sub contDiffAt_const).div_const (2:ℝ))

lemma lift_smooth (ho : IsOpen S) (hx : ContDiffOn ℝ 1 X S)
    (hr : ∀ t ∈ S, X t ∈ Ioo (-1:ℝ) 3) :
    ContDiffOn ℝ 1 (angle ∘ X) S := by
  intro t ht
  exact ((angle_smooth (hr t ht)).comp t (hx.contDiffAt (ho.mem_nhds ht))).contDiffWithinAt

lemma lift_regular (ho : IsOpen S) (hx : ContDiffOn ℝ 1 X S)
    (hr : ∀ t ∈ S, X t ∈ Ioo (-1:ℝ) 3)
    (ht : t ∈ S) (hd : deriv X t ≠ 0) : deriv (angle ∘ X) t ≠ 0 := by
  intro he
  have hc : DifferentiableAt ℝ coord ((angle ∘ X) t) := by unfold coord; fun_prop
  have h := ((lift_smooth ho hx hr).contDiffAt (ho.mem_nhds ht)).differentiableAt one_ne_zero
  have hi : X =ᶠ[𝓝 t] coord ∘ (angle ∘ X) := by
    filter_upwards [ho.mem_nhds ht] with u hu
    exact (coord_angle (Ioo_subset_Icc_self (hr u hu))).symm
  apply hd
  rw [hi.deriv_eq, (hc.hasDerivAt.comp t h.hasDerivAt).deriv, he, mul_zero]

lemma fold_angle (hb : 1 < b) : π/b ∈ Ioo (0:ℝ) π := by
  have h : 0 < b := by linarith
  exact ⟨by positivity, div_lt_self Real.pi_pos hb⟩

lemma inner_point (hb : 1 < b) (hb' : b < 2) :
    corner b ∈ Ioo (-1:ℝ) 3 ∧ (cosineMap b)^[3] (corner b) ∈ Ioo (-1:ℝ) 3 := by
  have h : 0 < b := by linarith
  have hf := fold_angle hb
  refine ⟨coord_inner hf, ?_⟩
  change (cosineMap b)^[3] (coord (π/b)) ∈ _
  rw [cosine_coord hb hb' (Ioo_subset_Icc_self hf)]
  apply coord_inner
  change |π-b*(|π-b*(|π-b*(π/b)|)|)| ∈ Ioo (0:ℝ) π
  rw [mul_div_cancel₀ _ h.ne', sub_self, abs_zero, mul_zero, sub_zero, abs_of_pos Real.pi_pos,
    abs_of_neg (by nlinarith [Real.pi_pos] : π-b*π < 0)]
  constructor <;> nlinarith [Real.pi_pos]

lemma all_switches (hb : 1 < b) (hb' : b < 2) : obstruction b := by
  obtain ⟨hq,hq'⟩ := inner_point hb hb'
  refine ⟨hq,hq',?_⟩
  intro S ho hs X Y hx hy hxy hr hg
  have hxs := lift_smooth ho hx (fun t ht => (hxy t ht).1)
  have hys := lift_smooth ho hy (fun t ht => (hxy t ht).2)
  have hreg (t : ℝ) (ht : t ∈ S) :
      deriv (angle ∘ X) t ≠ 0 ∨ deriv (angle ∘ Y) t ≠ 0 :=
    (hr t ht).imp (lift_regular ho hx (fun u hu => (hxy u hu).1) ht)
      (lift_regular ho hy (fun u hu => (hxy u hu).2) ht)
  have hang (t : ℝ) (ht : t ∈ S) (n : ℕ) :
      (cosineMap b)^[n] (X t) = coord ((tent b)^[n] (angle (X t))) := by
    rw [← cosine_coord hb hb' (angle_mem _) n,
      coord_angle (Ioo_subset_Icc_self (hxy t ht).1)]
  have he (t : ℝ) (ht : t ∈ S) :
      ∃ n : ℕ, (angle ∘ Y) t = (tent b)^[n+1] ((angle ∘ X) t) := by
    obtain ⟨n, hn⟩ := (hg t ht).2
    change Y t = (cosineMap b)^[n+1] (X t) at hn
    refine ⟨n, ?_⟩
    simp only [Function.comp_apply, hn, hang t ht]
    exact angle_coord ((tent_maps hb hb').iterate (n+1) (angle_mem _))
  obtain ⟨n,hn⟩ := rigid hb ho hs hxs hys hreg he
  refine ⟨n, ?_⟩
  intro t ht
  constructor
  · have hid := congrArg coord (hn t ht)
    simp only [Function.comp_apply, coord_angle (Ioo_subset_Icc_self (hxy t ht).2)] at hid
    exact hid.trans (hang t ht _).symm
  intro eq
  have hu := ho.mem_nhds ht
  have h₀ : ∀ᶠ u in 𝓝 t, (angle ∘ Y) u = (tent b)^[n+1] ((angle ∘ X) u) :=
    Eventually.mono hu hn
  apply no_fold hb ((hxs.contDiffAt hu).differentiableAt one_ne_zero)
    ((hys.contDiffAt hu).differentiableAt one_ne_zero) (hreg t ht) h₀
  rw [Function.comp_apply, eq]
  exact angle_coord (Ioo_subset_Icc_self (fold_angle hb))


end TraceIterates
end

open TraceIterates

theorem OMA.solution : type_of% @OMA.S_mo_47862.main := by
  exact ⟨fun _ _ hab _ hc hm => path hab hc hm,
    fun _ _ hm hf hp hg h => criterion hm hf hp hg h,
    fun _ ha ha' => examples ha ha', fun _ hb hb' => all_switches hb hb',
    all_switches (by norm_num [Real.lt_sqrt]) (by norm_num [Real.sqrt_lt])⟩
