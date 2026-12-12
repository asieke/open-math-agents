import FormalConjectures.Wikipedia.MoserWorm

/-!
# A rational series for the convex Moser worm constant

For every n this gives an approximation by finite rational arithmetic with
**relative error at most 2⁻ⁿ**, also an absolute error bound. The computation
is prohibitively large. It gives neither a new record numerical bound nor a
description of the optimizing shape.

Write δ = 1/m. Form all length-m words of velocities in the closed unit
disk on the δ-lattice, and cumulate with step δ from the origin. Test each
word using headings in the same disk with norm ≥ 1−4δ and translations
on the δ-grid of [−128,128]². The tests use squared distances only.

A code designates at most two sites in each vertical grid column. Include
the four corners of the centered 1/4-square as well. Fill all vertical
intervals between sites in a column with lattice points. Accept a code
if for every word, some heading and translation bring every sampled vertex
within 8δ of the filled set. Only direct motions are used. Every accepted
code gives a convex cover by taking the convex hull of its sites and
dilating by 1+136δ. Conversely every convex cover of area at most one can
be placed to contain the 1/4-square, by a single test worm. The resulting
inball bounds the radius by 128 and lets us absorb rounding errors by
dilation. Rounding the cover down, then retaining just the column extrema,
gives an accepted code.

To compute the cost of a code with s sites use all nonnegative weights
with common denominator 256ms+1 and sum ≤ 1. Missing weight goes to the
origin. Count grid points in [−256,256]² within 3δ of these combinations,
multiplying the count by δ². These pixels cover the entire hull by rounding
its barycentric coordinates. In the converse construction they lie within
the original cover dilated by 1+56δ.

Let S(m) be the minimum of 1 and all accepted costs. The preceding steps
give S(m)/(1+56δ)² ≤ M ≤ S(m)(1+136δ)² for m ≥ 8. The exact value below
is one minus the sum of all improvements of the running upper bound at
m = 512·2ⁿ. Each term uses finite rational arithmetic only. The size bounds
code_size, word_size, ticket_size imply exp(O(m log m)) combinations are
sufficient at scale m. For comparison, arXiv:2609.31352 §5 discusses
one-sided computable approximation for a nonconvex version.
-/

noncomputable section
namespace ArcGrid
open MeasureTheory

abbrev T := Set.Icc (0 : ℝ) 1
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev iso := Complex.orthonormalBasisOneI.repr

def Universal (K : Set ℂ) : Prop := ∀ f : T → ℂ, LipschitzWith 1 f →
  ∃ (a : Circle) (b : ℂ), ∀ t, (a : ℂ) * f t + b ∈ K

lemma transport_in {X : Set Plane} (h : X ∈ MoserWorm.WormCovers) :
    Universal (iso ⁻¹' X) := by
  intro f hf
  obtain ⟨e,v,hd,hw⟩ := h.2 (Set.range (iso ∘ f)) ⟨iso ∘ f,
    by simpa using iso.lipschitz.comp hf,rfl⟩
  let g := iso.trans (e.symm.trans iso.symm)
  have hg : LinearEquiv.det g.toLinearEquiv = 1 := by
    rw [show g.toLinearEquiv = iso.toLinearEquiv.trans
      (e.toLinearEquiv.symm.trans iso.toLinearEquiv.symm) from rfl]
    refine (LinearEquiv.det_conj e.toLinearEquiv.symm iso.toLinearEquiv.symm).trans ?_
    rw [LinearEquiv.det_symm,map_inv,hd,inv_one]
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex g
  · refine ⟨a,-iso.symm (e.symm v),fun t => ?_⟩
    obtain ⟨x,hx,hxt⟩ := hw (Set.mem_range_self t)
    change e x + v = iso (f t) at hxt
    change iso (rotation a (f t) + _) ∈ X
    rw [← ha,LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,← hxt]
    rw [← sub_eq_add_neg,← map_sub,LinearIsometryEquiv.apply_symm_apply,map_add,
      LinearIsometryEquiv.symm_apply_apply,add_sub_cancel_right]
    exact hx
  · rw [ha] at hg
    change LinearEquiv.det (Complex.conjLIE.toLinearEquiv.trans (rotation a).toLinearEquiv) = 1 at hg
    rw [LinearEquiv.det_trans,linearEquiv_det_rotation,Complex.linearEquiv_det_conjLIE,one_mul] at hg
    have := congrArg Units.val hg
    norm_num at this

lemma transport_out {K : Set ℂ} (hu : Universal K) (hm : MeasurableSet K) :
    iso.symm ⁻¹' K ∈ MoserWorm.WormCovers := by
  refine ⟨hm.preimage iso.symm.continuous.measurable, ?_⟩
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨a,b,hab⟩ := hu (iso.symm ∘ f) (by simpa using iso.symm.lipschitz.comp hf)
  let g := iso.symm.trans ((rotation a).symm.trans iso)
  refine ⟨g,-iso ((rotation a).symm b),?_,?_⟩
  · change LinearEquiv.det (iso.toLinearEquiv.symm.trans
      ((rotation a).toLinearEquiv.symm.trans iso.toLinearEquiv)) = 1
    refine (LinearEquiv.det_conj (rotation a).toLinearEquiv.symm iso.toLinearEquiv).trans ?_
    rw [LinearEquiv.det_symm,map_inv,linearEquiv_det_rotation,inv_one]
  · rintro _ ⟨t,rfl⟩
    refine ⟨iso ((rotation a) (iso.symm (f t)) + b),?_,?_⟩
    · simpa only [Set.mem_preimage,LinearIsometryEquiv.symm_apply_apply] using
        (show (rotation a) (iso.symm (f t)) + b ∈ K from hab t)
    · simp only [g,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,
        LinearIsometryEquiv.apply_symm_apply,map_add,add_neg_cancel_right]

lemma Universal.move {K : Set ℂ} (hu : Universal K) (a : Circle) (b : ℂ) :
    Universal ((fun z => (a : ℂ)*z+b) ⁻¹' K) := by
  intro f hf
  obtain ⟨u,v,huv⟩ := hu f hf
  refine ⟨a⁻¹ * u, (a⁻¹ : Circle).val * (v-b),fun t => ?_⟩
  change (a : ℂ) * (_ + _) + b ∈ K
  rw [mul_add,← mul_assoc,← mul_assoc,← Circle.coe_mul,← Circle.coe_mul,
    mul_inv_cancel_left,mul_inv_cancel,Circle.coe_one,one_mul,add_assoc,sub_add_cancel]
  exact huv t

lemma volume_move {K : Set ℂ} (h : MeasurableSet K) (a : Circle) (b : ℂ) :
    volume ((fun z => (a : ℂ)*z+b) ⁻¹' K) = volume K := by
  have hm : MeasurableSet ((fun z => z+b) ⁻¹' K) := h.preimage (by fun_prop)
  exact ((rotation a).measurePreserving.measure_preimage hm.nullMeasurableSet).trans
    (measure_preimage_add_right volume b K)

lemma convex_move {K : Set ℂ} (h : Convex ℝ K) (a : Circle) (b : ℂ) :
    Convex ℝ ((fun z => (a : ℂ)*z+b) ⁻¹' K) := by
  intro x hx y hy u v hu hv huv
  have hh := h (show (a : ℂ)*x+b ∈ K from hx) (show (a : ℂ)*y+b ∈ K from hy) hu hv huv
  change (a : ℂ)*(u • x+v • y)+b ∈ K
  convert hh using 1
  rw [smul_add,smul_add,mul_add,mul_smul_comm,mul_smul_comm]
  rw [add_add_add_comm, ← add_smul,huv,one_smul]

end ArcGrid
end

/- A polygonal path with velocities of norm at most one is a legitimate test worm. -/

noncomputable section
namespace ArcGrid
open Finset
variable {m : ℕ}

def time (hm : 0 < m) (j : ℕ) (hj : j ≤ m) : T :=
  ⟨(j:ℝ)/m,by
    constructor
    · positivity
    · exact (div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr (by simpa)⟩

def rtime (m : ℕ) (j : ℕ) : ℝ := (j:ℝ)/m

def ramp (m : ℕ) (j : ℕ) (t : T) : ℝ :=
  min (t.val) (rtime m (j+1)) - min (t.val) (rtime m j)

lemma ramp_mono (hm : 0 < m) (j : ℕ) : Monotone (ramp m j) := by
  intro s t h
  change s.val ≤ t.val at h
  have hr : rtime m j ≤ rtime m (j+1) := by unfold rtime; gcongr; omega
  unfold ramp
  rcases le_total t.val (rtime m j) with h₁|h₁
  · rw [min_eq_left (h.trans (h₁.trans hr)),min_eq_left (h.trans h₁),
      min_eq_left (h₁.trans hr),min_eq_left h₁,sub_self,sub_self]
  rcases le_total (rtime m j) s.val with h₂|h₂
  · rw [min_eq_right h₂,min_eq_right h₁]
    gcongr
  · rw [min_eq_left (h₂.trans hr),min_eq_left h₂,min_eq_right h₁,sub_self]
    exact sub_nonneg.mpr (le_min h₁ hr)

lemma ramp_sum (hm : 0 < m) (t : T) : ∑ j ∈ range m, ramp m j t = t.val := by
  unfold ramp
  rw [sum_range_sub (fun j => min t.val (rtime m j)) m]
  simp [rtime, div_self (by positivity : (m : ℝ) ≠ 0),min_eq_left t.2.2,min_eq_right t.2.1]

def walk (m : ℕ) (v : ℕ → ℂ) (t : T) : ℂ := ∑ j ∈ range m, ramp m j t • v j
def node (m : ℕ) (v : ℕ → ℂ) (i : ℕ) : ℂ := (1/(m:ℝ)) • ∑ j ∈ range i, v j

lemma walk_lip (hm : 0 < m) {v : ℕ → ℂ} (hv : ∀ j < m, ‖v j‖ ≤ 1) :
    LipschitzWith 1 (walk m v) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  simp only [NNReal.coe_one,one_mul]
  wlog h : t ≤ s generalizing s t
  · rw [dist_comm,dist_comm s]
    exact this t s (le_of_not_ge h)
  rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show t.val ≤ s.val from h)),
    dist_eq_norm,walk,walk,← sum_sub_distrib,← ramp_sum hm s,← ramp_sum hm t,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (ramp_mono hm j h))]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (ramp_mono hm j h)) (hv j (mem_range.mp hj))

lemma walk_node (hm : 0 < m) (v : ℕ → ℂ) {i : ℕ} (hi : i ≤ m) :
    walk m v (time hm i hi) = node m v i := by
  unfold walk node
  rw [smul_sum]
  refine (sum_subset (s₁:=range i) (s₂:=range m) (f:=fun j => ramp m j (time hm i hi) • v j)
    (range_mono hi) ?_).symm.trans ?_
  · intro j _ hj
    have hj' : i ≤ j := le_of_not_gt (mt mem_range.mpr hj)
    have h1 : (time hm i hi).val ≤ rtime m j := by
      change (i : ℝ)/m ≤ (j:ℝ)/m
      gcongr
    have h2 : rtime m j ≤ rtime m (j+1) := by unfold rtime; gcongr; omega
    simp [ramp,min_eq_left h1,min_eq_left (h1.trans h2)]
  · refine sum_congr rfl fun j hj => ?_
    have h1 : rtime m (j+1) ≤ (time hm i hi).val := by
      change ((j+1:ℕ):ℝ)/m ≤ (i:ℝ)/m
      have : j + 1 ≤ i := mem_range.mp hj
      gcongr
    have h2 : rtime m j ≤ rtime m (j+1) := by unfold rtime; gcongr; omega
    rw [ramp,min_eq_right h1,min_eq_right (h2.trans h1)]
    congr 1
    simp [rtime,add_div]

lemma node_norm (hm : 0 < m) {v : ℕ → ℂ} (hv : ∀ j < m, ‖v j‖ ≤ 1) {i : ℕ} (hi : i ≤ m) :
    ‖node m v i‖ ≤ 1 := by
  rw [node,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hh : ‖∑ j ∈ range i, v j‖ ≤ (m:ℝ) := calc
    _ ≤ ∑ j ∈ range i, (1:ℝ) := (norm_sum_le _ _).trans
      (sum_le_sum fun j hj => hv j ((mem_range.mp hj).trans_le hi))
    _ ≤ m := by simpa
  calc
    _ ≤ 1 / (m:ℝ) * m := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 1 := div_mul_cancel₀ _ (by positivity)

end ArcGrid
end

/- Rational planar arithmetic, pixels and rounding. -/

namespace ArcGrid
open Finset MeasureTheory
abbrev Q := ℚ × ℚ
def sq (q : Q) : ℚ := q.1^2+q.2^2
def cmul (u v : Q) : Q := (u.1*v.1-u.2*v.2,u.1*v.2+u.2*v.1)
def small (q : Q) (r : ℚ) : Prop := sq q ≤ r^2
instance (q : Q) (r : ℚ) : Decidable (small q r) := inferInstanceAs (Decidable (sq q ≤ r^2))
def mesh (m : ℕ) : ℚ := 1/m
def line (m R : ℕ) : Finset ℚ :=
  (Icc (-(R:ℤ)*m) ((R:ℤ)*m)).image fun j : ℤ => (j:ℚ)/m
def grid (m R : ℕ) : Finset Q := line m R ×ˢ line m R

noncomputable section

def ev : Q →+ ℂ where
  toFun q := ⟨q.1,q.2⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' := by intros; apply Complex.ext <;> simp

@[simp] lemma ev_re (q : Q) : (ev q).re = (q.1:ℝ) := rfl
@[simp] lemma ev_im (q : Q) : (ev q).im = (q.2:ℝ) := rfl
@[simp] lemma ev_cmul (u v : Q) : ev (cmul u v) = ev u * ev v := by apply Complex.ext <;> simp [cmul]
@[simp] lemma ev_smul (u : ℚ) (v : Q) : ev (u • v) = (u:ℝ) • ev v := by
  apply Complex.ext <;> simp [smul_eq_mul]
lemma ev_inj : Function.Injective ev := by
  intro u v huv
  exact Prod.ext (by simpa using congrArg Complex.re huv) (by simpa using congrArg Complex.im huv)

lemma ev_sq (q : Q) : (sq q:ℝ) = ‖ev q‖^2 := by
  rw [Complex.sq_norm]
  simp [sq,Complex.normSq_apply,pow_two]

lemma small_iff (q : Q) {r : ℚ} (hr : 0 ≤ r) : small q r ↔ ‖ev q‖ ≤ (r:ℝ) := by
  have hr' : (0:ℝ) ≤ r := by exact_mod_cast hr
  rw [small,← Rat.cast_le (K:=ℝ),ev_sq,Rat.cast_pow]
  exact sq_le_sq₀ (norm_nonneg _) hr'

def δ (m : ℕ) : ℝ := 1/m
@[simp] lemma mesh_real (m : ℕ) : (mesh m:ℝ) = δ m := by simp [mesh,δ]

variable {m R : ℕ}

lemma line_bound (hm : 0 < m) {x : ℚ} (hx : x ∈ line m R) : |(x:ℝ)| ≤ R := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,abs_le]
  have hm' : (0:ℝ) < m := by positivity
  rw [le_div_iff₀ hm',div_le_iff₀ hm']
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

lemma grid_bound (hm : 0 < m) {q : Q} (hq : q ∈ grid m R) : ‖ev q‖ ≤ 2*R := by
  obtain ⟨hx,hy⟩ := mem_product.mp hq
  simpa [two_mul] using (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (line_bound hm hx) (line_bound hm hy))

def pixel (m : ℕ) (q : Q) : Set ℂ := Complex.measurableEquivRealProd ⁻¹'
  (Set.Ico (q.1:ℝ) (q.1 + δ m) ×ˢ Set.Ico (q.2:ℝ) (q.2 + δ m))

lemma pixel_meas (m : ℕ) (q : Q) : MeasurableSet (pixel m q) :=
  (measurableSet_Ico.prod measurableSet_Ico).preimage Complex.measurableEquivRealProd.measurable

lemma pixel_area (m : ℕ) (q : Q) : volume (pixel m q) = ENNReal.ofReal ((δ m)^2) := by
  rw [pixel,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,Measure.volume_eq_prod,
    Measure.prod_prod,Real.volume_Ico,Real.volume_Ico,add_sub_cancel_left,add_sub_cancel_left,
    pow_two,ENNReal.ofReal_mul (by unfold δ; positivity)]

lemma pixel_close {z : ℂ} {q : Q} (h : z ∈ pixel m q) : ‖z - ev q‖ ≤ 2 * δ m := by
  change ((q.1:ℝ) ≤ z.re ∧ z.re < q.1 + δ m) ∧ ((q.2:ℝ) ≤ z.im ∧ z.im < q.2 + δ m) at h
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,ev_re,ev_im]
  rw [abs_of_nonneg (sub_nonneg.mpr h.1.1),abs_of_nonneg (sub_nonneg.mpr h.2.1)]
  linarith [h.1.2,h.2.2]

lemma line_floor (hm : 0 < m) {x : ℝ} (hx : |x| ≤ R) :
    ∃ a ∈ line m R, x ∈ Set.Ico (a:ℝ) (a + δ m) := by
  let k := ⌊x*m⌋
  refine ⟨(k:ℚ)/m,mem_image.mpr ⟨k,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩,?_⟩
  · apply Int.le_floor.mpr
    push_cast
    exact mul_le_mul_of_nonneg_right (abs_le.mp hx).1 (by positivity)
  · have hh : (k:ℝ) ≤ (R:ℝ)*m :=
      (Int.floor_le _).trans (mul_le_mul_of_nonneg_right (abs_le.mp hx).2 (by positivity))
    exact_mod_cast hh
  · simp only [Set.mem_Ico,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,δ]
    rw [← add_div,div_le_iff₀ (by positivity : (0:ℝ) < m),lt_div_iff₀ (by positivity : (0:ℝ) < m)]
    exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

lemma grid_floor (hm : 0 < m) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ∃ q ∈ grid m R, z ∈ pixel m q := by
  obtain ⟨a,ha,ha'⟩ := line_floor hm ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨b,hb,hb'⟩ := line_floor hm ((Complex.abs_im_le_norm z).trans hz)
  exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,ha',hb'⟩

lemma line_unique (hm : 0 < m) {x : ℝ} {a b : ℚ}
    (ha : a ∈ line m R) (hb : b ∈ line m R) (hax : x ∈ Set.Ico (a:ℝ) (a+δ m))
    (hbx : x ∈ Set.Ico (b:ℝ) (b+δ m)) : a = b := by
  have hh (c : ℚ) (hc : c ∈ line m R) (hcx : x ∈ Set.Ico (c:ℝ) (c+δ m)) :
      c = (⌊x*m⌋:ℤ)/ (m:ℚ) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    simp only [Set.mem_Ico,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,δ] at hcx
    rw [← add_div,div_le_iff₀ (by positivity : (0:ℝ) < m),lt_div_iff₀ (by positivity : (0:ℝ) < m)] at hcx
    rw [Int.floor_eq_iff.mpr hcx]
  exact (hh _ ha hax).trans (hh _ hb hbx).symm

lemma pixel_unique (hm : 0 < m) {z : ℂ} {q r : Q} (hq : q ∈ grid m R) (hr : r ∈ grid m R)
    (hz : z ∈ pixel m q) (hz' : z ∈ pixel m r) : q = r :=
  Prod.ext (line_unique hm (mem_product.mp hq).1 (mem_product.mp hr).1 hz.1 hz'.1)
    (line_unique hm (mem_product.mp hq).2 (mem_product.mp hr).2 hz.2 hz'.2)

end
end ArcGrid

/- A test worm fixes a common coordinate frame and guarantees a uniform inradius.
A packing argument then controls the diameter independently of the requested precision. -/

namespace ArcGrid
open MeasureTheory Finset
open scoped Pointwise

def corners : Finset Q := {(-1/8,-1/8),(1/8,-1/8),(1/8,1/8),(-1/8,1/8)}
noncomputable section

def Core (K : Set ℂ) : Prop := ∀ ⦃z : ℂ⦄, ‖z‖ ≤ 1/8 → z ∈ K

lemma core_of_corners {K : Set ℂ} (hk : Convex ℝ K) (hc : ∀ q ∈ corners, ev q ∈ K) : Core K := by
  intro z hz
  obtain ⟨hx,hx'⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans hz)
  obtain ⟨hy,hy'⟩ := abs_le.mp ((Complex.abs_im_le_norm _).trans hz)
  have h00 := hc (-1/8,-1/8) (by simp [corners])
  have h01 := hc (-1/8,1/8) (by simp [corners])
  have h10 := hc (1/8,-1/8) (by simp [corners])
  have h11 := hc (1/8,1/8) (by simp [corners])
  have h1 : 0 ≤ 1/2 - 4*z.re := by linarith
  have h2 : 0 ≤ 1/2 + 4*z.re := by linarith
  have h3 : 0 ≤ 1/2 - 4*z.im := by linarith
  have h4 : 0 ≤ 1/2 + 4*z.im := by linarith
  have h5 : 1/2 - 4*z.re + (1/2 + 4*z.re) = 1 := by ring
  have h6 : 1/2 - 4*z.im + (1/2 + 4*z.im) = 1 := by ring
  convert hk (hk h00 h10 h1 h2 h5) (hk h01 h11 h1 h2 h5) h3 h4 h6 using 1
  apply Complex.ext <;> simp <;> ring

def traceVel (i : ℕ) : ℂ := if i = 0 then 1 else if i = 1 then Complex.I else -1

lemma traceVel_unit (i : ℕ) : ‖traceVel i‖ ≤ 1 := by
  unfold traceVel
  split_ifs <;> simp

lemma trace_corners {q : Q} (hq : q ∈ corners) :
    ∃ t, walk 4 traceVel t + ev (-1/8,-1/8) = ev q := by
  simp only [corners,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · refine ⟨time (m:=4) (by decide) 0 (by decide),?_⟩
    rw [walk_node]; simp [node]
  · refine ⟨time (m:=4) (by decide) 1 (by decide),?_⟩
    rw [walk_node]
    apply Complex.ext <;> norm_num [node,sum_range_succ,traceVel]
  · refine ⟨time (m:=4) (by decide) 2 (by decide),?_⟩
    rw [walk_node]
    apply Complex.ext <;> norm_num [node,sum_range_succ,traceVel]
  · refine ⟨time (m:=4) (by decide) 3 (by decide),?_⟩
    rw [walk_node]
    apply Complex.ext <;> norm_num [node,sum_range_succ,traceVel]

lemma frame {K : Set ℂ} (hu : Universal K) :
    ∃ (a : Circle) (b : ℂ), ∀ q ∈ corners, (a : ℂ)* ev q + b ∈ K := by
  have hl : LipschitzWith 1 (fun t => walk 4 traceVel t + ev (-1/8,-1/8)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_add_right]
    exact (walk_lip (by decide) (fun j _ => traceVel_unit j)).dist_le_mul _ _
  obtain ⟨a,b,h⟩ := hu _ hl
  refine ⟨a,b,fun q hq => ?_⟩
  obtain ⟨t,ht⟩ := trace_corners hq
  rw [← ht]
  exact h t

lemma expanded {K : Set ℂ} (hk : Convex ℝ K) (hc : Core K) {x y : ℂ} (hy : y ∈ K)
    {r : ℝ} (hr : 0 < r) (hd : ‖x-y‖ ≤ r) : x ∈ (1+8*r) • K := by
  let u := (8*r)⁻¹ • (x-y)
  have hu : u ∈ K := by
    apply hc
    rw [show u = _ from rfl, norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    linarith
  have hn : 1+8*r ≠ 0 := by positivity
  refine Set.mem_smul_set.mpr ⟨_, hk hy hu (a:=1/(1+8*r)) (b:=8*r/(1+8*r))
    (by positivity) (by positivity) (by rw [← add_div,div_self hn]),?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hn,mul_div_cancel₀ _ hn,
    one_smul,show u = _ from rfl,smul_inv_smul₀ (by positivity : 8*r ≠ 0)]
  abel

lemma area_limit {K : Set ℂ} (hk : Convex ℝ K) (hc : Core K) (ha : volume K ≤ 1) :
    ∀ z ∈ K, ‖z‖ ≤ 128 := by
  intro z hz
  by_contra! h
  let c (j : ℕ) := ((j:ℝ)/512) • z
  let D (j : ℕ) := Metric.ball (c j) (1/16)
  have hsub : (⋃ j ∈ range 256, D j) ⊆ K := by
    refine Set.iUnion₂_subset fun j hj x hx => ?_
    have hj' : (j:ℝ) ≤ 256 := by exact_mod_cast Nat.le_of_lt (mem_range.mp hj)
    have ha : 0 ≤ (j:ℝ)/512 := by positivity
    have hb : 0 < 1-(j:ℝ)/512 := by linarith
    have hh : ‖x-c j‖ < 1/16 := by simpa [D,dist_eq_norm] using hx
    have hu : (1-(j:ℝ)/512)⁻¹ • (x-c j) ∈ K := by
      apply hc
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb]
      linarith
    convert hk hz hu ha hb.le (by ring) using 1
    rw [smul_inv_smul₀ hb.ne',← show c j = _ from rfl]
    abel
  have hsep {i j : ℕ} (hij : i < j) : 1/8 < dist (c i) (c j) := by
    have hi : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    unfold c
    rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_neg (by linarith)]
    nlinarith
  have hdis : (↑(range 256) : Set ℕ).PairwiseDisjoint D := by
    intro i _ j _ hij
    have hdist : 1/8 < dist (c i) (c j) := by
      rcases lt_or_gt_of_ne hij with h'|h'
      · exact hsep h'
      · rw [dist_comm]; exact hsep h'
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hi := Metric.mem_ball.mp hx
    have hj := Metric.mem_ball.mp hy
    linarith [dist_triangle_left (c i) (c j) x]
  have hh := (measure_mono hsub).trans ha
  rw [measure_biUnion_finset hdis (fun _ _ => measurableSet_ball)] at hh
  simp only [D,Complex.volume_ball,sum_const,card_range,nsmul_eq_mul] at hh
  have hlo : ENNReal.ofReal Real.pi ≤ ENNReal.ofReal 1 := by
    convert! hh using 1
    · rw [ENNReal.coe_nnreal_eq NNReal.pi,← ENNReal.ofReal_natCast 256,
        ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/16)]
      change _ = _ * (_ * ENNReal.ofReal Real.pi)
      rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
      norm_num
    · simp
  have := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1)).mp hlo
  linarith [Real.pi_gt_three]

end
end ArcGrid

/- Velocity words give a finite two-way approximation. Every word describes
a true worm. Every true worm stays within five mesh widths of some word. -/

namespace ArcGrid
open Finset

def speeds (m : ℕ) := (grid m 1).filter fun q => small q 1
abbrev Word (m : ℕ) := Fin m → ↥(speeds m)

variable {m : ℕ}
def step (p : Word m) (j : ℕ) : Q := if hj : j < m then (p ⟨j,hj⟩).val else 0

def pt (p : Word m) (i : Fin (m+1)) : Q := mesh m • ∑ j ∈ range i.val, step p j

noncomputable section
def vel (p : Word m) (j : ℕ) : ℂ := ev (step p j)
@[simp] lemma ev_pt (p : Word m) (i : Fin (m+1)) :
    ev (pt p i) = node m (vel p) i := by simp [pt,node,vel,δ]

lemma step_norm (p : Word m) (j : ℕ) (hj : j < m) : ‖vel p j‖ ≤ 1 := by
  have h := (mem_filter.mp (p ⟨j,hj⟩).prop).2
  rw [small_iff _ (by norm_num)] at h
  simpa [vel,step,hj] using h

lemma pt_norm (hm : 0 < m) (p : Word m) (i : Fin (m+1)) : ‖ev (pt p i)‖ ≤ 1 :=
  (ev_pt p i).symm ▸ node_norm hm (step_norm p) (Nat.le_of_lt_succ i.isLt)

lemma pt_zero (p : Word m) : pt p 0 = 0 := by simp [pt]

lemma δ_pos (hm : 0 < m) : 0 < δ m := by unfold δ; positivity
lemma δ_small (hm : 4 ≤ m) : δ m ≤ 1/4 := by
  have hh : (4:ℝ) ≤ m := by exact_mod_cast hm
  unfold δ
  gcongr

lemma speed_net (hm : 4 ≤ m) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ q : ↥(speeds m), ‖z-ev q.val‖ ≤ 4*δ m := by
  have hm' : 0 < m := by omega
  have hd := δ_pos hm'
  have hsmall := δ_small hm
  let w := (1-2*δ m) • z
  have hw : ‖w‖ ≤ 1-2*δ m := by
    rw [show w = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) hz
  obtain ⟨q,hq,hq'⟩ := grid_floor (R:=1) hm' (z:=w) (by norm_num; linarith)
  have he := pixel_close hq'
  have hq'' : small q 1 := by
    rw [small_iff _ (by norm_num),Rat.cast_one]
    linarith [norm_sub_norm_le w (ev q),abs_le.mp (abs_norm_sub_norm_le w (ev q)) |>.1]
  refine ⟨⟨q,mem_filter.mpr ⟨hq,hq''⟩⟩,?_⟩
  have hzw : ‖z - w‖ ≤ 2*δ m := by
    unfold w
    rw [sub_smul,one_smul,sub_sub_cancel,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hz
  change ‖z - ev q‖ ≤ _
  have hh := dist_triangle z w (ev q)
  simp only [dist_eq_norm] at hh
  linarith

def first : T := ⟨0,by simp⟩

lemma increments (hm : 4 ≤ m) {f : T → ℂ} (hf : LipschitzWith 1 f) :
    ∃ p : Word m, ∀ j, ∀ hj : j < m,
      ‖(f (time (by omega : 0 < m) (j+1) hj)-f (time (by omega : 0 < m) j hj.le)) -
        δ m • vel p j‖ ≤ δ m * (4*δ m) := by
  have hm' : 0 < m := by omega
  have hh (j : Fin m) :
      ∃ q : ↥(speeds m),
        ‖(f (time hm' (j.val+1) j.isLt) - f (time hm' j.val j.isLt.le)) -
           δ m • ev q.val‖ ≤ δ m * (4*δ m) := by
    let d := f (time hm' (j.val+1) j.isLt) - f (time hm' j.val j.isLt.le)
    have hd : ‖d‖ ≤ δ m := by
      have h := hf.dist_le_mul (time hm' (j.val+1) j.isLt) (time hm' j.val j.isLt.le)
      rw [dist_eq_norm,NNReal.coe_one,one_mul,Subtype.dist_eq,Real.dist_eq] at h
      refine h.trans ?_
      simp [time,add_div,δ]
    obtain ⟨q,hq⟩ := speed_net hm (z:=(δ m)⁻¹ • d) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (δ_pos hm')),
        inv_mul_le_iff₀ (δ_pos hm'),mul_one]; exact hd)
    refine ⟨q,?_⟩
    have ht := mul_le_mul_of_nonneg_left hq (δ_pos hm').le
    nth_rw 1 [← Real.norm_of_nonneg (δ_pos hm').le] at ht
    rw [← norm_smul,smul_sub,smul_inv_smul₀ (δ_pos hm').ne'] at ht
    exact ht
  choose p hp using hh
  refine ⟨p,fun j hj => ?_⟩
  simpa only [vel,step,dif_pos hj] using hp ⟨j,hj⟩

lemma word_net (hm : 4 ≤ m) {f : T → ℂ} (hf : LipschitzWith 1 f) :
    ∃ p : Word m, ∀ t, ∃ i, ‖f t - f first - ev (pt p i)‖ ≤ 5*δ m := by
  have hm' : 0 < m := by omega
  have hm'' : 0 < (m:ℝ) := by positivity
  obtain ⟨p,hp⟩ := increments hm hf
  have hnode (j : ℕ) (hj : j ≤ m) :
      ‖f (time hm' j hj) - f first - node m (vel p) j‖ ≤ j*(δ m*(4*δ m)) := by
    induction j with
    | zero =>
      have hh : time hm' 0 hj = first := Subtype.ext (by simp [time,first])
      simp [hh,node]
    | succ j ih =>
      have hi := add_le_add (ih (Nat.le_of_succ_le hj)) (hp j hj)
      refine le_trans ?_ (show _ ≤ ((j.succ:ℕ):ℝ) * _ from hi.trans (by push_cast; linarith))
      refine le_trans ?_ (norm_add_le _ _)
      apply le_of_eq
      congr 1
      rw [node,node,sum_range_succ,smul_add]
      unfold δ
      abel
  refine ⟨p,fun t => ?_⟩
  let j := ⌊t.val*m⌋₊
  have hj' : (j:ℝ) ≤ t.val*m := Nat.floor_le (mul_nonneg t.2.1 hm''.le)
  have hj : j ≤ m := by
    have h : (j:ℝ) ≤ m := hj'.trans (mul_le_of_le_one_left hm''.le t.2.2)
    exact_mod_cast h
  have ht : ‖f t - f (time hm' j hj)‖ ≤ δ m := by
    have h := hf.dist_le_mul t (time hm' j hj)
    rw [dist_eq_norm,NNReal.coe_one,one_mul,Subtype.dist_eq,Real.dist_eq] at h
    refine h.trans ?_
    change |t.val - (j:ℝ)/m| ≤ 1/m
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hm'').mpr hj')),sub_le_iff_le_add,← add_div,
      le_div_iff₀ hm'']
    rw [add_comm]
    exact (Nat.lt_floor_add_one _).le
  have he : (j:ℝ)*(δ m*(4*δ m)) ≤ 4*δ m := calc
    _ ≤ (m:ℝ)*(δ m*(4*δ m)) := by unfold δ; gcongr
    _ = 4*δ m := by rw [← mul_assoc,δ,mul_one_div_cancel hm''.ne',one_mul]
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩,?_⟩
  rw [ev_pt]
  change ‖f t - f first - node m (vel p) j‖ ≤ _
  rw [show f t - f first - node m (vel p) j =
      f t - f (time hm' j hj) + (f (time hm' j hj) - f first - node m (vel p) j) by abel]
  exact (norm_add_le _ _).trans ((add_le_add ht ((hnode j hj).trans he)).trans (by linarith))

end
end ArcGrid

/- Compress the supports by keeping at most two sites in each vertical column. -/

namespace ArcGrid
open MeasureTheory Finset
abbrev Axis (m : ℕ) := ↥(line m 128)
abbrev Code (m : ℕ) := Axis m → Option (Axis m × Axis m)
variable {m : ℕ}

def pair (x : Axis m) : Option (Axis m × Axis m) → Finset Q
  | none => ∅
  | some (a,b) => {(x.val,a.val),(x.val,b.val)}

def sites (c : Code m) : Finset Q := corners ∪ univ.biUnion fun x => pair x (c x)

def filled (c : Code m) : Finset Q := (grid m 128).filter fun q =>
  ∃ a ∈ sites c, ∃ b ∈ sites c, a.1 = q.1 ∧ b.1 = q.1 ∧ a.2 ≤ q.2 ∧ q.2 ≤ b.2

lemma sites_card (c : Code m) : (sites c).card ≤ 4 + (line m 128).card*2 := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · unfold corners
    exact (card_insert_le _ _).trans (by
      have h := card_insert_le (a:=((1/8,-1/8):Q)) (s:={((1/8,1/8):Q),(-1/8,1/8)})
      have h' := card_insert_le (a:=((1/8,1/8):Q)) (s:={((-1/8,1/8):Q)})
      simp only [card_singleton] at h'
      omega)
  · refine card_biUnion_le.trans ?_
    refine (sum_le_sum (g:=fun _ => 2) fun x _ => ?_).trans ?_
    · cases c x
      · simp [pair]
      · simp only [pair]
        exact (card_insert_le _ _).trans (by simp)
    · simp [Axis]

noncomputable section
def body (c : Code m) : Set ℂ := convexHull ℝ (ev '' ↑(sites c))

lemma body_convex (c : Code m) : Convex ℝ (body c) := convex_convexHull _ _
lemma body_compact (c : Code m) : IsCompact (body c) :=
  ((sites c).finite_toSet.image ev).isCompact_convexHull ℝ

lemma site_mem {c : Code m} {q : Q} (hq : q ∈ sites c) : ev q ∈ body c :=
  subset_convexHull ℝ _ ⟨_,hq,rfl⟩

lemma body_core (c : Code m) : Core (body c) :=
  core_of_corners (body_convex _) fun _ h => site_mem (mem_union_left _ h)

lemma site_bound (hm : 0 < m) (c : Code m) {q : Q} (hq : q ∈ sites c) : ‖ev q‖ ≤ 256 := by
  rcases mem_union.mp hq with h|h
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [corners,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num
  · obtain ⟨x,_,hx⟩ := mem_biUnion.mp h
    have hmem : q ∈ grid m 128 := by
      cases hh : c x with
      | none => simp [hh,pair] at hx
      | some ab =>
        simp only [hh,pair,mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact mem_product.mpr ⟨x.prop,ab.1.prop⟩
        · exact mem_product.mpr ⟨x.prop,ab.2.prop⟩
    exact (grid_bound hm hmem).trans (by norm_num)

lemma filled_mem {c : Code m} {q : Q} (hq : q ∈ filled c) : ev q ∈ body c := by
  obtain ⟨_,a,ha,b,hb,ha1,hb1,h1,h2⟩ := mem_filter.mp hq
  by_cases h : a.2 = b.2
  · have hq' : q = a := Prod.ext ha1.symm (le_antisymm (h2.trans_eq h.symm) h1)
    rw [hq']; exact site_mem ha
  have hh : (a.2:ℝ) < b.2 := by exact_mod_cast lt_of_le_of_ne (h1.trans h2) h
  have hh' : 0 < (b.2:ℝ) - a.2 := sub_pos.mpr hh
  have h3 : (a.2:ℝ) ≤ q.2 := by exact_mod_cast h1
  have h4 : (q.2:ℝ) ≤ b.2 := by exact_mod_cast h2
  have h5 : 0 ≤ ((b.2:ℝ)-q.2)/(b.2-a.2) := div_nonneg (sub_nonneg.mpr h4) hh'.le
  have h6 : 0 ≤ ((q.2:ℝ)-a.2)/(b.2-a.2) := div_nonneg (sub_nonneg.mpr h3) hh'.le
  convert (body_convex c) (site_mem ha) (site_mem hb) h5 h6
    (by rw [← add_div,sub_add_sub_cancel,div_self hh'.ne']) using 1
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,ev_re,ev_im,smul_eq_mul,ha1,hb1] <;> field_simp <;> ring

lemma compress (S : Finset Q) (hs : S ⊆ grid m 128) :
    ∃ c : Code m, S ⊆ filled c ∧ sites c ⊆ corners ∪ S := by
  classical
  let col (x : Axis m) := (line m 128).filter fun y => (x.val,y) ∈ S
  let c : Code m := fun x =>
    if h : (col x).Nonempty then some
      (⟨(col x).min' h,(mem_filter.mp (min'_mem _ h)).1⟩,
       ⟨(col x).max' h,(mem_filter.mp (max'_mem _ h)).1⟩) else none
  refine ⟨c,?_,?_⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp (hs h)
    let i : Axis m := ⟨x,hx⟩
    have hy' : y ∈ col i := mem_filter.mpr ⟨hy,h⟩
    have hn : (col i).Nonempty := ⟨_,hy'⟩
    refine mem_filter.mpr ⟨hs h,(x,(col i).min' hn),?_,(x,(col i).max' hn),?_,
      rfl,rfl,min'_le _ y hy',le_max' _ y hy'⟩
    · refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,?_⟩)
      rw [show c i = _ from dif_pos hn,pair]
      exact mem_insert_self _ _
    · refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,?_⟩)
      rw [show c i = _ from dif_pos hn,pair]
      exact mem_insert_of_mem (mem_singleton_self _)
  · intro q h
    rcases mem_union.mp h with hc|hs'
    · exact mem_union_left _ hc
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hs'
    refine mem_union_right _ ?_
    by_cases hn : (col i).Nonempty
    · simp only [c,dif_pos hn,pair,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact (mem_filter.mp (min'_mem (col i) hn)).2
      · exact (mem_filter.mp (max'_mem (col i) hn)).2
    · simp [c,hn,pair] at hi

end
end ArcGrid

/- Purely rational coverage test. -/

namespace ArcGrid
open Finset MeasureTheory
open scoped Pointwise
variable {m : ℕ}

def headings (m : ℕ) := (speeds m).filter fun q => (1-4*mesh m)^2 ≤ sq q

def accepts (c : Code m) : Prop :=
  ∀ p : Word m, ∃ u ∈ headings m, ∃ b ∈ grid m 128,
    ∀ i : Fin (m+1), ∃ q ∈ filled c, small (cmul u (pt p i) + b - q) (8*mesh m)

instance (c : Code m) : Decidable (accepts c) := by unfold accepts; infer_instance

noncomputable section

lemma heading_near (hm : 8 ≤ m) (a : Circle) :
    ∃ u ∈ headings m, ‖(a:ℂ)-ev u‖ ≤ 4*δ m := by
  obtain ⟨q,hq⟩ := speed_net (by omega : 4 ≤ m) (z:=(a:ℂ)) (Circle.norm_coe a).le
  refine ⟨q.val,mem_filter.mpr ⟨q.prop,?_⟩,hq⟩
  rw [← Rat.cast_le (K:=ℝ),ev_sq,Rat.cast_pow,Rat.cast_sub,Rat.cast_one,
    Rat.cast_mul,Rat.cast_ofNat,mesh_real]
  have h := norm_sub_norm_le (a:ℂ) (ev q.val)
  rw [Circle.norm_coe] at h
  exact pow_le_pow_left₀ (by linarith [δ_small (by omega : 4 ≤ m)]) (by linarith) _

lemma heading_normalize (hm : 8 ≤ m) {u : Q} (hu : u ∈ headings m) :
    ∃ a : Circle, ‖(a:ℂ)-ev u‖ ≤ 4*δ m := by
  obtain ⟨h,h'⟩ := mem_filter.mp hu
  have hh := (mem_filter.mp h).2
  rw [small_iff _ (by norm_num),Rat.cast_one] at hh
  rw [← Rat.cast_le (K:=ℝ),ev_sq,Rat.cast_pow,Rat.cast_sub,Rat.cast_one,
    Rat.cast_mul,Rat.cast_ofNat,mesh_real] at h'
  have hs : δ m ≤ 1/8 := by unfold δ; gcongr; exact_mod_cast hm
  have hl : 0 < 1-4*δ m := by linarith
  have hlow := (sq_le_sq₀ hl.le (norm_nonneg _)).mp h'
  have hn := hl.trans_le hlow
  let w := ‖ev u‖⁻¹ • ev u
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  refine ⟨⟨w,by simpa [Submonoid.unitSphere] using hw⟩,?_⟩
  change ‖w - ev u‖ ≤ _
  have he : ev u = ‖ev u‖ • w := (smul_inv_smul₀ hn.ne' _).symm
  nth_rw 1 [he]
  nth_rw 1 [← one_smul ℝ w]
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hh),hw]
  linarith

lemma passes_cover (hm : 8 ≤ m) {c : Code m} (ht : accepts c) :
    Universal ((1+8*(17*δ m)) • body c) := by
  intro f hf
  have hm' : 0 < m := by omega
  obtain ⟨p,hp⟩ := word_net (by omega : 4 ≤ m) hf
  obtain ⟨u,hu,b,_,h⟩ := ht p
  obtain ⟨a,ha⟩ := heading_normalize hm hu
  refine ⟨a,ev b - (a:ℂ)*f first,fun t => ?_⟩
  obtain ⟨i,hi⟩ := hp t
  obtain ⟨q,hq,hq'⟩ := h i
  apply expanded (body_convex _) (body_core _) (filled_mem hq) (by have := δ_pos hm'; positivity)
  rw [small_iff _ (by unfold mesh; positivity),map_sub,map_add,ev_cmul,Rat.cast_mul,Rat.cast_ofNat,
    mesh_real] at hq'
  have h1 : ‖(a:ℂ)*(f t - f first - ev (pt p i))‖ ≤ 5*δ m := by
    simpa only [norm_mul,Circle.norm_coe,one_mul]
  have h2 : ‖((a:ℂ)-ev u)*ev (pt p i)‖ ≤ 4*δ m := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pt_norm hm' p i)).trans ha
  rw [show (a:ℂ)*f t + (ev b - (a:ℂ)*f first) - ev q =
    (a:ℂ)*(f t - f first - ev (pt p i)) + ((a:ℂ)-ev u)*ev (pt p i) +
      (ev u*ev (pt p i) + ev b - ev q) by ring]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
    hq').trans ?_)
  linarith

lemma cover_passes (hm : 8 ≤ m) {K : Set ℂ} (hu : Universal K) (hk : Convex ℝ K)
    (hc : ∀ q ∈ corners, ev q ∈ K) (hv : volume K ≤ 1) :
    ∃ c : Code m, accepts c ∧ ∀ q ∈ sites c, ∃ z ∈ K, ‖z-ev q‖ ≤ 2*δ m := by
  classical
  have hm' : 0 < m := by omega
  have hd := δ_pos hm'
  have hb := area_limit hk (core_of_corners hk hc) hv
  let S := (grid m 128).filter fun q => ∃ z ∈ K, z ∈ pixel m q
  obtain ⟨c,hs,hs'⟩ := compress S (filter_subset _ _)
  refine ⟨c,?_,?_⟩
  · intro p
    obtain ⟨a,b,hab⟩ := hu _ (walk_lip hm' (step_norm p))
    have hp (i : Fin (m+1)) : (a:ℂ)*ev (pt p i)+b ∈ K := by
      rw [ev_pt,← walk_node hm' _ (Nat.le_of_lt_succ i.isLt)]
      exact hab _
    have hb' : b ∈ K := by simpa [pt_zero] using hp 0
    obtain ⟨u,hu,hu'⟩ := heading_near hm a
    obtain ⟨y,hy,hy'⟩ := grid_floor (R:=128) hm' (z:=b) (by simpa using hb b hb')
    refine ⟨u,hu,y,hy,fun i => ?_⟩
    obtain ⟨q,hq,hq'⟩ := grid_floor (R:=128) hm' (z:=(a:ℂ)*ev (pt p i)+b)
      (by simpa using hb _ (hp i))
    refine ⟨q,hs (mem_filter.mpr ⟨hq,_,hp i,hq'⟩),?_⟩
    rw [small_iff _ (by unfold mesh; positivity),map_sub,map_add,ev_cmul,Rat.cast_mul,
      Rat.cast_ofNat,mesh_real]
    have h1 : ‖(ev u-(a:ℂ))*ev (pt p i)‖ ≤ 4*δ m := by
      rw [norm_mul,norm_sub_rev (ev u)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pt_norm hm' p i)).trans hu'
    have h2 : ‖ev y-b‖ ≤ 2*δ m := by rw [norm_sub_rev]; exact pixel_close hy'
    rw [show ev u*ev (pt p i) + ev y - ev q =
      (ev u-(a:ℂ))*ev (pt p i) + (ev y-b) + ((a:ℂ)*ev (pt p i)+b-ev q) by ring]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
      (pixel_close hq')).trans ?_)
    linarith
  · intro q hq
    rcases mem_union.mp (hs' hq) with h|h
    · exact ⟨_,hc q h,by simp; positivity⟩
    obtain ⟨z,hz,hz'⟩ := (mem_filter.mp h).2
    exact ⟨z,hz,pixel_close hz'⟩

end
end ArcGrid

/- Approximate hull volume without any real arithmetic. At a sufficiently
large common denominator, rounding every barycentric weight down introduces
less than one mesh width of displacement. The missing weight goes to zero. -/

namespace ArcGrid
open Finset MeasureTheory
open scoped Pointwise
variable {m : ℕ}

def denom (c : Code m) : ℕ := 256*m*(sites c).card + 1
abbrev Ticket (c : Code m) := ↥(sites c) → Fin (denom c + 1)
def wt {c : Code m} (k : Ticket c) (i : ↥(sites c)) : ℚ := ((k i).val:ℚ)/denom c
def blend {c : Code m} (k : Ticket c) : Q := ∑ i, wt k i • i.val
def raster (c : Code m) : Finset Q := (grid m 256).filter fun q =>
  ∃ k : Ticket c, ∑ i, wt k i ≤ 1 ∧ small (q - blend k) (3*mesh m)
def cost (c : Code m) : ℚ := (raster c).card * mesh m ^ 2

noncomputable section

lemma body_sum {c : Code m} {z : ℂ} (hz : z ∈ body c) :
    ∃ w : ↥(sites c) → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∑ i, w i • ev i.val = z := by
  rw [body,← coe_image,Finset.convexHull_eq] at hz
  obtain ⟨f,hf,hs,he⟩ := hz
  rw [centerMass_eq_of_sum_1 _ _ hs,sum_image (fun _ _ _ _ h => ev_inj h)] at he
  rw [sum_image (fun _ _ _ _ h => ev_inj h)] at hs
  refine ⟨fun i => f (ev i.val),fun i => hf _ (mem_image_of_mem _ i.prop),?_,?_⟩
  · exact (sum_attach _ (fun i => f (ev i))).trans hs
  · exact (sum_attach _ (fun i => f (ev i) • ev i)).trans he

lemma ev_blend {c : Code m} (k : Ticket c) :
    ev (blend k) = ∑ i, (wt k i:ℝ) • ev i.val := by simp [blend]

lemma round_ticket (c : Code m) (w : ↥(sites c) → ℝ) (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) :
    ∃ k : Ticket c, ∑ i, wt k i ≤ 1 ∧
      ∀ i, |w i - (wt k i:ℝ)| ≤ 1/(denom c:ℝ) := by
  have hd : 0 < (denom c:ℝ) := by unfold denom; positivity
  have h2 (i) : w i ≤ 1 := by
    rw [← h1]; exact single_le_sum (fun j _ => h0 j) (mem_univ i)
  let k : Ticket c := fun i => ⟨⌊w i * denom c⌋₊,by
    have hi : (⌊w i * denom c⌋₊:ℝ) ≤ denom c :=
      (Nat.floor_le (mul_nonneg (h0 i) hd.le)).trans (mul_le_of_le_one_left hd.le (h2 i))
    exact Nat.lt_succ_of_le (by exact_mod_cast hi)⟩
  have h3 (i) : (wt k i:ℝ) ≤ w i := by
    simp only [wt,k,Rat.cast_div,Rat.cast_natCast]
    exact (div_le_iff₀ hd).mpr (Nat.floor_le (mul_nonneg (h0 i) hd.le))
  refine ⟨k,?_,?_⟩
  · rw [← Rat.cast_le (K:=ℝ),Rat.cast_sum,Rat.cast_one]
    exact (sum_le_sum fun i _ => h3 i).trans_eq h1
  · intro i
    rw [abs_of_nonneg (sub_nonneg.mpr (h3 i)),sub_le_iff_le_add]
    simp only [wt,k,Rat.cast_div,Rat.cast_natCast]
    rw [← add_div,le_div_iff₀ hd,add_comm]
    exact (Nat.lt_floor_add_one _).le

lemma approximate (hm : 0 < m) {c : Code m} {z : ℂ} (hz : z ∈ body c) :
    ∃ k : Ticket c, ∑ i, wt k i ≤ 1 ∧ ‖z-ev (blend k)‖ ≤ δ m := by
  obtain ⟨w,h0,h1,he⟩ := body_sum hz
  obtain ⟨k,hk,hk'⟩ := round_ticket c w h0 h1
  have hd : 0 < (denom c:ℝ) := by unfold denom; positivity
  refine ⟨k,hk,?_⟩
  rw [ev_blend,← he,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => (1/(denom c:ℝ))*256) fun i _ => ?_).trans ?_
  · rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hk' i) (site_bound hm c i.prop) (norm_nonneg _) (by positivity)
  · rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,δ]
    field_simp
    unfold denom
    push_cast
    linarith

lemma convex_sum_le {K : Set ℂ} (hk : Convex ℝ K) (hz : (0:ℂ) ∈ K)
    {ι : Type} [Fintype ι] {f : ι → ℂ} (hf : ∀ i, f i ∈ K) {w : ι → ℝ}
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i ≤ 1) : ∑ i, w i • f i ∈ K := by
  let t := ∑ i, w i
  have ht : 0 ≤ t := sum_nonneg fun i _ => h0 i
  rcases ht.eq_or_lt with h|h
  · have hh (i) : w i = 0 := le_antisymm
      ((single_le_sum (fun j _ => h0 j) (mem_univ i)).trans_eq h.symm) (h0 i)
    simpa [hh] using hz
  have hh := hk.sum_mem (t:=univ) (w:=fun i => t⁻¹*w i) (fun i _ => mul_nonneg
    (inv_nonneg.mpr h.le) (h0 i)) (by rw [← mul_sum,inv_mul_cancel₀ h.ne']) (fun i _ => hf i)
  have h' := hk hh hz ht (sub_nonneg.mpr h1) (by change t+(1-t)=1; ring)
  simpa only [smul_zero,add_zero,smul_sum,smul_smul,← mul_assoc,mul_inv_cancel₀ h.ne',one_mul] using h'

lemma blend_mem {K : Set ℂ} (hk : Convex ℝ K) (hz : (0:ℂ) ∈ K)
    {c : Code m} (hs : ∀ q ∈ sites c, ev q ∈ K)
    {k : Ticket c} (h : ∑ i, wt k i ≤ 1) : ev (blend k) ∈ K := by
  rw [ev_blend]
  apply convex_sum_le hk hz (fun i => hs _ i.prop)
  · intro i; unfold wt; positivity
  · exact_mod_cast h

def cells (c : Code m) := ⋃ q ∈ raster c, pixel m q

lemma cells_area (hm : 0 < m) (c : Code m) :
    volume (cells c) = ENNReal.ofReal (cost c) := by
  have hd : (↑(raster c) : Set Q).PairwiseDisjoint (pixel m) := by
    intro q hq r hr h
    exact Set.disjoint_left.mpr fun _ hz hz' =>
      h (pixel_unique hm (mem_filter.mp hq).1 (mem_filter.mp hr).1 hz hz')
  rw [cells,measure_biUnion_finset hd (fun _ _ => pixel_meas _ _)]
  simp only [pixel_area,sum_const,nsmul_eq_mul,cost,Rat.cast_mul,Rat.cast_natCast,
    Rat.cast_pow,mesh_real,ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (raster c).card),ENNReal.ofReal_natCast]

lemma inside_cells (hm : 0 < m) (c : Code m) : body c ⊆ cells c := by
  intro z hz
  have hb : body c ⊆ Metric.closedBall (0:ℂ) 256 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨q,hq,rfl⟩
    simpa using site_bound hm c hq
  obtain ⟨q,hq,hq'⟩ := grid_floor (R:=256) hm (z:=z) (by simpa using hb hz)
  obtain ⟨k,hk,hk'⟩ := approximate hm hz
  refine Set.mem_iUnion₂.mpr ⟨q,mem_filter.mpr ⟨hq,k,hk,?_⟩,hq'⟩
  rw [small_iff _ (by unfold mesh; positivity),map_sub,Rat.cast_mul,Rat.cast_ofNat,mesh_real]
  have h := dist_triangle_left (ev q) (ev (blend k)) z
  simp only [dist_eq_norm] at h
  linarith [pixel_close hq']

lemma cells_inside (hm : 0 < m) {c : Code m} {K : Set ℂ} (hk : Convex ℝ K) (hc : Core K)
    (hs : ∀ q ∈ sites c, ∃ z ∈ K, ‖z-ev q‖ ≤ 2*δ m) :
    cells c ⊆ (1+8*(7*δ m)) • K := by
  have hd := δ_pos hm
  intro x hx
  obtain ⟨q,hq,hxq⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨_,k,hk',hk''⟩ := mem_filter.mp hq
  rw [small_iff _ (by unfold mesh; positivity),map_sub,Rat.cast_mul,Rat.cast_ofNat,mesh_real] at hk''
  let L := K + Metric.closedBall (0:ℂ) (2*δ m)
  have h0 : (0:ℂ) ∈ L := Set.mem_add.mpr ⟨0,hc (by norm_num),0,by simp; positivity,by simp⟩
  have hL (p) (hp : p ∈ sites c) : ev p ∈ L := by
    obtain ⟨z,hz,hz'⟩ := hs p hp
    exact Set.mem_add.mpr ⟨z,hz,ev p-z,by simpa [norm_sub_rev (ev p)] using hz',by abel⟩
  obtain ⟨z,hz,v,hv,hve⟩ := Set.mem_add.mp (blend_mem (hk.add (convex_closedBall _ _)) h0 hL hk')
  apply expanded hk hc hz (by positivity : 0 < 7*δ m)
  rw [Metric.mem_closedBall,dist_zero_right] at hv
  rw [show x-z = (x-ev q)+(ev q-ev (blend k))+v by rw [← hve]; abel]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (pixel_close hxq) hk'')) hv).trans (by linarith))

end
end ArcGrid

/- Finite enumeration, its size and its two-sided approximation guarantees. -/

namespace ArcGrid
open MeasureTheory Finset
open scoped Pointwise

def levels (m : ℕ) : Finset ℚ := insert 1 ((univ.filter (@accepts m)).image cost)
def score (m : ℕ) : ℚ := (levels m).min' ⟨1,mem_insert_self _ _⟩
def upper (m : ℕ) : ℚ := (1+136*mesh m)^2 * score m

variable {m : ℕ}

lemma axis_size (hm : 0 < m) (R : ℕ) : (line m R).card = 2*R*m+1 := by
  unfold line
  rw [card_image_of_injective,Int.card_Icc]
  · rw [← Int.toNat_natCast (2*R*m+1)]
    congr 1
    push_cast
    ring
  · intro i j hij
    exact_mod_cast (div_left_inj' (by positivity : (m:ℚ) ≠ 0)).mp hij

lemma code_size (hm : 0 < m) :
    Fintype.card (Code m) = ((256*m+1)^2 + 1)^(256*m+1) := by
  simp [Code,Axis,axis_size hm,pow_two]

lemma word_size (hm : 0 < m) : Fintype.card (Word m) ≤ ((2*m+1)^2)^m := by
  refine le_trans (Fintype.card_fun (α:=Fin m) (β:=↥(speeds m))).le ?_
  erw [Fintype.card_coe,Fintype.card_fin]
  unfold speeds
  apply Nat.pow_le_pow_left
  refine (card_filter_le (grid m 1) (fun q => small q 1)).trans ?_
  simp [grid,axis_size hm,pow_two]

lemma ticket_size (hm : 0 < m) (c : Code m) :
    Fintype.card (Ticket c) ≤ (256*m*(512*m+6)+2)^(512*m+6) := by
  have hh := sites_card c
  rw [axis_size hm] at hh
  have hs : (sites c).card ≤ 512*m+6 := by omega
  refine le_trans (Fintype.card_fun (α:=↥(sites c)) (β:=Fin (denom c + 1))).le ?_
  erw [Fintype.card_coe,Fintype.card_fin]
  unfold denom
  have hh' := Nat.mul_le_mul_left (256*m) hs
  exact (Nat.pow_le_pow_left (by omega : 256*m*(sites c).card + 1 + 1 ≤ 256*m*(512*m+6)+2) _).trans
    (Nat.pow_le_pow_right (by omega) hs)

lemma score_le_one (m : ℕ) : score m ≤ 1 := min'_le _ _ (mem_insert_self _ _)
lemma score_le {c : Code m} (h : accepts c) : score m ≤ cost c :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)))

lemma score_cases (m : ℕ) : score m = 1 ∨ ∃ c : Code m, accepts c ∧ score m = cost c := by
  have hh : score m ∈ levels m := min'_mem _ _
  rcases mem_insert.mp hh with h|h
  · exact Or.inl h
  obtain ⟨c,hc,hc'⟩ := mem_image.mp h
  exact Or.inr ⟨c,(mem_filter.mp hc).2,hc'.symm⟩

lemma score_nonneg (m : ℕ) : 0 ≤ score m := by
  rcases score_cases m with h|⟨_,_,h⟩
  · rw [h]; exact zero_le_one
  · rw [h]; unfold cost; positivity

noncomputable section


lemma eligible {K : Set ℂ} (hk : Convex ℝ K) (hu : Universal K)
    (hm : MeasurableSet K) : MoserWorm.convexWormCoverConstant ≤ volume K := by
  rw [← iso.symm.measurePreserving.measure_preimage hm.nullMeasurableSet]
  exact sInf_le ⟨_,transport_out hu hm,hk.linear_preimage iso.symm.toLinearMap,rfl⟩

lemma M_bound : MoserWorm.convexWormCoverConstant ≤ 1 := by
  have h : MoserWorm.convexWormCoverConstant ≤ volume (Metric.closedBall (0:Plane) 0.5) :=
    sInf_le ⟨_,MoserWorm.disc_mem_worm_covers,convex_closedBall _ _,rfl⟩
  refine h.trans ?_
  rw [← iso.measurePreserving.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    show iso ⁻¹' Metric.closedBall 0 0.5 = Metric.closedBall (0:ℂ) 0.5 by ext; simp,
    Complex.volume_closedBall,ENNReal.coe_nnreal_eq NNReal.pi]
  change ENNReal.ofReal 0.5 ^ 2 * ENNReal.ofReal Real.pi ≤ 1
  rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 0.5),← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal (show (0.5:ℝ)^2 * Real.pi ≤ 1 by linarith [Real.pi_le_four])).trans
    ENNReal.ofReal_one.le

lemma M_ne_top : MoserWorm.convexWormCoverConstant ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top M_bound

lemma upper_bound (hm : 8 ≤ m) : MoserWorm.convexWormCoverConstant ≤ ENNReal.ofReal (upper m) := by
  have hm' : 0 < m := by omega
  have hd := δ_pos hm'
  rw [upper,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,
    mesh_real,ENNReal.ofReal_mul (by positivity)]
  rcases score_cases m with h|⟨c,hc,h⟩
  · rw [h,Rat.cast_one,ENNReal.ofReal_one,mul_one]
    exact M_bound.trans (by
      simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (show (1:ℝ) ≤ (1+136*δ m)^2 by nlinarith))
  rw [h,← cells_area hm']
  have hh := eligible ((body_convex c).smul _) (passes_cover hm hc)
    ((body_compact c).smul _).measurableSet
  rw [Measure.addHaar_smul_of_nonneg volume (by positivity : 0 ≤ 1+8*(17*δ m)),
    Complex.finrank_real_complex,show 1+8*(17*δ m)=1+136*δ m by ring] at hh
  exact hh.trans (mul_le_mul_right (measure_mono (inside_cells hm' c)) _)

lemma lower_bound (hm : 8 ≤ m) : ENNReal.ofReal (score m) ≤ ENNReal.ofReal ((1+56*δ m)^2) * MoserWorm.convexWormCoverConstant := by
  have hm' : 0 < m := by omega
  have hd := δ_pos hm'
  have ha : 0 < ENNReal.ofReal ((1+56*δ m)^2) := ENNReal.ofReal_pos.mpr (by positivity)
  rw [mul_comm,← ENNReal.div_le_iff ha.ne' ENNReal.ofReal_ne_top]
  refine le_sInf ?_
  rintro v ⟨X,hX,hk,rfl⟩
  rw [ENNReal.div_le_iff ha.ne' ENNReal.ofReal_ne_top,mul_comm]
  by_cases h : volume X ≤ 1
  · let Y := iso ⁻¹' X
    have hY : MeasurableSet Y := hX.1.preimage iso.continuous.measurable
    have hu := transport_in hX
    obtain ⟨a,b,hc⟩ := frame hu
    let K := (fun z => (a:ℂ)*z+b) ⁻¹' Y
    have hv : volume K = volume X := (volume_move hY a b).trans
      (iso.measurePreserving.measure_preimage hX.1.nullMeasurableSet)
    have hc' : Convex ℝ K := convex_move (hk.linear_preimage iso.toLinearMap) a b
    obtain ⟨c,ht,hs⟩ := cover_passes hm (hu.move a b) hc' hc (hv.le.trans h)
    have hi := measure_mono (μ:=volume) (cells_inside hm' hc' (core_of_corners hc' hc) hs)
    rw [Measure.addHaar_smul_of_nonneg volume (by positivity : 0 ≤ 1+8*(7*δ m)),
      Complex.finrank_real_complex,show 1+8*(7*δ m)=1+56*δ m by ring,hv,cells_area hm'] at hi
    exact (ENNReal.ofReal_le_ofReal (by exact_mod_cast score_le ht)).trans hi
  · have h1 : ENNReal.ofReal (score m) ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal (show (score m:ℝ) ≤ 1 by exact_mod_cast score_le_one m)
    have h2 : 1 ≤ ENNReal.ofReal ((1+56*δ m)^2) := by
      simpa using ENNReal.ofReal_le_ofReal (show (1:ℝ) ≤ (1+56*δ m)^2 by nlinarith)
    exact h1.trans (one_le_mul_of_one_le_of_one_le h2 (le_of_not_ge h))

end
end ArcGrid

/- Rational series with certified truncation error. -/

namespace ArcGrid
open Filter Finset


def resolution (n : ℕ) : ℕ := 512 * 2^n
def records : ℕ → ℚ
  | 0 => 1
  | n+1 => min (records n) (upper (resolution n))
def saving (n : ℕ) : ℚ := records n - records (n+1)

lemma resolution_big (n : ℕ) : 8 ≤ resolution n := by
  unfold resolution
  have : 0 < 2^n := by positivity
  omega

lemma relative (n : ℕ) :
    (1+136*δ (resolution n))^2 * (1+56*δ (resolution n))^2 ≤ 1+(1/2:ℝ)^n := by
  let t := (1/2:ℝ)^n
  have ht : 0 ≤ t := by unfold t; positivity
  have hh : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hd : δ (resolution n) = t/512 := by
    unfold δ resolution t
    push_cast
    rw [div_pow,one_pow]
    ring
  rw [hd,← mul_pow]
  have hu : (1+136*(t/512))*(1+56*(t/512)) ≤ 1+41/100*t := by nlinarith
  refine (pow_le_pow_left₀ (by positivity) hu 2).trans ?_
  change _ ≤ 1+t
  nlinarith

lemma bracket (n : ℕ) :
    MoserWorm.convexWormCoverConstant.toReal ≤ (upper (resolution n):ℝ) ∧
    (upper (resolution n):ℝ) ≤ (1 + (1/2:ℝ)^n) * MoserWorm.convexWormCoverConstant.toReal := by
  have hp := resolution_big n
  have hu := upper_bound hp
  have hl := lower_bound hp
  have hs : 0 ≤ (score (resolution n):ℝ) := by exact_mod_cast score_nonneg _
  have ht : 0 ≤ (upper (resolution n):ℝ) := by
    rw [upper,Rat.cast_mul]; positivity
  have hm := M_ne_top
  rw [← ENNReal.toReal_le_toReal hm ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal ht] at hu
  rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm),ENNReal.toReal_ofReal hs,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] at hl
  refine ⟨hu,?_⟩
  rw [upper,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,mesh_real]
  refine (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (relative n) ENNReal.toReal_nonneg

lemma records_lower (n : ℕ) : MoserWorm.convexWormCoverConstant.toReal ≤ (records n:ℝ) := by
  induction n with
  | zero =>
    simpa [records] using ENNReal.toReal_mono ENNReal.one_ne_top M_bound
  | succ n ih =>
    rw [records,Rat.cast_min]
    exact le_min ih (bracket n).1

lemma saving_nonneg (n : ℕ) : 0 ≤ saving n := by
  rw [saving,records]
  exact sub_nonneg.mpr (min_le_left _ _)

theorem precision (n : ℕ) : MoserWorm.convexWormCoverConstant.toReal ≤ (records (n+1):ℝ) ∧
    (records (n+1):ℝ)-MoserWorm.convexWormCoverConstant.toReal ≤ (1/2:ℝ)^n * MoserWorm.convexWormCoverConstant.toReal := by
  refine ⟨records_lower _,?_⟩
  rw [records,Rat.cast_min]
  linarith [min_le_right (records n:ℝ) (upper (resolution n):ℝ),(bracket n).2]

lemma limit_records : Tendsto (fun n => (records n:ℝ)) atTop (nhds MoserWorm.convexWormCoverConstant.toReal) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  have h' : Tendsto (fun n : ℕ => MoserWorm.convexWormCoverConstant.toReal + (1/2:ℝ)^n * MoserWorm.convexWormCoverConstant.toReal) atTop (nhds MoserWorm.convexWormCoverConstant.toReal) := by
    simpa using (h.mul_const MoserWorm.convexWormCoverConstant.toReal).const_add MoserWorm.convexWormCoverConstant.toReal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun n => (precision n).1) (fun n => by linarith [(precision n).2])

theorem series : HasSum (fun n => (saving n:ℝ)) (1-MoserWorm.convexWormCoverConstant.toReal) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by exact_mod_cast saving_nonneg n)]
  have hsum (n : ℕ) : ∑ i ∈ range n, (saving i:ℝ) = 1-(records n:ℝ) := by
    simp only [saving,Rat.cast_sub]
    rw [sum_range_sub' (fun j => (records j:ℝ)) n,records,Rat.cast_one]
  simp_rw [hsum]
  exact tendsto_const_nhds.sub limit_records

end ArcGrid

noncomputable def OMA.answer : ENNReal := ENNReal.ofReal (1 - ∑' n, (ArcGrid.saving n:ℝ))

theorem OMA.solution : MoserWorm.convex_mosers_worm_problem.answer = OMA.answer →
    type_of% @MoserWorm.convex_mosers_worm_problem := by
  intro h
  rw [h,OMA.answer,ArcGrid.series.tsum_eq,sub_sub_cancel,ENNReal.ofReal_toReal ArcGrid.M_ne_top]
