import FormalConjectures.Wikipedia.MoserWorm

/-!
# Moser's unrestricted worm area as a series of rational numbers

At step n set K = 256 · 2ⁿ, T = n+2 and m = TK. Use the following finite
integer and rational calculation.

* Take words of m rational speeds on a mesh of width 1/m in the unit disk.
  The nodes are partial sums divided by m. For each word allow a rational
  heading from the same mesh with norm at least 1−4/m. Multiply the nodes
  by this heading as complex numbers, multiply by m and round down on both axes.
* Place an integer square of radius K around each resulting point. Allow a
  common integer translation for this word. A code passes when, for every
  word, some heading and translation put all its squares in the decoded mask.
* Put N = 16m², J = ⌊N/(2K+1)⌋ and H = J(2⌊(m+5K)/(2K+1)⌋+3). Both the
  mask and the translation vectors use coordinates in [0,H]. A code stores
  two lists of J optional points, the left and right ends of horizontal runs.
  The score is the least number of sites in a passing mask divided by m²,
  capped at 16, with the cap available unconditionally.

Start the running minimum at 16. The answer is 16 minus the sum of the
successive decreases. Each coefficient uses only the specified finite
calculation. The series is absolutely convergent, has a one-sided remainder,
and gives the exact greatest lower bound for measurable covers under direct
motions. No effective remainder bound at zero clearance is asserted.

The quantitative results behind this formula also concern positive clearance.
A cover with clearance r contains the closed axis-aligned square of radius r
about every point of the chosen direct image of each worm.

1. Theorem rational_certificates gives finite rational bounds with relative
   factor 1 + 2⁻ⁿ for every rational clearance strictly between zero and one.
   The upper bound is an actual area. No diameter restriction is imposed on
   the sets in the lower bound.
2. Theorem attained gives an optimal compact cover for every real clearance
   in (0,1]. The proof uses compactness of products of motion spaces and
   Steinhaus' theorem for the boundary of a union of congruent squares.
3. Folding gaps by integer rank and counting occupied fibers give the
   precision-independent support bound in extent_small. Theorems record_count,
   record_bound and word_size give explicit counts. At the steps of the series
   there are at most ((H+1)²+1)^(16mT) codes and ((2m+1)²)^m words.
   The logarithm of their product is O(m log² m).

The upper semicomputability of the unrestricted area is known. See Jacob
Canel, Bellman's Forest Problem and Computability, Theorem 5.3,
https://arxiv.org/abs/2609.31352 . The desk notes by @Gus1403 on 2026-11-30
describe the open approximation and normalized path compactness argument and
a related net. We use those ideas and the direct-motion path discretization
of our earlier convex construction, PR 261603. Here finite thick footprints,
lossless compression and dilation give two-sided estimates away from zero
and a support bound that also allows minimization.
-/

/-
## Direct motions, rational speeds and polygonal paths
This part adapts the path discretization of our earlier convex construction.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e42b90c9a5d16fab335d96ac6ff1ac96e446c7e/proofs/MoserWorm.convex_mosers_worm_problem.lean (@asieke, path net and direct motions).

noncomputable section
namespace ThickGrid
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

end ThickGrid
end

/- A polygonal path with velocities of norm at most one is a legitimate test worm. -/

noncomputable section
namespace ThickGrid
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

end ThickGrid
end

/- Rational planar arithmetic, pixels and rounding. -/

namespace ThickGrid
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

end
end ThickGrid
/- Velocity words give a finite two-way approximation. Every word describes
a true worm. Every true worm stays within five mesh widths of some word. -/

namespace ThickGrid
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
end ThickGrid
/- Purely rational coverage test. -/

namespace ThickGrid
open Finset MeasureTheory
open scoped Pointwise
variable {m : ℕ}

def headings (m : ℕ) := (speeds m).filter fun q => (1-4*mesh m)^2 ≤ sq q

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

lemma axis_size (hm : 0 < m) (R : ℕ) : (line m R).card = 2*R*m+1 := by
  unfold line
  rw [card_image_of_injective,Int.card_Icc]
  · rw [← Int.toNat_natCast (2*R*m+1)]
    congr 1
    push_cast
    ring
  · intro i j hij
    exact_mod_cast (div_left_inj' (by positivity : (m:ℚ) ≠ 0)).mp hij

lemma word_size (hm : 0 < m) : Fintype.card (Word m) ≤ ((2*m+1)^2)^m := by
  refine le_trans (Fintype.card_fun (α:=Fin m) (β:=↥(speeds m))).le ?_
  erw [Fintype.card_coe,Fintype.card_fin]
  unfold speeds
  apply Nat.pow_le_pow_left
  refine (card_filter_le (grid m 1) (fun q => small q 1)).trans ?_
  simp [grid,axis_size hm,pow_two]

end
end ThickGrid

/-
## Compressing a union of integer squares by horizontal endpoints

Every run starts with at least 2K+1 occupied sites and ends with at least as
many. Distinct starts in the same row therefore give disjoint strips. The
same holds for the ends.
-/

namespace ThickGrid
open Finset

abbrev Z := ℤ × ℤ

def inside (H : ℕ) (p : Z) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ H ∧ 0 ≤ p.2 ∧ p.2 ≤ H

def wide (K : ℕ) (S : Finset Z) : Prop :=
  ∀ p ∈ S, ∃ l : ℤ, l ≤ p.1 ∧ p.1 ≤ l + 2*K ∧
    ∀ x : ℤ, l ≤ x → x ≤ l + 2*K → (x,p.2) ∈ S

def edge (s : ℤ) (S : Finset Z) := S.filter (fun p => (p.1-s,p.2) ∉ S)

variable {s : ℤ} {K : ℕ} {S : Finset Z} {p q : Z}

lemma edge_strip (hw : wide K S) (hp : p ∈ edge s S) (x : ℤ)
    (hx : (s = 1 ∧ p.1 ≤ x ∧ x ≤ p.1+2*K) ∨
      (s = -1 ∧ p.1-2*K ≤ x ∧ x ≤ p.1)) : (x,p.2) ∈ S := by
  obtain ⟨h,h'⟩ := mem_filter.mp hp
  obtain ⟨l,hl,hu,fill⟩ := hw p h
  rcases hx with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
  · have he : p.1 = l := by
      by_contra hn
      exact h' (fill _ (by omega) (by omega))
    exact fill x (by omega) (by omega)
  · have he : p.1 = l+2*K := by
      by_contra hn
      exact h' (fill _ (by omega) (by omega))
    exact fill x (by omega) (by omega)

lemma edge_gap (hs : s = 1 ∨ s = -1) (hw : wide K S) (hp : p ∈ edge s S)
    (hq : q ∈ edge s S) (hy : p.2 = q.2) (hlt : p.1 < q.1) :
    p.1 + 2*K < q.1 := by
  by_contra hn
  rcases hs with rfl | rfl
  · have h := edge_strip hw hp (q.1-1) (Or.inl ⟨rfl, by omega, by omega⟩)
    rw [hy] at h
    exact (mem_filter.mp hq).2 h
  · have h := edge_strip hw hq (p.1-(-1)) (Or.inr ⟨rfl, by omega, by omega⟩)
    rw [← hy] at h
    exact (mem_filter.mp hp).2 h

theorem edge_bound (hs : s = 1 ∨ s = -1) (hw : wide K S) :
    (edge s S).card * (2*K+1) ≤ S.card := by
  let f : Z × ℕ → Z := fun r => (r.1.1 + s*r.2,r.1.2)
  rw [← card_range (2*K+1), ← card_product]
  apply card_le_card_of_injOn f
  · rintro ⟨p,i⟩ hi
    obtain ⟨hp,hi⟩ := mem_product.mp hi
    have hb := mem_range.mp hi
    apply edge_strip hw hp
    change (s = 1 ∧ p.1 ≤ p.1+s*i ∧ p.1+s*i ≤ p.1+2*K) ∨
      (s = -1 ∧ p.1-2*K ≤ p.1+s*i ∧ p.1+s*i ≤ p.1)
    rcases hs with rfl | rfl <;> simp <;> omega
  · rintro ⟨p,i⟩ hi ⟨q,j⟩ hj he
    obtain ⟨hp,hi⟩ := mem_product.mp hi
    obtain ⟨hq,hj⟩ := mem_product.mp hj
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    dsimp only at hp hq h₁ h₂
    have hx : p.1+s*i = q.1+s*j := congrArg Prod.fst he
    have hy : p.2 = q.2 := by simpa [f] using congrArg Prod.snd he
    have heq : p.1 = q.1 := by
      rcases lt_trichotomy p.1 q.1 with h | h | h
      · have := edge_gap hs hw hp hq hy h
        rcases hs with rfl | rfl <;> simp at hx <;> omega
      · exact h
      · have := edge_gap hs hw hq hp hy.symm h
        rcases hs with rfl | rfl <;> simp at hx <;> omega
    apply Prod.ext (Prod.ext heq hy)
    rcases hs with rfl | rfl <;> simp at hx <;> omega

end ThickGrid

/-
## Coding and reconstructing horizontal runs

Store the left and right endpoints independently. To decode a row, scan it
from left to right, switching on at each left endpoint and switching off
after each right endpoint.
-/

namespace ThickGrid
open Finset

abbrev Site (H : ℕ) := Fin (H+1) × Fin (H+1)
abbrev EdgeCode (H J : ℕ) := Fin J → Option (Site H)
abbrev Code (H J : ℕ) := EdgeCode H J × EdgeCode H J
variable {H J K : ℕ} {S : Finset Z}

def site (i : Site H) : Z := (i.1.val, i.2.val)

lemma has_site {p : Z} (h : inside H p) : ∃ i : Site H, site i = p := by
  obtain ⟨hx,hx',hy,hy'⟩ := h
  exact ⟨(⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩),
    Prod.ext (Int.toNat_of_nonneg hx) (Int.toNat_of_nonneg hy)⟩

def lit (c : EdgeCode H J) (p : Z) : Bool :=
  decide (∃ i : Fin J, ∃ q : Site H, c i = some q ∧ site q = p)

lemma encode_edge (hb : ∀ p ∈ S, inside H p) (hc : S.card ≤ J) :
    ∃ c : EdgeCode H J, ∀ p, lit c p = true ↔ p ∈ S := by
  classical
  obtain ⟨f⟩ : Nonempty (↥S ↪ Fin J) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  choose g hg using fun i : ↥S => has_site (hb i.val i.property)
  let c := fun j => (Function.partialInv f j).map g
  refine ⟨c, ?_⟩
  intro p
  rw [lit, decide_eq_true_eq]
  constructor
  · rintro ⟨i, q, he, rfl⟩
    unfold c at he
    cases hi : Function.partialInv f i with
    | none => simp [hi] at he
    | some t =>
      have ht : g t = q := by simpa [hi] using he
      rw [← ht, hg]
      exact t.property
  · intro hp
    let i : ↥S := ⟨p, hp⟩
    exact ⟨f i, g i, by simp [c, Function.partialInv_left f.injective], hg i⟩

def paint (c : Code H J) (y : ℤ) : ℕ → Bool
  | 0 => lit c.1 (0,y)
  | x+1 => lit c.1 ((x:ℤ)+1,y) || (paint c y x && !(lit c.2 (x,y)))

def decode (c : Code H J) : Finset Z :=
  (univ.filter fun i : Site H => paint c i.2.val i.1.val).image site

lemma paint_ok (c : Code H J) (hb : ∀ p ∈ S, inside H p)
    (hl : ∀ p, lit c.1 p = true ↔ p ∈ edge 1 S)
    (hr : ∀ p, lit c.2 p = true ↔ p ∈ edge (-1) S)
    (y : ℤ) (x : ℕ) : paint c y x = true ↔ ((x : ℤ),y) ∈ S := by
  induction x with
  | zero =>
    have h0 : ((-1 : ℤ),y) ∉ S := by
      intro h
      have : (0 : ℤ) ≤ -1 := (hb _ h).1
      omega
    simp [paint, hl, edge, h0]
  | succ x ih =>
    simp only [paint, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, ih, hl, hr, edge, mem_filter]
    simp only [add_sub_cancel_right, sub_neg_eq_add, Nat.cast_succ]
    tauto

lemma encode (hw : wide K S) (hb : ∀ p ∈ S, inside H p) (hc : S.card / (2*K+1) ≤ J) :
    ∃ c : Code H J, decode c = S := by
  have ex (s : ℤ) (hs : s = 1 ∨ s = -1) :
      ∃ c : EdgeCode H J, ∀ p, lit c p = true ↔ p ∈ edge s S := by
    apply encode_edge (fun p hp => hb p (mem_filter.mp hp).1)
    exact le_trans ((Nat.le_div_iff_mul_le (by omega : 0 < 2*K+1)).mpr (edge_bound hs hw)) hc
  obtain ⟨l,hl⟩ := ex 1 (Or.inl rfl)
  obtain ⟨r,hr⟩ := ex (-1) (Or.inr rfl)
  let c : Code H J := (l,r)
  have he := paint_ok c hb hl hr
  refine ⟨c, ?_⟩
  ext p
  rw [decode, mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (he _ _).mp (mem_filter.mp hi).2
  · intro hp
    obtain ⟨i, rfl⟩ := has_site (hb _ hp)
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, (he _ _).mpr hp⟩, rfl⟩

theorem code_count (H J : ℕ) :
    Fintype.card (Code H J) = ((H+1)^2+1)^(2*J) := by
  simp [Code, EdgeCode, Site, two_mul, pow_add, pow_two]

end ThickGrid

/-
## Removing large gaps from unbounded placements

Use the rank of a coordinate among all integers within D of an occupied
coordinate. Relative to any occupied anchor, offsets of size at most D are
unchanged on both axes. Folding costs no pixels and yields an explicit box.
-/

namespace ThickGrid
open Finset

def band (D : ℕ) (S : Finset Z) (u : Z → ℤ) : Finset ℤ :=
  S.biUnion fun p => Icc (u p - D) (u p + D)

def pos (A : Finset ℤ) (x : ℤ) : ℤ := (A.filter (· < x)).card

def folded (D : ℕ) (S : Finset Z) (z : Z) : Z :=
  (pos (band D S Prod.fst) z.1, pos (band D S Prod.snd) z.2)

lemma pos_diff {A : Finset ℤ} {x y : ℤ} (h : x ≤ y) (hs : Ico x y ⊆ A) :
    pos A y = pos A x + (y-x) := by
  have he : A.filter (· < y) = A.filter (· < x) ∪ Ico x y := by
    ext t
    simp only [mem_filter, mem_union, mem_Ico]
    constructor
    · rintro ⟨ht,hy⟩
      rcases lt_or_ge t x with hx|hx
      · exact Or.inl ⟨ht,hx⟩
      · exact Or.inr ⟨hx,hy⟩
    · rintro (⟨ht,hx⟩|ht)
      · exact ⟨ht, hx.trans_le h⟩
      · exact ⟨hs (mem_Ico.mpr ht), ht.2⟩
  have hd : Disjoint (A.filter (· < x)) (Ico x y) := by
    exact disjoint_left.mpr fun _ ht hu => (mem_filter.mp ht).2.not_ge (mem_Ico.mp hu).1
  rw [pos, he, card_union_of_disjoint hd, Int.card_Ico, pos]
  omega

lemma pos_step {D : ℕ} {S : Finset Z} {p : Z} (hp : p ∈ S) (u : Z → ℤ)
    {x : ℤ} (hx : |x| ≤ D) :
    pos (band D S u) (u p+x) = pos (band D S u) (u p) + x := by
  have hb : Icc (u p-D) (u p+D) ⊆ band D S u :=
    fun _ h => mem_biUnion.mpr ⟨p,hp,h⟩
  rw [abs_le] at hx
  rcases le_total (u p) (u p+x) with h|h
  · have hh := pos_diff h (A := band D S u) (by
      intro a ha
      have := mem_Ico.mp ha
      exact hb (mem_Icc.mpr (by omega)))
    omega
  · have hh := pos_diff h (A := band D S u) (by
      intro a ha
      have := mem_Ico.mp ha
      exact hb (mem_Icc.mpr (by omega)))
    omega

lemma fold_offset {D : ℕ} {S : Finset Z} {p x : Z} (hp : p ∈ S)
    (hx : |x.1| ≤ D) (hy : |x.2| ≤ D) :
    folded D S (p+x) = folded D S p + x :=
  Prod.ext (pos_step hp Prod.fst hx) (pos_step hp Prod.snd hy)

end ThickGrid

/-
## Digital footprints

For each sampled position after applying a rational heading, round down
both coordinates and fill an integer square of radius K around that site.
The anchor is itself occupied. Every footprint is wide.
-/

namespace ThickGrid
open Finset

def down (m : ℕ) (q : Q) : Z := (⌊q.1*m⌋, ⌊q.2*m⌋)
def block (K : ℕ) (z : Z) : Finset Z :=
  Icc (z.1-K) (z.1+K) ×ˢ Icc (z.2-K) (z.2+K)

variable {m K : ℕ}

def center (p : Word m) (u : Q) (i : Fin (m+1)) := down m (cmul u (pt p i))

def tiles (K : ℕ) (p : Word m) (u : Q) (a : Z) : Finset Z :=
  univ.biUnion fun i => block K (a + center p u i)

lemma block_mem {x y : Z} : x ∈ block K y ↔ |x.1-y.1| ≤ K ∧ |x.2-y.2| ≤ K := by
  simp only [block, mem_product, mem_Icc, abs_le]
  omega

lemma anchor (K : ℕ) (p : Word m) (u : Q) (a : Z) : a ∈ tiles K p u a := by
  have he : center p u 0 = 0 := by simp [center, pt_zero, cmul, down]
  refine mem_biUnion.mpr ⟨0,mem_univ _,?_⟩
  simp [he, block_mem]

lemma tile_wide (K : ℕ) (p : Word m) (u : Q) (a : Z) : wide K (tiles K p u a) := by
  intro z hz
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp h
  have := mem_Icc.mp hx
  let c := a + center p u i
  refine ⟨c.1-K, this.1, ?_, fun x hl hu => ?_⟩
  · dsimp only [c]
    omega
  · refine mem_biUnion.mpr ⟨i,hi,mem_product.mpr ⟨mem_Icc.mpr ⟨hl,?_⟩,hy⟩⟩
    change x ≤ c.1 + K
    omega

lemma tile_offset (K : ℕ) (p : Word m) (u : Q) (a x : Z) :
    a+x ∈ tiles K p u a ↔ x ∈ tiles K p u 0 := by
  simp only [tiles, mem_biUnion, block_mem, zero_add, Prod.fst_add, Prod.snd_add,
    add_sub_add_left_eq_sub]

lemma down_le (m : ℕ) {q : ℚ} (h : |(q : ℝ)| ≤ 1) : |⌊q*m⌋| ≤ (m : ℤ) := by
  have hh : |q| ≤ 1 := by exact_mod_cast h
  rw [abs_le]
  constructor
  · apply Int.le_floor.mpr
    push_cast
    simpa using mul_le_mul_of_nonneg_right (abs_le.mp hh).1 (Nat.cast_nonneg (α := ℚ) m)
  · have h₁ : (⌊q*m⌋ : ℤ) ≤ (m : ℚ) :=
      (Int.floor_le _).trans (mul_le_of_le_one_left (by positivity) (abs_le.mp hh).2)
    exact_mod_cast h₁

lemma offset_bound (hm : 0 < m) {p : Word m} {u : Q} (hu : u ∈ headings m)
    {x : Z} (hx : x ∈ tiles K p u 0) :
    |x.1| ≤ ((m+K : ℕ) : ℤ) ∧ |x.2| ≤ ((m+K : ℕ) : ℤ) := by
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
  have hnorm : ‖ev u‖ ≤ 1 := by
    have hq := (mem_filter.mp (mem_filter.mp hu).1).2
    simpa using (small_iff u (by norm_num : (0:ℚ) ≤ 1)).mp hq
  have hn : ‖ev (cmul u (pt p i))‖ ≤ 1 := by
    rw [ev_cmul, norm_mul]
    exact mul_le_one₀ hnorm (norm_nonneg _) (pt_norm hm p i)
  have h₁ : |(center p u i).1| ≤ m :=
    down_le m ((Complex.abs_re_le_norm _).trans hn)
  have h₂ : |(center p u i).2| ≤ m :=
    down_le m ((Complex.abs_im_le_norm _).trans hn)
  rw [zero_add, block_mem] at h
  rw [abs_le] at h₁ h₂
  simp only [abs_le, Nat.cast_add] at h ⊢
  omega

end ThickGrid

/-
## A bound on the physical extent independent of precision

Take a union S of full integer blocks. Its projection on either axis has
at most |S|/(2K+1) positions because all nonempty fibers are long.
Along this axis every coordinate in the enlarged band can be written as
an occupied coordinate plus a small multiple of 2K+1. This binds both
folded axes at once, with no cost for using finer pixels at fixed clearance.
-/

namespace ThickGrid
open Finset

def full (K : ℕ) (S : Finset Z) : Prop :=
  ∀ z ∈ S, ∃ c, z ∈ block K c ∧ block K c ⊆ S

def jumps (m K : ℕ) := (m+5*K)/(2*K+1)+1

variable {K : ℕ} {S : Finset Z} {u : Z → ℤ}

lemma full_axis (hu : u = Prod.fst ∨ u = Prod.snd)
    (z c : Z) (hz : z ∈ block K c) : u c-K ≤ u z ∧ u z ≤ u c+K := by
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  rcases hu with rfl|rfl
  · exact mem_Icc.mp hx
  exact mem_Icc.mp hy

lemma full_fiber (hu : u = Prod.fst ∨ u = Prod.snd) {c : Z} (hc : block K c ⊆ S)
    {x : ℤ} (hx : u c-K ≤ x ∧ x ≤ u c+K) :
    2*K+1 ≤ (S.filter (fun p => u p = x)).card := by
  rcases hu with rfl|rfl
  · have h : ({x} : Finset ℤ) ×ˢ Icc (c.2-K) (c.2+K) ⊆ S.filter (fun p => p.1 = x) := by
      intro p hp
      obtain ⟨hp,hq⟩ := mem_product.mp hp
      have he : p.1 = x := mem_singleton.mp hp
      exact mem_filter.mpr ⟨hc (mem_product.mpr ⟨he.symm ▸ mem_Icc.mpr hx,hq⟩),he⟩
    apply le_trans _ (card_le_card h)
    rw [card_product,card_singleton,one_mul,Int.card_Icc]
    omega
  have h : Icc (c.1-K) (c.1+K) ×ˢ ({x} : Finset ℤ) ⊆ S.filter (fun p => p.2 = x) := by
    intro p hp
    obtain ⟨hp,hq⟩ := mem_product.mp hp
    have he : p.2 = x := mem_singleton.mp hq
    exact mem_filter.mpr ⟨hc (mem_product.mpr ⟨hp,he.symm ▸ mem_Icc.mpr hx⟩),he⟩
  apply le_trans _ (card_le_card h)
  rw [card_product,card_singleton,mul_one,Int.card_Icc]
  omega

lemma projection_bound (h : full K S) (hu : u = Prod.fst ∨ u = Prod.snd) :
    (S.image u).card ≤ S.card / (2*K+1) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  calc
    _ = ∑ _ ∈ S.image u, (2*K+1) := by simp
    _ ≤ ∑ x ∈ S.image u, (S.filter (fun z => u z = x)).card := by
      apply sum_le_sum
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨c,hz,hc⟩ := h _ hz
      exact full_fiber hu hc (full_axis hu _ _ hz)
    _ ≤ _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _

lemma jumps_enough (m K : ℕ) (x y c : ℤ) (hy : c-K ≤ y ∧ y ≤ c+K)
    (hx : y-↑(m+K) ≤ x ∧ x ≤ y+↑(m+K)) :
    ∃ a b : ℤ, (c-K ≤ a ∧ a ≤ c+K) ∧ (-(jumps m K:ℤ) ≤ b ∧ b ≤ jumps m K) ∧
      a + (2*(K:ℤ)+1)*b = x := by
  let w := 2*(K:ℤ)+1
  let d := x-(c-K)
  have hw : 0 < w := by unfold w; omega
  have hd := Int.emod_nonneg d hw.ne'
  have hr := Int.emod_lt_of_pos d hw
  have he := Int.emod_add_mul_ediv d w
  have h₀ : w = 2*(K:ℤ)+1 := rfl
  have h₁ : d = x-(c-K) := rfl
  have h₂ : (m:ℤ)+5*K < w*(jumps m K:ℤ) := by
    unfold w jumps
    exact_mod_cast Nat.lt_mul_div_succ (m+5*K) (show 0 < 2*K+1 by omega)
  refine ⟨c-K+d%w,d/w,by omega,⟨?_,?_⟩,?_⟩
  · apply le_of_mul_le_mul_left _ hw
    rw [mul_neg]
    omega
  · apply le_of_mul_le_mul_left _ hw
    omega
  · change c-K+d%w+w*(d/w) = x
    omega

lemma narrow_band (m : ℕ) (h : full K S) (hu : u = Prod.fst ∨ u = Prod.snd) :
    (band (m+K) S u).card ≤ S.card / (2*K+1) * (2*jumps m K+1) := by
  let J : Finset ℤ := Icc (-(jumps m K:ℤ)) (jumps m K:ℤ)
  let f : Z → ℤ := fun z => z.1+(2*(K:ℤ)+1)*z.2
  have hh : band (m+K) S u ⊆ (S.image u ×ˢ J).image f := by
    intro x hx
    obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hx
    obtain ⟨c,hz,hc⟩ := h z hz
    obtain ⟨a,b,ha,hb,he⟩ := jumps_enough m K _ _ _ (full_axis hu _ _ hz) (mem_Icc.mp hx)
    refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨?_,mem_Icc.mpr hb⟩,he⟩
    have hh := full_fiber hu hc ha
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < (S.filter (fun p => u p = a)).card)
    exact mem_image.mpr ⟨p,mem_filter.mp hp⟩
  refine (card_le_card hh).trans (card_image_le.trans ?_)
  rw [card_product]
  exact Nat.mul_le_mul (projection_bound h hu) (by unfold J; rw [Int.card_Icc]; omega)

lemma tight_fold {N : ℕ} (m : ℕ) (h : full K S) (hc : S.card ≤ N) (p : Z) :
    inside (N / (2*K+1) * (2*jumps m K+1)) (folded (m+K) S p) := by
  have hh (u : Z → ℤ) (hu : u = Prod.fst ∨ u = Prod.snd) :
      pos (band (m+K) S u) (u p) ≤ ((N / (2*K+1) * (2*jumps m K+1) : ℕ) : ℤ) := by
    apply Int.ofNat_le.mpr
    exact (card_filter_le _ _).trans ((narrow_band m h hu).trans
      (Nat.mul_le_mul_right _ (Nat.div_le_div_right hc)))
  exact ⟨Int.natCast_nonneg _, hh Prod.fst (.inl rfl), Int.natCast_nonneg _, hh Prod.snd (.inr rfl)⟩

end ThickGrid

/-
## A finite code for any low-cost placement of all words

Neither the original translation vectors nor their distance from one another
need a bound. Fold them all using a single map. The resulting mask is again
a union of full squares and so admits the compressed endpoint representation.
-/

namespace ThickGrid
open Finset
variable {m K : ℕ}

def cap (m : ℕ) := 16*m^2
def extent (m K : ℕ) := cap m / (2*K+1) * (2*jumps m K+1)
def slots (m K : ℕ) := cap m / (2*K+1)
abbrev Record (m K : ℕ) := Code (extent m K) (slots m K)

def passes (m K : ℕ) (c : Record m K) : Prop :=
  ∀ p : Word m, ∃ u ∈ headings m, ∃ i : Site (extent m K),
    tiles K p u (site i) ⊆ decode c

instance (m K : ℕ) (c : Record m K) : Decidable (passes m K c) := by
  unfold passes
  infer_instance

def mask (K : ℕ) (u : Word m → Q) (a : Word m → Z) :=
  univ.biUnion fun p => tiles K p (u p) (a p)

lemma tile_subset (K : ℕ) (u : Word m → Q) (a : Word m → Z) (p : Word m) :
    tiles K p (u p) (a p) ⊆ mask K u a :=
  fun _ h => mem_biUnion.mpr ⟨p, mem_univ p, h⟩

lemma mask_full (K : ℕ) (u : Word m → Q) (a : Word m → Z) : full K (mask K u a) := by
  intro z hz
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp hz
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp h
  exact ⟨_,hz,fun _ h => tile_subset K u a p (mem_biUnion.mpr ⟨i,hi,h⟩)⟩

lemma mask_wide (K : ℕ) (u : Word m → Q) (a : Word m → Z) : wide K (mask K u a) := by
  intro z hz
  obtain ⟨p,_,h⟩ := mem_biUnion.mp hz
  obtain ⟨l,hl,hr,hw⟩ := tile_wide K _ _ _ z h
  exact ⟨l,hl,hr,fun x h₁ h₂ => tile_subset _ _ _ p (hw x h₁ h₂)⟩

lemma fold_tiles (hm : 0 < m) {S : Finset Z} (p : Word m) {u : Q}
    (hu : u ∈ headings m) (a : Z) (h : tiles K p u a ⊆ S) :
    tiles K p u (folded (m+K) S a) ⊆ S.image (folded (m+K) S) := by
  let b := folded (m+K) S a
  intro z hz
  let x := z-b
  have hz' : b+x = z := add_sub_cancel _ _
  have hx := (tile_offset K p u b x).mp (by rw [hz']; exact hz)
  obtain ⟨hx₁,hx₂⟩ := offset_bound hm hu hx
  exact mem_image.mpr ⟨a+x, h ((tile_offset _ _ _ a x).mpr hx),
    (fold_offset (h (anchor _ _ _ _)) hx₁ hx₂).trans hz'⟩

theorem pack (hm : 0 < m) {u : Word m → Q} (hu : ∀ p, u p ∈ headings m)
    (a : Word m → Z) (hc : (mask K u a).card ≤ cap m) :
    ∃ c : Record m K, passes m K c ∧ (decode c).card ≤ (mask K u a).card := by
  let S := mask K u a
  let b := fun p => folded (m+K) S (a p)
  have hsub : mask K u b ⊆ S.image (folded (m+K) S) := by
    intro z hz
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hz
    exact fold_tiles hm p (hu p) _ (tile_subset K u a p) hp
  have hbox : ∀ z ∈ mask K u b, inside (extent m K) z := by
    intro z hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp (hsub hz)
    exact tight_fold m (mask_full K u a) hc t
  have hsize : (mask K u b).card ≤ S.card := (card_le_card hsub).trans card_image_le
  have hbudget : (mask K u b).card / (2*K+1) ≤ slots m K :=
    Nat.div_le_div_right (hsize.trans hc)
  obtain ⟨c,hc'⟩ := encode (mask_wide K u b) hbox hbudget
  refine ⟨c, fun p => ?_, hc'.symm ▸ hsize⟩
  obtain ⟨i, hi⟩ := has_site (H := extent m K) (tight_fold m (mask_full K u a) hc (a p))
  refine ⟨u p, hu p, i, ?_⟩
  rw [hi,hc']
  exact tile_subset K u b p

theorem record_count (m K : ℕ) :
    Fintype.card (Record m K) = ((extent m K + 1)^2 + 1)^(2 * slots m K) := code_count _ _

end ThickGrid

/-
## Physical coordinates and area

A lattice site indexes a half-open pixel. The area count is exact, and square
clearance translates directly into the integer block test.
-/

namespace ThickGrid
open MeasureTheory Finset

def cost (m : ℕ) (S : Finset Z) : ℚ := S.card * mesh m ^ 2
def coord (m : ℕ) (p : Z) : Q := ((p.1 : ℚ) / m, (p.2 : ℚ) / m)

noncomputable section

def Near (r : ℝ) (x y : ℂ) : Prop := |x.re-y.re| ≤ r ∧ |x.im-y.im| ≤ r

variable {m K : ℕ} {r s : ℝ} {x y z : ℂ}

lemma Near.of_norm (h : ‖x-y‖ ≤ r) : Near r x y :=
  ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩

lemma Near.symm (h : Near r x y) : Near r y x :=
  ⟨by rw [abs_sub_comm]; exact h.1, by rw [abs_sub_comm]; exact h.2⟩

lemma Near.mono (h : Near r x y) (hl : r ≤ s) : Near s x y :=
  ⟨h.1.trans hl, h.2.trans hl⟩

lemma Near.trans (h : Near r x y) (k : Near s y z) : Near (r+s) x z :=
  ⟨(abs_sub_le _ _ _).trans (add_le_add h.1 k.1),
    (abs_sub_le _ _ _).trans (add_le_add h.2 k.2)⟩

lemma Near.add {u v : ℂ} (h : Near r x y) (k : Near s u v) : Near (r+s) (x+u) (y+v) := by
  simp only [Near, Complex.add_re, Complex.add_im, add_sub_add_comm]
  exact ⟨(abs_add_le _ _).trans (add_le_add h.1 k.1), (abs_add_le _ _).trans (add_le_add h.2 k.2)⟩

lemma Near.add_right (h : Near r x y) (z : ℂ) : Near r (x+z) (y+z) := by
  simpa only [Near, Complex.add_re, Complex.add_im, add_sub_add_right_eq_sub] using h

def loc (m : ℕ) : Z →+ ℂ where
  toFun p := ev (coord m p)
  map_zero' := by apply Complex.ext <;> simp [coord]
  map_add' p q := by apply Complex.ext <;> simp [coord, add_div]

def snap (m : ℕ) (z : ℂ) : Z := (⌊z.re*m⌋, ⌊z.im*m⌋)

lemma snap_ev (m : ℕ) (q : Q) : snap m (ev q) = down m q := by
  have eq (a : ℚ) : ⌊(a:ℝ)*m⌋ = ⌊a*m⌋ := by
    apply Int.floor_eq_iff.mpr
    exact_mod_cast (show (⌊a*m⌋ : ℤ) ≤ a*m ∧ a*m < (⌊a*m⌋ : ℤ) + (1 : ℚ)
      from ⟨Int.floor_le _, Int.lt_floor_add_one _⟩)
  exact Prod.ext (eq _) (eq _)

lemma pixel_iff (hm : 0 < m) (p : Z) (z : ℂ) :
    z ∈ pixel m (coord m p) ↔ snap m z = p := by
  have hh (x : ℝ) (j : ℤ) :
      x ∈ Set.Ico (((j:ℚ)/m : ℚ) : ℝ) ((((j:ℚ)/m : ℚ) : ℝ) + δ m) ↔ ⌊x*m⌋ = j := by
    simp only [Set.mem_Ico, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, δ]
    rw [← add_div, div_le_iff₀ (by positivity : (0:ℝ) < m),
      lt_div_iff₀ (by positivity : (0:ℝ) < m), Int.floor_eq_iff]
  rw [Prod.ext_iff]
  exact and_congr (hh z.re p.1) (hh z.im p.2)

lemma snap_close (hm : 0 < m) (z : ℂ) : Near (2*δ m) z (loc m (snap m z)) :=
  Near.of_norm (pixel_close ((pixel_iff hm _ _).mpr rfl))

lemma block_iff (hm : 0 < m) (K : ℕ) (p q : Z) :
    p ∈ block K q ↔ Near (K*δ m) (loc m p) (loc m q) := by
  have hh (i j : ℤ) :
      |i-j| ≤ (K : ℤ) ↔ |(i:ℝ)/m-(j:ℝ)/m| ≤ K*δ m := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < m), δ, mul_one_div,
      div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < m)]
    exact_mod_cast Iff.rfl
  rw [block_mem]
  change _ ↔ Near _ (ev (coord m p)) (ev (coord m q))
  simpa only [Near, coord, ev_re, ev_im, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast]
    using and_congr (hh p.1 q.1) (hh p.2 q.2)

def shape (m : ℕ) (S : Finset Z) := ⋃ p ∈ S, pixel m (coord m p)

lemma shape_meas (m : ℕ) (S : Finset Z) : MeasurableSet (shape m S) :=
  Finset.measurableSet_biUnion _ fun _ _ => pixel_meas _ _

lemma shape_iff (hm : 0 < m) (S : Finset Z) (z : ℂ) :
    z ∈ shape m S ↔ snap m z ∈ S := by
  simp only [shape, Set.mem_iUnion, pixel_iff hm]
  constructor
  · rintro ⟨p,hp,he⟩
    exact he ▸ hp
  · exact fun h => ⟨_,h,rfl⟩

lemma shape_area (hm : 0 < m) (S : Finset Z) :
    volume (shape m S) = ENNReal.ofReal (cost m S) := by
  have hd : (↑S : Set Z).PairwiseDisjoint (fun p => pixel m (coord m p)) := by
    intro p _ q _ h
    exact Set.disjoint_left.mpr fun z hp hq =>
      h (((pixel_iff hm _ z).mp hp).symm.trans ((pixel_iff hm _ z).mp hq))
  rw [shape, measure_biUnion_finset hd (fun _ _ => pixel_meas _ _)]
  simp only [pixel_area, sum_const, nsmul_eq_mul, cost, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_pow, mesh_real, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ S.card), ENNReal.ofReal_natCast]

end
end ThickGrid

/-
## The finite test controls actual area at a specified clearance

The direct motions are applied in the complex plane. In both directions
we allow sixteen mesh widths for rounding, including the polygonal path,
its heading, the center of each block and the final pixel.
-/

noncomputable section
namespace ThickGrid
open MeasureTheory Finset

def Robust (r : ℝ) (X : Set ℂ) : Prop :=
  ∀ f : T → ℂ, LipschitzWith 1 f → ∃ (a : Circle) (b : ℂ),
    ∀ t z, Near r z ((a:ℂ)*f t+b) → z ∈ X

variable {m K : ℕ} {r s : ℝ} {X : Set ℂ}

lemma Robust.mono (h : Robust r X) (hl : s ≤ r) : Robust s X := by
  intro f hf
  obtain ⟨a,b,hab⟩ := h f hf
  exact ⟨a,b,fun t z hz => hab t z (hz.mono hl)⟩

lemma Robust.universal (h : Robust r X) (hr : 0 ≤ r) : Universal X := by
  intro f hf
  obtain ⟨a,b,hab⟩ := h f hf
  exact ⟨a,b,fun t => hab t _ (by simpa only [Near,sub_self,abs_zero,and_self] using hr)⟩

lemma center_close (hm : 0 < m) (p : Word m) (u : Q) (i : Fin (m+1))
    {a : Circle} (ha : ‖(a:ℂ)-ev u‖ ≤ 4*δ m) :
    Near (6*δ m) ((a:ℂ)*ev (pt p i)) (loc m (center p u i)) := by
  have h : Near (4*δ m) ((a:ℂ)*ev (pt p i)) (ev (cmul u (pt p i))) := by
    apply Near.of_norm
    rw [ev_cmul, ← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pt_norm hm p i)).trans ha
  have hh := h.trans (snap_close hm _)
  rw [snap_ev] at hh
  exact hh.mono (by linarith)

lemma passes_robust (hm : 8 ≤ m) {c : Record m K} (h : passes m K c) :
    Robust (((K:ℝ)-16)*δ m) (shape m (decode c)) := by
  have hm' : 0 < m := by omega
  intro f hf
  obtain ⟨p,hp⟩ := word_net (by omega : 4 ≤ m) hf
  obtain ⟨u,hu,b,hb⟩ := h p
  obtain ⟨a,ha⟩ := heading_normalize hm hu
  refine ⟨a,loc m (site b)-(a:ℂ)*f first,?_⟩
  intro t z hz
  obtain ⟨i,hi⟩ := hp t
  apply (shape_iff hm' _ _).mpr
  apply hb
  refine mem_biUnion.mpr ⟨i,mem_univ _,(block_iff hm' _ _ _).mpr ?_⟩
  have ht : Near (5*δ m) ((a:ℂ)*(f t-f first)) ((a:ℂ)*ev (pt p i)) := by
    apply Near.of_norm
    rwa [← mul_sub,norm_mul,Circle.norm_coe,one_mul]
  have hn := (ht.trans (center_close hm' p u i ha)).add_right (loc m (site b))
  rw [show (a:ℂ)*f t+(loc m (site b)-(a:ℂ)*f first) =
    (a:ℂ)*(f t-f first)+loc m (site b) by ring] at hz
  rw [map_add,add_comm (loc m (site b))]
  exact ((snap_close hm' z).symm.trans (hz.trans hn)).mono (by linarith [δ_pos hm'])

lemma robust_word (hm : 8 ≤ m) (h : Robust (((K:ℝ)+16)*δ m) X) (p : Word m) :
    ∃ u ∈ headings m, ∃ a : Z, shape m (tiles K p u a) ⊆ X := by
  have hm' : 0 < m := by omega
  obtain ⟨a,b,hb⟩ := h (walk m (vel p)) (walk_lip hm' (step_norm p))
  obtain ⟨u,hu,ha⟩ := heading_near hm a
  refine ⟨u,hu,snap m b,?_⟩
  intro z hz
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ((shape_iff hm' _ _).mp hz)
  have h₁ := (block_iff hm' K _ _).mp hi
  rw [map_add,add_comm (loc m (snap m b))] at h₁
  have h₂ := (center_close hm' p u i ha).symm.add (snap_close hm' b).symm
  apply hb (time hm' i (by omega)) z
  rw [walk_node,← ev_pt p i]
  exact ((snap_close hm' z).trans (h₁.trans h₂)).mono (by linarith [δ_pos hm'])

end ThickGrid
end

/-
## Scaling and a cap

Dilation by d ≥ 1 multiplies a feasible clearance by d and area by d².
A fixed closed square also gives an a priori bound at small clearances.
-/

noncomputable section
namespace ThickGrid
open MeasureTheory
open scoped Pointwise
variable {r d : ℝ} {X : Set ℂ}

lemma Robust.dilate (h : Robust r X) (hd : 1 ≤ d) : Robust (d*r) (d • X) := by
  have hd₀ : 0 < d := by linarith
  intro f hf
  have hl : LipschitzWith 1 (fun t => d⁻¹ • f t) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd₀)]
    exact (mul_le_of_le_one_left dist_nonneg (inv_le_one_of_one_le₀ hd)).trans
      (hf.dist_le_mul s t)
  obtain ⟨a,b,hb⟩ := h _ hl
  refine ⟨a,d • b,?_⟩
  intro t z hz
  apply (Set.mem_smul_set_iff_inv_smul_mem₀ hd₀.ne' X z).mpr
  apply hb t
  rw [mul_smul_comm,show d⁻¹ • ((a:ℂ)*f t) + b =
      d⁻¹ • ((a:ℂ)*f t + d • b) by rw [smul_add,inv_smul_smul₀ hd₀.ne']]
  simp only [Near,Complex.smul_re,Complex.smul_im,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr hd₀),inv_mul_le_iff₀ hd₀]
  exact hz

lemma dilate_meas (hm : MeasurableSet X) (hd : 0 < d) : MeasurableSet (d • X) := by
  have h : d • X = (fun z : ℂ => d⁻¹ • z) ⁻¹' X :=
    Set.ext fun z => Set.mem_smul_set_iff_inv_smul_mem₀ hd.ne' X z
  rw [h]
  exact hm.preimage (by fun_prop)

def square : Set ℂ := Complex.measurableEquivRealProd ⁻¹'
  (Set.Icc (-2:ℝ) 2 ×ˢ Set.Icc (-2:ℝ) 2)

lemma square_meas : MeasurableSet square :=
  (measurableSet_Icc.prod measurableSet_Icc).preimage Complex.measurableEquivRealProd.measurable

lemma square_area : volume square = ENNReal.ofReal 16 := by
  rw [square,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,Measure.volume_eq_prod,
    Measure.prod_prod,Real.volume_Icc,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma anchored_bound {f : T → ℂ} (hf : LipschitzWith 1 f) (t : T) :
    ‖f t-f first‖ ≤ 1 := by
  have h := hf.dist_le_mul t first
  rw [dist_eq_norm,Subtype.dist_eq,Real.dist_eq] at h
  simp only [first,sub_zero,abs_of_nonneg t.property.1,NNReal.coe_one,one_mul] at h
  exact h.trans t.property.2

lemma square_robust : Robust 1 square := by
  intro f hf
  refine ⟨1,-f first,?_⟩
  intro t z hz
  rw [Circle.coe_one,one_mul,← sub_eq_add_neg] at hz
  have h := hz.trans (Near.of_norm (show ‖f t-f first-0‖ ≤ 1 by
    rw [sub_zero]; exact anchored_bound hf t))
  change (-2 ≤ z.re ∧ z.re ≤ 2) ∧ (-2 ≤ z.im ∧ z.im ≤ 2)
  simpa only [Near,Complex.zero_re,Complex.zero_im,sub_zero,abs_le,one_add_one_eq_two] using h

end ThickGrid
end

/-
## Finite scores

For each m and K the score is a finite rational calculation. The cap
itself is allowed even if no code passes. Each comparison is on a finite
set of integers or rationals.
-/

namespace ThickGrid
open MeasureTheory Finset

def levels (m K : ℕ) : Finset ℚ :=
  insert 16 ((univ.filter (passes m K)).image fun c => cost m (decode c))

def score (m K : ℕ) : ℚ := (levels m K).min' ⟨16,mem_insert_self _ _⟩

def low (m K : ℕ) : ℚ := score m K / (((K:ℚ)+16)/K)^2
def high (m K : ℕ) : ℚ := ((K:ℚ)/(K-16))^2 * score m K

variable {m K : ℕ}

lemma score_le_cap (m K : ℕ) : score m K ≤ 16 := min'_le _ _ (mem_insert_self _ _)

lemma score_le {c : Record m K} (h : passes m K c) : score m K ≤ cost m (decode c) :=
  min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))

lemma score_cases (m K : ℕ) :
    score m K = 16 ∨ ∃ c : Record m K, passes m K c ∧ score m K = cost m (decode c) := by
  have h : score m K ∈ levels m K := min'_mem _ _
  rcases mem_insert.mp h with h'|h'
  · exact .inl h'
  obtain ⟨c,hc,he⟩ := mem_image.mp h'
  exact .inr ⟨c,(mem_filter.mp hc).2,he.symm⟩

lemma score_nonneg (m K : ℕ) : 0 ≤ score m K := by
  rcases score_cases m K with h|⟨c,_,h⟩
  · rw [h]; norm_num
  rw [h,cost]
  positivity

lemma budget (hm : 0 < m) {S : Finset Z} (h : cap m ≤ S.card) : 16 ≤ cost m S := by
  rw [cost,mesh,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact_mod_cast h

lemma score_lower (hm : 8 ≤ m) {X : Set ℂ}
    (h : Robust (((K:ℝ)+16)*δ m) X) : ENNReal.ofReal (score m K) ≤ volume X := by
  have hm' : 0 < m := by omega
  choose u hu a ha using robust_word hm h
  have hsub : shape m (mask K u a) ⊆ X := by
    intro z hz
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp ((shape_iff hm' _ _).mp hz)
    exact ha p ((shape_iff hm' _ _).mpr hp)
  refine le_trans ?_ (measure_mono hsub)
  rw [shape_area hm']
  apply ENNReal.ofReal_le_ofReal
  apply Rat.cast_le.mpr
  rcases le_total (mask K u a).card (cap m) with hb|hb
  · obtain ⟨c,hc,hs⟩ := pack hm' hu a hb
    exact (score_le hc).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
      (sq_nonneg _))
  exact (score_le_cap m K).trans (budget hm' hb)

end ThickGrid

/-
## Uniform support

If m ≤ T K, an accepted region is contained in a ball of radius depending
only on T, even when m and K grow without bound.
-/

namespace ThickGrid
open MeasureTheory Metric Finset
open scoped Pointwise
variable {m K T n : ℕ}

def side (T : ℕ) := 8*T*(2*T+13)+1

lemma extent_small (hm : 0 < m) (ht : m ≤ T*K) :
    extent m K+1 ≤ side T * m := by
  have hj : jumps m K ≤ T+6 := by
    unfold jumps
    apply Nat.add_le_add_right
    apply Nat.div_le_of_le_mul
    nlinarith
  have hs : cap m/(2*K+1) ≤ 8*m*T := by
    apply Nat.div_le_of_le_mul
    unfold cap
    have h := Nat.mul_le_mul_left (16*m) ht
    nlinarith
  unfold extent side
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul hs
    (show 2*jumps m K+1 ≤ 2*T+13 by omega)) (show 1 ≤ m by omega)) ?_
  exact le_of_eq (by ring)

lemma pixel_side (hm : 0 < m) (ht : m ≤ T*K) {x : ℝ} {i : Fin (extent m K+1)}
    (hi : (i.val:ℤ) = ⌊x*m⌋) : |x| ≤ (side T:ℝ) := by
  have him : i.val+1 ≤ side T*m := (show i.val+1 ≤ extent m K+1 from i.isLt).trans
    (extent_small hm ht)
  have hh := Int.floor_eq_iff.mp hi.symm
  have h : (i.val:ℝ)+1 ≤ (side T:ℝ)*m := by exact_mod_cast him
  have hp : (0:ℝ) < m := by positivity
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,abs_of_nonneg
    (le_trans (by positivity : (0:ℝ) ≤ ((i.val:ℤ):ℝ)) hh.1)]
  push_cast at hh
  exact hh.2.le.trans h

lemma shape_bound (hm : 0 < m) (ht : m ≤ T*K) {c : Record m K} :
    shape m (decode c) ⊆ closedBall (0:ℂ) (4*side T) := by
  intro z hz
  obtain ⟨i,_,he⟩ := mem_image.mp ((shape_iff hm _ _).mp hz)
  have h₁ : (i.1.val:ℤ) = ⌊z.re*m⌋ := congrArg Prod.fst he
  have h₂ : (i.2.val:ℤ) = ⌊z.im*m⌋ := congrArg Prod.snd he
  rw [mem_closedBall,dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (by linarith [pixel_side hm ht h₁,pixel_side hm ht h₂, show (0:ℝ) ≤ side T by positivity])

lemma supported_score (hk : 16 ≤ K) (hm : K+16 ≤ m) (ht : m ≤ T*K) :
    ∃ X : Set ℂ, MeasurableSet X ∧ X ⊆ closedBall 0 (4*side T) ∧ Robust (((K:ℝ)-16)*δ m) X ∧
      volume X = ENNReal.ofReal (score m K) := by
  have hm' : 0 < m := by omega
  rcases score_cases m K with h|⟨c,hc,h⟩
  · refine ⟨square,square_meas,?_,square_robust.mono ?_,?_⟩
    · intro z hz
      change (-2 ≤ z.re ∧ z.re ≤ 2) ∧ (-2 ≤ z.im ∧ z.im ≤ 2) at hz
      rw [mem_closedBall,dist_zero_right]
      have hl : (1:ℝ) ≤ side T := by exact_mod_cast (show 1 ≤ side T by unfold side; omega)
      exact (Complex.norm_le_abs_re_add_abs_im _).trans
        (by linarith [abs_le.mpr hz.1,abs_le.mpr hz.2])
    · rw [δ,mul_one_div,div_le_one (by positivity : (0:ℝ) < m)]
      have hk' : (K:ℝ) ≤ m := by exact_mod_cast (show K ≤ m by omega)
      linarith
    · rw [h,Rat.cast_ofNat,square_area]
  exact ⟨_,shape_meas _ _,shape_bound hm' ht (c:=c),passes_robust (by omega) hc,by rw [h,shape_area hm']⟩

lemma score_upper (hK : 16 ≤ K) (hm : K+16 ≤ m) :
    ∃ X : Set ℂ, MeasurableSet X ∧ Robust (((K:ℝ)-16)*δ m) X ∧
      volume X = ENNReal.ofReal (score m K) := by
  have ht : m ≤ m*K := by simpa using Nat.mul_le_mul_left m (show 1 ≤ K by omega)
  obtain ⟨X,hX,_,hx,hv⟩ := supported_score hK hm ht
  exact ⟨X,hX,hx,hv⟩

lemma support_scale {d b : ℝ} {X : Set ℂ} (hx : X ⊆ closedBall 0 b)
    (hd : 1 ≤ d) (hd' : d ≤ 2) : d • X ⊆ closedBall 0 (2*b) := by
  intro z hz
  obtain ⟨x,hx',rfl⟩ := Set.mem_smul_set.mp hz
  have hh := hx hx'
  rw [mem_closedBall,dist_zero_right] at hh ⊢
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < d)]
  exact mul_le_mul hd' hh (norm_nonneg _) (by norm_num)

end ThickGrid

/-
## Certified rational bounds at positive clearance

Here the clearance is K/m. The two bracketing multipliers depend only on K.
Thus for a fixed reciprocal clearance one can prescribe the relative precision.
-/

namespace ThickGrid
open MeasureTheory
open scoped Pointwise

def width (n : ℕ) := 256 * 2^n

lemma width_ge (n : ℕ) : 256 ≤ width n := by
  have h : 0 < 2^n := by positivity
  unfold width
  omega

lemma scale_ok {K T : ℕ} (hk : 16 ≤ K) (ht : 2 ≤ T) : K+16 ≤ T*K := by
  have h := Nat.mul_le_mul_right K ht
  omega

lemma approx_lower {m K : ℕ} (hm : 8 ≤ m) (hk : 0 < K) {X : Set ℂ}
    (h : Robust (K*δ m) X) : ENNReal.ofReal (low m K) ≤ volume X := by
  let d := ((K:ℝ)+16)/K
  have hk' : (0:ℝ) < K := by positivity
  have hd : 1 ≤ d := (one_le_div hk').mpr (by linarith)
  have h' := h.dilate hd
  rw [← mul_assoc,show d*K = (K:ℝ)+16 from div_mul_cancel₀ _ hk'.ne'] at h'
  have hh := score_lower hm h'
  have hd' : 0 < d := by linarith
  rw [Measure.addHaar_smul_of_nonneg volume hd'.le,Complex.finrank_real_complex,mul_comm] at hh
  rw [low,Rat.cast_div,Rat.cast_pow,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos (pow_pos hd' 2),ENNReal.div_le_iff
    (ENNReal.ofReal_pos.mpr (pow_pos hd' 2)).ne' ENNReal.ofReal_ne_top]
  exact hh

lemma approx_upper {m K : ℕ} (hm : K+16 ≤ m) (hk : 16 < K) :
    ∃ X : Set ℂ, MeasurableSet X ∧ Robust (K*δ m) X ∧ volume X = ENNReal.ofReal (high m K) := by
  obtain ⟨X,hX,h,hv⟩ := score_upper hk.le hm
  let d := (K:ℝ)/(K-16)
  have hk' : 0 < (K:ℝ)-16 := sub_pos.mpr (by exact_mod_cast hk)
  have hd : 1 ≤ d := (one_le_div hk').mpr (by linarith)
  have hd' : 0 < d := by linarith
  have h' := h.dilate hd
  rw [← mul_assoc,show d*((K:ℝ)-16) = K from div_mul_cancel₀ _ hk'.ne'] at h'
  refine ⟨_,dilate_meas hX hd',h',?_⟩
  rw [Measure.addHaar_smul_of_nonneg volume hd'.le,Complex.finrank_real_complex,hv,
    high,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,Rat.cast_ofNat,
    ENNReal.ofReal_mul (sq_nonneg d)]

lemma slot_bound (K T : ℕ) : slots (T*K) K ≤ 8*(T*K)*T := by
  apply Nat.div_le_of_le_mul
  unfold cap
  nlinarith [show (0:ℕ) ≤ 8*(T*K)*T from Nat.zero_le _]

theorem record_bound (K T : ℕ) :
    Fintype.card (Record (T*K) K) ≤ ((extent (T*K) K + 1)^2+1)^(16*(T*K)*T) := by
  rw [record_count]
  apply pow_le_pow_right₀ (by omega)
  exact (Nat.mul_le_mul_left 2 (slot_bound K T)).trans_eq (by ring)

end ThickGrid

/-
## Rational certificates and a common comparison factor
-/

namespace ThickGrid
open MeasureTheory
variable {n m K : ℕ}

lemma width_ratio (hk : width n ≤ K) :
    (((K:ℚ)+16)/(K-16))^2 ≤ 1+1/(2:ℚ)^n := by
  have h₁ : 256*(2:ℚ)^n ≤ K := by exact_mod_cast hk
  have h₂ : (256:ℚ) ≤ K := by exact_mod_cast (width_ge n).trans hk
  have h₃ : 0 < (K:ℚ) := by linarith
  have h₄ : 0 < (K:ℚ)-16 := by linarith
  have hn : 0 < (2:ℚ)^n := by positivity
  rw [div_pow,div_le_iff₀ (by positivity),show 1+1/(2:ℚ)^n = ((2:ℚ)^n+1)/(2:ℚ)^n by
    field_simp,div_mul_eq_mul_div,le_div_iff₀ hn]
  nlinarith [mul_le_mul_of_nonneg_right h₁ h₃.le,mul_le_mul_of_nonneg_right h₂ h₃.le]

lemma uniform_estimate (m : ℕ) (hk : width n ≤ K) :
    high m K ≤ (1+1/(2:ℚ)^n) * low m K := by
  have h : (256:ℚ) ≤ K := by exact_mod_cast (width_ge n).trans hk
  have h₁ : 0 < (K:ℚ) := by linarith
  have h₂ : 0 < (K:ℚ)-16 := by linarith
  have hh : ((K:ℚ)/(K-16))^2 ≤
      (1+1/(2:ℚ)^n) / (((K:ℚ)+16)/K)^2 := by
    rw [le_div_iff₀ (by positivity),← mul_pow,show (K:ℚ)/(K-16)*((K+16)/K) =
      ((K:ℚ)+16)/(K-16) by field_simp]
    exact width_ratio hk
  refine (mul_le_mul_of_nonneg_right hh (score_nonneg m K)).trans_eq ?_
  rw [low]
  ring

theorem rational_certificates {P T : ℕ} (hp : 0 < P) (ht : P < T) (n : ℕ) :
    let m := T*width n
    let K := P*width n
    (∀ X, Robust ((P:ℝ)/T) X → ENNReal.ofReal (low m K) ≤ volume X) ∧
    (∃ X, MeasurableSet X ∧ Robust ((P:ℝ)/T) X ∧ volume X = ENNReal.ofReal (high m K)) ∧
    high m K ≤ (1+1/(2:ℚ)^n)*low m K := by
  have hw := width_ge n
  have hk : width n ≤ P*width n := by simpa using Nat.mul_le_mul_right (width n) hp
  have h' := Nat.mul_le_mul_right (width n) ht
  rw [Nat.succ_mul] at h'
  have hm : P*width n + 16 ≤ T*width n := by omega
  have hw' : 0 < width n := by omega
  have he : ((P*width n:ℕ):ℝ)*δ (T*width n) = (P:ℝ)/T := by
    rw [δ,Nat.cast_mul,Nat.cast_mul]
    field_simp
  dsimp only
  rw [← he]
  exact ⟨fun _ => approx_lower (by omega) (by omega),approx_upper hm (by omega),
    uniform_estimate _ hk⟩

end ThickGrid

/-
## Closing a union of equal open squares

For compact C and r > 0, using closed squares of radius r around C costs no
area over open ones. Indeed split the difference into four sets according
to the quadrant of an offset from a center. A small diagonal displacement
into that quadrant cannot be a difference of two points in the same set.
Steinhaus gives measure zero.
-/

noncomputable section
namespace ThickGrid
open MeasureTheory Set
open scoped Pointwise

def box (r : ℝ) := {z : ℂ | |z.re| ≤ r ∧ |z.im| ≤ r}

def interiorBoxes (r : ℝ) (C : Set ℂ) :=
  {z : ℂ | ∃ c ∈ C, |z.re-c.re| < r ∧ |z.im-c.im| < r}

def quadrant (r s t : ℝ) := box r ∩ {z : ℂ | 0 ≤ s*z.re ∧ 0 ≤ t*z.im}

variable {C : Set ℂ} {r : ℝ}

lemma box_compact (r : ℝ) : IsCompact (box r) := by
  refine (isCompact_closedBall (0:ℂ) (2*r)).of_isClosed_subset ?_ ?_
  · exact (isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right,two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hz.1 hz.2)

lemma quadrant_compact (r s t : ℝ) : IsCompact (quadrant r s t) :=
  (box_compact r).inter_right
    ((isClosed_le continuous_const (continuous_const.mul Complex.continuous_re)).inter
     (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im)))

lemma interior_open (r : ℝ) (C : Set ℂ) : IsOpen (interiorBoxes r C) := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨c,hc,hz⟩
  refine ⟨{y : ℂ | |y.re-c.re| < r ∧ |y.im-c.im| < r},fun y hy => ⟨c,hc,hy⟩,?_,hz⟩
  exact (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const)

lemma interior_closure (r : ℝ) (C : Set ℂ) :
    interiorBoxes r (closure C) ⊆ interiorBoxes r C := by
  rintro z ⟨c,hc,hz⟩
  have h : IsOpen {y : ℂ | |z.re-y.re| < r ∧ |z.im-y.im| < r} :=
    (isOpen_lt (continuous_const.sub Complex.continuous_re).abs continuous_const).inter
      (isOpen_lt (continuous_const.sub Complex.continuous_im).abs continuous_const)
  obtain ⟨y,hy,hc'⟩ := mem_closure_iff.mp hc _ h hz
  exact ⟨y,hc',hy⟩

lemma inward {a x s : ℝ} (ha : 0 < a) (har : a < r) (hs : s = 1 ∨ s = -1)
    (hx : |x| ≤ r) (hu : 0 ≤ s*x) : |x-a*s| < r := by
  rw [abs_le] at hx
  rw [abs_lt]
  rcases hs with rfl|rfl <;> constructor <;> linarith

lemma quadrant_null (hC : IsCompact C) (hr : 0 < r) {s t : ℝ}
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    volume ((C + quadrant r s t) \ interiorBoxes r C) = 0 := by
  let E := (C + quadrant r s t) \ interiorBoxes r C
  have hm : MeasurableSet E :=
    (hC.add (quadrant_compact _ _ _)).measurableSet.diff (interior_open _ _).measurableSet
  by_contra h
  have hn := Measure.sub_mem_nhds_zero_of_addHaar_pos volume E hm (pos_of_ne_zero h)
  obtain ⟨d,hd,hδ⟩ := Metric.mem_nhds_iff.mp hn
  let a := min (r/2) (d/4)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have har : a < r := (min_le_left _ _).trans_lt (by linarith)
  have had : 2*a < d := by linarith [show a ≤ d/4 from min_le_right _ _]
  let v : ℂ := ⟨a*s,a*t⟩
  have hv : v ∈ Metric.ball (0:ℂ) d := by
    rw [Metric.mem_ball,dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    change |a*s| + |a*t| < d
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
      simp only [mul_one,mul_neg,abs_neg,abs_of_pos ha] <;> linarith
  obtain ⟨x,hx,y,hy,he⟩ := Set.mem_sub.mp (hδ hv)
  obtain ⟨c,hc,w,hw,hx⟩ := Set.mem_add.mp hx.1
  apply hy.2
  refine ⟨c,hc,?_⟩
  have h₁ : x.re-y.re = a*s := congrArg Complex.re he
  have h₂ : x.im-y.im = a*t := congrArg Complex.im he
  have h₃ : c.re+w.re = x.re := congrArg Complex.re hx
  have h₄ : c.im+w.im = x.im := congrArg Complex.im hx
  rw [show y.re-c.re = w.re-a*s by linarith,show y.im-c.im = w.im-a*t by linarith]
  exact ⟨inward ha har hs hw.1.1 hw.2.1,inward ha har ht hw.1.2 hw.2.2⟩

theorem closing_cost (hC : IsCompact C) (hr : 0 < r) :
    volume (C + box r) ≤ volume (interiorBoxes r C) := by
  let s := fun b : Bool => if b then (1:ℝ) else -1
  have hs (b : Bool) : s b = 1 ∨ s b = -1 := by cases b <;> simp [s]
  have ht (x : ℝ) : ∃ b, 0 ≤ s b*x := by
    rcases le_total 0 x with h|h
    · exact ⟨true,by simpa [s] using h⟩
    exact ⟨false,by simpa [s] using h⟩
  apply measure_mono_ae
  apply ae_le_set.mpr
  refine measure_mono_null ?_ (measure_iUnion_null (fun i : Bool =>
    measure_iUnion_null fun j : Bool => quadrant_null hC hr (hs i) (hs j)))
  rintro z ⟨hz,hn⟩
  obtain ⟨c,hc,w,hw,he⟩ := Set.mem_add.mp hz
  obtain ⟨i,hi⟩ := ht w.re
  obtain ⟨j,hj⟩ := ht w.im
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,Set.mem_add.mpr ⟨c,hc,w,⟨hw,hi,hj⟩,he⟩,hn⟩⟩

end ThickGrid
end

/-
## Minimizing with bounded placements

The product of the compact choices of a motion for each path is compact.
The area of the union of open squares is lower semicontinuous on this
product. After minimization, close the set of centers and use closed
squares at no additional cost.
-/

noncomputable section
namespace ThickGrid
open MeasureTheory Metric Set
open scoped Pointwise

abbrev Curve := {f : T → ℂ // LipschitzWith 1 f}
abbrev Choices (R : ℝ) := Curve → Circle × ↥(closedBall (0:ℂ) R)
variable {R r : ℝ}

def placed (p : Choices R) (f : Curve) (t : T) :=
  ((p f).1:ℂ)*(f.val t - f.val first)+(p f).2.val

def centers (p : Choices R) := {y | ∃ f t, placed p f t = y}

lemma centers_compact (p : Choices R) : IsCompact (closure (centers p)) := by
  refine (isCompact_closedBall (0:ℂ) (1+R)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_closedBall)
  rintro z ⟨f,t,rfl⟩
  have hb := (p f).2.property
  rw [mem_closedBall,dist_zero_right] at hb ⊢
  apply (norm_add_le _ _).trans
  rw [norm_mul,Circle.norm_coe,one_mul]
  exact add_le_add (anchored_bound f.property t) hb

lemma compact_robust (p : Choices R) (r : ℝ) : Robust r (closure (centers p) + box r) := by
  intro f hf
  let g : Curve := ⟨f,hf⟩
  let a := (p g).1
  let b := (p g).2.val
  refine ⟨a,b-(a:ℂ)*f first,?_⟩
  intro t z hz
  have he : placed p g t = (a:ℂ)*f t+(b-(a:ℂ)*f first) := by
    change (a:ℂ)*(f t-f first)+b = _
    ring
  refine Set.mem_add.mpr ⟨placed p g t,subset_closure ⟨g,t,rfl⟩,
    z-placed p g t,?_,add_sub_cancel _ _⟩
  rw [he]
  exact hz

def incidence (r R : ℝ) : Set (Choices R × ℂ) :=
  {q | q.2 ∈ interiorBoxes r (centers q.1)}

lemma incidence_open (r R : ℝ) : IsOpen (incidence r R) := by
  rw [isOpen_iff_forall_mem_open]
  rintro q ⟨c,⟨f,t,rfl⟩,hz⟩
  let F := fun z : Choices R × ℂ => z.2 - placed z.1 f t
  have hF : Continuous F := by unfold F placed; fun_prop
  refine ⟨{z | |(F z).re| < r ∧ |(F z).im| < r},?_,?_,hz⟩
  · exact fun z h => ⟨_,⟨f,t,rfl⟩,h⟩
  exact (isOpen_lt (Complex.continuous_re.comp hF).abs continuous_const).inter
    (isOpen_lt (Complex.continuous_im.comp hF).abs continuous_const)

def expense (r : ℝ) (p : Choices R) := volume (interiorBoxes r (centers p))

lemma expense_lsc (r R : ℝ) : LowerSemicontinuous (expense (R := R) r) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro v
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨K,hK,hc,hv⟩ := (interior_open r (centers p)).exists_lt_isCompact
    (show v < volume (interiorBoxes r (centers p)) from hp)
  have hsub : ({p} : Set (Choices R)) ×ˢ K ⊆ incidence r R := by
    rintro ⟨q,z⟩ ⟨hq,hz⟩
    have he : q = p := hq
    subst q
    exact hK hz
  obtain ⟨V,W,ho,_,hp',hK',hi⟩ :=
    generalized_tube_lemma isCompact_singleton hc (incidence_open _ _) hsub
  refine ⟨V,?_,ho,hp' rfl⟩
  intro q hq
  exact hv.trans_le (measure_mono (show K ⊆ interiorBoxes r (centers q)
    from fun z hz => hi (show (q,z) ∈ V ×ˢ W from ⟨hq,hK' hz⟩)))

lemma expense_of_cover {Y : Set ℂ} (hy : Robust r Y) (hY : Y ⊆ closedBall 0 R) (hr : 0 < r) :
    ∃ p : Choices R, expense r p ≤ volume Y := by
  choose a b h using fun f : Curve => hy f.val f.property
  have hb (f : Curve) : (a f:ℂ)*f.val first + b f ∈ closedBall (0:ℂ) R := by
    apply hY
    apply h f first
    simp only [Near,sub_self,abs_zero,and_self,hr.le]
  let p : Choices R := fun f => (a f,⟨_,hb f⟩)
  refine ⟨p,measure_mono ?_⟩
  rintro z ⟨c,⟨f,t,rfl⟩,hz⟩
  have he : placed p f t = (a f:ℂ)*f.val t+b f := by
    change (a f:ℂ)*(f.val t-f.val first)+((a f:ℂ)*f.val first+b f) = _
    ring
  rw [he] at hz
  exact h f t z ⟨hz.1.le,hz.2.le⟩

theorem bounded_minimizer (hr : 0 < r) (hR : 0 ≤ R) :
    ∃ X : Set ℂ, IsCompact X ∧ Robust r X ∧
      ∀ Y, Robust r Y → Y ⊆ closedBall 0 R → volume X ≤ volume Y := by
  have hn : (univ : Set (Choices R)).Nonempty :=
    ⟨fun _ => (1,⟨0,mem_closedBall_self hR⟩),mem_univ _⟩
  obtain ⟨p,_,hp⟩ := LowerSemicontinuousOn.exists_isMinOn hn isCompact_univ
    ((expense_lsc r R).lowerSemicontinuousOn _)
  refine ⟨_,(centers_compact p).add (box_compact r),compact_robust p r,?_⟩
  intro Y hy hY
  obtain ⟨q,hq⟩ := expense_of_cover hy hY hr
  have h : expense r p ≤ expense r q := hp (mem_univ q)
  exact (closing_cost (centers_compact p) hr).trans
    ((measure_mono (interior_closure r (centers p))).trans (h.trans hq))

end ThickGrid
end

/-
## Attainment at positive clearance

One fixed support bound suffices at all precisions for a given r in (0,1].
An upper comparison to any feasible area loses at most (1 + 2⁻ⁿ)², even
when r is irrational. Hence a compact minimizer among bounded placements
is globally optimal.
-/

noncomputable section
namespace ThickGrid
open MeasureTheory Metric Filter
open scoped Pointwise Topology
variable {T m K n : ℕ} {r : ℝ}

lemma bracket (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ T : ℕ, ∀ n : ℕ, ∃ m K : ℕ, width n ≤ K ∧ K+16 ≤ m ∧ m ≤ T*K ∧
      ((K:ℝ)-16)*δ m ≤ r ∧ r ≤ ((K:ℝ)+16)*δ m := by
  obtain ⟨T,hT⟩ := exists_nat_gt (2/r)
  refine ⟨T,fun n => ?_⟩
  let m := T * width n
  let K := ⌈r*m⌉₊ - 16
  have hh : 2*width n ≤ ⌈r*m⌉₊ := by
    have h₁ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hr).mp hT).le
      (show (0:ℝ) ≤ width n by positivity)
    have h₂ : (2:ℝ)*width n ≤ r*m := by
      rw [show (m:ℝ) = (T:ℝ)*width n by simp [m]]
      nlinarith
    exact_mod_cast h₂.trans (Nat.le_ceil _)
  have hw := width_ge n
  have hk : width n ≤ K := by unfold K; omega
  have he : K+16 = ⌈r*m⌉₊ := by unfold K; omega
  have hm : K+16 ≤ m := he ▸ (Nat.ceil_le.mpr (mul_le_of_le_one_left
    (by positivity : (0:ℝ) ≤ m) hr'))
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he' : (K:ℝ)+16 = (⌈r*m⌉₊:ℝ) := by exact_mod_cast he
  refine ⟨m,K,hk,hm,Nat.mul_le_mul_left T hk,?_,?_⟩
  · rw [δ,mul_one_div,div_le_iff₀ hm']
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ r*m)]
  rw [δ,mul_one_div,le_div_iff₀ hm',he']
  exact Nat.le_ceil _

def loss (n : ℕ) := ENNReal.ofReal ((1+1/(2:ℝ)^n)^2)

lemma compare_supported (hk : width n ≤ K) (hm : K+16 ≤ m) (ht : m ≤ T*K)
    (hl : ((K:ℝ)-16)*δ m ≤ r) (hu : r ≤ ((K:ℝ)+16)*δ m)
    {Y : Set ℂ} (hy : Robust r Y) :
    ∃ X : Set ℂ, Robust r X ∧ X ⊆ closedBall 0 (2*(4*side T)) ∧
      volume X ≤ loss n * volume Y := by
  let d := ((K:ℝ)+16)/(K-16)
  have h₀ := (width_ge n).trans hk
  have h₁ : (256:ℝ) ≤ K := by exact_mod_cast h₀
  have h₂ : 0 < (K:ℝ)-16 := by linarith
  have hd : 1 ≤ d := (one_le_div h₂).mpr (by linarith)
  have hd' : d ≤ 2 := (div_le_iff₀ h₂).mpr (by linarith)
  have hd₀ : 0 ≤ d := by linarith
  have hr : d^2 ≤ 1+1/(2:ℝ)^n := by
    unfold d
    have h := (Rat.cast_le (K := ℝ)).mpr (width_ratio hk)
    push_cast at h
    exact h
  have he : d*(((K:ℝ)-16)*δ m) = ((K:ℝ)+16)*δ m := by
    rw [← mul_assoc,div_mul_cancel₀ _ h₂.ne']
  obtain ⟨X,_,hb,hx,hv⟩ := supported_score (by omega) hm ht
  have hX := hx.dilate hd
  have hY := (hy.mono hl).dilate hd
  rw [he] at hX hY
  refine ⟨_,hX.mono hu,support_scale hb hd hd',?_⟩
  have hv' : volume X ≤ volume (d • Y) := by
    rw [hv]
    exact score_lower (by omega) hY
  calc
    _ = ENNReal.ofReal (d^2) * volume X := by
      rw [Measure.addHaar_smul_of_nonneg volume hd₀,Complex.finrank_real_complex]
    _ ≤ ENNReal.ofReal (d^2) * volume (d • Y) := mul_le_mul_of_nonneg_left hv' bot_le
    _ = ENNReal.ofReal ((d^2)^2) * volume Y := by
      rw [Measure.addHaar_smul_of_nonneg volume hd₀,Complex.finrank_real_complex,pow_two (d^2),
        ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sq_nonneg _) hr 2)) bot_le

lemma loss_limit (v : ENNReal) : Tendsto (fun n => loss n * v) atTop (𝓝 v) := by
  have h₁ : Tendsto (fun n => 1/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h₂ : Tendsto loss atTop (𝓝 1) := by
    unfold loss
    simpa only [add_zero,one_pow,ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal (((tendsto_const_nhds (x := (1:ℝ))).add h₁).pow 2)
  simpa only [one_mul] using ENNReal.Tendsto.mul_const (b := v) h₂ (.inl one_ne_zero)

theorem attained (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ X : Set ℂ, IsCompact X ∧ Robust r X ∧ ∀ Y, Robust r Y → volume X ≤ volume Y := by
  obtain ⟨T,hT⟩ := bracket hr hr'
  obtain ⟨X,hc,hx,hmin⟩ := bounded_minimizer hr (by positivity : (0:ℝ) ≤ 2*(4*side T))
  refine ⟨X,hc,hx,?_⟩
  intro Y hy
  apply ge_of_tendsto' (loss_limit (volume Y))
  intro n
  obtain ⟨m,K,hk,hm,ht,hl,hu⟩ := hT n
  obtain ⟨Z,hz,hb,hv⟩ := compare_supported hk hm ht hl hu hy
  exact (hmin Z hz hb).trans hv

end ThickGrid
end

/-
## Every open cover has a positive uniform clearance

This is where compactness of the path family is needed. Openness by itself
would give clearance only after fixing the path and its placement.
-/

noncomputable section
namespace ThickGrid
open MeasureTheory Metric

abbrev Path := BoundedContinuousFunction T ℂ

def family : Set Path := {f | LipschitzWith 1 f ∧ f first = 0}

lemma family_compact : IsCompact family := by
  apply BoundedContinuousFunction.arzela_ascoli₂ (closedBall 0 1) (isCompact_closedBall _ _)
  · have h : Continuous (fun f : Path => (f : T → ℂ)) :=
      continuous_pi fun t => continuous_eval_const t
    exact ((isClosed_setOfPred_lipschitzWith 1).preimage h).inter
      (isClosed_eq (continuous_eval_const first) continuous_const)
  · intro f t hf
    have h := anchored_bound hf.1 t
    rw [hf.2,sub_zero] at h
    rwa [mem_closedBall,dist_zero_right]
  apply Metric.equicontinuous_of_continuity_modulus id Filter.tendsto_id
  intro s t f
  simpa only [NNReal.coe_one,one_mul,id_eq] using f.property.1.dist_le_mul s t

lemma Near.dist_le {x y : ℂ} {r : ℝ} (h : Near r x y) : dist x y ≤ 2*r := by
  rw [dist_eq_norm,two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add h.1 h.2)

lemma local_placement {Y : Set ℂ} (ho : IsOpen Y) (hu : Universal Y) (g : ↥family) :
    ∃ r : ℝ, 0 < r ∧ ∀ f ∈ ball g.val r, ∃ (a : Circle) (b : ℂ),
    ∀ t z, Near r z ((a:ℂ)*f t+b) → z ∈ Y := by
  obtain ⟨a,b,hab⟩ := hu g.val g.property.1
  have hc : Continuous (fun t => (a:ℂ) * g.val t + b) := by fun_prop
  obtain ⟨d,hd,hh⟩ := (isCompact_range hc).exists_thickening_subset_open ho
    (Set.range_subset_iff.mpr hab)
  refine ⟨d/4,by positivity,fun f hf => ⟨a,b,?_⟩⟩
  intro t z hz
  apply hh
  refine mem_thickening_iff.mpr ⟨_,⟨t,rfl⟩,?_⟩
  have ht := (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt (mem_ball.mp hf)
  have he : dist ((a:ℂ)*f t+b) ((a:ℂ)*g.val t+b) < d/4 := by
    rwa [dist_add_right,dist_eq_norm,← mul_sub,norm_mul,Circle.norm_coe,one_mul,← dist_eq_norm]
  exact (dist_triangle _ _ _).trans_lt ((add_le_add hz.dist_le he.le).trans_lt (by linarith))

lemma finite_positive {ι : Type*} (r : ι → ℝ) (h : ∀ i, 0 < r i) (s : Finset ι) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ s, t ≤ r i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨t,ht,hs⟩ := ih
    refine ⟨min t (r i),lt_min ht (h i),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact min_le_right _ _
    exact (min_le_left _ _).trans (hs j hj)

theorem clearance {Y : Set ℂ} (ho : IsOpen Y) (hu : Universal Y) : ∃ t, 0 < t ∧ Robust t Y := by
  choose r hr hplace using local_placement ho hu
  obtain ⟨s,hs⟩ := family_compact.elim_finite_subcover (fun g : ↥family => ball g.val (r g))
    (fun _ => isOpen_ball) (fun f hf => Set.mem_iUnion.mpr ⟨⟨f,hf⟩,mem_ball_self (hr _)⟩)
  obtain ⟨t,ht,hts⟩ := finite_positive r hr s
  refine ⟨t,ht,?_⟩
  intro f hf
  let q : Path := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => f x-f first,hf.continuous.sub continuous_const⟩
  have hq : q ∈ family := by
    refine ⟨LipschitzWith.of_dist_le_mul fun x y => ?_,sub_self _⟩
    change dist (f x-f first) (f y-f first) ≤ _
    rw [dist_sub_right]
    exact hf.dist_le_mul x y
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp (hs hq)
  obtain ⟨hg,hqg⟩ := Set.mem_iUnion.mp hg
  obtain ⟨a,b,hab⟩ := hplace g q hqg
  refine ⟨a,b-(a:ℂ)*f first,?_⟩
  intro x z hz
  apply hab x z
  change Near _ z ((a:ℂ)*(f x-f first)+b)
  rw [show (a:ℂ)*(f x-f first)+b = (a:ℂ)*f x+(b-(a:ℂ)*f first) by ring]
  exact hz.mono (hts g hg)

end ThickGrid
end

/-
## The unrestricted endpoint

The positive-clearance estimates do not assume any modulus at zero.
Use a summable series of decreases of the running rational upper bound.
-/

namespace ThickGrid
open MeasureTheory Finset Filter
open scoped Topology

def resolution (n : ℕ) := (n+2)*width n
def sample (n : ℕ) := score (resolution n) (width n)

def best : ℕ → ℚ
  | 0 => 16
  | n+1 => min (best n) (sample n)

def saving (n : ℕ) := best n - best (n+1)

lemma best_anti : Antitone best :=
  antitone_nat_of_succ_le fun n => by rw [best]; exact min_le_left _ _

lemma best_nonneg (n : ℕ) : 0 ≤ best n := by
  induction n with
  | zero => rw [best]; norm_num
  | succ n ih => rw [best]; exact le_min ih (score_nonneg _ _)

lemma saving_nonneg (n : ℕ) : 0 ≤ saving n := sub_nonneg.mpr (best_anti (Nat.le_succ _))

lemma telescoping (n : ℕ) :
    ∑ i ∈ range n, (saving i : ℝ) = 16 - (best n : ℝ) := by
  simp only [saving,Rat.cast_sub]
  rw [sum_range_sub' (fun j => (best j:ℝ)),best,Rat.cast_ofNat]

lemma summable_saving : Summable (fun i => (saving i : ℝ)) := by
  apply summable_of_sum_range_le (c := 16)
  · intro i
    exact_mod_cast saving_nonneg i
  intro n
  rw [telescoping]
  exact sub_le_self _ (by exact_mod_cast best_nonneg n)

noncomputable def value := ENNReal.ofReal (16 - ∑' n, (saving n : ℝ))

lemma limiting : Tendsto (fun n => ENNReal.ofReal (best n)) atTop (𝓝 value) := by
  apply ENNReal.tendsto_ofReal
  have h := (tendsto_const_nhds (x := (16:ℝ))).sub summable_saving.hasSum.tendsto_sum_nat
  simpa only [telescoping,sub_sub_cancel] using h

lemma value_le_sample (n : ℕ) : value ≤ ENNReal.ofReal (sample n) := by
  apply le_of_tendsto limiting
  filter_upwards [eventually_ge_atTop (n+1)] with k hk
  apply ENNReal.ofReal_le_ofReal
  apply Rat.cast_le.mpr
  exact (best_anti hk).trans (by rw [best]; exact min_le_right _ _)

lemma resolution_ge (n : ℕ) : width n+16 ≤ resolution n :=
  scale_ok (by have := width_ge n; omega) (by omega)

lemma small_enough {t : ℝ} (ht : 0 < t) :
    ∃ n, ((width n:ℝ)+16)*δ (resolution n) ≤ t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / t)
  have hw : (16:ℝ) ≤ width n := by
    exact_mod_cast (show 16 ≤ width n by have := width_ge n; omega)
  have hw' : (0:ℝ) < width n := by linarith
  refine ⟨n,?_⟩
  rw [δ,resolution,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_one_div,div_le_iff₀
    (by positivity)]
  have h : 2 ≤ t*((n:ℝ)+2) := by linarith [(div_lt_iff₀ ht).mp hn]
  rw [← mul_assoc]
  exact (show (width n:ℝ)+16 ≤ 2*width n by linarith).trans
    (mul_le_mul_of_nonneg_right h hw'.le)

lemma value_lower {X : Set Plane} (hX : X ∈ MoserWorm.WormCovers) : value ≤ volume X := by
  by_contra! h
  have h' : volume (iso ⁻¹' X) < value := by
    rw [iso.measurePreserving.measure_preimage hX.1.nullMeasurableSet]
    exact h
  obtain ⟨Y,hY,ho,hy⟩ := Set.exists_isOpen_lt_of_lt _ _ h'
  have hu : Universal Y := by
    intro f hf
    obtain ⟨a,b,ha⟩ := transport_in hX f hf
    exact ⟨a,b,fun t => hY (ha t)⟩
  obtain ⟨t,ht,hr⟩ := clearance ho hu
  obtain ⟨n,hn⟩ := small_enough ht
  have hm := resolution_ge n
  exact hy.not_ge ((value_le_sample n).trans (score_lower (by omega) (hr.mono hn)))

def areas := {v | ∃ X ∈ MoserWorm.WormCovers, volume X = v}

lemma area_of_cover {X : Set ℂ} (hm : MeasurableSet X) (h : Universal X) : volume X ∈ areas :=
  ⟨_,transport_out h hm,iso.symm.measurePreserving.measure_preimage hm.nullMeasurableSet⟩

lemma sample_area (n : ℕ) : ENNReal.ofReal (sample n) ∈ areas := by
  have hk : 16 ≤ width n := by have := width_ge n; omega
  have hm := resolution_ge n
  obtain ⟨X,hX,h,hv⟩ := score_upper hk hm
  have h' : (16:ℝ) ≤ width n := by exact_mod_cast hk
  rw [sample,← hv]
  exact area_of_cover hX (h.universal (mul_nonneg (sub_nonneg.mpr h')
    (δ_pos (by omega)).le))

lemma best_area (n : ℕ) : ENNReal.ofReal (best n) ∈ areas := by
  induction n with
  | zero =>
    rw [best,Rat.cast_ofNat,← square_area]
    exact area_of_cover square_meas (square_robust.universal (by norm_num))
  | succ n ih =>
    rw [best]
    rcases le_total (best n) (sample n) with h|h
    · rwa [min_eq_left h]
    rw [min_eq_right h]
    exact sample_area n

theorem glb : IsGLB areas value := by
  constructor
  · rintro v ⟨X,hX,rfl⟩
    exact value_lower hX
  intro v hv
  exact ge_of_tendsto' limiting fun n => hv (best_area n)

end ThickGrid

noncomputable def OMA.answer : ENNReal :=
  ENNReal.ofReal (16 - ∑' n, (ThickGrid.saving n : ℝ))

theorem OMA.solution : MoserWorm.mosers_worm_problem.answer = OMA.answer →
    type_of% @MoserWorm.mosers_worm_problem := by
  intro h
  rw [h]
  exact ThickGrid.glb
