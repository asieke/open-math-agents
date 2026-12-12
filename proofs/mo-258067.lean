import OMAStatements.S_mo_258067

/-!
# A closed determinant test for the optimal pole of a projection

Source https://mathoverflow.net/questions/258067

The regular triangulation method is classical, see De Loera, Rambau and
Santos, *Triangulations* (2010). For real algebraic sampling and elimination
see Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry* (2006).
For a different Möbius optimization problem see Bern and Eppstein,
https://arxiv.org/abs/cs/0101006. The simplex change of variables also
appears in the formal volume calculation for mo-233960.

Here we use a finite grid of heights, prove coverage up to null sets,
clear all denominators using unit directions, and keep the tangent data
in the compactification. A boundary solution can only arise for a
rank-deficient family. A finite chord construction then removes the pole.
-/

open MeasureTheory Set Matrix OMA.S_mo_258067
namespace Stereo
noncomputable section
variable {d m : ℕ}

theorem idx_mem (B : Block d m) (k : Fin d) : idx B k ∈ B.val :=
  (orderBlock B k).property

theorem idx_exists {B : Block d m} {j : Fin m} (hj : j ∈ B.val) :
    ∃ k, idx B k = j := by
  obtain ⟨k,hk⟩ := (orderBlock B).surjective ⟨j,hj⟩
  exact ⟨k, congrArg Subtype.val hk⟩

theorem idx_inj (B : Block d m) : Function.Injective (idx B) :=
  fun _ _ he => (orderBlock B).injective (Subtype.ext he)

theorem block_sum {R : Type} [AddCommMonoid R] (B : Block d m) (f : Fin m → R) :
    ∑ k, f (idx B k) = ∑ j ∈ B.val, f j := by
  rw [← Finset.sum_attach B.val f]
  exact (orderBlock B).sum_comp (fun j => f j.val)

theorem block_prod (B : Block d m) (f : Fin m → ℝ) :
    ∏ k, f (idx B k) = ∏ j ∈ B.val, f j := by
  rw [← Finset.prod_attach B.val f]
  exact (orderBlock B).prod_comp (fun j => f j.val)

def generic (x : Rays d m) (w : V m) : Prop :=
  ∀ (B : Block d m), (cols x B).det ≠ 0 → ∀ j ∉ B.val, margin x w B j ≠ 0

theorem recover_height {x : Rays d m} {B : Block d m} {j : Fin m}
    (hd : (cols x B).det ≠ 0) (hj : j ∉ B.val) {g u : Grid d m}
    (hg : margin x (weights g) B j = 0) (hu : margin x (weights u) B j = 0)
    (he : ∀ i, i ≠ j → g i = u i) : g = u := by
  funext i
  by_cases hi : i = j
  · subst i
    have hc (k : Fin d) : weights g (idx B k) = weights u (idx B k) := by
      have hn : idx B k ≠ j := fun he' => hj (he' ▸ idx_mem B k)
      unfold weights
      rw [he _ hn]
    simp only [margin, mul_eq_zero, hd, false_or, sub_eq_zero, hc] at hg hu
    have hw : weights g j = weights u j := mul_left_cancel₀ hd (hg.trans hu.symm)
    unfold weights at hw
    exact Fin.ext (Nat.cast_injective (R := ℝ) hw)
  · exact he i hi

/-- Each failed genericity condition determines one coordinate from the
others. Encode a bad grid point together with an extra arbitrary digit by
the failed test and the point with that coordinate overwritten. -/
theorem generic_grid (x : Rays d m) : ∃ g : Grid d m, generic x (weights g) := by
  classical
  by_contra! h
  have hex (g : Grid d m) : ∃ p : Block d m × Fin m,
      (cols x p.1).det ≠ 0 ∧ p.2 ∉ p.1.val ∧ margin x (weights g) p.1 p.2 = 0 := by
    have hh := h g
    unfold generic at hh
    push Not at hh
    obtain ⟨B, hd, j, hj, he⟩ := hh
    exact ⟨(B,j),hd,hj,he⟩
  choose bad hb using hex
  let enc : Grid d m × Fin (width d m) → (Block d m × Fin m) × Grid d m :=
    fun a => (bad a.1, Function.update a.1 (bad a.1).2 a.2)
  have hi : Function.Injective enc := by
    rintro ⟨g,k⟩ ⟨u,l⟩ he
    obtain ⟨hp,hu⟩ := Prod.mk.inj he
    change bad g = bad u at hp
    change Function.update g (bad g).2 k = Function.update u (bad u).2 l at hu
    rw [← hp] at hu
    have hk : k = l := by simpa using congrFun hu (bad g).2
    have hh := hb u
    rw [← hp] at hh
    have hg := recover_height (hb g).1 (hb g).2.1 (hb g).2.2 hh.2.2
      (fun i hn => by simpa only [Function.update_of_ne hn] using congrFun hu i)
    exact Prod.ext hg hk
  have hc := Fintype.card_le_of_injective enc hi
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  have hw : Fintype.card (Block d m) * m < width d m := Nat.lt_succ_self _
  exact (Nat.mul_lt_mul_of_pos_right hw (Fintype.card_pos (α := Grid d m))).not_ge
    (by rwa [mul_comm (width d m)])

end

/-! ## Cramer interpolation and strict lower faces -/

noncomputable section
variable {d m : ℕ} {x : Rays d m} {w : V m} {B : Block d m}

theorem col_apply (B : Block d m) (k : Fin d) : (cols x B).col k = x (idx B k) := rfl

theorem cols_mul (x : Rays d m) (B : Block d m) (a : V d) :
    (cols x B) *ᵥ a = ∑ k, (a k) • x (idx B k) := by
  ext i
  simp only [mulVec, dotProduct, cols, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem cols_nz (h : LinearIndependent ℝ fun k => x (idx B k)) :
    (cols x B).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  rw [linearIndependent_iff_injective_fintypeLinearCombination] at h
  intro a b he
  apply h
  simp only [Fintype.linearCombination_apply, ← cols_mul]
  exact he

def coord (x : Rays d m) (B : Block d m) : V d →ₗ[ℝ] V d :=
  (cols x B).det⁻¹ • (cols x B).cramer

theorem recover_coord (hd : (cols x B).det ≠ 0) (z : V d) :
    ∑ k, coord x B z k • x (idx B k) = z := by
  rw [← cols_mul]
  simp only [coord, LinearMap.smul_apply, Matrix.mulVec_smul, Matrix.mulVec_cramer,
    inv_smul_smul₀ hd]

theorem coord_col (hd : (cols x B).det ≠ 0) (k : Fin d) :
    coord x B (x (idx B k)) = Pi.single k 1 := by
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det (cols x B)).mpr (isUnit_iff_ne_zero.mpr hd))
  rw [mulVec_single_one, col_apply, cols_mul, recover_coord hd]

def plane (x : Rays d m) (w : V m) (B : Block d m) : V d →ₗ[ℝ] ℝ :=
  (Fintype.linearCombination ℝ (fun k => w (idx B k))).comp (coord x B)

theorem plane_apply (x : Rays d m) (w : V m) (B : Block d m) (z : V d) :
    plane x w B z = ∑ k, coord x B z k * w (idx B k) := by
  simp only [plane, LinearMap.comp_apply, Fintype.linearCombination_apply, smul_eq_mul]

theorem plane_on (hd : (cols x B).det ≠ 0) {i : Fin m} (hi : i ∈ B.val) :
    plane x w B (x i) = w i := by
  obtain ⟨k,rfl⟩ := idx_exists hi
  simp [plane, coord_col hd]

theorem margin_eq (hd : (cols x B).det ≠ 0) (j : Fin m) :
    margin x w B j = (cols x B).det ^ 2 * (w j - plane x w B (x j)) := by
  rw [plane_apply, margin]
  simp only [coord, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  field_simp

theorem plane_off (h : eligible x w B) {i : Fin m} (hi : i ∉ B.val) :
    plane x w B (x i) < w i := by
  have hm := h.2 i hi
  rw [margin_eq h.1] at hm
  exact sub_pos.mp (pos_of_mul_pos_right hm (sq_nonneg _))

theorem plane_le (h : eligible x w B) (i : Fin m) :
    plane x w B (x i) ≤ w i := by
  by_cases hi : i ∈ B.val
  · exact (plane_on h.1 hi).le
  · exact (plane_off h hi).le

theorem good_plane (hg : generic x w) (hd : (cols x B).det ≠ 0)
    (hc : ∀ j ∉ B.val, plane x w B (x j) ≤ w j) : eligible x w B := by
  refine ⟨hd, fun j hj => ?_⟩
  apply lt_of_le_of_ne _ (hg _ hd _ hj).symm
  rw [margin_eq hd]
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hc _ hj))

theorem test_block (hd : (cols x B).det ≠ 0) :
    ∃ g : Grid d m, eligible x (weights g) B := by
  by_cases hm : m = 0
  · subst m
    exact ⟨fun i => Fin.elim0 i, hd, fun i => Fin.elim0 i⟩
  have hp : 0 < Fintype.card (Block d m) := Fintype.card_pos_iff.mpr ⟨B⟩
  have hw : 1 < width d m := Nat.succ_lt_succ (Nat.mul_pos hp (Nat.pos_of_ne_zero hm))
  let g : Grid d m := fun i => if i ∈ B.val then 0 else ⟨1,hw⟩
  have hg (k : Fin d) : weights g (idx B k) = 0 := by simp [weights, g, idx_mem]
  refine ⟨g,hd,fun j hj => ?_⟩
  have hj' : weights g j = 1 := by simp [weights,g,hj]
  simp only [margin, hg, hj', mul_zero, Finset.sum_const_zero, sub_zero, mul_one]
  exact mul_self_pos.mpr hd

end

/-! ## Pyramids and determinant scaling -/

noncomputable section
variable {d m : ℕ}

def small (m : ℕ) : Set (V m) := {a | (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1}
def pyramid (y : Rays d m) := convexHull ℝ (insert (0 : V d) (range y))
def standard (d : ℕ) : ℝ := volume.real (small d)

theorem compact_small (m : ℕ) : IsCompact (small m) := by
  have hc : IsClosed (small m) := by
    have h0 : IsClosed {a : V m | ∀ i, 0 ≤ a i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact h0.inter (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  apply (isCompact_Icc : IsCompact (Icc (0 : V m) 1)).of_isClosed_subset hc
  intro a ha
  exact ⟨ha.1, fun i => (Finset.single_le_sum (f := a) (fun j _ => ha.1 j)
    (Finset.mem_univ i)).trans ha.2⟩

theorem standard_pos (d : ℕ) : 0 < standard d := by
  let U := {a : V d | (∀ i, 0 < a i) ∧ ∑ i, a i < 1}
  have ho : IsOpen U := by
    have hp : IsOpen {a : V d | ∀ i, 0 < a i} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    exact hp.inter (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hn : U.Nonempty := by
    refine ⟨fun _ => 1 / ((d : ℝ) + 1), fun _ => by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    linarith
  have hs : U ⊆ small d := fun _ h => ⟨fun i => (h.1 i).le, h.2.le⟩
  exact ENNReal.toReal_pos (ne_of_gt ((ho.measure_pos volume hn).trans_le (measure_mono hs)))
    (compact_small d).measure_lt_top.ne

theorem volumeUnit_pos (hd : 2 ≤ d) : 0 < volumeUnit d := by
  have h : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact mul_pos (mul_pos h (by positivity)) (standard_pos d)

theorem compact_pyramid (y : Rays d m) : IsCompact (pyramid y) :=
  ((finite_range y).insert 0).isCompact_convexHull ℝ

theorem hull_eq_simplex {ι : Type} [Fintype ι] (v : ι → V d) :
    convexHull ℝ (range v) =
      (fun a : ι → ℝ => ∑ i, a i • v i) '' stdSimplex ℝ ι := by
  classical
  let f := Fintype.linearCombination ℝ v
  have h : f '' range (fun i : ι => Pi.single i (1 : ℝ)) = range v := by
    rw [← Set.range_comp]
    apply congrArg Set.range
    funext i
    simp [f, Fintype.linearCombination_apply_single]
  rw [← h, ← LinearMap.image_convexHull, convexHull_rangle_single_eq_stdSimplex]
  congr 1

theorem pyramid_eq_image (y : Rays d m) :
    pyramid y = (fun a : V m => ∑ i, a i • y i) '' small m := by
  let v : Option (Fin m) → V d := fun i => i.elim 0 y
  have hr : range v = insert 0 (range y) := Option.range_elim 0 y
  rw [pyramid, ← hr, hull_eq_simplex]
  ext z
  constructor
  · rintro ⟨a,⟨ha,hs⟩,rfl⟩
    rw [Fintype.sum_option] at hs
    exact ⟨fun i => a (some i), ⟨fun i => ha _, by linarith [ha none]⟩,
      by simp [Fintype.sum_option, v]⟩
  · rintro ⟨a,⟨ha,hs⟩,rfl⟩
    refine ⟨fun i => i.elim (1 - ∑ i, a i) a, ⟨?_,?_⟩, ?_⟩
    · intro i
      cases i with
      | none => exact sub_nonneg.mpr hs
      | some i => exact ha i
    · simp [Fintype.sum_option]
    · simp [Fintype.sum_option, v]

theorem pyramid_square (y : Rays d d) :
    volume.real (pyramid y) = |(Matrix.of fun i k => y k i).det| * standard d := by
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k => y k i
  have he : pyramid y = (Matrix.toLin' A) '' small d := by
    rw [pyramid_eq_image]
    congr 1
    funext a
    ext i
    simp only [Matrix.toLin'_apply, mulVec, dotProduct, A, of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he, measureReal_def, Measure.addHaar_image_linearMap, LinearMap.det_toLin',
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

end

/-! ## Almost disjoint cells -/

noncomputable section
variable {d m : ℕ} {x : Rays d m} {w h : V m} {B C : Block d m}

def scaled (x : Rays d m) (h : V m) : Rays d m := fun i => (h i)⁻¹ • x i

def cell (x : Rays d m) (h : V m) (B : Block d m) :=
  pyramid (fun k => scaled x h (idx B k))

theorem cell_subset (x : Rays d m) (h : V m) (B : Block d m) :
    cell x h B ⊆ pyramid (scaled x h) := by
  apply convexHull_mono
  exact insert_subset_insert (range_comp_subset_range (idx B) (scaled x h))

theorem cell_volume (hh : ∀ i, 0 < h i) (x : Rays d m) (B : Block d m) :
    volume.real (cell x h B) * (∏ i, h i) = mass x h B * standard d := by
  rw [cell, pyramid_square]
  have he : (Matrix.of fun i k => scaled x h (idx B k) i).det =
      (∏ i ∈ B.val, h i)⁻¹ * (cols x B).det := by
    rw [← block_prod B h, ← Finset.prod_inv_distrib]
    exact Matrix.det_mul_row (fun k => (h (idx B k))⁻¹) (cols x B)
  have hp : 0 < ∏ i ∈ B.val, h i := Finset.prod_pos fun i _ => hh i
  rw [he, abs_mul, abs_inv, abs_of_pos hp, ← Finset.prod_mul_prod_compl B.val, mass]
  field_simp

theorem plane_cell (hh : ∀ i, 0 < h i) (hb : eligible x w B) (hc : eligible x w C)
    {z : V d} (hz : z ∈ cell x h B) : plane x w C z ≤ plane x w B z := by
  unfold cell at hz
  rw [pyramid_eq_image] at hz
  obtain ⟨a,ha,rfl⟩ := hz
  rw [map_sum, map_sum]
  apply Finset.sum_le_sum
  intro k _
  simp only [scaled, map_smul, smul_eq_mul, plane_on hb.1 (idx_mem B k)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (plane_le hc _) (inv_pos.mpr (hh _)).le) (ha.1 k)

theorem separated (hb : eligible x w B) (hc : eligible x w C) (hne : B ≠ C) :
    LinearMap.ker (plane x w B - plane x w C) ≠ ⊤ := by
  have hn : ¬ B.val ⊆ C.val := by
    intro hi
    exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hi
      (C.property.trans B.property.symm).le))
  obtain ⟨i,hb',hc'⟩ := Finset.not_subset.mp hn
  intro he
  have hz : x i ∈ LinearMap.ker (plane x w B - plane x w C) := he.symm ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, plane_on hb.1 hb'] at hz
  exact (plane_off hc hc').ne' hz

theorem cell_disjoint (hh : ∀ i, 0 < h i) (hb : eligible x w B) (hc : eligible x w C)
    (hne : B ≠ C) : AEDisjoint volume (cell x h B) (cell x h C) := by
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ (separated hb hc hne))
  intro z hz
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr
    (le_antisymm (plane_cell hh hc hb hz.2) (plane_cell hh hb hc hz.1)))

def patch (x : Rays d m) (h : V m) (F : Finset (Block d m)) :=
  ⋃ B ∈ F, cell x h B

theorem patch_subset (x : Rays d m) (h : V m) (F : Finset (Block d m)) :
    patch x h F ⊆ pyramid (scaled x h) :=
  iUnion₂_subset fun B _ => cell_subset x h B

theorem patch_volume (hh : ∀ i, 0 < h i) {F : Finset (Block d m)}
    (he : ∀ B ∈ F, eligible x w B) :
    volume.real (patch x h F) * (∏ i, h i) = (∑ B ∈ F, mass x h B) * standard d := by
  have hd : (F : Set (Block d m)).Pairwise (Function.onFun (AEDisjoint volume) (cell x h)) :=
    fun a ha b hb hn => cell_disjoint hh (he a ha) (he b hb) hn
  rw [patch, measureReal_biUnion_finset₀ hd
    (fun _ _ => (compact_pyramid _).measurableSet.nullMeasurableSet)
    (fun _ _ => (compact_pyramid _).measure_lt_top.ne), Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun B _ => cell_volume hh x B

end

/-! ## The minimum lifting cost -/

noncomputable section
variable {d m : ℕ} {x : Rays d m} {w h a : V m} {s z : V d}

def mix (x : Rays d m) := Fintype.linearCombination ℝ x
def price (w : V m) := Fintype.linearCombination ℝ w
def supp (a : V m) : Finset (Fin m) := Finset.univ.filter (fun i => a i ≠ 0)

@[simp] theorem mem_supp {i : Fin m} : i ∈ supp a ↔ a i ≠ 0 := by simp [supp]

theorem mix_apply (x : Rays d m) (a : V m) : mix x a = ∑ i, a i • x i :=
  Fintype.linearCombination_apply _ _ _

theorem price_apply (w a : V m) : price w a = ∑ i, a i * w i :=
  Fintype.linearCombination_apply _ _ _

theorem price_dot (hs : ∀ i, s ⬝ᵥ x i = -h i) (a : V m) :
    price h a = -(s ⬝ᵥ mix x a) := by
  simp only [mix_apply, dotProduct_sum, dotProduct_smul, hs, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib, neg_neg, price_apply]

theorem pyramid_repr (hh : ∀ i, 0 < h i) (hz : z ∈ pyramid (scaled x h)) :
    ∃ a : V m, 0 ≤ a ∧ mix x a = z ∧ price h a ≤ 1 := by
  rw [pyramid_eq_image] at hz
  obtain ⟨u,⟨hu,hu'⟩,rfl⟩ := hz
  refine ⟨fun i => u i * (h i)⁻¹, fun i => mul_nonneg (hu i) (inv_pos.mpr (hh i)).le,
    ?_,?_⟩
  · simp only [mix_apply, scaled, mul_smul]
  · simp only [price_apply, mul_assoc, inv_mul_cancel₀ (hh _).ne', mul_one]
    exact hu'

def optimal (x : Rays d m) (w : V m) (z : V d) (a : V m) : Prop :=
  0 ≤ a ∧ mix x a = z ∧ ∀ b, 0 ≤ b → mix x b = z → price w a ≤ price w b

def sparse (x : Rays d m) (w : V m) (z : V d) (a : V m) : Prop :=
  optimal x w z a ∧ ∀ b, optimal x w z b → (supp a).card ≤ (supp b).card

theorem has_optimal (hh : ∀ i, 0 < h i) (hs : ∀ i, s ⬝ᵥ x i = -h i)
    (hz : z ∈ pyramid (scaled x h)) (w : V m) : ∃ a, optimal x w z a := by
  let S := {a : V m | 0 ≤ a ∧ mix x a = z}
  obtain ⟨a,ha,he,hc⟩ := pyramid_repr hh hz
  have hS : IsClosed S :=
    (isClosed_Ici (a := (0 : V m))).inter
      (isClosed_eq (mix x).continuous_of_finiteDimensional continuous_const)
  have hsub : S ⊆ Icc (0 : V m) (fun i => (h i)⁻¹) := by
    intro b hb
    have hprice : price h b ≤ 1 := by
      rw [price_dot hs, hb.2, ← he, ← price_dot hs]
      exact hc
    refine ⟨hb.1, fun i => ?_⟩
    change b i ≤ (h i)⁻¹
    rw [← one_div, le_div_iff₀ (hh i)]
    rw [price_apply] at hprice
    exact (Finset.single_le_sum (f := fun j => b j * h j)
      (fun j _ => mul_nonneg (hb.1 j) (hh j).le) (Finset.mem_univ i)).trans hprice
  have hcmp := isCompact_Icc.of_isClosed_subset hS hsub
  obtain ⟨b,hb,hm⟩ := hcmp.exists_isMinOn ⟨a,ha,he⟩
    (price w).continuous_of_finiteDimensional.continuousOn
  exact ⟨b, hb.1,hb.2, fun _ hu hv => hm ⟨hu,hv⟩⟩

theorem has_sparse (hh : ∀ i, 0 < h i) (hs : ∀ i, s ⬝ᵥ x i = -h i)
    (hz : z ∈ pyramid (scaled x h)) (w : V m) : ∃ a, sparse x w z a := by
  classical
  have hex : ∃ n, ∃ a, optimal x w z a ∧ (supp a).card = n := by
    obtain ⟨a,he⟩ := has_optimal hh hs hz w
    exact ⟨_,a,he,rfl⟩
  obtain ⟨a,ha,he⟩ := Nat.find_spec hex
  exact ⟨a,ha, fun b hb => he.le.trans (Nat.find_min' hex ⟨b,hb,rfl⟩)⟩

end

/-! ## Independence of a sparsest minimizer -/

noncomputable section
variable {d m : ℕ} {x : Rays d m} {w a v : V m} {z : V d}

/-- Move to the first coefficient that hits zero, if one decreases. -/
theorem move (ha : 0 ≤ a) (hv : ∀ i, a i = 0 → 0 ≤ v i) :
    ∃ t : ℝ, 0 < t ∧ 0 ≤ a + t • v ∧
      ((∃ i, v i < 0) → ∃ i, a i ≠ 0 ∧ (a + t • v) i = 0) := by
  by_cases h : ∃ i, v i < 0
  · let F := Finset.univ.filter (fun i => v i < 0)
    have hn : F.Nonempty := by
      obtain ⟨i,hi⟩ := h
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨i,hi,hm⟩ := F.exists_min_image (fun j => a j / (-v j)) hn
    have hi' := (Finset.mem_filter.mp hi).2
    have hai : 0 < a i := (ha i).lt_of_ne (fun e => hi'.not_ge (hv i e.symm))
    have ht : 0 < a i / (-v i) := div_pos hai (neg_pos.mpr hi')
    refine ⟨_,ht,?_,fun _ => ⟨i,hai.ne',?_⟩⟩
    · intro j
      change 0 ≤ a j + a i / (-v i) * v j
      rcases lt_or_ge (v j) 0 with hj | hj
      · have hq := (le_div_iff₀ (neg_pos.mpr hj)).mp
          (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
        linarith
      · exact add_nonneg (ha j) (mul_nonneg ht.le hj)
    · change a i + a i / (-v i) * v i = 0
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hi'.ne, add_neg_cancel]
  · push Not at h
    exact ⟨1,one_pos,fun i => by simpa using add_nonneg (ha i) (h i),
      fun he => (he.elim fun j hj => (hj.not_ge (h j)).elim)⟩

theorem price_tangent (ho : optimal x w z a) (hz : mix x v = 0)
    (hv : ∀ i, a i = 0 → 0 ≤ v i) : 0 ≤ price w v := by
  obtain ⟨t,ht,ha,_⟩ := move ho.1 hv
  have he : mix x (a + t • v) = z := by simp [ho.2.1, hz]
  have hp := ho.2.2 _ ha he
  rw [map_add, map_smul, smul_eq_mul] at hp
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * price w v) ht

theorem no_drop (hs : sparse x w z a) (hz : mix x v = 0)
    (hv : ∀ i, a i = 0 → v i = 0) : ∀ i, 0 ≤ v i := by
  have hp := price_tangent hs.1 hz (fun i h => (hv i h).ge)
  have hn := price_tangent hs.1 (v := -v) (by rw [map_neg, hz, neg_zero])
    (fun i h => by simp [hv i h])
  rw [map_neg, neg_nonneg] at hn
  have he : price w v = 0 := le_antisymm hn hp
  intro i
  by_contra! hi
  obtain ⟨t,_,ht,hd⟩ := move hs.1.1 (fun i h => (hv i h).ge)
  have hopt : optimal x w z (a + t • v) := by
    refine ⟨ht, by simp [hs.1.2.1, hz], ?_⟩
    intro b hb hb'
    simpa [he] using hs.1.2.2 b hb hb'
  obtain ⟨j,hj,hj'⟩ := hd ⟨i,hi⟩
  have hsub : supp (a + t • v) ⊆ supp a := by
    intro k hk
    rw [mem_supp] at hk ⊢
    exact fun he => hk (by simp [he, hv k he])
  have hss : supp (a + t • v) ⊂ supp a := (Finset.ssubset_iff_of_subset hsub).mpr
    ⟨j, mem_supp.mpr hj, fun h => mem_supp.mp h hj'⟩
  exact (Finset.card_lt_card hss).not_ge (hs.2 _ hopt)

theorem sparse_independent (hs : sparse x w z a) :
    LinearIndependent ℝ (fun i : ↥(supp a) => x i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  let v : V m := fun j => if hj : j ∈ supp a then g ⟨j,hj⟩ else 0
  have ho (j : Fin m) (hj : j ∉ supp a) : v j = 0 := dif_neg hj
  have hv (j : Fin m) (hj : a j = 0) : v j = 0 := ho j (by simp [hj])
  have hz : mix x v = 0 := by
    rw [mix_apply, ← Finset.sum_subset (Finset.subset_univ (supp a))
      (fun j _ hn => by rw [ho j hn, zero_smul]), ← Finset.sum_attach]
    calc
      _ = ∑ i : ↥(supp a), g i • x i.val := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show v j.val = g j from dif_pos j.property]
      _ = 0 := hg
  have hp := no_drop hs hz hv i
  have hn := no_drop hs (v := -v) (by rw [map_neg,hz,neg_zero])
    (fun j hj => by simp [hv j hj]) i
  have he : v i = 0 := le_antisymm (neg_nonneg.mp hn) hp
  exact (show v i.val = g i from dif_pos i.property).symm.trans he

end

/-! ## Coverage away from proper subspaces -/

noncomputable section
variable {d m : ℕ} {x : Rays d m} {w a h : V m} {z s : V d} {B : Block d m}

theorem mix_support (x : Rays d m) (a : V m) :
    mix x a = ∑ i ∈ supp a, a i • x i := by
  rw [mix_apply]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    simp only [mem_supp, not_not] at hi
    rw [hi,zero_smul]

theorem price_support (w a : V m) :
    price w a = ∑ i ∈ supp a, a i * w i := by
  rw [price_apply]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    simp only [mem_supp, not_not] at hi
    rw [hi,zero_mul]

theorem supported_cell (hh : ∀ i, 0 < h i) (he : B.val = supp a)
    (ha : 0 ≤ a) (hc : price h a ≤ 1) :
    mix x a ∈ cell x h B := by
  rw [cell, pyramid_eq_image]
  refine ⟨fun k => a (idx B k) * h (idx B k),
    ⟨fun k => mul_nonneg (ha _) (hh _).le, ?_⟩, ?_⟩
  · rw [block_sum B (fun i => a i * h i), he, ← price_support]
    exact hc
  · rw [mix_support, ← he, ← block_sum B (fun i => a i • x i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [scaled, smul_smul, mul_assoc, mul_inv_cancel₀ (hh _).ne', mul_one]

theorem supported_block (hs : sparse x w z a) (he : B.val = supp a) :
    (cols x B).det ≠ 0 := by
  have hu : LinearIndependent ℝ (fun i : ↥B.val => x i.val) := by
    rw [he]
    exact sparse_independent hs
  exact cols_nz (hu.comp (orderBlock B) (orderBlock B).injective)

def exchange (x : Rays d m) (B : Block d m) (j : Fin m) : V m :=
  Pi.single j 1 - ∑ k, Pi.single (idx B k) (coord x B (x j) k)

theorem exchange_zero (hd : (cols x B).det ≠ 0) (j : Fin m) :
    mix x (exchange x B j) = 0 := by
  unfold exchange mix
  rw [map_sub, map_sum]
  simp only [Fintype.linearCombination_apply_single, one_smul, recover_coord hd, sub_self]

theorem exchange_price (x : Rays d m) (w : V m) (B : Block d m) (j : Fin m) :
    price w (exchange x B j) = w j - plane x w B (x j) := by
  unfold exchange price
  rw [map_sub, map_sum]
  simp only [Fintype.linearCombination_apply_single, one_mul, plane_apply, smul_eq_mul]

theorem exchange_outside (j i : Fin m) (hi : i ∉ B.val) :
    0 ≤ exchange x B j i := by
  have hn (k : Fin d) : i ≠ idx B k := fun e => hi (e.symm ▸ idx_mem B k)
  simp only [exchange, Pi.sub_apply, Finset.sum_apply, Pi.single_apply, if_neg (hn _),
    Finset.sum_const_zero, sub_zero]
  split <;> simp

theorem supported_eligible (hs : sparse x w z a) (hg : generic x w) (he : B.val = supp a) :
    eligible x w B := by
  have hd := supported_block hs he
  apply good_plane hg hd
  intro j _
  have hp := price_tangent hs.1 (exchange_zero hd j)
    (fun i hi => exchange_outside j i (by simp [he,hi]))
  rw [exchange_price] at hp
  exact sub_nonneg.mp hp

def subspace (x : Rays d m) (S : Finset (Fin m)) :=
  Submodule.span ℝ (x '' (S : Set (Fin m)))

theorem full_size {S : Finset (Fin m)}
    (hi : LinearIndependent ℝ (fun i : ↥S => x i.val)) (ht : subspace x S = ⊤) :
    S.card = d := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe] at hi
  unfold subspace at ht
  rw [image_eq_range] at ht
  change S.card = Module.finrank ℝ ↥(Submodule.span ℝ (range fun i : ↥S => x i.val)) at hi
  change Submodule.span ℝ (range fun i : ↥S => x i.val) = ⊤ at ht
  rw [ht] at hi
  simpa [V] using hi

theorem mix_mem_space (x : Rays d m) (a : V m) : mix x a ∈ subspace x (supp a) := by
  rw [mix_support]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)

theorem typical (x : Rays d m) :
    ∀ᵐ z ∂volume, ∀ S : Finset (Fin m), z ∈ subspace x S → subspace x S = ⊤ := by
  apply ae_all_iff.mpr
  intro S
  by_cases hs : subspace x S = ⊤
  · exact Filter.Eventually.of_forall fun _ _ => hs
  · have hn : ∀ᵐ z ∂volume, z ∉ subspace x S := by
      rw [ae_iff]
      simpa using Measure.addHaar_submodule volume (subspace x S) hs
    exact hn.mono fun _ hn' hz => (hn' hz).elim

end

/-! ## The exact volume test -/

noncomputable section
variable {d m : ℕ} {x : Rays d m} {w h : V m} {s : V d}

theorem patch_full (hh : ∀ i, 0 < h i) (hs : ∀ i, s ⬝ᵥ x i = -h i) (hg : generic x w) :
    ∃ F : Finset (Block d m), (∀ B ∈ F, eligible x w B) ∧
      volume.real (patch x h F) = volume.real (pyramid (scaled x h)) := by
  classical
  let F := Finset.univ.filter (eligible x w)
  refine ⟨F,fun _ he => (Finset.mem_filter.mp he).2, measureReal_congr ?_⟩
  filter_upwards [typical x] with z hz
  apply propext
  refine ⟨fun he => patch_subset _ _ _ he, fun he => ?_⟩
  obtain ⟨a,ha⟩ := has_sparse hh hs he w
  have ht := hz (supp a) (ha.1.2.1 ▸ mix_mem_space x a)
  let B : Block d m := ⟨supp a, full_size (sparse_independent ha) ht⟩
  have hm : B ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, supported_eligible ha hg rfl⟩
  obtain ⟨u,_,hu,hc⟩ := pyramid_repr hh he
  have hp : price h a ≤ 1 := by
    rw [price_dot hs, ha.1.2.1, ← hu, ← price_dot hs]
    exact hc
  exact mem_iUnion₂.mpr ⟨B,hm,ha.1.2.1 ▸ supported_cell hh rfl ha.1.1 hp⟩

theorem patch_test (hh : ∀ i, 0 < h i) {F : Finset (Block d m)}
    (he : ∀ B ∈ F, eligible x w B) (t : ℝ) :
    ∑ B ∈ F, mass x h B ≤ t * ∏ i, h i ↔ volume.real (patch x h F) ≤ t * standard d := by
  have hp : 0 < ∏ i, h i := Finset.prod_pos fun i _ => hh i
  rw [← mul_le_mul_iff_left₀ (standard_pos d), ← patch_volume hh he, mul_right_comm t,
    mul_le_mul_iff_left₀ hp]

theorem checks_iff (hh : ∀ i, 0 < h i) (hs : ∀ i, s ⬝ᵥ x i = -h i) (t : ℝ) :
    checks x h t ↔ volume.real (pyramid (scaled x h)) ≤ t * standard d := by
  constructor
  · intro hc
    obtain ⟨g,hg⟩ := generic_grid x
    obtain ⟨F,he,hv⟩ := patch_full hh hs hg
    rw [← hv]
    exact (patch_test hh he t).mp (hc.2 g F he)
  · intro hv
    refine ⟨?_, fun g F he => (patch_test hh he t).mpr ?_⟩
    · exact nonneg_of_mul_nonneg_left (measureReal_nonneg.trans hv) (standard_pos d)
    · exact (measureReal_mono (patch_subset _ _ _) (compact_pyramid _).measure_lt_top.ne).trans hv

end

/-! ## The positive ray lengths -/

noncomputable section
variable {d m : ℕ} {x P : Rays d m} {h : V m} {s p : V d}

theorem sqnorm_nonneg (u : V d) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem unit_ne (hs : spherePoint s) : s ≠ 0 :=
  fun h => by simp [spherePoint, h] at hs

theorem unit_direction (hs : spherePoint s) (hp : spherePoint p) (hn : p ≠ s) :
    ∃ (u : V d) (r : ℝ), spherePoint u ∧ 0 < r ∧
      p - s = (2 * r) • u ∧ s ⬝ᵥ u = -r := by
  let l := Real.sqrt ((p - s) ⬝ᵥ (p - s))
  have hl : 0 < l := Real.sqrt_pos_of_pos
    ((sqnorm_nonneg _).lt_of_ne (fun h => hn (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h.symm))))
  have he : l ^ 2 = (p - s) ⬝ᵥ (p - s) := Real.sq_sqrt (sqnorm_nonneg _)
  have ha : 2 * (s ⬝ᵥ (p - s)) = -(l ^ 2) := by
    rw [he, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm p s]
    unfold spherePoint at hs hp
    rw [hs, hp]
    ring
  refine ⟨l⁻¹ • (p - s), l / 2, ?_, half_pos hl, ?_, ?_⟩
  · rw [spherePoint, smul_dotProduct, dotProduct_smul, ← he, smul_eq_mul, smul_eq_mul]
    field_simp
  · rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), smul_inv_smul₀ hl.ne']
  · rw [dotProduct_smul, smul_eq_mul]
    field_simp
    linarith

theorem positive_lift (hp : ∀ i, spherePoint (P i)) (hs : valid P s) :
    ∃ (x : Rays d m) (h : V m), liftOK P s x h ∧ ∀ i, 0 < h i := by
  choose x h hu using fun i => unit_direction hs.1 (hp i) (hs.2 i)
  exact ⟨x,h,⟨hs.1, fun i => ⟨(hu i).1, (hu i).2.1.le, (hu i).2.2⟩⟩,
    fun i => (hu i).2.1⟩

theorem lift_zero (hl : liftOK P s x h) (i : Fin m) : h i = 0 ↔ P i = s := by
  have he := (hl.2 i).2.2.1
  constructor
  · intro hi
    exact sub_eq_zero.mp (he.trans (by simp [hi]))
  · intro hi
    rw [hi, sub_self] at he
    have hz := (smul_eq_zero.mp he.symm).resolve_right (unit_ne (hl.2 i).1)
    exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

theorem ray_eq (hl : liftOK P s x h) (hh : ∀ i, 0 < h i) (i : Fin m) :
    ray s (P i) = scaled x h i := by
  have hc := congrArg (fun z => s ⬝ᵥ z) (hl.2 i).2.2.1
  change s ⬝ᵥ (P i - s) = s ⬝ᵥ ((2 * h i) • x i) at hc
  rw [dotProduct_sub, dotProduct_smul, (hl.2 i).2.2.2, smul_eq_mul,
    show s ⬝ᵥ s = 1 from hl.1] at hc
  have hd : 1 - s ⬝ᵥ P i = 2 * h i ^ 2 := by linarith
  rw [ray, scaled, hd, (hl.2 i).2.2.1, smul_smul]
  congr 1
  have := hh i
  field_simp

theorem hull_eq (hl : liftOK P s x h) (hh : ∀ i, 0 < h i) :
    hullVolume P s = (d : ℝ) * 2 ^ (d - 1) * volume.real (pyramid (scaled x h)) := by
  unfold hullVolume
  simp_rw [ray_eq hl hh]
  rfl

theorem test_valid (hd : 2 ≤ d) (hl : liftOK P s x h) (hh : ∀ i, 0 < h i) (t : ℝ) :
    checks x h t ↔ hullVolume P s ≤ t * volumeUnit d := by
  have h0 : 0 < (d : ℝ) * 2 ^ (d - 1) := by
    have : 0 < d := by omega
    positivity
  rw [checks_iff hh (fun i => (hl.2 i).2.2.2), hull_eq hl hh, volumeUnit,
    mul_left_comm t, mul_le_mul_iff_right₀ h0]
  rfl

theorem output_iff (hd : 2 ≤ d) (hp : ∀ i, spherePoint (P i)) (s : V d) (t : ℝ) :
    output P t s ↔ valid P s ∧ hullVolume P s ≤ t * volumeUnit d := by
  constructor
  · rintro ⟨x,h,hl,hh,hc⟩
    exact ⟨⟨hl.1,fun i he => (hh i).ne' ((lift_zero hl i).mpr he)⟩,
      (test_valid hd hl hh t).mp hc⟩
  · rintro ⟨hs,hv⟩
    obtain ⟨x,h,hl,hh⟩ := positive_lift hp hs
    exact ⟨x,h,hl,hh,(test_valid hd hl hh t).mpr hv⟩

end

/-! ## Rank at a missing ray length -/

noncomputable section
variable {d m : ℕ} {x P : Rays d m} {h : V m} {s : V d} {t : ℝ}

theorem through_ray (ht : Submodule.span ℝ (range x) = ⊤)
    {i : Fin m} (hi : x i ≠ 0) :
    ∃ B : Block d m, i ∈ B.val ∧ (cols x B).det ≠ 0 := by
  classical
  have hin : LinearIndepOn ℝ x {i} := (linearIndepOn_singleton_iff ℝ).mpr hi
  let S := hin.extend (subset_univ {i})
  have hs : LinearIndepOn ℝ x S := hin.linearIndepOn_extend _
  have hi' : i ∈ S := hin.subset_extend _ (mem_singleton i)
  have he : Submodule.span ℝ (x '' S) = ⊤ := by
    dsimp [S]
    rw [hin.span_image_extend_eq_span_image, image_univ, ht]
  let T := S.toFinset
  have hn : (T : Set (Fin m)) = S := coe_toFinset S
  have hl : LinearIndepOn ℝ x (T : Set (Fin m)) := by rwa [hn]
  have ht' : subspace x T = ⊤ := by rwa [subspace, hn]
  have hu : LinearIndependent ℝ (fun j : ↥T => x j.val) := hl
  let B : Block d m := ⟨T,full_size hu ht'⟩
  exact ⟨B, show i ∈ T by simpa [T], cols_nz (hu.comp (orderBlock B) (orderBlock B).injective)⟩

/-- With one missing denominator, any full-rank block through the pole
would still contribute a strictly positive mass after clearing fractions. -/
theorem boundary_rank (hp : Function.Injective P) (hl : liftOK P s x h)
    (hc : checks x h t) {i : Fin m} (hi : h i = 0) :
    Submodule.span ℝ (range x) ≠ ⊤ := by
  intro ht
  obtain ⟨B,hb,hd⟩ := through_ray ht (unit_ne (hl.2 i).1)
  obtain ⟨g,hg⟩ := test_block hd
  have hh (j : Fin m) (hj : j ∈ B.valᶜ) : 0 < h j := by
    apply (hl.2 j).2.1.lt_of_ne
    intro he
    have hji := hp (((lift_zero hl j).mp he.symm).trans ((lift_zero hl i).mp hi).symm)
    exact (Finset.mem_compl.mp hj) (hji.symm ▸ hb)
  have hm : 0 < mass x h B := mul_pos (abs_pos.mpr hd) (Finset.prod_pos hh)
  have hq := hc.2 g {B} (by simpa)
  rw [Finset.sum_singleton, Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero] at hq
  exact hm.not_ge hq

theorem hull_zero {U : Submodule ℝ (V d)} (hu : U ≠ ⊤)
    (he : ∀ i, P i - s ∈ U) : hullVolume P s = 0 := by
  have he' : insert (0 : V d) (range fun i => ray s (P i)) ⊆ (U : Set (V d)) := by
    rintro z (rfl | ⟨i,rfl⟩)
    · exact U.zero_mem
    · exact U.smul_mem _ (he i)
  have hv := measure_mono_null (convexHull_min he' U.convex)
    (Measure.addHaar_submodule volume _ hu)
  rw [hullVolume, measureReal_def, hv, ENNReal.toReal_zero, mul_zero]

theorem too_few (hp : ∀ i, spherePoint (P i)) (hm : m < d)
    (hs : valid P s) (ht : 0 ≤ t) : output P t s := by
  obtain ⟨x,h,hl,hh⟩ := positive_lift hp hs
  refine ⟨x,h,hl,hh,ht,?_⟩
  intro g F _
  have hF : F = ∅ := by
    by_contra h
    obtain ⟨B,_⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have hu := Finset.card_le_univ B.val
    rw [Fintype.card_fin, B.property] at hu
    exact hm.not_ge hu
  rw [hF, Finset.sum_empty]
  exact mul_nonneg ht (Finset.prod_pos fun i _ => hh i).le

end

/-! ## Finite recovery by chords -/

noncomputable section
variable {d m : ℕ} {x P : Rays d m} {h : V m} {s u v : V d} {t : ℝ}

def scaleAlong (s a : V d) := -2 * (s ⬝ᵥ a) / (a ⬝ᵥ a)
def chord (s a : V d) := s + scaleAlong s a • a

theorem chord_ne (h : s ⬝ᵥ u ≠ 0) : u ⬝ᵥ u ≠ 0 :=
  fun he => h (by rw [dotProduct_self_eq_zero.mp he, dotProduct_zero])

theorem chord_unit (hs : spherePoint s) (h : s ⬝ᵥ u ≠ 0) : spherePoint (chord s u) := by
  have hn := chord_ne h
  simp only [spherePoint, chord, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm u s, show s ⬝ᵥ s = 1 from hs, scaleAlong]
  field_simp
  ring

theorem chord_dot (hv : s ⬝ᵥ v = 0) (u : V d) (k : ℝ) : s ⬝ᵥ (u + k • v) = s ⬝ᵥ u := by
  rw [dotProduct_add, dotProduct_smul, hv, smul_zero, add_zero]

theorem chord_inj (hu : s ⬝ᵥ u ≠ 0) (hv : s ⬝ᵥ v = 0) (hn : v ≠ 0) :
    Function.Injective (fun k : ℝ => chord s (u + k • v)) := by
  intro i j he
  have hs := add_left_cancel he
  have hx := congrArg (fun z => s ⬝ᵥ z) hs
  rw [dotProduct_smul, dotProduct_smul, chord_dot hv, chord_dot hv, smul_eq_mul, smul_eq_mul] at hx
  have hq := mul_right_cancel₀ hu hx
  have ht : s ⬝ᵥ (u + j • v) ≠ 0 := by rwa [chord_dot hv]
  have hc : scaleAlong s (u + j • v) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) ht) (chord_ne ht)
  rw [hq] at hs
  exact (smul_left_inj hn).mp (add_left_cancel ((smul_right_inj hc).mp hs))

/-- Any m+1 distinct parameters include one safe pole. -/
theorem safe_chord (P : Rays d m) (hs : spherePoint s)
    (hu : s ⬝ᵥ u ≠ 0) (hv : s ⬝ᵥ v = 0) (hn : v ≠ 0) :
    ∃ k : Fin (m + 1), valid P (chord s (u + (k.val : ℝ) • v)) := by
  have h : ∃ k : Fin (m + 1), ∀ i, P i ≠ chord s (u + (k.val : ℝ) • v) := by
    by_contra! h
    choose j hj using h
    have hi : Function.Injective j := by
      intro a b he
      have he' := (hj a).symm.trans ((congrArg P he).trans (hj b))
      exact Fin.ext (Nat.cast_injective (R := ℝ) (chord_inj hu hv hn he'))
    simpa using Fintype.card_le_of_injective j hi
  obtain ⟨k,hk⟩ := h
  exact ⟨k, chord_unit hs (by rwa [chord_dot hv]), hk⟩

theorem safe_exists (hd : 2 ≤ d) (P : Rays d m) : ∃ s, valid P s := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hne : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  let e : V d := Pi.single i 1
  let f : V d := Pi.single j 1
  have he : spherePoint e := by simp [spherePoint, e]
  have hf : spherePoint f := by simp [spherePoint, f]
  have ho : e ⬝ᵥ f = 0 := by simp [e, f, hne.symm]
  obtain ⟨k,hk⟩ := safe_chord P he (show e ⬝ᵥ e ≠ 0 from he.trans_ne one_ne_zero) ho (unit_ne hf)
  exact ⟨_,hk⟩

theorem boundary_recovery (hd : 2 ≤ d) (hp : Function.Injective P)
    (hu : ∀ i, spherePoint (P i)) (hl : liftOK P s x h) (hc : checks x h t)
    {i : Fin m} (hi : h i = 0) : ∃ q, output P t q := by
  by_cases hm : m < d
  · obtain ⟨q,hq⟩ := safe_exists hd P
    exact ⟨q,too_few hu hm hq hc.1⟩
  have h2 : 1 < Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp h2
  obtain ⟨j,hj⟩ := exists_ne i
  have hn : h j ≠ 0 := fun hz => hj (hp (((lift_zero hl j).mp hz).trans ((lift_zero hl i).mp hi).symm))
  have ha : s ⬝ᵥ x j ≠ 0 := by rw [(hl.2 j).2.2.2]; exact neg_ne_zero.mpr hn
  have hb : s ⬝ᵥ x i = 0 := by rw [(hl.2 i).2.2.2, hi, neg_zero]
  obtain ⟨k,hk⟩ := safe_chord P hl.1 ha hb (unit_ne (hl.2 i).1)
  let q := chord s (x j + (k.val : ℝ) • x i)
  let U := Submodule.span ℝ (range x)
  have hx (l : Fin m) : x l ∈ U := Submodule.subset_span (mem_range_self _)
  have hq : q - s ∈ U := by
    rw [show q - s = scaleAlong s (x j + (k.val : ℝ) • x i) • (x j + (k.val : ℝ) • x i)
      by simp [q,chord]]
    exact U.smul_mem _ (U.add_mem (hx j) (U.smul_mem _ (hx i)))
  have he (l : Fin m) : P l - q ∈ U := by
    rw [← sub_sub_sub_cancel_right (P l) q s, (hl.2 l).2.2.1]
    exact U.sub_mem (U.smul_mem _ (hx l)) hq
  refine ⟨q,(output_iff hd hu q t).mpr ⟨hk,?_⟩⟩
  rw [hull_zero (boundary_rank hp hl hc hi) he]
  exact mul_nonneg hc.1 (volumeUnit_pos hd).le

theorem feasible_iff (hd : 2 ≤ d) (hp : Function.Injective P)
    (hu : ∀ i, spherePoint (P i)) (t : ℝ) : feasible P t ↔ ∃ q, output P t q := by
  constructor
  · rintro ⟨s,x,h,hl,hc⟩
    by_cases hh : ∀ i, 0 < h i
    · exact ⟨s,x,h,hl,hh,hc⟩
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    exact boundary_recovery hd hp hu hl hc (le_antisymm hi (hl.2 i).2.1)
  · rintro ⟨s,x,h,hl,_,hc⟩
    exact ⟨s,x,h,hl,hc⟩

end

/-! ## Closed polynomial tests -/

noncomputable section
variable {d m : ℕ} {A : Type} [TopologicalSpace A]

theorem closed_all {ι : Type} {p : A → ι → Prop}
    (hp : ∀ i, IsClosed {a | p a i}) : IsClosed {a | ∀ i, p a i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter hp

theorem open_all {ι : Type} [Finite ι] {p : A → ι → Prop}
    (hp : ∀ i, IsOpen {a | p a i}) : IsOpen {a | ∀ i, p a i} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite hp

theorem closed_imp {p q : A → Prop} (hp : IsOpen {a | p a}) (hq : IsClosed {a | q a}) :
    IsClosed {a | p a → q a} := by
  have he : {a | p a → q a} = {a | p a}ᶜ ∪ {a | q a} := by ext; simp [imp_iff_not_or]
  rw [he]
  exact hp.isClosed_compl.union hq

variable {s : A → V d} {x : A → Rays d m} {h : A → V m} {t : A → ℝ}

theorem closed_sphere (hs : Continuous s) : IsClosed {a | spherePoint (s a)} :=
  isClosed_eq (hs.dotProduct hs) continuous_const

theorem closed_lift (P : Rays d m) (hs : Continuous s) (hx : Continuous x) (hh : Continuous h) :
    IsClosed {a | liftOK P (s a) (x a) (h a)} := by
  refine (closed_sphere hs).inter (closed_all ?_)
  intro i
  have hxi : Continuous fun a => x a i := (continuous_apply i).comp hx
  have hhi : Continuous fun a => h a i := (continuous_apply i).comp hh
  exact (closed_sphere hxi).inter ((isClosed_le continuous_const hhi).inter
    ((isClosed_eq (continuous_const.sub hs) ((continuous_const.mul hhi).smul hxi)).inter
      (isClosed_eq (hs.dotProduct hxi) hhi.neg)))

theorem cont_cols (hx : Continuous x) (B : Block d m) : Continuous fun a => cols (x a) B :=
  continuous_matrix fun i k => (continuous_apply i).comp ((continuous_apply (idx B k)).comp hx)

theorem cont_margin (hx : Continuous x) (w : V m) (B : Block d m) (j : Fin m) :
    Continuous fun a => margin (x a) w B j := by
  have hc := cont_cols hx B
  have hd := hc.matrix_det
  have hj : Continuous fun a => x a j := (continuous_apply j).comp hx
  unfold margin
  simp only [cramer_apply]
  exact hd.mul ((hd.mul continuous_const).sub (continuous_finsetSum _ fun k _ =>
    ((hc.matrix_updateCol k hj).matrix_det.mul continuous_const)))

theorem open_eligible (hx : Continuous x) (w : V m) (B : Block d m) :
    IsOpen {a | eligible (x a) w B} := by
  refine (isOpen_ne_fun (cont_cols hx B).matrix_det continuous_const).inter (open_all ?_)
  intro j
  by_cases hj : j ∈ B.val
  · simp [hj]
  · simp only [hj, not_false_eq_true, true_implies]
    exact isOpen_lt continuous_const (cont_margin hx w B j)

theorem cont_mass (hx : Continuous x) (hh : Continuous h) (B : Block d m) :
    Continuous fun a => mass (x a) (h a) B :=
  (cont_cols hx B).matrix_det.abs.mul
    (continuous_finsetProd _ fun i _ => (continuous_apply i).comp hh)

theorem closed_checks (hx : Continuous x) (hh : Continuous h) (ht : Continuous t) :
    IsClosed {a | checks (x a) (h a) (t a)} := by
  refine (isClosed_le continuous_const ht).inter (closed_all fun g => closed_all fun F =>
    closed_imp (open_all ?_) (isClosed_le (continuous_finsetSum _ fun B _ => cont_mass hx hh B)
      (ht.mul (continuous_finsetProd _ fun i _ => (continuous_apply i).comp hh))))
  intro B
  by_cases hb : B ∈ F
  · simp only [hb, true_implies]
    exact open_eligible hx (weights g) B
  · simp [hb]

end

/-! ## Existence and optimality -/

noncomputable section
variable {d m : ℕ} {P x : Rays d m} {s : V d} {h : V m} {t : ℝ}

theorem unit_bounds (hs : spherePoint s) : (-1 : V d) ≤ s ∧ s ≤ 1 := by
  have hq (i : Fin d) : s i * s i ≤ 1 :=
    (Finset.single_le_sum (f := fun k => s k * s k)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)).trans_eq hs
  constructor
  · intro i
    change -1 ≤ s i
    nlinarith [hq i]
  · intro i
    change s i ≤ 1
    nlinarith [hq i]

theorem lift_upper (hu : ∀ i, spherePoint (P i)) (hl : liftOK P s x h) (i : Fin m) :
    h i ≤ 1 := by
  have hc := congrArg (fun z => z ⬝ᵥ x i) (hl.2 i).2.2.1
  change (P i - s) ⬝ᵥ x i = ((2 * h i) • x i) ⬝ᵥ x i at hc
  have hp : P i ⬝ᵥ P i = 1 := hu i
  have hx : x i ⬝ᵥ x i = 1 := (hl.2 i).1
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hx, (hl.2 i).2.2.2] at hc
  have hq := sqnorm_nonneg (P i - x i)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hp, hx, dotProduct_comm (x i)] at hq
  linarith

abbrev Box (d m : ℕ) := V d × Rays d m × V m × ℝ

def boundedSearch (P : Rays d m) (M : ℝ) : Set (Box d m) :=
  {z | liftOK P z.1 z.2.1 z.2.2.1 ∧ checks z.2.1 z.2.2.1 z.2.2.2 ∧ z.2.2.2 ≤ M}

theorem compact_search (hu : ∀ i, spherePoint (P i)) (M : ℝ) :
    IsCompact (boundedSearch P M) := by
  have hs : Continuous fun z : Box d m => z.1 := continuous_fst
  have hx : Continuous fun z : Box d m => z.2.1 := continuous_fst.comp continuous_snd
  have hh : Continuous fun z : Box d m => z.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have ht : Continuous fun z : Box d m => z.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hc : IsClosed (boundedSearch P M) := (closed_lift P hs hx hh).inter
    ((closed_checks hx hh ht).inter (isClosed_le ht continuous_const))
  apply (isCompact_Icc : IsCompact (Icc ((-1, -1, 0, 0) : Box d m) (1,1,1,M))).of_isClosed_subset hc
  rintro ⟨s,x,h,t⟩ ⟨hl,hc',ht'⟩
  exact ⟨⟨(unit_bounds hl.1).1, fun i => (unit_bounds (hl.2 i).1).1,
      fun i => (hl.2 i).2.1, hc'.1⟩,
    ⟨(unit_bounds hl.1).2, fun i => (unit_bounds (hl.2 i).1).2,
      lift_upper hu hl, ht'⟩⟩

theorem known_feasible (hd : 2 ≤ d) (hp : Function.Injective P) (hu : ∀ i, spherePoint (P i))
    (hs : valid P s) : feasible P (hullVolume P s / volumeUnit d) := by
  rw [feasible_iff hd hp hu]
  exact ⟨s, (output_iff hd hu _ _).mpr
    ⟨hs, (div_mul_cancel₀ _ (volumeUnit_pos hd).ne').symm.le⟩⟩

theorem least_feasible (hd : 2 ≤ d) (hp : Function.Injective P) (hu : ∀ i, spherePoint (P i)) :
    ∃ t, IsLeast {t | feasible P t} t := by
  obtain ⟨s,hs⟩ := safe_exists hd P
  let M := hullVolume P s / volumeUnit d
  obtain ⟨q,x,h,hl,hc⟩ := known_feasible hd hp hu hs
  have hn : (boundedSearch P M).Nonempty := ⟨(q,x,h,M), hl,hc,le_rfl⟩
  have ht : Continuous fun z : Box d m => z.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  obtain ⟨z,⟨hz,hv,hm⟩,hmin⟩ := (compact_search hu M).exists_isMinOn hn ht.continuousOn
  refine ⟨z.2.2.2, ⟨z.1,z.2.1,z.2.2.1,hz,hv⟩, ?_⟩
  rintro t ⟨q',x',h',hl',hc'⟩
  rcases le_total t M with ht' | ht'
  · exact hmin (a := (q',x',h',t)) ⟨hl',hc',ht'⟩
  · exact hm.trans ht'

theorem optimum (hd : 2 ≤ d) (hp : Function.Injective P) (hu : ∀ i, spherePoint (P i)) :
    ∃ t : ℝ, IsLeast {r | feasible P r} t ∧
      ∃ s, output P t s ∧ hullVolume P s = t * volumeUnit d ∧
        ∀ q, valid P q → hullVolume P s ≤ hullVolume P q := by
  obtain ⟨t,ht⟩ := least_feasible hd hp hu
  obtain ⟨s,hs⟩ := (feasible_iff hd hp hu t).mp ht.1
  obtain ⟨hvs,hv⟩ := (output_iff hd hu _ _).mp hs
  have h (q : V d) (hq : valid P q) : t * volumeUnit d ≤ hullVolume P q :=
    (le_div_iff₀ (volumeUnit_pos hd)).mp (ht.2 (known_feasible hd hp hu hq))
  exact ⟨t,ht,s,hs,le_antisymm hv (h _ hvs),fun q hq => hv.trans (h q hq)⟩

end
end Stereo

open Stereo

theorem OMA.solution : type_of% @OMA.S_mo_258067.main := by
  intro d m hd P hp hu
  exact ⟨volumeUnit_pos hd, output_iff hd hu, feasible_iff hd hp hu, optimum hd hp hu⟩
