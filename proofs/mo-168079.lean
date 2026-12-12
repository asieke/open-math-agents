import OMAStatements.S_mo_168079

/-!
# Exact minimum overlap along a circle of translations

Source https://mathoverflow.net/questions/168079

For the broader context of piecewise quadratic overlap under free
translation see Abrahamsen et al., https://arxiv.org/abs/2510.05896.
Here we minimize over a prescribed circle. Vertical integration gives
explicit terms, each with a constant number of switching tests. We use
two rational charts and a single stationary polynomial per open arc.
An identically zero stationary polynomial needs no root search since
the leftmost minimum cannot be interior to a constant arc.
-/

open MeasureTheory Set Filter OMA.S_mo_168079
open scoped Topology
namespace CircleOverlap

noncomputable section

theorem pos_sq_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_left h.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [max_eq_left (le_of_lt ht)]
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have he : (fun t : ℝ => t⁻¹ • ((max 0 (0 + t)) ^ 2 - (max 0 (0 : ℝ)) ^ 2)) =
        fun t => max 0 t := by
      funext t
      simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero, smul_eq_mul]
      rcases le_or_gt t 0 with ht | ht
      · simp [max_eq_left ht]
      · rw [max_eq_right ht.le]
        field_simp
    rw [he]
    have hc : Continuous (fun t : ℝ => max 0 t) := continuous_const.max continuous_id
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · rw [max_eq_right h.le]
    have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    simp [max_eq_right (le_of_lt ht)]

def hinge (m c x : ℝ) := max 0 (m * x + c)
def primitive (a b m c : ℝ) :=
  if m = 0 then (b - a) * max 0 c
  else (1 / (2 * m)) * ((hinge m c b) ^ 2 - (hinge m c a) ^ 2)

theorem cont_hinge (m c : ℝ) : Continuous (hinge m c) := by unfold hinge; fun_prop

theorem integrate_hinge (a b m c : ℝ) :
    ∫ x in a..b, hinge m c x = primitive a b m c := by
  by_cases hm : m = 0
  · subst m
    simp [hinge, primitive, intervalIntegral.integral_const]
  let F := fun x => (1 / (2 * m)) * (hinge m c x) ^ 2
  have hd (x : ℝ) : HasDerivAt F (hinge m c x) x := by
    have h₁ : HasDerivAt (fun t : ℝ => m * t + c) m x := by
      simpa using ((hasDerivAt_id' x).const_mul m).add_const c
    have h₂ := ((pos_sq_deriv (m * x + c)).comp x h₁).const_mul (1 / (2 * m))
    have he : (1 / (2 * m)) * (2 * hinge m c x * m) = hinge m c x := by
      field_simp
    exact he ▸ h₂
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((cont_hinge m c).intervalIntegrable _ _)]
  unfold F primitive
  rw [if_neg hm, mul_sub]

/-- Length of the intersection of two non-inverted vertical intervals. -/
theorem section_length {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    max 0 (min b d - max a c) =
    max 0 (b - c) + max 0 (a - d) - max 0 (b - d) - max 0 (a - c) := by
  rcases le_total b d with hbd | hdb <;> rcases le_total a c with hac | hca
  · rw [min_eq_left hbd, max_eq_right hac, max_eq_left (sub_nonpos.mpr (hac.trans hcd)),
      max_eq_left (sub_nonpos.mpr hbd), max_eq_left (sub_nonpos.mpr hac)]
    ring
  · rw [min_eq_left hbd, max_eq_left hca, max_eq_right (sub_nonneg.mpr hab),
      max_eq_right (sub_nonneg.mpr (hca.trans hab)), max_eq_left (sub_nonpos.mpr (hab.trans hbd)),
      max_eq_left (sub_nonpos.mpr hbd), max_eq_right (sub_nonneg.mpr hca)]
    ring
  · rw [min_eq_right hdb, max_eq_right hac, max_eq_right (sub_nonneg.mpr hcd),
      max_eq_right (sub_nonneg.mpr (hcd.trans hdb)), max_eq_left (sub_nonpos.mpr (hac.trans hcd)),
      max_eq_right (sub_nonneg.mpr hdb), max_eq_left (sub_nonpos.mpr hac)]
    ring
  · rw [min_eq_right hdb, max_eq_left hca, max_eq_right (sub_nonneg.mpr (hcd.trans hdb)),
      max_eq_right (sub_nonneg.mpr hdb), max_eq_right (sub_nonneg.mpr hca)]
    rcases le_total a d with h | h
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
      ring

/-! ## Vertical sections and Lebesgue area -/

def leftX (A B : Cell) (z : Point) := max A.l (B.l + z.1)
def rightX (A B : Cell) (z : Point) := max (leftX A B z) (min A.r (B.r + z.1))
def moved (b : Line) (z : Point) (x : ℝ) := b.y (x - z.1) + z.2
def bottomY (A B : Cell) (z : Point) (x : ℝ) := max (A.lo.y x) (moved B.lo z x)
def topY (A B : Cell) (z : Point) (x : ℝ) :=
  max (bottomY A B z x) (min (A.hi.y x) (moved B.hi z x))

def patch (A B : Cell) (z : Point) : Set Point := tile A ∩ {p | p - z ∈ tile B}

theorem span_iff {A B : Cell} {z : Point} {x : ℝ} :
    x ∈ Ioc (leftX A B z) (rightX A B z) ↔
      x ∈ Ioc A.l A.r ∧ x - z.1 ∈ Ioc B.l B.r := by
  simp only [rightX, leftX, mem_Ioc, max_lt_iff, le_max_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hl, hl'⟩, (h | ⟨hr, hr'⟩)⟩
    · rcases h with h | h <;> linarith
    · exact ⟨⟨hl, hr⟩, by linarith, by linarith⟩
  · rintro ⟨⟨hl, hr⟩, hl', hr'⟩
    exact ⟨⟨hl, by linarith⟩, Or.inr ⟨hr, by linarith⟩⟩

theorem vertical_iff {a b c d y : ℝ} :
    y ∈ Ioo (max a c) (max (max a c) (min b d)) ↔ y ∈ Ioo a b ∧ y ∈ Ioo c d := by
  rw [mem_Ioo, max_lt_iff, lt_max_iff, lt_min_iff, lt_max_iff, mem_Ioo, mem_Ioo]
  constructor
  · rintro ⟨⟨ha, hc⟩, ((h | h) | ⟨hb, hd⟩)⟩
    · exact (ha.asymm h).elim
    · exact (hc.asymm h).elim
    · exact ⟨⟨ha, hb⟩, hc, hd⟩
  · rintro ⟨⟨ha, hb⟩, hc, hd⟩
    exact ⟨⟨ha, hc⟩, Or.inr ⟨hb, hd⟩⟩

theorem patch_eq (A B : Cell) (z : Point) :
    patch A B z = regionBetween (bottomY A B z) (topY A B z)
      (Ioc (leftX A B z) (rightX A B z)) := by
  ext p
  change (p.1 ∈ Ioc A.l A.r ∧ p.2 ∈ Ioo (A.lo.y p.1) (A.hi.y p.1)) ∧
    (p.1 - z.1 ∈ Ioc B.l B.r ∧ p.2 - z.2 ∈ Ioo (B.lo.y (p.1 - z.1)) (B.hi.y (p.1 - z.1))) ↔
    p.1 ∈ Ioc (leftX A B z) (rightX A B z) ∧ p.2 ∈ Ioo (bottomY A B z p.1) (topY A B z p.1)
  unfold topY bottomY
  rw [span_iff, vertical_iff]
  simp only [moved, mem_Ioo, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  tauto

theorem bottom_cont (A B : Cell) (z : Point) : Continuous (bottomY A B z) := by
  unfold bottomY moved Line.y
  fun_prop

theorem top_cont (A B : Cell) (z : Point) : Continuous (topY A B z) := by
  unfold topY bottomY moved Line.y
  fun_prop

theorem measurable_patch (A B : Cell) (z : Point) : MeasurableSet (patch A B z) := by
  rw [patch_eq]
  exact measurableSet_regionBetween (bottom_cont _ _ _).measurable
    (top_cont _ _ _).measurable measurableSet_Ioc

theorem patch_volume (A B : Cell) (z : Point) :
    volume (patch A B z) = ENNReal.ofReal
      (∫ x in leftX A B z..rightX A B z, topY A B z x - bottomY A B z x) := by
  rw [patch_eq, Measure.volume_eq_prod,
    intervalIntegral.integral_of_le (show leftX A B z ≤ rightX A B z from le_max_left _ _)]
  exact volume_regionBetween_eq_integral (bottom_cont _ _ _).integrableOn_Ioc
    (top_cont _ _ _).integrableOn_Ioc measurableSet_Ioc (fun _ _ => le_max_left _ _)

theorem volume_real_patch (A B : Cell) (z : Point) :
    volume.real (patch A B z) =
      ∫ x in leftX A B z..rightX A B z, topY A B z x - bottomY A B z x := by
  rw [measureReal_def, patch_volume, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg (le_max_left _ _) fun _ _ =>
    sub_nonneg.mpr (le_max_left _ _)

theorem area_sum (P Q : Polygon) (z : Point) :
    overlap P Q z =
    ∑ i : Fin P.n, ∑ j : Fin Q.n, volume.real (patch (P.cell i) (Q.cell j) z) := by
  let T (k : Fin P.n × Fin Q.n) := patch (P.cell k.1) (Q.cell k.2) z
  have hd : Pairwise (Function.onFun Disjoint T) := by
    intro k l hne
    exact Set.disjoint_left.mpr fun x hk hl => hne (Prod.ext
      (by_contra fun hn => Set.disjoint_left.mp (P.disjoint _ _ hn) hk.1 hl.1)
      (by_contra fun hn => Set.disjoint_left.mp (Q.disjoint _ _ hn) hk.2 hl.2))
  have he : region P ∩ {p | p - z ∈ region Q} = ⋃ k, T k := by
    ext p
    simp only [T, region, mem_inter_iff, mem_iUnion, mem_ofPred_eq, patch]
    constructor
    · rintro ⟨⟨i, hi⟩, j, hj⟩
      exact ⟨(i, j), hi, hj⟩
    · rintro ⟨k, hi, hj⟩
      exact ⟨⟨k.1, hi⟩, k.2, hj⟩
  have hfin (k) : volume (T k) ≠ ⊤ := by
    unfold T
    rw [patch_volume]
    exact ENNReal.ofReal_ne_top
  unfold overlap
  rw [he, measureReal_iUnion_fintype hd (fun _ => measurable_patch _ _ _) hfin,
    Fintype.sum_prod_type]

/-! ## Four signed cuts per cell pair -/

def intercept (a b : Line) (z : Point) := a.b - b.b + b.m * z.1 - z.2
def gap (a b : Line) (z : Point) := hinge (a.m - b.m) (intercept a b z)
def cut (A B : Cell) (z : Point) (a b : Line) :=
  primitive (leftX A B z) (rightX A B z) (a.m - b.m) (intercept a b z)

theorem gap_eq (a b : Line) (z : Point) (x : ℝ) :
    gap a b z x = max 0 (a.y x - moved b z x) := by
  unfold gap hinge intercept moved Line.y
  congr 1
  ring

theorem patch_formula (A B : Cell) (z : Point) :
    volume.real (patch A B z) = cut A B z A.hi B.lo + cut A B z A.lo B.hi -
      cut A B z A.hi B.hi - cut A B z A.lo B.lo := by
  let L := leftX A B z
  let H := rightX A B z
  have hlh : L ≤ H := le_max_left _ _
  have hi (a b : Line) : IntervalIntegrable (gap a b z) volume L H :=
    (cont_hinge _ _).intervalIntegrable _ _
  have he (a b : Line) : (∫ x in L..H, gap a b z x) = cut A B z a b :=
    integrate_hinge _ _ _ _
  rw [volume_real_patch]
  calc
    _ = ∫ x in L..H, gap A.hi B.lo z x + gap A.lo B.hi z x -
        gap A.hi B.hi z x - gap A.lo B.lo z x := by
      rw [intervalIntegral.integral_of_le hlh, intervalIntegral.integral_of_le hlh]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      obtain ⟨ha, hb⟩ := span_iff.mp hx
      have hm : moved B.lo z x ≤ moved B.hi z x := add_le_add_left (B.ordered _ hb) _
      simp only [gap_eq, topY, bottomY]
      rw [← max_sub_sub_right, sub_self]
      exact section_length (A.ordered x ha) hm
    _ = _ := by
      rw [intervalIntegral.integral_sub (((hi _ _).add (hi _ _)).sub (hi _ _)) (hi _ _),
          intervalIntegral.integral_sub ((hi _ _).add (hi _ _)) (hi _ _),
          intervalIntegral.integral_add (hi _ _) (hi _ _), he, he, he, he]

theorem cont_cut (A B : Cell) (a b : Line) :
    Continuous (fun z => cut A B z a b) := by
  unfold cut primitive hinge leftX rightX
  by_cases h : a.m - b.m = 0
  · simp only [h, if_true, intercept, leftX]
    fun_prop
  · simp only [if_neg h, intercept, leftX]
    fun_prop

theorem cont_overlap (P Q : Polygon) : Continuous (overlap P Q) := by
  have he : overlap P Q = fun z =>
      ∑ i : Fin P.n, ∑ j : Fin Q.n, volume.real (patch (P.cell i) (Q.cell j) z) :=
    funext (area_sum P Q)
  rw [he]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  simp_rw [patch_formula]
  exact (((cont_cut _ _ _ _).add (cont_cut _ _ _ _)).sub (cont_cut _ _ _ _)).sub (cont_cut _ _ _ _)

open Polynomial

/-! ## Exact chart evaluation -/

theorem Dpos (t : ℝ) : 0 < D.eval t := by
  simp only [D, eval_add, eval_one, eval_pow, eval_X]
  positivity

theorem cont_shift (R : ℝ) : Continuous (shift R) :=
  ((U R).continuous.div D.continuous fun t => (Dpos t).ne').prodMk
    ((Y R).continuous.div D.continuous fun t => (Dpos t).ne')

def leftP (p : Piece) (t : ℝ) := upper p.l p.l' t
def rightP (p : Piece) (t : ℝ) := upper (leftP p t) (lower p.r p.r' t) t

theorem eval_upper (a b : Poly) (t : ℝ) :
    (upper a b t).eval t = max (a.eval t) (b.eval t) := by
  unfold upper
  split
  · rename_i h
    exact (max_eq_right h.le).symm
  · rename_i h
    exact (max_eq_left (le_of_not_gt h)).symm

theorem eval_lower (a b : Poly) (t : ℝ) :
    (lower a b t).eval t = min (a.eval t) (b.eval t) := by
  unfold lower
  split
  · rename_i h
    exact (min_eq_left h.le).symm
  · rename_i h
    exact (min_eq_right (le_of_not_gt h)).symm

theorem eval_positive (p : Poly) (t : ℝ) :
    (positive p t).eval t = max 0 (p.eval t) := by
  unfold positive
  split
  · rename_i h
    exact (max_eq_right h.le).symm
  · rename_i h
    rw [eval_zero, max_eq_left (le_of_not_gt h)]

theorem active_val (p : Piece) (t : ℝ) :
    (active p t).eval t = p.sign *
      primitive ((leftP p t).eval t) ((rightP p t).eval t) p.slope (p.offset.eval t) := by
  by_cases h : p.slope = 0 <;>
    simp [active, leftP, rightP, primitive, h, height, eval_positive, hinge]

theorem primitive_scale {q : ℝ} (hq : 0 < q) (a b m c : ℝ) :
    primitive (q * a) (q * b) m (q * c) = q ^ 2 * primitive a b m c := by
  have hm (x : ℝ) : max 0 (q * x) = q * max 0 x := by
    rw [mul_max_of_nonneg _ _ hq.le, mul_zero]
  have he (x : ℝ) : hinge m (q * c) (q * x) = q * hinge m c x := by
    unfold hinge
    rw [show m * (q * x) + q * c = q * (m * x + c) by ring, hm]
  unfold primitive
  split
  · rw [hm]
    ring
  · rw [he, he]
    ring

theorem component_eval (A B : Cell) (R t : ℝ) (i j : Bool) :
    (active (component R A B i j) t).eval t =
      D.eval t ^ 2 * (if i = j then (-1 : ℝ) else 1) *
        cut A B (shift R t) (if i then A.hi else A.lo) (if j then B.hi else B.lo) := by
  let a := if i then A.hi else A.lo
  let b := if j then B.hi else B.lo
  have hd := Dpos t
  have ha (x : ℝ) : x * D.eval t + (U R).eval t = D.eval t * (x + (shift R t).1) := by
    simp only [shift]
    field_simp
  have hb : (a.b - b.b) * D.eval t + b.m * (U R).eval t - (Y R).eval t =
      D.eval t * intercept a b (shift R t) := by
    simp only [intercept, shift]
    field_simp
  rw [active_val]
  simp only [leftP, rightP, eval_upper, eval_lower, component, eval_mul, eval_C,
    eval_add, eval_sub, ha B.l, ha B.r, mul_comm A.l, mul_comm A.r,
    ← mul_max_of_nonneg _ _ hd.le, ← mul_min_of_nonneg _ _ hd.le]
  rw [hb, primitive_scale hd]
  unfold cut rightX leftX
  ring

theorem chart_formula (P Q : Polygon) (R t : ℝ) :
    overlap P Q (shift R t) = (profile (parts P Q R) t).eval t / (D.eval t) ^ 2 := by
  rw [eq_div_iff (pow_ne_zero _ (Dpos t).ne'), area_sum, profile, eval_finsetSum]
  simp only [Index, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [parts, Fintype.sum_bool, component_eval, patch_formula]
  simp
  ring

/-! ## Uniform polynomial degree bounds -/

def bounded (p : Piece) : Prop :=
  (∀ x ∈ ends p, x.natDegree ≤ 2) ∧ p.offset.natDegree ≤ 2

theorem component_bounded (A B : Cell) (R : ℝ) (i j : Bool) :
    bounded (component R A B i j) := by
  have hd : D.natDegree ≤ 2 := (natDegree_add_le _ _).trans (by simp)
  have hu : (U R).natDegree ≤ 2 :=
    (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
  have hy : (Y R).natDegree ≤ 2 := (natDegree_C_mul_le _ _).trans (by simp)
  have ha (x : ℝ) : (C x * D).natDegree ≤ 2 := (natDegree_C_mul_le _ _).trans hd
  have hb (x : ℝ) : (C x * D + U R).natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le (ha x) hu)
  constructor
  · intro x hx
    simp only [ends, component, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · apply ha
    · apply ha
    · apply hb
    · apply hb
  · exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (ha _) ((natDegree_C_mul_le _ _).trans hu))) hy)

theorem height_bound {p : Piece} (hp : bounded p) {x : Poly} (hx : x ∈ ends p) :
    (height p x).natDegree ≤ 2 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (hp.1 x hx)) hp.2)

theorem tests_bound {p : Piece} (hp : bounded p) {q : Poly} (hq : q ∈ tests p) :
    q.natDegree ≤ 2 := by
  rcases Finset.mem_union.mp hq with h | h
  · obtain ⟨a,ha,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    exact (natDegree_sub_le _ _).trans (max_le (hp.1 a ha) (hp.1 b hb))
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact height_bound hp hx

theorem left_mem (p : Piece) (t : ℝ) : leftP p t ∈ ends p := by
  unfold leftP upper
  split <;> simp [ends]

theorem lower_mem (p : Piece) (t : ℝ) : lower p.r p.r' t ∈ ends p := by
  unfold lower
  split <;> simp [ends]

theorem right_mem (p : Piece) (t : ℝ) : rightP p t ∈ ends p := by
  unfold rightP upper
  split
  · exact lower_mem _ _
  · exact left_mem _ _

theorem active_bound {p : Piece} (hp : bounded p) (t : ℝ) : (active p t).natDegree ≤ 4 := by
  have ha := left_mem p t
  have hb := right_mem p t
  have hq {x : Poly} (hx : x ∈ ends p) : (positive (height p x) t).natDegree ≤ 2 := by
    unfold positive
    split
    · exact height_bound hp hx
    · simp
  have hsq {x : Poly} (hx : x ∈ ends p) : (positive (height p x) t ^ 2).natDegree ≤ 4 := by
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left 2 (hq hx)
  unfold active
  dsimp only
  apply (natDegree_C_mul_le _ _).trans
  split
  · exact natDegree_mul_le.trans (Nat.add_le_add
      ((natDegree_sub_le _ _).trans (max_le (hp.1 _ hb) (hp.1 _ ha))) (hq ha))
  · exact (natDegree_C_mul_le _ _).trans
      ((natDegree_sub_le _ _).trans (max_le (hsq hb) (hsq ha)))

/-- The prospective degree-five coefficient cancels exactly. -/
theorem station_bound {p : Poly} (hp : p.natDegree ≤ 4) : (station p).natDegree ≤ 4 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 5 := ⟨n - 5, by omega⟩
  have hd : (derivative p).natDegree ≤ 3 :=
    (natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp 1)
  rw [station, D, mul_add, mul_one, mul_assoc (C (4 : ℝ)) X p, coeff_sub,
    coeff_add, coeff_eq_zero_of_natDegree_lt (p := derivative p) (by omega),
    coeff_mul_X_pow _ 2 (k + 3), coeff_C_mul, coeff_X_mul _ (k + 4), coeff_derivative]
  cases k with
  | zero => norm_num; ring
  | succ k =>
    rw [coeff_eq_zero_of_natDegree_lt (p := p) (n := k.succ + 4) (by omega)]
    simp

variable {ι : Type} [Fintype ι] {f : ι → Piece}

theorem profile_bound (hf : ∀ i, bounded (f i)) (t : ℝ) :
    (profile f t).natDegree ≤ 4 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => active_bound (hf i) t

theorem parts_bounded (P Q : Polygon) (R : ℝ) (k : Index P Q) : bounded (parts P Q R k) :=
  component_bounded _ _ _ _ _

/-! ## Size of the candidate set -/

theorem card_rootsOf (p : Poly) : (rootsOf p).card ≤ p.natDegree :=
  p.roots.toFinset_card_le.trans (card_roots' p)

theorem card_ends (p : Piece) : (ends p).card ≤ 4 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)

theorem card_tests (p : Piece) : (tests p).card ≤ 20 := by
  have him (f : Poly → Poly) : ((ends p).image f).card ≤ 4 :=
    Finset.card_image_le.trans (card_ends p)
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add
    ((Finset.card_biUnion_le_card_mul _ _ 4 fun _ _ => him _).trans
      (Nat.mul_le_mul_right 4 (card_ends p))) (him _)

theorem card_events {p : Piece} (hp : bounded p) :
    ((tests p).biUnion rootsOf).card ≤ 40 :=
  (Finset.card_biUnion_le_card_mul _ _ 2 fun q hq =>
    (card_rootsOf q).trans (tests_bound hp hq)).trans (Nat.mul_le_mul_right 2 (card_tests p))

variable {ι : Type} [Fintype ι] {f : ι → Piece}

theorem card_breaks (hf : ∀ i, bounded (f i)) :
    (breaks f).card ≤ 2 + 40 * Fintype.card ι := by
  let T := Finset.univ.biUnion fun i => (tests (f i)).biUnion rootsOf
  have hT : T.card ≤ Fintype.card ι * 40 := by
    rw [← Finset.card_univ]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun i _ => card_events (hf i)
  have h : (breaks f).card ≤ T.card + 1 + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_filter_le _ _) 1)) 1)
  omega

theorem card_candidates (hf : ∀ i, bounded (f i)) :
    (candidates f).card ≤ 10 + 200 * Fintype.card ι := by
  have h : (candidates f).card ≤ (breaks f).card + (breaks f).card * 4 := by
    apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add_left
    apply Finset.card_biUnion_le_card_mul
    intro a _
    exact (Finset.card_filter_le _ _).trans
      ((card_rootsOf _).trans (station_bound (profile_bound hf _)))
  have := card_breaks hf
  omega

theorem card_directions (P Q : Polygon) (r : ℝ) :
    (directions P Q r).card ≤ 20 + 1600 * P.n * Q.n := by
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add
    (Finset.card_image_le.trans (card_candidates (parts_bounded P Q r)))
    (Finset.card_image_le.trans (card_candidates (parts_bounded P Q (-r))))).trans
  simp only [Index, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  exact le_of_eq (by ring)

/-! ## No change of formula between events -/

theorem positive_through {q : Poly} {a b s t : ℝ}
    (h : ∀ x ∈ Ioo a b, x ∉ rootsOf q) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hpos : 0 < q.eval s) : 0 < q.eval t := by
  by_contra! hnon
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hpos
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc (a := t) (b := s)
    q.continuous.continuousOn (mem_uIcc_of_le hnon hpos.le)
  have hx' : x ∈ Ioo a b := by
    rcases mem_uIcc.mp hx with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨ht.1.trans_le l, r.trans_lt hs.2⟩
    · exact ⟨hs.1.trans_le l, r.trans_lt ht.2⟩
  exact h x hx' (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hx0))

theorem active_agree {p : Piece} {s t : ℝ}
    (h : ∀ q ∈ tests p, 0 < q.eval s ↔ 0 < q.eval t) :
    active p s = active p t := by
  have cmp {x y : Poly} (hx : x ∈ ends p) (hy : y ∈ ends p) :
      x.eval s < y.eval s ↔ x.eval t < y.eval t := by
    have hm : y - x ∈ tests p := Finset.mem_union_left _ <|
      Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
    simpa only [eval_sub, sub_pos] using h _ hm
  have top {x y : Poly} (hx : x ∈ ends p) (hy : y ∈ ends p) : upper x y s = upper x y t := by
    simp only [upper, cmp hx hy]
  have bot {x y : Poly} (hx : x ∈ ends p) (hy : y ∈ ends p) : lower x y s = lower x y t := by
    simp only [lower, cmp hx hy]
  have pos {x : Poly} (hx : x ∈ ends p) :
      positive (height p x) s = positive (height p x) t := by
    have hm : height p x ∈ tests p :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    simp only [positive, h _ hm]
  have ha : leftP p s = leftP p t := top (by simp [ends]) (by simp [ends])
  have hb : rightP p s = rightP p t := by
    unfold rightP
    rw [ha, bot (x := p.r) (y := p.r') (by simp [ends]) (by simp [ends])]
    exact top (left_mem _ _) (lower_mem _ _)
  unfold active
  dsimp only
  rw [← leftP, ← leftP, ← rightP, ← rightP]
  rw [ha, hb, pos (left_mem p t), pos (right_mem p t)]

variable {ι : Type} [Fintype ι] {f : ι → Piece}

theorem profile_agree {a b s t : ℝ} (hsub : Ioo a b ⊆ Icc (-1) 1)
    (hgap : ∀ x ∈ Ioo a b, x ∉ breaks f) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    profile f s = profile f t := by
  refine Finset.sum_congr rfl fun i _ => active_agree ?_
  intro q hq
  have h : ∀ x ∈ Ioo a b, x ∉ rootsOf q := by
    intro x hx hr
    exact hgap x hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨q, hq, hr⟩⟩, hsub hx⟩)))
  exact ⟨positive_through h hs ht, positive_through h ht hs⟩

/-! ## Stationarity and consecutive events -/

/-- The consecutive pair that contains any non-event parameter. -/
theorem gap_of_nonmem {B : Finset ℝ} (hl : -1 ∈ B) (hr : 1 ∈ B)
    {t : ℝ} (ht : t ∈ Icc (-1) 1) (h : t ∉ B) :
    ∃ a ∈ B, t ∈ Ioo a (rightEnd B a) ∧ Ioo a (rightEnd B a) ⊆ Icc (-1) 1 ∧
      ∀ x ∈ Ioo a (rightEnd B a), x ∉ B := by
  let L := B.filter (· < t)
  have hm : -1 ∈ L := Finset.mem_filter.mpr ⟨hl, ht.1.lt_of_ne (by
    rintro rfl
    exact h hl)⟩
  have hL : L.Nonempty := ⟨-1, hm⟩
  let a := L.max' hL
  obtain ⟨ha, hat⟩ : a ∈ B ∧ a < t := Finset.mem_filter.mp (L.max'_mem hL)
  have hla : -1 ≤ a := L.le_max' _ hm
  let U := B.filter (a < ·)
  have hu : 1 ∈ U := Finset.mem_filter.mpr ⟨hr, hat.trans_le ht.2⟩
  have hU : U.Nonempty := ⟨1, hu⟩
  let b := U.min' hU
  have he : rightEnd B a = b := dif_pos hU
  obtain ⟨hb, hab⟩ : b ∈ B ∧ a < b := Finset.mem_filter.mp (U.min'_mem hU)
  have hbr : b ≤ 1 := U.min'_le _ hu
  have htb : t < b := by
    rcases lt_trichotomy t b with ht' | ht' | ht'
    · exact ht'
    · exact (h (ht' ▸ hb)).elim
    · exact (hab.not_ge (L.le_max' b (Finset.mem_filter.mpr ⟨hb, ht'⟩))).elim
  refine ⟨a, ha, ?_⟩
  rw [he]
  exact ⟨⟨hat, htb⟩, fun _ hx => ⟨hla.trans hx.1.le, hx.2.le.trans hbr⟩,
    fun x hx hB => hx.2.not_ge (U.min'_le x (Finset.mem_filter.mpr ⟨hB, hx.1⟩))⟩

def ratio (p : Poly) (t : ℝ) := p.eval t / (D.eval t) ^ 2

theorem ratio_deriv (p : Poly) (t : ℝ) :
    HasDerivAt (ratio p) ((station p).eval t / (D.eval t) ^ 3) t := by
  have hd : (derivative D).eval t = 2 * t := by
    norm_num [D]
  have h := (p.hasDerivAt t).div ((D.hasDerivAt t).pow 2) (pow_ne_zero _ (Dpos t).ne')
  have he : ((derivative p).eval t * (D.eval t) ^ 2 -
      p.eval t * (↑(2 : ℕ) * (D.eval t) ^ (2 - 1) * (derivative D).eval t)) /
        ((D.eval t) ^ 2) ^ 2 = (station p).eval t / (D.eval t) ^ 3 := by
    rw [hd, station, eval_sub, eval_mul, eval_mul, eval_mul, eval_C, eval_X]
    norm_num
    have := Dpos t
    field_simp
    ring
  rw [← he]
  exact h

theorem ratio_constant {p : Poly} (hs : station p = 0) (s t : ℝ) :
    ratio p s = ratio p t := by
  apply is_const_of_deriv_eq_zero (fun x => (ratio_deriv p x).differentiableAt) _ s t
  intro x
  rw [(ratio_deriv p x).deriv, hs, eval_zero, zero_div]

theorem least_minimum {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ t ∈ Icc (-1 : ℝ) 1, (∀ x ∈ Icc (-1 : ℝ) 1, g t ≤ g x) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, g s = g t → t ≤ s := by
  have hn : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn hn hg.continuousOn
  have hc : IsCompact (Icc (-1 : ℝ) 1 ∩ {t | g t = g x}) :=
    isCompact_Icc.inter_right (isClosed_eq hg continuous_const)
  obtain ⟨t, ⟨ht,he⟩,hl⟩ := hc.exists_isLeast ⟨x,hx,rfl⟩
  change g t = g x at he
  exact ⟨t,ht,fun _ hy => he.symm ▸ hmin hy, fun _ hy hy' => hl ⟨hy, hy'.trans he⟩⟩

/-! ## The first minimizing parameter -/

theorem min_candidate {ι : Type} [Fintype ι] (f : ι → Piece)
    {g : ℝ → ℝ} (hg : Continuous g) (he : ∀ t, g t = ratio (profile f t) t) :
    ∃ t ∈ candidates f, ∀ x ∈ Icc (-1 : ℝ) 1, g t ≤ g x := by
  obtain ⟨t,ht,hmin,hleast⟩ := least_minimum hg
  refine ⟨t,?_,hmin⟩
  by_cases hm : t ∈ breaks f
  · exact Finset.mem_union_left _ hm
  obtain ⟨a, ha, ht', hsub, hgap⟩ := gap_of_nonmem (B := breaks f)
    (by simp [breaks]) (by simp [breaks]) ht hm
  let b := rightEnd (breaks f) a
  change t ∈ Ioo a b at ht'
  let m := (a + b) / 2
  have hm' : m ∈ Ioo a b := by
    unfold m
    obtain ⟨l,r⟩ := ht'
    constructor <;> linarith
  let p := profile f m
  have heq (x : ℝ) (hx : x ∈ Ioo a b) : g x = ratio p x := by
    rw [he, profile_agree hsub hgap hx hm']
  have hloc : IsLocalMin (ratio p) t := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with x hx
    change ratio p t ≤ ratio p x
    rw [← heq t ht', ← heq x hx]
    exact hmin x (hsub hx)
  have hz := hloc.hasDerivAt_eq_zero (ratio_deriv p t)
  have hroot : (station p).eval t = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ (Dpos t).ne')
  have hs : station p ≠ 0 := by
    intro h
    obtain ⟨s,has,hst⟩ := exists_between ht'.1
    have hsm : s ∈ Ioo a b := ⟨has, hst.trans ht'.2⟩
    apply hst.not_ge
    apply hleast s (hsub hsm)
    rw [heq s hsm, heq t ht']
    exact ratio_constant h s t
  have hr : t ∈ rootsOf (station p) := Multiset.mem_toFinset.mpr ((mem_roots hs).mpr hroot)
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨a,ha,Finset.mem_filter.mpr ⟨hr,ht'⟩⟩)

theorem chart_min (P Q : Polygon) (R : ℝ) :
    ∃ t ∈ candidates (parts P Q R), ∀ x ∈ Icc (-1 : ℝ) 1,
      overlap P Q (shift R t) ≤ overlap P Q (shift R x) :=
  min_candidate (parts P Q R) ((cont_overlap P Q).comp (cont_shift R)) (chart_formula P Q R)

/-! ## Covering the whole direction circle -/

theorem shift_radius (R t : ℝ) : (shift R t).1 ^ 2 + (shift R t).2 ^ 2 = R ^ 2 := by
  simp only [shift, U, Y, eval_mul, eval_C, eval_X, eval_sub, eval_one, eval_pow]
  have hd := Dpos t
  field_simp
  simp only [D, eval_add, eval_one, eval_X, eval_pow]
  ring

theorem shift_right {r x y : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hw : x ^ 2 + y ^ 2 = r ^ 2) :
    ∃ t ∈ Icc (-1 : ℝ) 1, shift r t = (x, y) := by
  have hd : 0 < r + x := by linarith
  have hy : -r ≤ y ∧ y ≤ r := by
    constructor <;> nlinarith [sq_nonneg x]
  refine ⟨y / (r + x), ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩, ?_⟩
  apply Prod.ext
  · apply (div_eq_iff (Dpos _).ne').mpr
    simp only [U, D, eval_add, eval_mul, eval_X, eval_C, eval_sub, eval_one, eval_pow]
    field_simp
    linear_combination -(r + x) * hw
  · apply (div_eq_iff (Dpos _).ne').mpr
    simp only [Y, D, eval_add, eval_mul, eval_X, eval_C, eval_one, eval_pow]
    field_simp
    linear_combination -y * hw

theorem cover {r : ℝ} (hr : 0 < r) {w : Point} (hw : w.1 ^ 2 + w.2 ^ 2 = r ^ 2) :
    ∃ t ∈ Icc (-1 : ℝ) 1, shift r t = w ∨ shift (-r) t = w := by
  rcases le_total 0 w.1 with hx | hx
  · obtain ⟨t,ht,he⟩ := shift_right hr hx hw
    exact ⟨t,ht,Or.inl he⟩
  · obtain ⟨t,ht,he⟩ := shift_right (y := -w.2) hr (neg_nonneg.mpr hx) (by simpa using hw)
    refine ⟨t,ht,Or.inr ?_⟩
    have hn : shift (-r) t = -shift r t := by
      simp [shift, U, Y, neg_div]
    rw [hn, he]
    simp

theorem circle_min (P Q : Polygon) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ directions P Q r, z.1 ^ 2 + z.2 ^ 2 = r ^ 2 ∧
      ∀ w : Point, w.1 ^ 2 + w.2 ^ 2 = r ^ 2 → overlap P Q z ≤ overlap P Q w := by
  obtain ⟨s,hs,hmin⟩ := chart_min P Q r
  obtain ⟨t,ht,hmin'⟩ := chart_min P Q (-r)
  have hz {z : Point} (h : overlap P Q z ≤ overlap P Q (shift r s))
      (h' : overlap P Q z ≤ overlap P Q (shift (-r) t))
      (w : Point) (hw : w.1 ^ 2 + w.2 ^ 2 = r ^ 2) : overlap P Q z ≤ overlap P Q w := by
    obtain ⟨x,hx,hx' | hx'⟩ := cover hr hw
    · rw [← hx']
      exact h.trans (hmin x hx)
    · rw [← hx']
      exact h'.trans (hmin' x hx)
  rcases le_total (overlap P Q (shift r s)) (overlap P Q (shift (-r) t)) with h | h
  · exact ⟨shift r s, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs),
      shift_radius _ _, hz le_rfl h⟩
  · exact ⟨shift (-r) t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht),
      (shift_radius _ _).trans (neg_sq _), hz h le_rfl⟩

end
end CircleOverlap

open CircleOverlap

theorem OMA.solution : type_of% @OMA.S_mo_168079.main := by
  intro P Q r hr
  exact ⟨chart_formula P Q, fun R t => station_bound (profile_bound (parts_bounded P Q R) t),
    card_directions P Q r, circle_min P Q hr⟩
