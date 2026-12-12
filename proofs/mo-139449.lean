import OMAStatements.S_mo_139449

/-!
# Two-way diffusion by inward jumps and upwinding

Source: https://mathoverflow.net/questions/139449
Credit: @asieke. The source discussion points to R. Beals,
J. Math. Phys. 22 (1981), 954–960 and 24 (1983), 1932.

The sample tests use first order Taylor inequalities, with compactness
giving the reverse implication. The step uses no spectral solve.
At the poles the jumps realizing the second derivative vanish. At zero
the spatial equation is still imposed. Even when a time step is very
short, its contribution to the error estimate is controlled by clipping
to the prescribed face and keeping the row denominator in the estimate.
-/

open Set Filter Topology
open OMA.S_mo_139449

noncomputable section
namespace TwoWay

variable {x y z t s r h M N : ℝ} {g F G : Value} {b : Face} {J K : Field}

variable {D : Set ℝ} {f p q : ℝ → ℝ}

lemma first (hc : Convex ℝ D) (hx : x ∈ D) (hy : y ∈ D) (hM : 0 ≤ M)
    (hf : ∀ z ∈ D, HasDerivWithinAt f (p z) D z)
    (hp : ∀ z ∈ D, |p z - p x| ≤ M * |z-x|) :
    |f y - f x - p x * (y-x)| ≤ M * (y-x)^2 := by
  have sub := hc.segment_subset hx hy
  have e : ∀ z ∈ segment ℝ x y, HasDerivWithinAt
      (fun u => f u - p x * u) (p z - p x) (segment ℝ x y) z := by
    intro z hz
    simpa [Pi.sub_def] using ((hf z (sub hz)).sub ((hasDerivWithinAt_id z D).const_mul (p x))).mono sub
  have b : ∀ z ∈ segment ℝ x y, ‖p z - p x‖ ≤ M * ‖y-x‖ := by
    intro z hz
    rw [Real.norm_eq_abs]
    apply (hp z (sub hz)).trans
    exact mul_le_mul_of_nonneg_left (by simpa using norm_sub_le_of_mem_segment hz) hM
  have v := (convex_segment x y).norm_image_sub_le_of_norm_hasDerivWithin_le e b
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at v
  rwa [show f y - f x - p x * (y-x) = (f y-p x*y) - (f x-p x*x) by ring]

lemma second (hc : Convex ℝ D) (hx : x ∈ D) (hy : y ∈ D) (hM : 0 ≤ M)
    (hf : ∀ z ∈ D, HasDerivWithinAt f (p z) D z)
    (hp : ∀ z ∈ D, HasDerivWithinAt p (q z) D z)
    (hq : ∀ z ∈ D, |q z - q x| ≤ M * |z-x|) :
    |f y - f x - p x * (y-x) - q x/2 * (y-x)^2| ≤ M * |y-x|^3 := by
  have sub := hc.segment_subset hx hy
  have e : ∀ z ∈ segment ℝ x y, HasDerivWithinAt
      (fun u => f u - p x * u - q x/2 * (u-x)^2)
      (p z - p x - q x * (z-x)) (segment ℝ x y) z := by
    intro z hz
    have w := hasDerivWithinAt_id z D
    have g := (((hf z (sub hz)).sub (w.const_mul (p x))).sub
      (((w.sub_const x).pow 2).const_mul (q x/2))).mono sub
    convert g using 1 <;> try rfl
    norm_num
    ring
  have b : ∀ z ∈ segment ℝ x y, ‖p z - p x - q x * (z-x)‖ ≤ M * |y-x|^2 := by
    intro z hz
    rw [Real.norm_eq_abs]
    apply (first hc hx (sub hz) hM hp hq).trans
    have k : |z-x| ≤ |y-x| := by simpa using norm_sub_le_of_mem_segment hz
    rw [← sq_abs (z-x)]
    gcongr
  have v := (convex_segment x y).norm_image_sub_le_of_norm_hasDerivWithin_le e b
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← pow_succ] at v
  rwa [show f y - f x - p x * (y-x) - q x/2 * (y-x)^2 =
    (f y - p x * y - q x/2 * (y-x)^2) - (f x - p x * x - q x/2 * (x-x)^2) by ring]

lemma recover
    (h : ∀ y ∈ D, |f y - f x - r * (y-x)| ≤ M * (y-x)^2) :
    HasDerivWithinAt f r D x := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have l : Tendsto (fun y => M * |y-x|) (𝓝[D \ {x}] x) (𝓝 0) := by
    have w : Continuous (fun y : ℝ => M * |y-x|) := by fun_prop
    simpa using (w.tendsto x).mono_left (nhdsWithin_le_nhds (s := D \ {x}))
  filter_upwards [l.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with y hy hd
  have hn : y-x ≠ 0 := sub_ne_zero.mpr hd.2
  rw [Real.dist_eq, slope_def_field, div_sub' hn, abs_div]
  refine lt_of_le_of_lt ?_ hy
  rw [div_le_iff₀ (abs_pos.mpr hn), mul_assoc, ← sq, sq_abs]
  simpa [mul_comm] using h y hd.1

lemma lipX (H : Regular b g M J) (hx : x ∈ X) (ht : t ∈ T) (i : Fin 4)
    (z : ℝ) (hz : z ∈ X) : |J (z,t) i - J (x,t) i| ≤ M * |z-x| := by
  simpa using H.2.1 (x,t) (z,t) ⟨hx,ht⟩ ⟨hz,ht⟩ i

lemma firstX (H : Regular b g M J) (hM : 0 ≤ M) (hx : x ∈ X) (ht : t ∈ T) (hy : y ∈ X) :
    |J (y,t) 0 - J (x,t) 0 - J (x,t) 1 * (y-x)| ≤ M * (y-x)^2 :=
  first (p := fun z => J (z,t) 1) (convex_Icc _ _) hx hy hM
    (fun z hz => (H.2.2 z hz t ht).1) (lipX H hx ht 1)

lemma secondX (H : Regular b g M J) (hM : 0 ≤ M) (hx : x ∈ X) (ht : t ∈ T) (hy : y ∈ X) :
    |J (y,t) 0 - J (x,t) 0 - J (x,t) 1 * (y-x) - J (x,t) 2 / 2 * (y-x)^2| ≤ M * |y-x|^3 :=
  second (p := fun z => J (z,t) 1) (q := fun z => J (z,t) 2) (convex_Icc _ _) hx hy hM
    (fun z hz => (H.2.2 z hz t ht).1) (fun z hz => (H.2.2 z hz t ht).2.1) (lipX H hx ht 2)

lemma firstT (H : Regular b g M J) (hM : 0 ≤ M) (hx : x ∈ X) (ht : t ∈ T) (hs : s ∈ T) :
    |J (x,s) 0 - J (x,t) 0 - J (x,t) 3 * (s-t)| ≤ M * (s-t)^2 :=
  first (p := fun v => J (x,v) 3) (convex_Icc _ _) ht hs hM
    (fun z hz => (H.2.2 x hx z hz).2.2) (fun z hz => by
      simpa using H.2.1 (x,t) (x,z) ⟨hx,ht⟩ ⟨hx,hz⟩ 3)

lemma toLocal (H : Regular b g M J) (hM : 0 ≤ M) (p q : Pt) :
    localTest b g M p q (J p) (J q) := by
  rintro hp hq
  refine ⟨(H.1 p hp).2, H.2.1 p q hp hq, ?_, ?_⟩
  · rcases p with ⟨x,t⟩
    rcases q with ⟨z,s⟩
    rintro (e : t = s)
    subst s
    exact ⟨firstX H hM hp.1 hp.2 hq.1,
      first (p := fun a => J (a,t) 2) (convex_Icc _ _) hp.1 hq.1 hM
        (fun a ha => (H.2.2 a ha t hp.2).2.1) (lipX H hp.1 hp.2 2)⟩
  · rcases p with ⟨x,t⟩
    rcases q with ⟨z,s⟩
    rintro (e : x = z)
    subst z
    exact firstT H hM hp.1 hp.2 hq.2

lemma fromLocal (hb : ∀ p i, |J p i| ≤ M)
    (H : ∀ p q, localTest b g M p q (J p) (J q)) : Regular b g M J := by
  refine ⟨fun p hp => ⟨hb p, (H p p hp hp).1⟩,
    fun p q hp hq => (H p q hp hq).2.1, ?_⟩
  intro x hx t ht
  have hr (z : ℝ) (hz : z ∈ X) := (H (x,t) (z,t) ⟨hx,ht⟩ ⟨hz,ht⟩).2.2.1 rfl
  exact ⟨recover (M := M) (fun z hz => (hr z hz).1),
    recover (M := M) (fun z hz => (hr z hz).2),
    recover (M := M) (fun s hs => (H (x,t) (x,s) ⟨hx,ht⟩ ⟨hx,hs⟩).2.2.2 rfl)⟩

lemma closedTest (b : Face) (g : Value) (M : ℝ) (p q : Pt) :
    IsClosed {J : Field | localTest b g M p q (J p) (J q)} := by
  simp only [localTest, node, lip, ofPred_forall, ofPred_and]
  repeat' (first | (apply isClosed_iInter; intro h) | apply IsClosed.inter)
  all_goals first | exact isClosed_eq (by fun_prop) (by fun_prop)
                  | exact isClosed_le (by fun_prop) (by fun_prop)

lemma cluster (hM : 0 ≤ M) (p : Pt) (i : Fin 4) {Y : Set ℝ} (hy : IsClosed Y)
    (h : ∀ S : Finset Pt, ∀ hp : p ∈ S,
      ∃ j, passes b g M S j ∧ j ⟨p,hp⟩ i ∈ Y) :
    ∃ J, Regular b g M J ∧ J p i ∈ Y := by
  classical
  let D : Set Field := {J | ∀ p, ∀ i, J p i ∈ Icc (-M) M}
  have c : IsCompact D := isCompact_pi_infinite (fun p =>
    isCompact_pi_infinite fun i => isCompact_Icc)
  have d : IsCompact (D ∩ {J : Field | J p i ∈ Y}) :=
    c.inter_right (hy.preimage (continuous_apply_apply p i))
  let R (k : Pt × Pt) : Set Field := {J | localTest b g M k.1 k.2 (J k.1) (J k.2)}
  have a (s : Finset (Pt × Pt)) : ((D ∩ {J : Field | J p i ∈ Y}) ∩ ⋂ k ∈ s, R k).Nonempty := by
    let S := insert p (s.image Prod.fst ∪ s.image Prod.snd)
    have h0 : p ∈ S := Finset.mem_insert_self _ _
    obtain ⟨j,⟨hj,ht⟩,hw⟩ := h S h0
    let J : Field := fun p => if e : p ∈ S then j ⟨p,e⟩ else 0
    refine ⟨J, ⟨?_,?_⟩, mem_iInter.mpr fun k => mem_iInter.mpr fun hk => ?_⟩
    · intro p i
      change -M ≤ J p i ∧ J p i ≤ M
      rw [← abs_le]
      unfold J
      split
      · exact hj _ i
      · simpa using hM
    · change J p i ∈ Y
      simpa only [J, dif_pos h0] using hw
    · have hp : k.1 ∈ S := 
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))
      have hq : k.2 ∈ S := 
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
      change localTest b g M k.1 k.2 (J k.1) (J k.2)
      simpa only [J, dif_pos hp, dif_pos hq] using ht ⟨k.1,hp⟩ ⟨k.2,hq⟩
  obtain ⟨J,⟨hb,hm⟩,ht⟩ := d.inter_iInter_nonempty R (fun k => closedTest _ _ _ _ _) a
  exact ⟨J, fromLocal (J := J) (fun p i => abs_le.mpr (hb p i)) fun p q =>
    mem_iInter.mp ht (p,q), hm⟩

lemma feasibleIff (hM : 0 ≤ M) : (∃ J, Regular b g M J) ↔ feasible b g M := by
  classical
  constructor
  · rintro ⟨J,H⟩ S
    let j (p : S) : Vec := if inside p.val then J p.val else 0
    refine ⟨j, ?_, ?_⟩
    · intro p i
      unfold j
      split
      · exact (H.1 _ ‹_›).1 i
      · simpa using hM
    · intro p q hp hq
      rw [show j p = J p.val by simp [j,hp], show j q = J q.val by simp [j,hq]]
      exact toLocal H hM _ _ hp hq
  · intro h
    obtain ⟨J,H,_⟩ := cluster (g := g) (b := b) hM (0,0) 0 isClosed_univ
      (fun S _ => by obtain ⟨j,hj⟩ := h S; exact ⟨j,hj,mem_univ _⟩)
    exact ⟨J,H⟩

lemma query (hM : 0 ≤ M) {p : Pt} (_hp : inside p) (i : Fin 4) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset Pt, ∃ hp : p ∈ S, ∀ j : S → Vec, passes b g M S j →
      ∃ J, Regular b g M J ∧ |J p i - j ⟨p,hp⟩ i| < ε := by
  classical
  by_contra! bad
  let Y := {v : ℝ | ∀ J, Regular b g M J → ε ≤ |J p i - v|}
  have hY : IsClosed Y := by
    simp only [Y, ofPred_forall]
    exact isClosed_iInter fun J => isClosed_iInter fun _ => isClosed_le continuous_const
      (by fun_prop)
  obtain ⟨J,H,hJ⟩ := cluster (g := g) (b := b) hM p i hY bad
  have w : ε ≤ |J p i - J p i| := hJ J H
  simp at w
  exact he.not_ge w

lemma insideJump (hx : x ∈ X) (ha : 0 < h) (hb : h ≤ 1) :
    x + h*(1-x) ∈ X ∧ x - h*(1+x) ∈ X ∧ x - h*x ∈ X := by
  have p := hx.1
  have q := hx.2
  have a := mul_nonneg ha.le (show 0 ≤ 1-x by linarith)
  have b := mul_nonneg ha.le (show 0 ≤ 1+x by linarith)
  have c := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1-x by linarith)
  have d := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1+x by linarith)
  unfold X
  simp only [mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩

lemma addBounds {a b c d : ℝ} (p : |a| ≤ c) (q : |b| ≤ d) : |a+b| ≤ c+d :=
  (abs_add_le a b).trans (add_le_add p q)

lemma scaleBound {a b : ℝ} (hx : 0 ≤ x) (p : |a| ≤ b) : |x*a| ≤ x*b := by
  rw [abs_mul, abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left p hx

lemma spatialStable (ha : 0 < h) (hb : h ≤ 1) (hx : x ∈ X) (ht : t ∈ T) (d : close F G r) :
    |spatial h F x t - spatial h G x t| ≤ (2+2*h)*r := by
  obtain ⟨p,q,k⟩ := insideJump hx ha hb
  have g := addBounds (addBounds
    (scaleBound (show 0 ≤ 1+x by linarith [hx.1]) (d _ p _ ht))
    (scaleBound (sub_nonneg.mpr hx.2) (d _ q _ ht)))
    (scaleBound (show 0 ≤ 2*h by positivity) (d _ k _ ht))
  unfold spatial
  rw [abs_le] at g ⊢
  constructor <;> linarith only [g.1,g.2]

set_option maxHeartbeats 600000 in
lemma spatialErr (H : Regular b g M J) (hM : 0 ≤ M) (ha : 0 < h) (hb : h ≤ 1)
    (hx : x ∈ X) (ht : t ∈ T) :
    |spatial h (val J) x t - (2+2*h+h^2) * val J x t - h^2*x*J (x,t) 3| ≤ 18*M*h^3 := by
  obtain ⟨p,q,k⟩ := insideJump hx ha hb
  have a : 0 ≤ 1+x := by linarith [hx.1]
  have b := sub_nonneg.mpr hx.2
  have c : |x| ≤ 1 := abs_le.mpr hx
  have err (z : ℝ) (hz : z ∈ X) (hd : |z-x| ≤ 2*h) :
      |J (z,t) 0 - J (x,t) 0 - J (x,t) 1 * (z-x) - J (x,t) 2 / 2 * (z-x)^2| ≤ 8*M*h^3 := by
    apply (secondX H hM hx ht hz).trans
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd 3) hM]
  have u := err _ p (by rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg ha.le b)]
                        nlinarith [hx.1])
  have v := err _ q (by rw [show x-h*(1+x)-x = -(h*(1+x)) by ring, abs_neg,
                             abs_of_nonneg (mul_nonneg ha.le a)]
                        nlinarith [hx.2])
  have w := firstX H hM hx ht k
  have e : (x-h*x-x)^2 ≤ h^2 := sq_le_sq.mpr (by
    rw [show x-h*x-x = -(h*x) by ring, abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) c)
  have s := addBounds (addBounds (scaleBound a u) (scaleBound b v))
    (scaleBound (show 0 ≤ 2*h by positivity) (w.trans (mul_le_mul_of_nonneg_left e hM)))
  have eq : x * J (x,t) 3 = (1 - x^2)*J (x,t) 2 - 2*x*J (x,t) 1 - J (x,t) 0 :=
    (H.1 (x,t) ⟨hx,ht⟩).2.1
  unfold spatial val
  rw [abs_le] at s ⊢
  constructor <;> linarith only [s.1, s.2, congrArg (fun a => h^2*a) eq]

lemma lenBounds (ha : 0 < h) (x : ℝ) (ht : t ∈ T) : 0 ≤ len h x t ∧ len h x t ≤ h := by
  have e : 0 ≤ gap x t := by
    unfold gap
    split
    · exact sub_nonneg.mpr ht.2
    · exact ht.1
  unfold len
  split
  · exact ⟨ha.le,le_rfl⟩
  · exact ⟨le_min ha.le e, min_le_left _ _⟩

lemma moveIn (ha : 0 < h) (x : ℝ) (ht : t ∈ T) : move h x t ∈ T := by
  have a := (lenBounds ha x ht).1
  unfold move
  split
  · exact ht
  next he =>
    have b : len h x t ≤ gap x t := by rw [len, if_neg he]; exact min_le_right _ _
    unfold gap at b
    split
    next hn =>
      rw [if_pos hn] at b
      exact ⟨by linarith [ht.1], by linarith⟩
    next hn =>
      rw [if_neg hn] at b
      exact ⟨by linarith, by linarith [ht.2]⟩

lemma moveGap (ha : 0 < h) (x : ℝ) (ht : t ∈ T) :
    |move h x t - t| ≤ len h x t ∧ |x| * (move h x t - t) = -x * len h x t := by
  have a := (lenBounds ha x ht).1
  unfold move
  split
  next h0 => simp [h0, len, ha.le]
  next _ =>
    split
    next hn => rw [abs_of_neg hn, add_sub_cancel_left, abs_of_nonneg a]; exact ⟨le_rfl,rfl⟩
    next hn =>
      rw [abs_of_nonneg (not_lt.mp hn), show t-len h x t-t = -len h x t by ring,
        abs_neg, abs_of_nonneg a]
      exact ⟨le_rfl, by ring⟩

lemma atFace (hx : x ≠ 0) (hc : gap x t ≤ h) : inflow x (move h x t) := by
  rw [move, if_neg hx, len, if_neg hx, min_eq_right hc]
  unfold gap
  by_cases p : x < 0
  · right
    rw [if_pos p, if_pos p]
    exact ⟨p.le, by ring⟩
  · left
    rw [if_neg p, if_neg p]
    exact ⟨not_lt.mp p, by ring⟩

lemma denPos (ha : 0 < h) (x : ℝ) (ht : t ∈ T) : 0 < denom h x t := by
  unfold denom
  by_cases he : x = 0
  · rw [len, if_pos he]
    positivity
  · have a := (lenBounds ha x ht).1
    have b := abs_pos.mpr he
    positivity

def active (h x t : ℝ) := if gap x t ≤ h then 0 else |x| * h^2
def weight (h x t : ℝ) := len h x t * (2+2*h) + active h x t

lemma weightBounds (ha : 0 < h) (hx : x ∈ X) (ht : t ∈ T) :
    weight h x t ≤ len h x t * (2+3*h) ∧
    weight h x t + len h x t * h^2 ≤ denom h x t := by
  have a := (lenBounds ha x ht).1
  unfold weight active denom
  split
  · constructor <;> nlinarith [show 0 ≤ |x| * h^2 by positivity]
  next hgt =>
    have e : len h x t = h := by simp [len, min_eq_left (le_of_not_ge hgt)]
    rw [e]
    constructor <;> linarith [mul_le_mul_of_nonneg_right
      (show |x| ≤ 1 from abs_le.mpr hx) (sq_nonneg h)]

lemma factors (ha : 0 < h) : 0 < factor h ∧ factor h < 1 :=
  ⟨by unfold factor; positivity, (div_lt_one (by positivity : 0 < 2+3*h+h^2)).mpr
    (by nlinarith)⟩

lemma contraction (ha : 0 < h) (hx : x ∈ X) (ht : t ∈ T) :
    weight h x t ≤ factor h * denom h x t := by
  obtain ⟨a,b⟩ := weightBounds ha hx ht
  rw [factor, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2+3*h+h^2)]
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg h),
    mul_le_mul_of_nonneg_left b (show 0 ≤ 2+3*h by positivity)]

lemma scaledStep (g : Value) (ha : 0 < h) (F : Value) (x : ℝ) (ht : t ∈ T) :
    denom h x t * update g h F x t =
      len h x t * spatial h F x t + |x| * h^2 * traceVal g h F x t :=
  mul_div_cancel₀ _ (denPos ha x ht).ne'

lemma stability (g : Value) (ha : 0 < h) (hb : h ≤ 1) (d : close F G r)
    (hx : x ∈ X) (ht : t ∈ T) :
    denom h x t * |update g h F x t - update g h G x t| ≤ weight h x t * r := by
  have p := (lenBounds ha x ht).1
  have e : |(|x| * h^2 * (traceVal g h F x t - traceVal g h G x t))| ≤ active h x t * r := by
    unfold traceVal active
    split
    · simp
    · exact scaleBound (by positivity) (d x hx _ (moveIn ha x ht))
  have k := addBounds (scaleBound p (spatialStable ha hb hx ht d)) e
  rw [← abs_of_pos (denPos ha x ht), ← abs_mul, mul_sub, scaledStep g ha F x ht,
    scaledStep g ha G x ht]
  unfold weight
  rw [abs_le] at k ⊢
  constructor <;> linarith only [k.1,k.2]

lemma stable (g : Value) (ha : 0 < h) (hb : h ≤ 1) (hr : 0 ≤ r) (d : close F G r) :
    close (update g h F) (update g h G) (factor h * r) := by
  intro x hx t ht
  apply le_of_mul_le_mul_left _ (denPos ha x ht)
  exact (stability g ha hb d hx ht).trans
    ((mul_le_mul_of_nonneg_right (contraction ha hx ht) hr).trans_eq (by ring))

lemma temporalErr (H : Regular inflow g M J) (hM : 0 ≤ M)
    (ha : 0 < h) (hx : x ∈ X) (ht : t ∈ T) :
    |(|x| * h^2 * (traceVal g h (val J) x t - val J x t) +
      len h x t * h^2*x*J (x,t) 3)| ≤ len h x t * M * h^3 := by
  obtain ⟨p,q⟩ := lenBounds ha x ht
  have v := moveIn ha x ht
  obtain ⟨a,b⟩ := moveGap ha x ht
  have err := firstT H hM hx ht v
  have r : (move h x t - t)^2 ≤ len h x t * h := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) a 2).trans (by nlinarith)
  have e : |x| * traceVal g h (val J) x t = |x| * J (x,move h x t) 0 := by
    by_cases he : x = 0
    · simp [he]
    unfold traceVal
    split
    next hc =>
      have w : J (x,move h x t) 0 = g x (move h x t) :=
        (H.1 (x,move h x t) ⟨hx,v⟩).2.2 (atFace he hc)
      rw [w]
    · rfl
  have w := scaleBound (show 0 ≤ |x| * h^2 by positivity)
    (err.trans (mul_le_mul_of_nonneg_left r hM))
  have k := mul_le_mul_of_nonneg_right (show |x| ≤ 1 from abs_le.mpr hx)
    (show 0 ≤ len h x t * M * h^3 by positivity)
  unfold val at *
  rw [abs_le] at w ⊢
  constructor <;> linarith only [w.1,w.2,k,congrArg (fun u => h^2*u) e,
    congrArg (fun u => h^2*J (x,t) 3*u) b]

lemma residual (H : Regular inflow g M J) (hM : 0 ≤ M)
    (ha : 0 < h) (hb : h ≤ 1) (hx : x ∈ X) (ht : t ∈ T) :
    denom h x t * |update g h (val J) x t - val J x t| ≤ 19 * len h x t * M * h^3 := by
  have k := addBounds (scaleBound (lenBounds ha x ht).1 (spatialErr H hM ha hb hx ht))
    (temporalErr H hM ha hx ht)
  rw [← abs_of_pos (denPos ha x ht), ← abs_mul, mul_sub, scaledStep g ha _ x ht]
  unfold denom
  rw [abs_le] at k ⊢
  constructor <;> linarith only [k.1,k.2]

lemma accuracy (H : Regular inflow g M J) (hM : 0 ≤ M) (ha : 0 < h) (hb : h ≤ 1)
    (n : ℕ) : close (iterate g h n) (val J) (M * (factor h ^ n + 24*h)) := by
  induction n with
  | zero =>
    intro x hx t ht
    rw [iterate, zero_sub, abs_neg, pow_zero]
    exact ((H.1 (x,t) ⟨hx,ht⟩).1 0).trans (by nlinarith)
  | succ n ih =>
    intro x hx t ht
    have a := stability g ha hb ih hx ht
    have b := residual H hM ha hb hx ht
    have f := (factors ha).1
    have w := mul_le_mul_of_nonneg_right (contraction ha hx ht)
      (show 0 ≤ M * factor h ^ n by positivity)
    have v := mul_le_mul_of_nonneg_right (weightBounds ha hx ht).2
      (show 0 ≤ 24 * M * h by positivity)
    have p := (lenBounds ha x ht).1
    rw [iterate, pow_succ]
    apply le_of_mul_le_mul_left _ (denPos ha x ht)
    have e := mul_le_mul_of_nonneg_left
      (abs_sub_le (update g h (iterate g h n) x t) (update g h (val J) x t) (val J x t))
      (denPos ha x ht).le
    linarith only [a,b,v,w,e,show 0 ≤ len h x t * M * h^3 by positivity]

lemma unique (H : Regular inflow g M J) (L : Regular inflow g N K) (hM : 0 ≤ M)
    (hN : 0 ≤ N) : close (val J) (val K) 0 := by
  intro x hx t ht
  have bound (h : ℝ) (ha : 0 < h) (hb : h ≤ 1) :
      |val J x t - val K x t| ≤ (M+N) * (24*h) := by
    have e := tendsto_pow_atTop_nhds_zero_of_lt_one (factors ha).1.le (factors ha).2
    have l : Tendsto (fun n : ℕ => (M+N) * (factor h ^ n + 24*h)) atTop (𝓝 ((M+N)*(24*h))) :=
      by simpa using (e.add_const (24*h)).const_mul (M+N)
    apply ge_of_tendsto l
    filter_upwards with n
    have g1 := accuracy H hM ha hb n x hx t ht
    rw [abs_sub_comm] at g1
    have g2 := accuracy L hN ha hb n x hx t ht
    exact (abs_sub_le _ _ _).trans ((add_le_add g1 g2).trans_eq (by ring))
  have lim : Tendsto (fun h : ℝ => (M+N)*(24*h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have c : Continuous (fun h : ℝ => (M+N)*(24*h)) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with h ha hb
  exact bound h ha (le_of_lt hb)


end TwoWay
end

open TwoWay

theorem OMA.solution : type_of% @OMA.S_mo_139449.main := by
  refine ⟨fun _ _ _ hM => feasibleIff hM, fun _ _ _ hm _ hp i _ he => query hm hp i he, ?_, fun _ _ _ _ _ hm hn H L => unique H L hm hn⟩
  intro g h ha hb
  exact ⟨(factors ha).1, (factors ha).2, fun _ _ _ hr d => stable g ha hb hr d,
    fun _ hm _ H => accuracy H hm ha hb⟩
