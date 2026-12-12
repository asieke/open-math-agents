import OMAStatements.S_mo_3471

/-!
# Bounding the Fourier error without matching through the turning point

Source: https://mathoverflow.net/questions/3471
Credit: @asieke. See Bavinck and Grasman, TN 73/73, for classical
matched expansions. The period asymptotic used for interpretation
is stated in the source question.

The Liénard coordinate bounds the amplitude from below by following
the negative excursion for at most ρ² units of slow time. On the slow
branch two corrected clocks with opposite monotonicity bound the
inverse graph. Outside the slow branch the remaining interval is short.
Two translates of an extended antitone profile then enclose the whole
trajectory, allowing an integrated estimate uniform in frequency.
-/

open Set Real Filter Topology MeasureTheory
open OMA.S_mo_3471

noncomputable section
namespace CycleEstimate

variable {ρ P x y s t a b r : ℝ} {X V Z : ℝ → ℝ}

lemma reducedOne : reduced 1 = 0 := by norm_num [reduced]

lemma hsize : 1/2 ≤ H := by
  unfold H reduced
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma hpos : 0 < H := by linarith [hsize]

lemma reducedLower (h : 1 ≤ x) : (x-1)^2/2 ≤ reduced x := by
  unfold reduced
  linarith [log_le_sub_one_of_pos (show 0 < x by linarith)]

lemma reducedMono : StrictMonoOn reduced (Ici 1) := by
  intro x hx y hy hxy
  have hp : 0 < x := zero_lt_one.trans_le hx
  have e := log_le_sub_one_of_pos (div_pos (hp.trans hxy) hp)
  rw [log_div (hp.trans hxy).ne' hp.ne'] at e
  have k : y/x ≤ 1 + (y-x) := (div_le_iff₀ hp).mpr
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr (mem_Ici.mp hx))])
  unfold reduced
  nlinarith [sq_pos_of_pos (sub_pos.mpr hxy), mem_Ici.mp hx]

lemma reducedNear (hp : 0 < ρ) : reduced (1+ρ) ≤ 2*ρ^2 := by
  have e := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+ρ by positivity))
  rw [log_inv] at e
  have v : (1+ρ)⁻¹ ≤ 1-ρ+ρ^2 := by
    rw [← one_div, div_le_iff₀ (by positivity : 0 < 1+ρ)]
    linarith [show 0 ≤ ρ^3 by positivity]
  unfold reduced
  nlinarith

structure Shape (Z : ℝ → ℝ) : Prop where
  middle : ∀ r ∈ Ioo (0:ℝ) 1, Z r ∈ Icc (1:ℝ) 2 ∧ reduced (Z r) = H * (1-r)
  left : ∀ r ≤ 0, Z r = 4
  right : ∀ r ≥ 1, Z r = -4

lemma shapeExists : ∃ Z, Shape Z := by
  have iv (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      ∃ z ∈ Icc (1:ℝ) 2, reduced z = H*(1-r) := by
    have ct : ContinuousOn reduced (Icc 1 2) := by
      unfold reduced
      refine ContinuousOn.sub (by fun_prop) ?_
      exact continuousOn_id.log (fun x hx => (zero_lt_one.trans_le hx.1).ne')
    apply intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) ct
    rw [reducedOne]
    exact ⟨mul_nonneg hpos.le (sub_nonneg.mpr hr.2.le),
      mul_le_of_le_one_right hpos.le (by linarith [hr.1])⟩
  let Z (r : ℝ) := if r ≤ 0 then (4:ℝ) else if h : r ∈ Ioo (0:ℝ) 1 then (iv r h).choose else -4
  refine ⟨Z, ?_, fun r hr => by simp [Z,hr], ?_⟩
  · intro r hr
    simp only [Z, if_neg hr.1.not_ge, dif_pos hr]
    exact (iv r hr).choose_spec
  · intro r hr
    simp [Z,show ¬ r ≤ 0 by linarith,not_lt.mpr hr]

lemma Shape.cap (z : Shape Z) (r : ℝ) : |Z r| ≤ 4 := by
  rcases le_or_gt r 0 with h|h
  · rw [z.left r h]; norm_num
  rcases le_or_gt 1 r with k|k
  · rw [z.right r k]; norm_num
  have e := (z.middle r ⟨h,k⟩).1
  exact abs_le.mpr ⟨by linarith [e.1],by linarith [e.2]⟩

lemma Shape.mono (z : Shape Z) : Antitone Z := by
  intro x y h
  rcases le_or_gt x 0 with g|g
  · rw [z.left _ g]; exact (abs_le.mp (z.cap y)).2
  rcases le_or_gt 1 y with k|k
  · rw [z.right _ k]; exact (abs_le.mp (z.cap x)).1
  obtain ⟨a,b⟩ := z.middle x ⟨g,h.trans_lt k⟩
  obtain ⟨c,d⟩ := z.middle y ⟨g.trans_le h,k⟩
  apply (reducedMono.le_iff_le (mem_Ici.mpr c.1) (mem_Ici.mpr a.1)).mp
  rw [d,b]
  exact mul_le_mul_of_nonneg_left (by linarith) hpos.le

lemma increasing {f : ℝ → ℝ}
    (h : ∀ u ∈ Icc a b, ∃ d, HasDerivAt f d u ∧ 0 ≤ d) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro u hu
    obtain ⟨_,e,_⟩ := h u hu
    exact e.continuousAt.continuousWithinAt
  · intro u hu
    obtain ⟨_,e,_⟩ := h u (interior_subset hu)
    exact e.differentiableAt.differentiableWithinAt
  · intro u hu
    obtain ⟨_,e,l⟩ := h u (interior_subset hu)
    rwa [e.deriv]

lemma decreasing {f : ℝ → ℝ}
    (h : ∀ u ∈ Icc a b, ∃ d, HasDerivAt f d u ∧ d ≤ 0) : AntitoneOn f (Icc a b) := by
  have k : MonotoneOn (fun u => -f u) (Icc a b) := by
    apply increasing
    intro u hu
    obtain ⟨d,e,l⟩ := h u hu
    exact ⟨-d,e.neg,neg_nonneg.mpr l⟩
  exact fun _ ha _ hb hab => neg_le_neg_iff.mp (k ha hb hab)

structure Data (ρ P : ℝ) (X V : ℝ → ℝ) : Prop extends Cycle ρ P X V where
  small : ρ ≤ 1/20
  pos : 0 < ρ
  period : 0 < P
  cap : P ≤ 2

lemma Data.cont (h : Data ρ P X V) : Continuous X :=
  continuous_iff_continuousAt.mpr fun s => (h.position s).continuousAt

lemma Data.endVal (h : Data ρ P X V) : X P = -X 0 := by simpa using h.anti 0

lemma Data.falls (h : Data ρ P X V) : AntitoneOn X (Icc 0 P) :=
  decreasing (fun u hu => ⟨V u,h.position u,h.down u hu⟩)

lemma Data.range (h : Data ρ P X V) (hs : s ∈ Icc 0 P) : X s ∈ Icc (-X 0) (X 0) := by
  rw [← h.endVal]
  exact ⟨h.falls hs (right_mem_Icc.mpr h.period.le) hs.2,
    h.falls (left_mem_Icc.mpr h.period.le) hs hs.1⟩

lemma Data.hit (h : Data ρ P X V) (hx : -X 0 ≤ x) (hy : x ≤ X 0) :
    ∃ t ∈ Icc 0 P, X t = x :=
  intermediate_value_Icc' h.period.le h.cont.continuousOn ⟨by rw [h.endVal]; exact hx,hy⟩

def lienard (ρ : ℝ) (X V : ℝ → ℝ) (s : ℝ) := X s^3/3-X s + ρ^3*V s

lemma lieDer (h : Data ρ P X V) (s : ℝ) : HasDerivAt (lienard ρ X V) (-X s) s := by
  have e := h.position s
  convert ((((e.pow 3).div_const 3).fun_sub e).fun_add
    ((h.velocity s).const_mul (ρ^3))) using 1 <;> try rfl
  have p := h.pos
  norm_num
  field_simp
  ring

lemma zeroCross (h : Data ρ P X V) :
    ∃ s ∈ Icc 0 P, X s = 0 ∧ lienard ρ X V s ≤ -2/3 := by
  obtain ⟨s,hs,es⟩ := h.hit (x := 0) (by linarith [h.peak]) (by linarith [h.peak])
  obtain ⟨a,ha,ea⟩ := h.hit (x := 1) (by linarith [h.peak]) h.peak
  have k : a ≤ s := by
    by_contra! w
    linarith [h.falls hs ha w.le]
  have e : AntitoneOn (lienard ρ X V) (Icc a s) := by
    apply decreasing
    intro u hu
    have g : 0 ≤ X u := es ▸ h.falls ⟨ha.1.trans hu.1,hu.2.trans hs.2⟩ hs hu.2
    exact ⟨_,lieDer h u,neg_nonpos.mpr g⟩
  refine ⟨s,hs,es,(e (left_mem_Icc.mpr k) (right_mem_Icc.mpr k) k).trans ?_⟩
  have p := h.pos
  unfold lienard
  rw [ea]
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ ρ^3 by positivity) (h.down a ha)]

lemma fastControl (h : Data ρ P X V) (ha : X 0 ≤ 2) (hs : s ∈ Icc 0 P)
    (es : X s = 0) (ls : lienard ρ X V s ≤ -2/3)
    (ht : t ∈ Icc s P) (dt : t ≤ s + ρ^2) :
    X t + 2 - 6*ρ^2 + 3*ρ^3 * V t ≤ 0 := by
  have e : AntitoneOn (fun u => lienard ρ X V u - 2*u) (Icc s P) := by
    apply decreasing
    intro u hu
    have v := (h.range (show u ∈ Icc 0 P from ⟨hs.1.trans hu.1,hu.2⟩)).1
    exact ⟨_,(lieDer h u).fun_sub ((hasDerivAt_id' u).const_mul 2), by linarith⟩
  have v := e (left_mem_Icc.mpr hs.2) ht ht.1
  have g := h.falls hs (show t ∈ Icc 0 P from ⟨hs.1.trans ht.1,ht.2⟩) ht.1
  have w : X t^3/3 - X t + 2/3 ≥ (X t + 2)/3 := by
    have p := (h.range (show t ∈ Icc 0 P from ⟨hs.1.trans ht.1,ht.2⟩)).1
    nlinarith [mul_nonneg (show 0 ≤ X t + 2 by linarith)
      (show 0 ≤ X t^2 - 2 * X t by nlinarith)]
  unfold lienard at v ls
  linarith only [v,ls,w,dt]

lemma integratedControl (h : Data ρ P X V) (ha : X 0 ≤ 2) (hs : s ∈ Icc 0 P)
    (es : X s = 0) (ls : lienard ρ X V s ≤ -2/3) (hs' : s+ρ^2 ≤ P) :
    (X (s+ρ^2) + 2 - 6*ρ^2) * exp (1/(3*ρ)) ≤ 2 := by
  have p := h.pos
  let f (u : ℝ) := (X u + 2 - 6*ρ^2) * exp ((u-s)/(3*ρ^3))
  have dec : AntitoneOn f (Icc s (s+ρ^2)) := by
    apply decreasing
    intro u hu
    have b := fastControl h ha hs es ls (show u ∈ Icc s P from ⟨hu.1,hu.2.trans hs'⟩) hu.2
    refine ⟨_, (((h.position u).add_const 2).sub_const (6*ρ^2)).mul
      ((((hasDerivAt_id' u).sub_const s).div_const (3*ρ^3)).exp), ?_⟩
    apply le_of_mul_le_mul_left _ (show 0 < 3*ρ^3 by positivity)
    have k := mul_nonpos_of_nonpos_of_nonneg b (exp_pos ((u-s)/(3*ρ^3))).le
    field_simp
    linarith only [k]
  have hr : s ≤ s+ρ^2 := by nlinarith
  have w := dec (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr
  unfold f at w
  rw [show (s+ρ^2-s)/(3*ρ^3) = 1/(3*ρ) by field_simp; ring, es, sub_self,
    zero_div, exp_zero, mul_one] at w
  nlinarith

lemma ampLower (h : Data ρ P X V) : 2 - 42*ρ^2 ≤ X 0 := by
  rcases le_total 2 (X 0) with ha|ha
  · nlinarith
  obtain ⟨s,hs,es,ls⟩ := zeroCross h
  have p := h.pos
  rcases le_total P (s+ρ^2) with hp|hp
  · have e := fastControl h ha hs es ls (right_mem_Icc.mpr hs.2) hp
    rw [h.endVal,h.finish] at e
    nlinarith
  have k := integratedControl h ha hs es ls hp
  have b := pow_div_factorial_le_exp (1/(3*ρ)) (by positivity) 2
  rw [show ((Nat.factorial 2 : ℕ):ℝ) = 2 by norm_num] at b
  have w : 2 ≤ 36*ρ^2 * exp (1/(3*ρ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left b (show 0 ≤ 36*ρ^2 by positivity))
    field_simp
    norm_num
  have v := le_of_mul_le_mul_right (k.trans w) (exp_pos _)
  have y := h.range (show s+ρ^2 ∈ Icc 0 P from ⟨by nlinarith [hs.1],hp⟩)
  linarith [y.1]

lemma crosses (h : Data ρ P X V) : 1+ρ ≤ X 0 := by
  nlinarith [ampLower h, h.small, h.pos]

lemma slowLengthLower (h : Data ρ P X V) : H - 84*ρ^2 ≤ reduced (X 0) := by
  rcases le_total 2 (X 0) with a|a
  · have e : H ≤ reduced (X 0) := reducedMono.monotoneOn
      (show (2:ℝ) ∈ Ici 1 by norm_num) (mem_Ici.mpr h.peak) a
    nlinarith
  have g := log_le_log (zero_lt_one.trans_le h.peak) a
  unfold H reduced
  nlinarith [ampLower h, sq_nonneg (X 0 - 2)]

lemma velocityBound (h : Data ρ P X V) (ht : t ∈ Icc 0 P) (hx : 1+ρ ≤ X t) :
    -V t ≤ 1/ρ := by
  have p := h.pos
  have c : Continuous V := continuous_iff_continuousAt.mpr fun s => (h.velocity s).continuousAt
  apply image_le_of_deriv_right_lt_deriv_boundary'
    (a := 0) (b := t) (f := fun s => -V s)
    (f' := fun s => -(((1-X s^2)*V s-X s)/ρ^3))
    (B := fun _ => 1/ρ) (B' := fun _ => 0) c.neg.continuousOn
    (fun s _ => (h.velocity s).neg.hasDerivWithinAt)
    (by rw [h.start]; simp [p.le]) continuousOn_const
    (fun s _ => (hasDerivAt_const s _).hasDerivWithinAt) _ (right_mem_Icc.mpr ht.1)
  intro s hs e
  have g := hx.trans (h.falls ⟨hs.1,hs.2.le.trans ht.2⟩ ht hs.2.le)
  have k : V s = -(1/ρ) := by linarith
  rw [k]
  apply neg_neg_of_pos
  apply div_pos _ (by positivity)
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ X s by linarith)
    (show 0 ≤ X s - 1 - ρ by linarith)]

def clock (ρ : ℝ) (X V : ℝ → ℝ) (b t : ℝ) :=
  reduced (X t) + t + (ρ^3 * V t + b) / X t

lemma clockDer (h : Data ρ P X V) (hx : 0 < X t) (b : ℝ) :
    HasDerivAt (clock ρ X V b) (-((ρ^3*V t + b) * V t) / X t^2) t := by
  have u := h.position t
  have v := ((h.velocity t).const_mul (ρ^3)).add_const b
  have e := ((((u.pow 2).sub_const 1).div_const 2).fun_sub (u.log hx.ne')).fun_add
    (hasDerivAt_id' t)
  convert e.fun_add (v.fun_div u hx.ne') using 1 <;> try rfl
  have p := h.pos
  norm_num
  field_simp
  ring

lemma velocityScaled (h : Data ρ P X V) (ht : t ∈ Icc 0 P) (hx : 1+ρ ≤ X t) :
    -ρ^2 ≤ ρ^3 * V t ∧ ρ^3 * V t ≤ 0 := by
  have p := h.pos
  have a := velocityBound h ht hx
  rw [le_div_iff₀ p] at a
  refine ⟨?_,mul_nonpos_of_nonneg_of_nonpos (by positivity) (h.down t ht)⟩
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg ρ)]

lemma clockMono (h : Data ρ P X V) (ht : t ∈ Icc 0 P) (hx : 1+ρ ≤ X t) :
    AntitoneOn (clock ρ X V 0) (Icc 0 t) ∧
    MonotoneOn (clock ρ X V (ρ^2)) (Icc 0 t) := by
  have e (s : ℝ) (hs : s ∈ Icc 0 t) : s ∈ Icc 0 P := ⟨hs.1,hs.2.trans ht.2⟩
  have g (s : ℝ) (hs : s ∈ Icc 0 t) : 1+ρ ≤ X s :=
    hx.trans (h.falls (e s hs) ht hs.2)
  have p (s : ℝ) (hs : s ∈ Icc 0 t) : 0 < X s := by linarith [g s hs,h.pos]
  constructor
  · apply decreasing
    intro u hu
    refine ⟨_,clockDer h (p u hu) 0,?_⟩
    have b := (velocityScaled h (e u hu) (g u hu)).2
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (h.down u (e u hu)))) (sq_nonneg _)
  · apply increasing
    intro u hu
    refine ⟨_,clockDer h (p u hu) (ρ^2),?_⟩
    have b := (velocityScaled h (e u hu) (g u hu)).1
    exact div_nonneg (neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (h.down u (e u hu)))) (sq_nonneg _)

lemma slow (h : Data ρ P X V) (ht : t ∈ Icc 0 P) (hx : 1+ρ ≤ X t) :
    |reduced (X t) + t - reduced (X 0)| ≤ ρ^2 := by
  obtain ⟨a,b⟩ := clockMono h ht hx
  have e := a (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  have f := b (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  have p : 0 < X t := by linarith [h.pos]
  have q := h.peak
  have g := velocityScaled h ht hx
  have w : -ρ^2 ≤ (ρ^3*V t)/X t := by
    rw [le_div_iff₀ p]
    nlinarith [g.1, mul_nonneg (sq_nonneg ρ) (show 0 ≤ X t - 1 by linarith [h.pos])]
  have u : (ρ^3*V t+ρ^2)/X t ≤ ρ^2 := by
    rw [div_le_iff₀ p]
    linarith only [g.2, mul_nonneg (sq_nonneg ρ) (show 0 ≤ X t - 1 by linarith [h.pos])]
  have r : 0 ≤ ρ^2/X 0 := div_nonneg (sq_nonneg _) (by linarith)
  simp only [clock, h.start, mul_zero, add_zero, zero_add, zero_div] at e f
  rw [abs_le]
  constructor <;> linarith only [u,w,r,e,f]

lemma cutoff (h : Data ρ P X V) :
    ∃ a ∈ Icc 0 P, X a = 1+ρ ∧ H - 87*ρ^2 ≤ a ∧ reduced (X 0) ≤ P + 3*ρ^2 := by
  obtain ⟨a,ha,e⟩ := h.hit (x := 1+ρ) (by linarith [h.pos,h.peak]) (crosses h)
  have g := abs_le.mp (slow h ha e.ge)
  rw [e] at g
  have b := reducedNear h.pos
  exact ⟨a,ha,e,by linarith [g.1,slowLengthLower h], by linarith [g.1,ha.2]⟩

lemma amplitude (h : Data ρ P X V) : X 0 ≤ 4 := by
  obtain ⟨_,_,_,_,w⟩ := cutoff h
  have e := reducedLower h.peak
  nlinarith [h.small,h.pos,h.cap]

def shift (ρ P : ℝ) := 180*ρ^2 + 4*|P-H|

lemma shiftPos (h : Data ρ P X V) : 0 < shift ρ P := by
  have p := h.pos
  unfold shift
  positivity

lemma cover (h : Data ρ P X V) :
    90*ρ^2 + 2*|P-H| ≤ H * shift ρ P := by
  have g := mul_le_mul_of_nonneg_right hsize (shiftPos h).le
  unfold shift at *
  linarith

lemma rescale (h : Data ρ P X V) (hr : r ∈ Icc (0:ℝ) 1) :
    P*r ∈ Icc 0 P ∧ |P*r-H*r| ≤ |P-H| := by
  refine ⟨⟨mul_nonneg h.period.le hr.1,mul_le_of_le_one_right h.period.le hr.2⟩,?_⟩
  rw [← sub_mul, abs_mul, abs_of_nonneg hr.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hr.2

lemma slowBefore (h : Data ρ P X V) (hr : r ∈ Icc (0:ℝ) 1) (he : r+shift ρ P < 1) :
    1+ρ ≤ X (P*r) := by
  obtain ⟨a,ha,ea,lb,_⟩ := cutoff h
  obtain ⟨p,g⟩ := rescale h hr
  have w := mul_le_mul_of_nonneg_left he.le hpos.le
  have b : P*r ≤ a := by
    linarith [cover h, (abs_le.mp g).2, abs_nonneg (P-H), sq_nonneg ρ]
  exact ea.ge.trans (h.falls p ha b)

lemma enclosing (h : Data ρ P X V) (z : Shape Z) (hr : r ∈ Icc (0:ℝ) 1) :
    Z (r + shift ρ P) ≤ X (P*r) ∧ X (P*r) ≤ Z (r - shift ρ P) := by
  have e := shiftPos h
  have a := amplitude h
  obtain ⟨p,g⟩ := rescale h hr
  obtain ⟨v,w⟩ := h.range p
  have l := cover h
  have j := abs_le.mp g
  constructor
  · rcases le_or_gt 1 (r+shift ρ P) with H1|H1
    · rw [z.right _ H1]; linarith
    obtain ⟨b,c⟩ := z.middle (r+shift ρ P) ⟨by linarith [hr.1],H1⟩
    have y := slowBefore h hr H1
    apply (reducedMono.le_iff_le (mem_Ici.mpr b.1)
      (mem_Ici.mpr (show 1 ≤ X (P*r) by linarith [h.pos]))).mp
    rw [c]
    linarith [(abs_le.mp (slow h p y)).1,slowLengthLower h,j.2,abs_nonneg (P-H),sq_nonneg ρ]
  · rcases le_or_gt (r-shift ρ P) 0 with H1|H1
    · rw [z.left _ H1]; linarith
    obtain ⟨b,c⟩ := z.middle (r-shift ρ P) ⟨H1,by linarith [hr.2]⟩
    rcases le_total (1+ρ) (X (P*r)) with y|y
    · obtain ⟨_,_,_,_,ub⟩ := cutoff h
      apply (reducedMono.le_iff_le (mem_Ici.mpr (show 1 ≤ X (P*r) by linarith [h.pos]))
        (mem_Ici.mpr b.1)).mp
      rw [c]
      linarith [(abs_le.mp (slow h p y)).2,j.1,le_abs_self (P-H),sq_nonneg ρ]
    · refine y.trans ((reducedMono.le_iff_le
        (mem_Ici.mpr (show 1 ≤ 1+ρ by linarith [h.pos])) (mem_Ici.mpr b.1)).mp ?_)
      rw [c]
      linarith [reducedNear h.pos, mul_nonneg hpos.le (sub_nonneg.mpr hr.2),
        abs_nonneg (P-H),sq_nonneg ρ]

lemma pointError (h : Data ρ P X V) (z : Shape Z) (hr : r ∈ Icc (0:ℝ) 1) :
    |X (P*r) - Z r| ≤ Z (r - shift ρ P) - Z (r + shift ρ P) := by
  have e := shiftPos h
  obtain ⟨p,q⟩ := enclosing h z hr
  have a := z.mono (show r ≤ r+shift ρ P by linarith)
  have b := z.mono (show r-shift ρ P ≤ r by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma translated (z : Shape Z) (hs : 0 ≤ s) :
    (∫ r in (0:ℝ)..1, Z (r-s) - Z (r+s)) ≤ 16*s := by
  have a : Antitone (fun r => Z (r-s)) := fun _ _ h => z.mono (by linarith)
  have b : Antitone (fun r => Z (r+s)) := fun _ _ h => z.mono (by linarith)
  rw [intervalIntegral.integral_sub a.intervalIntegrable b.intervalIntegrable,
    intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_comp_add_right]
  have e (x y w : ℝ) : (∫ r in x..y, Z r) + (∫ r in y..w, Z r) = ∫ r in x..w, Z r :=
    intervalIntegral.integral_add_adjacent_intervals z.mono.intervalIntegrable
      z.mono.intervalIntegrable
  have g (x : ℝ) : |∫ r in x-s..x+s, Z r| ≤ 8*s := by
    have c : ‖∫ r in x-s..x+s, Z r‖ ≤ 4*|(x+s)-(x-s)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun r _ => by simpa using z.cap r)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x+s-(x-s))] at c
    linarith
  linarith only [e (0-s) (0+s) (1+s), e (0-s) (1-s) (1+s),
    (abs_le.mp (g 0)).2, (abs_le.mp (g 1)).1]

lemma integrableGap (h : Data ρ P X V) (z : Shape Z) :
    IntervalIntegrable (fun r => |X (P*r)-Z r|) volume 0 1 := by
  have c : Continuous (fun r => X (P*r)) := h.cont.comp (continuous_const.mul continuous_id)
  exact ((c.intervalIntegrable _ _).sub z.mono.intervalIntegrable).abs

lemma integralError (h : Data ρ P X V) (z : Shape Z) :
    (∫ r in (0:ℝ)..1, |X (P*r) - Z r|) ≤ 3000*ρ^2 + 64*|P-H| := by
  have a : Antitone (fun r => Z (r-shift ρ P)) := fun _ _ h => z.mono (by linarith)
  have b : Antitone (fun r => Z (r+shift ρ P)) := fun _ _ h => z.mono (by linarith)
  refine (intervalIntegral.integral_mono_on zero_le_one (integrableGap h z)
    (a.intervalIntegrable.sub b.intervalIntegrable) (fun _ hr => pointError h z hr)).trans ?_
  apply (translated z (shiftPos h).le).trans
  unfold shift
  nlinarith

def phase (n : ℕ) (r : ℝ) := Complex.exp (↑(-π * (n:ℝ) * r) * Complex.I)

lemma phaseCont (n : ℕ) : Continuous (phase n) := by unfold phase; fun_prop

lemma phaseNorm (n : ℕ) (r : ℝ) : ‖phase n r‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma foldNorm (n : ℕ) : ‖(1-(-1:ℂ)^n)/2‖ ≤ 1 := by
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (norm_sub_le _ _).trans
  simp
  norm_num

lemma modeBound (h : Data ρ P X V) (z : Shape Z) (n : ℕ) :
    ‖mode (fun r => X (P*r)) n - mode Z n‖ ≤ 3000*ρ^2 + 64*|P-H| := by
  have xa : Continuous (fun r => (X (P*r) : ℂ) * phase n r) :=
    (Complex.continuous_ofReal.comp (h.cont.comp (continuous_const.mul continuous_id))).mul
      (phaseCont n)
  have za : IntervalIntegrable (fun r => (Z r : ℂ)) volume 0 1 :=
    z.mono.intervalIntegrable.mono_fun
      (Complex.continuous_ofReal.measurable.comp z.mono.measurable).aestronglyMeasurable
      (Eventually.of_forall (fun r => by simp))
  have v := za.mul_continuousOn (phaseCont n).continuousOn
  unfold mode
  rw [← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (foldNorm n)).trans ?_
  change ‖(∫ r in (0:ℝ)..1, (X (P*r):ℂ) * phase n r) -
    ∫ r in (0:ℝ)..1, (Z r:ℂ) * phase n r‖ ≤ _
  rw [← intervalIntegral.integral_sub (xa.intervalIntegrable _ _) v]
  apply le_trans _ (integralError h z)
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ (integrableGap h z)
  filter_upwards with r _
  rw [← sub_mul, norm_mul, phaseNorm, mul_one, ← Complex.ofReal_sub]
  exact le_of_eq (Complex.norm_real _)


end CycleEstimate
end

open CycleEstimate

theorem OMA.solution : type_of% @OMA.S_mo_3471.main := by
  obtain ⟨Z,z⟩ := shapeExists
  refine ⟨Z,z.mono,z.middle,?_⟩
  intro ρ P X V p s q b hy
  have h : Data ρ P X V := ⟨hy,s,p,q,b⟩
  exact ⟨integralError h z,modeBound h z⟩
