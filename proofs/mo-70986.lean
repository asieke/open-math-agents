import OMAStatements.S_mo_70986

/-!
# Localization and error estimates for a free boundary stencil

Source: https://mathoverflow.net/questions/70986
Credit: @asieke. See Bozorgnia and Bazarganzadeh on numerical schemes
for quadrature domains and Levine and Peres on the divisible sandpile.

For a source of absolute mass m, use a strip barrier with profile
m (R - |s|)₊² / (4R) in each coordinate. Its second difference is
at most m/(2R) with a downward jump of m at the source coordinate.
The sum of these costs fits the threshold budget. A second quadratic
vanishing on the walls controls all errors, including arbitrary
residuals of approximate solutions.
-/

open Filter Topology Finset
open OMA.S_mo_70986

noncomputable section
namespace WetGrid

variable {d a b c r : ℝ} {R D n : ℕ} {z : Site} {m f u v : Grid} {S : Finset Site}

lemma shrinkLip (hd : 0 ≤ d) (a b : ℝ) :
    4 * |shrink d a - shrink d b| ≤ |a-b| := by
  unfold shrink
  simp only [max_def]
  rw [← abs_of_pos (show (0:ℝ) < 4 by norm_num), ← abs_mul, abs_le]
  have p := le_abs_self (a-b)
  have q := neg_le_abs (a-b)
  split_ifs <;> constructor <;> linarith

lemma shrinkCap (_hd : 0 ≤ d) (hr : 0 ≤ r) (h : |a| ≤ 4*r + d) : |shrink d a| ≤ r := by
  unfold shrink
  rw [abs_le] at h ⊢
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

lemma norm4 (z : Site) (u : Grid) : |sum4 u z| ≤ sum4 (fun p => |u p|) z := by
  unfold sum4
  exact (abs_add_le _ _).trans (add_le_add_left
    ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)

lemma order4 (z : Site) (h : u ≤ v) : sum4 u z ≤ sum4 v z :=
  add_le_add (add_le_add (add_le_add (h _) (h _)) (h _)) (h _)

lemma stepLip (hd : 0 ≤ d) (f u v : Grid) (z : Site) :
    4 * |step d f u z - step d f v z| ≤ sum4 (fun p => |u p - v p|) z := by
  apply (shrinkLip hd _ _).trans
  rw [add_sub_add_right_eq_sub, show sum4 u z - sum4 v z = sum4 (fun p => u p - v p) z by
    unfold sum4; ring]
  exact norm4 z _

lemma equations (hd : 0 ≤ d) (h : u = step d f u) : balance d f u := by
  intro z
  have e := congrFun h z
  unfold step shrink at e
  rw [abs_le]
  simp only [max_def] at e
  split_ifs at e <;> refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ⟨?_,?_⟩⟩ <;> linarith

lemma ratioBounds (hD : 0 < D) : 0 < ratio D ∧ ratio D < 1 := by
  have b : (1:ℝ) ≤ D := by exact_mod_cast hD
  have p : (0:ℝ) < D := by positivity
  have c : 1/(2*(D:ℝ)^2) < 1 :=
    (div_lt_one (by positivity)).mpr (by nlinarith)
  unfold ratio
  exact ⟨by linarith, sub_lt_self _ (by positivity)⟩

lemma weightPos (D : ℕ) (z : Site) : 0 ≤ weight D z := le_max_left _ _

lemma weightEq (h : |z.1| ≤ (D:ℤ)) : weight D z = (D:ℝ)^2 - (z.1:ℝ)^2 := by
  have e : |(z.1:ℝ)| ≤ D := by exact_mod_cast h
  exact max_eq_right (sub_nonneg.mpr (sq_le_sq.mpr (by simpa using e)))

lemma drift (hD : 0 < D) (h : |z.1| < (D:ℤ)) :
    sum4 (weight D) z = 4 * weight D z - 2 ∧
    sum4 (weight D) z ≤ 4 * ratio D * weight D z ∧ 1 ≤ weight D z := by
  have a := weightEq (z := east z) (D := D) (by unfold east; dsimp; rw [abs_le]; have e := abs_lt.mp h; omega)
  have b := weightEq (z := west z) (D := D) (by unfold west; dsimp; rw [abs_le]; have e := abs_lt.mp h; omega)
  have c := weightEq h.le
  have e : sum4 (weight D) z = 4 * weight D z - 2 := by
    rw [sum4, a, b, weightEq (z := north z) h.le, weightEq (z := south z) h.le, c]
    simp only [east, west, north, south, Int.cast_add, Int.cast_one, Int.cast_sub]
    ring
  refine ⟨e,?_,?_⟩
  · rw [e, ratio]
    have p : (0:ℝ) < D := by positivity
    have u : weight D z ≤ (D:ℝ)^2 := by rw [c]; nlinarith
    field_simp
    linarith
  · rw [c]
    have k : |(z.1:ℝ)| + 1 ≤ D := by exact_mod_cast (show |z.1| + 1 ≤ (D:ℤ) by omega)
    nlinarith [abs_nonneg (z.1:ℝ), sq_abs (z.1:ℝ)]

def ridge (R : ℕ) (k : ℤ) := (max 0 ((R:ℝ) - |(k:ℝ)|))^2

lemma ridgeOff {k : ℤ} (h : (R:ℤ) ≤ |k|) : ridge R k = 0 := by
  have e : (R:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast h
  rw [ridge, max_eq_left (sub_nonpos.mpr e), sq, zero_mul]

lemma ridgeOn {k : ℤ} (h : |k| ≤ (R:ℤ)) : ridge R k = ((R:ℝ) - |(k:ℝ)|)^2 := by
  have e : |(k:ℝ)| ≤ R := by exact_mod_cast h
  rw [ridge, max_eq_right (sub_nonneg.mpr e)]

lemma ridgeMax (R : ℕ) (k : ℤ) : ridge R k ≤ ((R:ℝ) - |(k:ℝ)|)^2 := by
  rcases le_total |k| (R:ℤ) with h|h
  · exact (ridgeOn h).le
  · rw [ridgeOff h]; positivity

lemma ridgePos {k : ℤ} (h : 0 < k) (R : ℕ) :
    ridge R (k+1) + ridge R (k-1) ≤ 2 * ridge R k + 2 := by
  rcases le_or_gt k (R:ℤ) with hk|hk
  · have a := ridgeMax R (k+1)
    have b := ridgeMax R (k-1)
    rw [ridgeOn (k := k) (by rw [abs_of_pos h]; exact hk)]
    have p : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rw [Int.cast_add, Int.cast_one, abs_of_nonneg (by linarith : 0 ≤ (k:ℝ)+1)] at a
    rw [Int.cast_sub, Int.cast_one, abs_of_nonneg (by linarith : 0 ≤ (k:ℝ)-1)] at b
    rw [abs_of_nonneg (by linarith : 0 ≤ (k:ℝ))]
    linarith
  · rw [ridgeOff (show (R:ℤ) ≤ |k+1| by exact le_trans (by omega) (le_abs_self _)),
      ridgeOff (show (R:ℤ) ≤ |k-1| by exact le_trans (by omega) (le_abs_self _)),
      ridgeOff (hk.le.trans (le_abs_self _))]
    norm_num

lemma ridgeLap (hR : 0 < R) (k : ℤ) :
    ridge R (k+1) + ridge R (k-1) + (if k = 0 then 4*(R:ℝ) else 0)
      ≤ 2 * ridge R k + 2 := by
  rcases lt_trichotomy 0 k with h|h|h
  · rw [if_neg h.ne',add_zero]
    exact ridgePos h R
  · subst k
    norm_num [ridge]
    have e : (1:ℝ) ≤ R := by exact_mod_cast hR
    rw [max_eq_right (sub_nonneg.mpr e)]
    nlinarith
  · have e := ridgePos (neg_pos.mpr h) R
    have g (n : ℤ) : ridge R (-n) = ridge R n := by simp [ridge]
    rw [show -k+1 = -(k-1) by ring, show -k-1 = -(k+1) by ring, g, g, g] at e
    rw [if_neg h.ne]
    linarith

def coord (i : Bool) (p : Site) := if i then p.1 else p.2
def strip (i : Bool) (R : ℕ) (p z : Site) := ridge R (coord i z - coord i p)

lemma stripLap (hR : 0 < R) (i : Bool) (p z : Site) :
    sum4 (strip i R p) z + (if z = p then 4*(R:ℝ) else 0) ≤ 4 * strip i R p z + 2 := by
  let k := coord i z - coord i p
  have e : sum4 (strip i R p) z = ridge R (k+1) + ridge R (k-1) + 2 * ridge R k := by
    cases i <;> simp [k, sum4, strip, coord, east, west, north, south,
      show ∀ a b : ℤ, a+1-b = a-b+1 by intros; ring,
      show ∀ a b : ℤ, a-1-b = a-b-1 by intros; ring] <;> ring
  have g : (if z = p then 4*(R:ℝ) else 0) ≤ (if k = 0 then 4*(R:ℝ) else 0) := by
    by_cases w : z = p
    · simp [w,k]
    · rw [if_neg w]
      split <;> positivity
  rw [e]
  change _ ≤ 4*ridge R k + 2
  linarith only [g, ridgeLap hR k]

lemma stripZero {i : Bool} {p : Site} (h : |coord i p| + (R:ℤ) ≤ (D:ℤ))
    (hz : (D:ℤ) ≤ |coord i z|) : strip i R p z = 0 := by
  have e := abs_sub_abs_le_abs_sub (coord i z) (coord i p)
  exact ridgeOff (by omega)

lemma stripWeight {p : Site} (h : |p.1| + (R:ℤ) ≤ (D:ℤ)) (z : Site) :
    strip true R p z ≤ weight D z := by
  have g : |(p.1:ℝ)| + (R:ℝ) ≤ (D:ℝ) := by exact_mod_cast h
  have e := abs_sub_abs_le_abs_sub (z.1:ℝ) (p.1:ℝ)
  simp only [strip, coord, if_true, ridge, Int.cast_sub, weight]
  rcases le_total ((R:ℝ)-|(z.1:ℝ)-p.1|) 0 with k|k
  · rw [max_eq_left k, sq, zero_mul]
    exact le_max_left _ _
  rw [max_eq_right k]
  apply le_trans _ (le_max_right _ _)
  have c := abs_nonneg (z.1:ℝ)
  have b : (R:ℝ)-|(z.1:ℝ)-p.1| ≤ D-|(z.1:ℝ)| := by linarith
  nlinarith [sq_abs (z.1:ℝ), pow_le_pow_left₀ k b 2,
    mul_nonneg (k.trans b) c]

def wall (i : Bool) (R : ℕ) (S : Finset Site) (m : Grid) (z : Site) :=
  ∑ p ∈ S, |m p| / (4*R) * strip i R p z

lemma wallPos (i : Bool) (R : ℕ) (S : Finset Site) (m : Grid) (z : Site) :
    0 ≤ wall i R S m z := by
  unfold wall strip ridge
  exact sum_nonneg fun _ _ => by positivity

lemma wallStep (hR : 0 < R) (hm : mass S m ≤ 2*R*d) (i : Bool) (z : Site) :
    sum4 (wall i R S m) z + |source S m z| ≤ 4 * wall i R S m z + d := by
  have g : ∑ p ∈ S, 2 * (|m p| / (4*R)) ≤ d := by
    rw [← mul_sum, ← sum_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    unfold mass at hm
    linarith
  refine (add_le_add_right (abs_sum_le_sum_abs _ _) _).trans
    (le_trans ?_ (add_le_add_right g _))
  unfold sum4 wall
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have k := mul_le_mul_of_nonneg_left (stripLap hR i p z)
    (show 0 ≤ |m p| / (4*R) by positivity)
  have id : |if z = p then m p else 0| =
      |m p| / (4*R) * (if z=p then 4*(R:ℝ) else 0) := by
    split
    · rw [div_mul_cancel₀ _ (by positivity)]
    · simp
  rw [id]
  unfold sum4 at k
  linarith only [k]

lemma underWall (hd : 0 ≤ d) (hR : 0 < R) (hm : mass S m ≤ 2*R*d) (i : Bool) (n : ℕ) :
    (fun z => |iterate d (source S m) n z|) ≤ wall i R S m := by
  induction n with
  | zero =>
    intro z
    simpa [iterate] using wallPos i R S m z
  | succ n ih =>
    intro z
    apply shrinkCap hd (wallPos i R S m z)
    refine (abs_add_le _ _).trans ((add_le_add_left ?_ _).trans (wallStep hR hm i z))
    exact (norm4 z _).trans (order4 z ih)

structure Enclosed (R D : ℕ) (S : Finset Site) (m : Grid) (d : ℝ) : Prop where
  hd : 0 < d
  hr : 0 < R
  le : R ≤ D
  budget : mass S m ≤ 2*R*d
  room : ∀ p ∈ S, |p.1| + (R:ℤ) ≤ (D:ℤ) ∧ |p.2| + (R:ℤ) ≤ (D:ℤ)

lemma Enclosed.pos (h : Enclosed R D S m d) : 0 < D := h.hr.trans_le h.le

lemma supported (h : Enclosed R D S m d) (n : ℕ) : outside D (iterate d (source S m) n) := by
  intro z hz
  have b (i : Bool) (hi : (D:ℤ) ≤ |coord i z|) : iterate d (source S m) n z = 0 := by
    have e : wall i R S m z = 0 := by
      apply sum_eq_zero
      intro p hp
      have g : |coord i p| + (R:ℤ) ≤ (D:ℤ) := by
        cases i
        · exact (h.room p hp).2
        · exact (h.room p hp).1
      rw [stripZero g hi, mul_zero]
    exact abs_nonpos_iff.mp ((underWall h.hd.le h.hr h.budget i n z).trans_eq e)
  exact hz.elim (b true) (b false)

lemma starts (h : Enclosed R D S m d) (n : ℕ) (z : Site) :
    |iterate d (source S m) n z| ≤ mass S m / (4*R) * weight D z := by
  apply (underWall h.hd.le h.hr h.budget true n z).trans
  unfold wall mass
  rw [sum_div, sum_mul]
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (stripWeight (h.room p hp).1 z)
    (by positivity)

lemma gain (hd : 0 ≤ d) (hD : 0 < D) {u' v' : Grid}
    (hu : outside D u') (hv : outside D v') (he : ∀ z, |step d f u z - u' z| ≤ b)
    (eq : v' = step d f v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : ∀ z, |u z - v z| ≤ (a+2*b) * weight D z) (z : Site) :
    |u' z - v' z| ≤ (a * ratio D + 2*b) * weight D z := by
  by_cases hz : (D:ℤ) ≤ |z.1|
  · rw [hu z (.inl hz), hv z (.inl hz), sub_zero, abs_zero]
    have p := weightPos D z
    have q := (ratioBounds hD).1
    positivity
  have q := drift hD (lt_of_not_ge hz)
  have h : 4 * |step d f u z - step d f v z| ≤ (a + 2*b) * sum4 (weight D) z := by
    have k : (fun p => |u p - v p|) ≤ (fun p => (a + 2*b) * weight D p) := e
    apply (stepLip hd f u v z).trans
    exact (order4 z k).trans_eq (by unfold sum4; ring)
  rw [eq]
  have t := he z
  rw [abs_sub_comm] at t
  have j := abs_sub_le (u' z) (step d f u z) (step d f v z)
  linarith only [t,j,h, mul_le_mul_of_nonneg_left q.2.1 ha,
    congrArg (fun x => b*x) q.1]

lemma gap (h : Enclosed R D S m d) (n k : ℕ) (z : Site) :
    |iterate d (source S m) (n+k) z - iterate d (source S m) n z| ≤
    mass S m / (4*R) * ratio D ^ n * weight D z := by
  induction n generalizing z with
  | zero => simpa [iterate] using starts h k z
  | succ n ih =>
    have p := (ratioBounds h.pos).1
    have w : 0 ≤ mass S m := sum_nonneg fun _ _ => abs_nonneg _
    have g := gain (f := source S m) (u := iterate d (source S m) (n+k))
      (v := iterate d (source S m) n) (a := mass S m / (4*R) * ratio D ^ n)
      (b := 0) h.hd.le h.pos (supported h (n+k+1)) (supported h (n+1))
      (fun z => by simp [iterate]) rfl (by positivity) le_rfl (by simpa using ih) z
    rw [Nat.succ_add, pow_succ, ← mul_assoc]
    simpa using g

lemma rateZero (hD : 0 < D) (a : ℝ) (z : Site) :
    Tendsto (fun n : ℕ => a * ratio D ^ n * weight D z) atTop (𝓝 0) := by
  have p := ratioBounds hD
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one p.1.le p.2).const_mul a).mul_const
    (weight D z)

lemma converge (h : Enclosed R D S m d) (z : Site) :
    ∃ x, Tendsto (fun n => iterate d (source S m) n z) atTop (𝓝 x) := by
  apply cauchySeq_tendsto_of_complete
  let a := mass S m / (4*R)
  apply cauchySeq_of_le_tendsto_0 (fun n => 2*a * ratio D ^ n * weight D z) _
    (rateZero h.pos (2*a) z)
  intro n l N hn hl
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Real.dist_eq]
  have g := gap h N j z
  rw [abs_sub_comm] at g
  exact (abs_sub_le _ _ _).trans ((add_le_add (gap h N i z) g).trans_eq (by unfold a; ring))

lemma fixedLimit (h : Enclosed R D S m d) :
    ∃ u, outside D u ∧ u = step d (source S m) u ∧
    (∀ z, Tendsto (fun n => iterate d (source S m) n z) atTop (𝓝 (u z))) ∧
    ∀ n z, |iterate d (source S m) n z - u z| ≤
      mass S m / (4*R) * ratio D ^ n * weight D z := by
  choose u hu using converge h
  refine ⟨u, ?_, ?_, hu, ?_⟩
  · intro z hz
    have l : Tendsto (fun n => iterate d (source S m) n z) atTop (𝓝 0) :=
      tendsto_const_nhds.congr (fun n => (supported h n z hz).symm)
    exact tendsto_nhds_unique (hu z) l
  · ext z
    have c : Continuous (fun v : Grid => step d (source S m) v z) := by
      unfold step shrink sum4
      fun_prop
    have l := (c.tendsto u).comp (tendsto_pi_nhds.mpr hu)
    exact tendsto_nhds_unique ((hu z).comp (tendsto_add_atTop_nat 1)) l
  · intro n z
    apply le_of_tendsto (tendsto_const_nhds.sub ((hu z).comp
      (tendsto_add_atTop_nat n))).abs
    filter_upwards with k
    rw [abs_sub_comm]
    simpa [Function.comp_def, Nat.add_comm] using gap h n k z

lemma residualEstimate (hd : 0 ≤ d) (hD : 0 < D)
    (hu : outside D u) (eq : u = step d f u) (hb : 0 ≤ b)
    (hv : outside D v) (he : ∀ z, |step d f v z - v z| ≤ b) (z : Site) :
    |v z - u z| ≤ 2*b * weight D z := by
  let p : Site := (-(D:ℤ),-(D:ℤ))
  let q : Site := ((D:ℤ),(D:ℤ))
  obtain ⟨M,hM⟩ := ((Set.finite_Icc p q).image (fun w => |v w - u w|)).bddAbove
  let a := max 0 M
  have ha : 0 ≤ a := le_max_left _ _
  have init (w : Site) : |v w - u w| ≤ (a+2*b) * weight D w := by
    by_cases h : (D:ℤ) ≤ |w.1| ∨ (D:ℤ) ≤ |w.2|
    · rw [hv w h, hu w h, sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (weightPos _ _)
    push Not at h
    have g : w ∈ Set.Icc p q :=
      ⟨⟨(abs_lt.mp h.1).1.le,(abs_lt.mp h.2).1.le⟩,⟨(abs_lt.mp h.1).2.le,(abs_lt.mp h.2).2.le⟩⟩
    have j : |v w - u w| ≤ M := hM (Set.mem_image_of_mem _ g)
    exact (j.trans (le_max_right 0 M)).trans
      ((le_add_of_nonneg_right (show 0 ≤ 2*b by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (drift hD h.1).2.2))
  have bound (n : ℕ) (w : Site) : |v w - u w| ≤ (a * ratio D ^ n + 2*b) * weight D w := by
    induction n generalizing w with
    | zero => simpa using init w
    | succ n ih =>
      have r := (ratioBounds hD).1
      rw [pow_succ, ← mul_assoc]
      exact gain (a := a * ratio D ^ n) hd hD hv hu he eq (by positivity) hb ih w
  have l : Tendsto (fun n : ℕ => (a * ratio D ^ n + 2*b) * weight D z) atTop
      (𝓝 (2*b*weight D z)) := by
    simp only [add_mul]
    simpa using (rateZero hD a z).add_const (2*b*weight D z)
  exact ge_of_tendsto l (Eventually.of_forall fun n => bound n z)

lemma posIter (hd : 0 ≤ d) (n : ℕ) (z : Site) : 0 ≤ iterate d delta n z := by
  induction n generalizing z with
  | zero => exact le_rfl
  | succ n ih =>
    have e : 0 ≤ sum4 (iterate d delta n) z :=
      add_nonneg (add_nonneg (add_nonneg (ih _) (ih _)) (ih _)) (ih _)
    have k : 0 ≤ delta z := by unfold delta; split <;> norm_num
    rw [iterate, step, shrink, max_eq_left (by linarith :
      -(sum4 (iterate d delta n) z + delta z) - d ≤ 0), sub_zero]
    exact div_nonneg (le_max_left _ _) (by norm_num)

lemma rotateIter (d : ℝ) (n : ℕ) (z : Site) :
    iterate d delta n (turn z) = iterate d delta n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have e : turn z = 0 ↔ z = 0 := by simp [turn, Prod.ext_iff, and_comm]
    have k : delta (turn z) = delta z := by simp only [delta,e]
    rw [iterate, step, step, k, sum4, sum4]
    rw [show east (turn z) = turn (south z) by simp [turn,east,south]; ring,
        show west (turn z) = turn (north z) by simp [turn,west,north]; ring,
        show north (turn z) = turn (east z) by rfl,
        show south (turn z) = turn (west z) by rfl, ih, ih, ih, ih]
    ring_nf

lemma pointData (hd : 0 < d) (hR : 0 < R) (hD : R ≤ D) (h1 : 1 ≤ 2*R*d) :
    ∃ u, outside D u ∧ (∀ z, 0 ≤ u z) ∧ balance d delta u ∧
      (∀ n z, |iterate d delta n z - u z| ≤ 1/(4*(R:ℝ))*ratio D^n*weight D z) ∧
      ∀ z, u (turn z) = u z := by
  have a : mass {0} (fun _ => 1) = 1 := by simp [mass]
  have e : source {0} (fun _ => 1) = delta := by ext; simp [source,delta]
  have h : Enclosed R D {0} (fun _ => 1) d :=
    ⟨hd, hR, hD, by rwa [a], by simpa using hD⟩
  obtain ⟨u,hu,eq,lim,b⟩ := fixedLimit h
  rw [e] at eq lim b
  rw [a] at b
  refine ⟨u,hu,fun z => ge_of_tendsto (lim z) (Eventually.of_forall fun n =>
    posIter hd.le n z),equations hd.le eq,b,?_⟩
  intro z
  exact tendsto_nhds_unique (lim (turn z)) ((lim z).congr fun n => (rotateIter d n z).symm)

lemma center (p : ∀ z, 0 ≤ u z) (e : balance d delta u) (hd : d < 1) : 0 < u 0 := by
  by_contra! w
  have a := abs_le.mp ((e 0).2.2 (le_antisymm w (p 0)))
  have b : 0 ≤ sum4 u 0 := add_nonneg (add_nonneg (add_nonneg (p _) (p _)) (p _)) (p _)
  have c : delta 0 = 1 := by simp [delta]
  linarith [a.2]

lemma centerDrop (e : balance d delta u) (h : ∀ z, u (turn z) = u z) (p : 0 < u 0) :
    u 0 - u (1,0) = (1-d)/4 := by
  have a : u (0,1) = u (1,0) := by simpa [turn] using h (1,0)
  have b : u (-1,0) = u (0,1) := by simpa [turn] using h (0,1)
  have c : u (0,-1) = u (-1,0) := by simpa [turn] using h (-1,0)
  have g := (e 0).1 p
  simp [sum4, delta, east, west, north, south, c,b,a] at g
  linarith

lemma dry (p : ∀ z, 0 ≤ u z) (e : balance d delta u) (z : Site) (h : u z = 0) :
    u (east z) ≤ d ∧ u (west z) ≤ d ∧ u (north z) ≤ d ∧ u (south z) ≤ d := by
  have a := (abs_le.mp ((e z).2.2 h)).2
  have b : 0 ≤ delta z := by unfold delta; split <;> norm_num
  unfold sum4 at a
  exact ⟨by linarith [p (west z), p (north z), p (south z)],
    by linarith [p (east z), p (north z), p (south z)],
    by linarith [p (west z), p (east z), p (south z)],
    by linarith [p (west z), p (north z), p (east z)]⟩


end WetGrid
end

open WetGrid

theorem OMA.solution : type_of% @OMA.S_mo_70986.main := by
  intro d R D hd hr hD
  refine ⟨ratioBounds (hr.trans_le hD), ?_, ?_⟩
  · intro S m hm hs
    have h : Enclosed R D S m d := ⟨hd, hr, hD, hm, hs⟩
    obtain ⟨u,hu,eq,_,b⟩ := fixedLimit h
    exact ⟨u,hu,eq,equations hd.le eq,b,fun _ _ he hv err =>
      residualEstimate hd.le h.pos hu eq he hv err⟩
  · intro h1 h2
    obtain ⟨u,hu,p,e,b,rot⟩ := pointData hd hr hD h2
    have a := center p e h1
    exact ⟨u,hu,p,e,b,rot,a,centerDrop e rot a,dry p e⟩
