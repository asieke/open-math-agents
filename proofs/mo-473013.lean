import OMAStatements.S_mo_473013
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Order.CountableDenseLinearOrder

namespace HexProof473013
open Hex473013

def nx (u : Grid) : ℤ := 2*u.1 + u.2
def ny (u : Grid) : ℤ := u.1 + 2*u.2
def dot (u c : Grid) : ℤ := nx u * c.1 + ny u * c.2
def normal (d : Dir) (p : Point) : ℝ :=
  (nx (step d) : ℝ)*p.1 + (ny (step d) : ℝ)*p.2

def addGrid (c u : Grid) : Grid := (c.1+u.1,c.2+u.2)
def walkEnd (c : Grid) (ds : List Dir) : Grid :=
  ds.foldl next c

lemma level_form (c : Grid) (d : Dir) (p : Point) :
    level c d p = normal d p - 6*(dot (step d) c : ℝ) := by
  unfold level normal dot nx ny
  push_cast
  ring

def line (p v : Point) (t : ℝ) : Point := (p.1 + t*v.1, p.2 + t*v.2)
def delta (p q : Point) : Point := (q.1-p.1,q.2-p.2)

lemma level_line (c : Grid) (d : Dir) (p v : Point) (t : ℝ) :
    level c d (line p v t) = level c d p + t * normal d v := by
  simp only [level_form, normal, line]
  ring

lemma normal_delta (c : Grid) (d : Dir) (p q : Point) :
    normal d (delta p q) = level c d q - level c d p := by
  simp only [level_form, normal, delta]
  ring

/-- The gate is centered at the midpoint between the room centers, with endpoints
offset by the two signs of its tangent vector. -/
def vertex (c u : Grid) (s : ℤ) : Grid :=
  (6*c.1 + 3*u.1 - s * ny u, 6*c.2 + 3*u.2 + s * nx u)

def castPoint (c : Grid) : Point := (c.1, c.2)

lemma gate_vertices (c : Grid) (d : Dir) (p : Point) :
    OpenGate c d p ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        p = atTime (castPoint (vertex c (step d) (-1))) (castPoint (vertex c (step d) 1)) t := by
  constructor
  · rintro ⟨h, hs⟩
    cases d
    · have h₁ := hs Dir.ne (by decide)
      have h₂ := hs Dir.se (by decide)
      refine ⟨((c.1 : ℝ)*6+4-p.1)/2, ?_, ?_, ?_⟩
      all_goals
        norm_num [level_form, normal, dot, nx, ny, step] at h h₁ h₂
      · linarith
      · linarith
      · apply Prod.ext <;> simp [atTime, vertex, castPoint, nx, ny, step] <;> linarith
    · have h₁ := hs Dir.e (by decide)
      have h₂ := hs Dir.nw (by decide)
      refine ⟨((c.1 : ℝ)*6+2-p.1)/4, ?_, ?_, ?_⟩
      all_goals
        norm_num [level_form, normal, dot, nx, ny, step] at h h₁ h₂
      · linarith
      · linarith
      · apply Prod.ext <;> simp [atTime, vertex, castPoint, nx, ny, step] <;> linarith
    · have h₁ := hs Dir.ne (by decide)
      have h₂ := hs Dir.w (by decide)
      refine ⟨((c.1 : ℝ)*6-2-p.1)/2, ?_, ?_, ?_⟩
      all_goals
        norm_num [level_form, normal, dot, nx, ny, step] at h h₁ h₂
      · linarith
      · linarith
      · apply Prod.ext <;> simp [atTime, vertex, castPoint, nx, ny, step] <;> linarith
    · have h₁ := hs Dir.nw (by decide)
      have h₂ := hs Dir.sw (by decide)
      refine ⟨(p.1-(c.1 : ℝ)*6+4)/2, ?_, ?_, ?_⟩
      all_goals
        norm_num [level_form, normal, dot, nx, ny, step] at h h₁ h₂
      · linarith
      · linarith
      · apply Prod.ext <;> simp [atTime, vertex, castPoint, nx, ny, step] <;> linarith
    · have h₁ := hs Dir.w (by decide)
      have h₂ := hs Dir.se (by decide)
      refine ⟨(p.1-(c.1 : ℝ)*6+2)/4, ?_, ?_, ?_⟩
      all_goals
        norm_num [level_form, normal, dot, nx, ny, step] at h h₁ h₂
      · linarith
      · linarith
      · apply Prod.ext <;> simp [atTime, vertex, castPoint, nx, ny, step] <;> linarith
    · have h₁ := hs Dir.sw (by decide)
      have h₂ := hs Dir.e (by decide)
      refine ⟨(p.1-(c.1 : ℝ)*6-2)/2, ?_, ?_, ?_⟩
      all_goals
        norm_num [level_form, normal, dot, nx, ny, step] at h h₁ h₂
      · linarith
      · linarith
      · apply Prod.ext <;> simp [atTime, vertex, castPoint, nx, ny, step] <;> linarith
  · rintro ⟨t, ht, ht', rfl⟩
    constructor
    · cases d <;> simp [level_form, normal, dot, nx, ny, step, castPoint, vertex, atTime] <;> ring
    · intro f hf
      cases d <;> cases f <;> (try exact (hf rfl).elim) <;>
        simp [level_form, normal, dot, nx, ny, step, castPoint, vertex, atTime] <;> linarith

def opposite : Dir → Dir
  | .e => .w | .ne => .sw | .nw => .se
  | .w => .e | .sw => .ne | .se => .nw

lemma normal_opposite (d : Dir) (v : Point) : normal (opposite d) v = -normal d v := by
  cases d <;> norm_num [normal, opposite, nx, ny, step] <;> ring

lemma gate_opposite (c : Grid) (d : Dir) (p : Point) :
    OpenGate c d p → OpenGate (next c d) (opposite d) p := by
  intro h
  obtain ⟨t, ht, ht', hp⟩ := (gate_vertices c d p).1 h
  have hL : vertex (next c d) (step (opposite d)) (-1) = vertex c (step d) 1 := by
    cases d <;> apply Prod.ext <;> norm_num [vertex, next, nx, ny, step, opposite] <;> ring
  have hR : vertex (next c d) (step (opposite d)) 1 = vertex c (step d) (-1) := by
    cases d <;> apply Prod.ext <;> norm_num [vertex, next, nx, ny, step, opposite] <;> ring
  apply (gate_vertices (next c d) (opposite d) p).2
  refine ⟨1-t, by linarith, by linarith, ?_⟩
  rw [hL, hR, hp]
  apply Prod.ext <;> simp only [atTime] <;> ring

/-- All forward steps for a fixed displacement increase one of the six integer
normal coordinates by at least one. The ordering of the first two normal
components and zero determines which coordinate to use. -/
lemma direction_bound (v : Point) :
    ∃ f : Dir, ∀ d, 0 < normal d v → 1 ≤ dot (step f) (step d) := by
  let a := normal Dir.e v
  let b := normal Dir.ne v
  have ha : a = 2*v.1 + v.2 := by norm_num [a, normal, nx, ny, step]
  have hb : b = v.1 + 2*v.2 := by norm_num [b, normal, nx, ny, step]
  rcases le_total a b with hab | hba
  · rcases le_total 0 a with ha₀ | ha₀
    · refine ⟨Dir.ne, ?_⟩
      intro d hd
      cases d <;> norm_num [normal, nx, ny, step, dot] at hd ⊢ <;> linarith
    · rcases le_total 0 b with hb₀ | hb₀
      · refine ⟨Dir.nw, ?_⟩
        intro d hd
        cases d <;> norm_num [normal, nx, ny, step, dot] at hd ⊢ <;> linarith
      · refine ⟨Dir.w, ?_⟩
        intro d hd
        cases d <;> norm_num [normal, nx, ny, step, dot] at hd ⊢ <;> linarith
  · rcases le_total 0 b with hb₀ | hb₀
    · refine ⟨Dir.e, ?_⟩
      intro d hd
      cases d <;> norm_num [normal, nx, ny, step, dot] at hd ⊢ <;> linarith
    · rcases le_total 0 a with ha₀ | ha₀
      · refine ⟨Dir.se, ?_⟩
        intro d hd
        cases d <;> norm_num [normal, nx, ny, step, dot] at hd ⊢ <;> linarith
      · refine ⟨Dir.sw, ?_⟩
        intro d hd
        cases d <;> norm_num [normal, nx, ny, step, dot] at hd ⊢ <;> linarith

lemma dot_next (f d : Dir) (c : Grid) :
    dot (step f) (next c d) = dot (step f) c + dot (step f) (step d) := by
  simp [dot, next]
  ring

lemma trace_length (p q : Point) (f : Dir)
    (hf : ∀ d, 0 < normal d (delta p q) → 1 ≤ dot (step f) (step d))
    (c : Grid) (lo : ℝ) (ds : List Dir) (h : Trace p q c lo ds) :
    (ds.length : ℤ) ≤ dot (step f) (walkEnd c ds) - dot (step f) c := by
  induction ds generalizing c lo with
  | nil => simp [walkEnd]
  | cons d ds ih =>
    obtain ⟨t, _, _, _, hd, ht⟩ := h
    have h₁ := hf d (by rw [normal_delta c]; exact sub_pos.mpr hd)
    have h₂ := ih (next c d) t ht
    rw [dot_next] at h₂
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, walkEnd, List.foldl_cons] at *
    omega

lemma transport_end (c : Grid) (g : Element) (ds : List Dir) (h : g.1 = c) :
    (transport c g ds).1 = walkEnd c ds := by
  induction ds generalizing c g with
  | nil => exact h
  | cons d ds ih =>
    exact ih (next c d) (applyMirror c d g) (by simp [applyMirror, mirror, h, next])

def galleryBound (c : Grid) : ℕ := 2 * (c.1.natAbs + c.2.natAbs)

lemma dot_bound (f : Dir) (c : Grid) : dot (step f) c ≤ (galleryBound c : ℤ) := by
  have hl₁ : -(c.1.natAbs : ℤ) ≤ c.1 := by omega
  have hr₁ : c.1 ≤ (c.1.natAbs : ℤ) := by omega
  have hl₂ : -(c.2.natAbs : ℤ) ≤ c.2 := by omega
  have hr₂ : c.2 ≤ (c.2.natAbs : ℤ) := by omega
  simp only [galleryBound, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
  cases f <;> norm_num only [dot, step, nx, ny, Prod.fst, Prod.snd,
    one_mul, mul_one, mul_zero, add_zero, zero_add, zero_mul] <;> omega

lemma gallery_bound {p q : Point} {ds : List Dir} {w : Element}
    (h : Trace p q (0,0) 0 ds) (hw : transport (0,0) ident ds = w) :
    ds.length ≤ galleryBound w.1 := by
  obtain ⟨f, hf⟩ := direction_bound (delta p q)
  have h₁ := trace_length p q f hf (0,0) 0 ds h
  have h₂ := transport_end (0,0) ident ds rfl
  rw [hw] at h₂
  rw [← h₂, show dot (step f) (0,0) = 0 by simp [dot], sub_zero] at h₁
  exact_mod_cast h₁.trans (dot_bound f w.1)

end HexProof473013

namespace HexProof473013
open Hex473013

def affineValue (A B C : ℝ) (p : Point) : ℝ := A*p.1 + B*p.2 + C
def tangent (A B : ℝ) : Point := (B,-A)

lemma value_atTime (A B C : ℝ) (p q : Point) (t : ℝ) :
    affineValue A B C (atTime p q t) =
      (1-t)*affineValue A B C p + t*affineValue A B C q := by
  simp only [affineValue, atTime]
  ring

lemma value_line (A B C : ℝ) (p : Point) (t : ℝ) :
    affineValue A B C (line p (tangent A B) t) = affineValue A B C p := by
  simp only [affineValue, tangent, line]
  ring

lemma value_vertices (A B C : ℝ) (c : Grid) (d : Dir) :
    affineValue A B C (castPoint (vertex c (step d) 1)) -
      affineValue A B C (castPoint (vertex c (step d) (-1))) =
      2 * normal d (tangent A B) := by
  simp only [affineValue, castPoint, vertex, normal, tangent]
  push_cast
  ring

/-- An oriented line crosses each gate outwards exactly when its affine
expression is negative at the first vertex and positive at the second. -/
def LinePass (A B C : ℝ) (c : Grid) : List Dir → Prop
  | [] => True
  | d :: ds =>
    affineValue A B C (castPoint (vertex c (step d) (-1))) < 0 ∧
    0 < affineValue A B C (castPoint (vertex c (step d) 1)) ∧
    LinePass A B C (next c d) ds

lemma pass_of_trace (p q : Point) (c : Grid) (lo : ℝ) (ds : List Dir)
    (h : Trace p q c lo ds) :
    LinePass (-(delta p q).2) (delta p q).1
      ((delta p q).2*p.1 - (delta p q).1*p.2) c ds := by
  let A := -(delta p q).2
  let B := (delta p q).1
  let C := (delta p q).2*p.1 - (delta p q).1*p.2
  change LinePass A B C c ds
  have hv : tangent A B = delta p q := by simp [A, B, tangent]
  have hline (t : ℝ) : affineValue A B C (atTime p q t) = 0 := by
    simp only [affineValue, A, B, C, delta, atTime]
    ring
  induction ds generalizing c lo with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨t, _, _, hg, hd, hs⟩ := h
    obtain ⟨u, hu, hu', he⟩ := (gate_vertices c d _).1 hg
    have hzero := hline t
    rw [he, value_atTime] at hzero
    have hdiff := value_vertices A B C c d
    rw [hv, normal_delta c] at hdiff
    have hpos :
        0 < affineValue A B C (castPoint (vertex c (step d) 1)) -
          affineValue A B C (castPoint (vertex c (step d) (-1))) := by linarith
    have hleft := mul_pos hu hpos
    have hright := mul_pos (sub_pos.mpr hu') hpos
    exact ⟨by nlinarith, by nlinarith, ih (next c d) t hs⟩

lemma crossing_of_signs (A B C : ℝ) (c : Grid) (d : Dir)
    (hl : affineValue A B C (castPoint (vertex c (step d) (-1))) < 0)
    (hr : 0 < affineValue A B C (castPoint (vertex c (step d) 1))) :
    ∃ p, affineValue A B C p = 0 ∧ OpenGate c d p ∧ 0 < normal d (tangent A B) := by
  let L := castPoint (vertex c (step d) (-1))
  let R := castPoint (vertex c (step d) 1)
  let l := affineValue A B C L
  let r := affineValue A B C R
  change l < 0 at hl
  change 0 < r at hr
  have hd : 0 < r-l := by linarith
  have hv : r-l = 2 * normal d (tangent A B) := value_vertices A B C c d
  let t := -l / (r-l)
  have ht : 0 < t := div_pos (neg_pos.mpr hl) hd
  have ht' : t < 1 := (div_lt_one hd).2 (by linarith)
  have hmul : t*(r-l) = -l := div_mul_cancel₀ _ hd.ne'
  refine ⟨atTime L R t, ?_, (gate_vertices c d _).2 ⟨t, ht, ht', rfl⟩, by linarith⟩
  rw [value_atTime]
  change (1-t)*l + t*r = 0
  linarith only [hmul]

lemma same_line (A B C : ℝ) (p q : Point)
    (hp : affineValue A B C p = 0) (hq : affineValue A B C q = 0)
    (hn : A ≠ 0 ∨ B ≠ 0) :
    ∃ t, line p (tangent A B) t = q := by
  have h : A*(q.1-p.1) + B*(q.2-p.2) = 0 := by
    unfold affineValue at hp hq
    linear_combination hq - hp
  by_cases hB : B = 0
  · have hA := hn.resolve_right (not_not_intro hB)
    have he : q.1 = p.1 := by
      rw [hB, zero_mul, add_zero, mul_eq_zero] at h
      exact sub_eq_zero.mp (h.resolve_left hA)
    refine ⟨(q.2-p.2)/(-A), Prod.ext ?_ ?_⟩
    · simp [line, tangent, hB, he]
    · simp only [line, tangent, div_mul_cancel₀ _ (neg_ne_zero.mpr hA)]
      ring
  · refine ⟨(q.1-p.1)/B, Prod.ext ?_ ?_⟩
    · simp only [line, tangent, div_mul_cancel₀ _ hB]
      ring
    · change p.2 + (q.1-p.1)/B * -A = q.2
      apply mul_right_cancel₀ hB
      calc
        (p.2 + (q.1-p.1)/B * -A) * B =
            p.2*B + ((q.1-p.1)/B * B) * -A := by ring
        _ = q.2*B := by rw [div_mul_cancel₀ _ hB]; linarith only [h]

/-- At the starting point of the remaining ray, every tight wall inequality
strictly decreases along the ray. -/
def Entry (c : Grid) (p v : Point) : Prop :=
  ∀ d, level c d p ≤ 6 ∧ (level c d p = 6 → normal d v < 0)

lemma entry_after_gate (c : Grid) (d : Dir) (q v : Point)
    (hg : OpenGate c d q) (hv : 0 < normal d v) : Entry (next c d) q v := by
  have h := gate_opposite c d q hg
  intro f
  by_cases he : f = opposite d
  · subst f
    exact ⟨h.1.le, fun _ => by rw [normal_opposite]; linarith⟩
  · exact ⟨(h.2 f he).le, fun hz => ((h.2 f he).ne hz).elim⟩

lemma positive_cap (f : Dir → ℝ) (ds : List Dir) (h : ∀ d ∈ ds, 0 < f d) :
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ ds, t ≤ f d := by
  induction ds with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons d ds ih =>
    obtain ⟨t, ht, hts⟩ := ih (by intro f he; exact h f (List.mem_cons_of_mem _ he))
    refine ⟨min t (f d), lt_min ht (h d (by simp)), ?_⟩
    intro f he
    rcases List.mem_cons.mp he with rfl | he
    · exact min_le_right ..
    · exact (min_le_left ..).trans (hts f he)

lemma enter_inside (c : Grid) (p v : Point) (h : Entry c p v) :
    ∃ t : ℝ, 0 < t ∧ Inside c (line p v t) := by
  let f (d : Dir) :=
    if level c d p < 6 then (6-level c d p)/(abs (normal d v) + 1) else 1
  have hf (d : Dir) : 0 < f d := by
    dsimp [f]
    split
    · exact div_pos (by linarith) (by positivity)
    · exact zero_lt_one
  obtain ⟨t, ht, hts⟩ := positive_cap f
      [Dir.e, Dir.ne, Dir.nw, Dir.w, Dir.sw, Dir.se] (fun d _ => hf d)
  refine ⟨t, ht, ?_⟩
  intro d
  have hle := hts d (by cases d <;> simp)
  rw [level_line]
  rcases (h d).1.lt_or_eq with hs | hs
  · have hA : 0 < |normal d v| + 1 := by positivity
    have hb : t * (|normal d v| + 1) ≤ 6 - level c d p :=
      (le_div_iff₀ hA).1 (by simpa [f, hs] using hle)
    have hlt := mul_lt_mul_of_pos_left (show normal d v < |normal d v| + 1 by
      linarith [le_abs_self (normal d v)]) ht
    linarith
  · rw [hs]
    have hn := mul_neg_of_pos_of_neg ht ((h d).2 hs)
    linarith

lemma line_line (p v : Point) (s t : ℝ) :
    line (line p v s) v t = line p v (s+t) := by
  apply Prod.ext <;> simp only [line] <;> ring

lemma line_atTime (p v : Point) (s t u : ℝ) (h : s < t) :
    atTime (line p v s) (line p v t) ((u-s)/(t-s)) = line p v u := by
  have hn : t-s ≠ 0 := sub_ne_zero.mpr h.ne'
  have he : ((u-s)/(t-s))*(t-s) = u-s := div_mul_cancel₀ _ hn
  apply Prod.ext <;> simp only [line, atTime]
  · linear_combination v.1 * he
  · linear_combination v.2 * he

lemma ray_to_trace (A B C : ℝ) (p : Point)
    (hp : affineValue A B C p = 0) (c : Grid) (r : ℝ) (ds : List Dir)
    (hg : LinePass A B C c ds) (he : Entry c (line p (tangent A B) r) (tangent A B)) :
    ∃ t : ℝ, r < t ∧ ∀ s ≤ r,
      Trace (line p (tangent A B) s) (line p (tangent A B) t) c ((r-s)/(t-s)) ds := by
  let v := tangent A B
  change Entry c (line p v r) v at he
  change ∃ t : ℝ, r < t ∧ ∀ s ≤ r, Trace (line p v s) (line p v t) c ((r-s)/(t-s)) ds
  induction ds generalizing c r with
  | nil =>
    obtain ⟨u, hu, hi⟩ := enter_inside c (line p v r) v he
    rw [line_line] at hi
    exact ⟨r+u, by linarith, fun _ _ => hi⟩
  | cons d ds ih =>
    obtain ⟨hl, hr, hrest⟩ := hg
    obtain ⟨q, hq, hgate, hv⟩ := crossing_of_signs A B C c d hl hr
    change 0 < normal d v at hv
    have hn : A ≠ 0 ∨ B ≠ 0 := by
      by_contra! hn
      simp [v, tangent, normal, hn.1, hn.2] at hv
    obtain ⟨u, rfl⟩ := same_line A B C p q hp hq hn
    have hru : r < u := by
      have hlt := (he d).1.lt_of_ne (fun hz => (not_lt_of_ge hv.le) ((he d).2 hz))
      have hge := hgate.1
      rw [level_line] at hlt hge
      exact lt_of_mul_lt_mul_right (by linarith : r * normal d v < u * normal d v) hv.le
    obtain ⟨t, hut, ht⟩ := ih (next c d) u hrest
      (entry_after_gate c d _ v hgate hv)
    refine ⟨t, hru.trans hut, fun s hs => ?_⟩
    have hst := (hs.trans_lt hru).trans hut
    have hden := sub_pos.mpr hst
    refine ⟨(u-s)/(t-s), (div_lt_div_iff_of_pos_right hden).2 (by linarith),
      (div_lt_one hden).2 (by linarith), ?_, ?_, ht s (hs.trans hru.le)⟩
    · rw [line_atTime p v s t u hst]
      exact hgate
    · rw [level_line, level_line]
      exact add_lt_add_right (mul_lt_mul_of_pos_right hst hv) _

lemma trace_end {p q : Point} {c : Grid} {r : ℝ} {ds : List Dir} (h : Trace p q c r ds) :
    Inside (walkEnd c ds) q := by
  induction ds generalizing c r with
  | nil => exact h
  | cons d ds ih =>
    obtain ⟨t, _, _, _, _, ht⟩ := h
    exact ih ht

lemma realize_pass (ds : List Dir) (w : Element)
    (hw : transport (0,0) ident ds = w) (A B C : ℝ)
    (hg : LinePass A B C (0,0) ds) : Realized w := by
  cases ds with
  | nil =>
    have hw' : ident = w := hw
    subst w
    have hi : Inside (0,0) (0,0) := by
      intro d
      cases d <;> norm_num [level, step]
    have hj : Inside (0,0) (1,0) := by
      intro d
      cases d <;> norm_num [level, step]
    exact ⟨(0,0), (1,0), [], hi, hj, hj, rfl⟩
  | cons d ds =>
    let v := tangent A B
    let v' : Point := (-v.1,-v.2)
    obtain ⟨z, hz, hgate, hv⟩ := crossing_of_signs A B C (0,0) d hg.1 hg.2.1
    have he : Entry (0,0) z v' := by
      intro f
      by_cases he : f = d
      · subst f
        refine ⟨hgate.1.le, fun _ => ?_⟩
        change 0 < normal d v at hv
        simp only [normal, v'] at hv ⊢
        linarith
      · exact ⟨(hgate.2 f he).le, fun h => ((hgate.2 f he).ne h).elim⟩
    obtain ⟨s, _, hs⟩ := enter_inside (0,0) z v' he
    let p := line z v (-s)
    have hp : Inside (0,0) p := by
      have h : line z v' s = p := by
        apply Prod.ext <;> simp [p, line, v']
      rwa [h] at hs
    have hpzero : affineValue A B C p = 0 := by
      unfold p v
      rwa [value_line]
    have hp₀ : line p v 0 = p := by simp [line]
    have he₀ : Entry (0,0) (line p v 0) v := by
      rw [hp₀]
      exact fun f => ⟨(hp f).le, fun hz => ((hp f).ne hz).elim⟩
    obtain ⟨t, _, ht⟩ := ray_to_trace A B C p hpzero (0,0) 0 (d :: ds) hg he₀
    have htr := ht 0 le_rfl
    rw [hp₀, sub_self, zero_div] at htr
    have hq := trace_end htr
    rw [← transport_end (0,0) ident (d :: ds) rfl, hw] at hq
    exact ⟨p, line p v t, d :: ds, hp, hq, htr, hw⟩

end HexProof473013

namespace HexProof473013

abbrev Row := ℤ × ℤ × ℤ

def shiftRow (r : Row) : Row := (r.2.1, r.2.2, 0)

def combineRows (p n : Row) : Row :=
  (p.1*n.2.1 - n.1*p.2.1, p.1*n.2.2 - n.1*p.2.2, 0)

/-- Eliminate the first variable. Each positive coefficient gives a lower
bound, each negative coefficient gives an upper bound, and every lower bound
must be strictly below every upper bound. The remaining variables shift left. -/
def eliminate (rs : List Row) : List Row :=
  ((rs.filter fun r => decide (r.1 = 0)).map shiftRow) ++
    ((rs.filter fun r => decide (0 < r.1)).flatMap fun p =>
      (rs.filter fun r => decide (r.1 < 0)).map (combineRows p))

def restValue (r : Row) (y z : ℝ) : ℝ := (r.2.1 : ℝ)*y + (r.2.2 : ℝ)*z

def Holds (rs : List Row) (x y z : ℝ) : Prop :=
  ∀ r ∈ rs, 0 < (r.1 : ℝ)*x + restValue r y z

lemma eliminate_mem (rs : List Row) (r : Row) :
    r ∈ eliminate rs ↔
      (∃ u ∈ rs, u.1 = 0 ∧ shiftRow u = r) ∨
        ∃ p ∈ rs, 0 < p.1 ∧ ∃ n ∈ rs, n.1 < 0 ∧ combineRows p n = r := by
  simp only [eliminate, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro (⟨u, ⟨hu, hz⟩, rfl⟩ | ⟨p, ⟨hp, hpos⟩, n, ⟨hn, hneg⟩, rfl⟩)
    · exact .inl ⟨u, hu, hz, rfl⟩
    · exact .inr ⟨p, hp, hpos, n, hn, hneg, rfl⟩
  · rintro (⟨u, hu, hz, rfl⟩ | ⟨p, hp, hpos, n, hn, hneg, rfl⟩)
    · exact .inl ⟨u, ⟨hu, hz⟩, rfl⟩
    · exact .inr ⟨p, ⟨hp, hpos⟩, n, ⟨hn, hneg⟩, rfl⟩

lemma shift_value (r : Row) (y z w : ℝ) :
    ((shiftRow r).1 : ℝ)*y + restValue (shiftRow r) z w = restValue r y z := by
  simp [shiftRow, restValue]

lemma combine_value (p n : Row) (y z w : ℝ) :
    ((combineRows p n).1 : ℝ)*y + restValue (combineRows p n) z w =
      (p.1 : ℝ)*restValue n y z - (n.1 : ℝ)*restValue p y z := by
  simp [combineRows, restValue]
  ring

lemma cross_bounds (p n : Row) (hp : 0 < p.1) (hn : n.1 < 0) (y z : ℝ) :
    -restValue p y z / (p.1 : ℝ) < restValue n y z / -(n.1 : ℝ) ↔
      0 < (p.1 : ℝ)*restValue n y z - (n.1 : ℝ)*restValue p y z := by
  have hp' : 0 < (p.1 : ℝ) := by exact_mod_cast hp
  have hn' : 0 < -(n.1 : ℝ) := by exact neg_pos.mpr (by exact_mod_cast hn)
  rw [div_lt_div_iff₀ hp' hn']
  constructor <;> intro h <;> linarith only [h]

lemma eliminate_iff (rs : List Row) (y z w : ℝ) :
    (∃ x, Holds rs x y z) ↔ Holds (eliminate rs) y z w := by
  constructor
  · rintro ⟨x, hx⟩ r hr
    rcases (eliminate_mem rs r).1 hr with ⟨a, ha, h0, rfl⟩ | ⟨p, hp, hp', n, hn, hn', rfl⟩
    · rw [shift_value]
      simpa [h0] using hx a ha
    · rw [combine_value]
      have hl := hx p hp
      have hu := hx n hn
      have hpc : 0 < (p.1 : ℝ) := by exact_mod_cast hp'
      have hnc : 0 < -(n.1 : ℝ) := neg_pos.mpr (by exact_mod_cast hn')
      apply (cross_bounds p n hp' hn' y z).1
      have hxl : -restValue p y z / (p.1 : ℝ) < x := by
        apply (div_lt_iff₀ hpc).2
        linarith only [hl]
      have hxu : x < restValue n y z / -(n.1 : ℝ) := by
        apply (lt_div_iff₀ hnc).2
        linarith only [hu]
      exact hxl.trans hxu
  · intro h
    classical
    let lower := ((rs.filter fun r => decide (0 < r.1)).map
      (fun r => -restValue r y z / (r.1 : ℝ))).toFinset
    let upper := ((rs.filter fun r => decide (r.1 < 0)).map
      (fun r => restValue r y z / -(r.1 : ℝ))).toFinset
    obtain ⟨x, hlo, hhi⟩ := Order.exists_between_finsets lower upper (by
      intro l hl u hu
      simp only [lower, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hl
      simp only [upper, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hu
      obtain ⟨p, ⟨hp, hp'⟩, rfl⟩ := hl
      obtain ⟨n, ⟨hn, hn'⟩, rfl⟩ := hu
      apply (cross_bounds p n hp' hn' y z).2
      rw [← combine_value p n y z w]
      exact h _ ((eliminate_mem rs _).2 (.inr ⟨p, hp, hp', n, hn, hn', rfl⟩)))
    refine ⟨x, fun r hr => ?_⟩
    rcases lt_trichotomy r.1 0 with hn | hz | hp
    · have hb := hhi (restValue r y z / -(r.1 : ℝ)) (by
        simpa only [upper, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
          using ⟨r, ⟨hr, hn⟩, rfl⟩)
      have hnc : 0 < -(r.1 : ℝ) := neg_pos.mpr (by exact_mod_cast hn)
      have := (lt_div_iff₀ hnc).1 hb
      linarith
    · have hb := h _ ((eliminate_mem rs _).2 (.inl ⟨r, hr, hz, rfl⟩))
      rw [shift_value] at hb
      simpa [hz] using hb
    · have hb := hlo (-restValue r y z / (r.1 : ℝ)) (by
        simpa only [lower, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
          using ⟨r, ⟨hr, hp⟩, rfl⟩)
      have hpc : 0 < (r.1 : ℝ) := by exact_mod_cast hp
      have := (div_lt_iff₀ hpc).1 hb
      linarith

def feasible (rs : List Row) : Bool := (eliminate (eliminate (eliminate rs))).isEmpty

lemma feasible_iff (rs : List Row) : feasible rs = true ↔ ∃ x y z, Holds rs x y z := by
  have h₁ : (∃ x y z, Holds rs x y z) ↔ ∃ y z, Holds (eliminate rs) y z 0 := by
    constructor
    · rintro ⟨x, y, z, h⟩
      exact ⟨y, z, (eliminate_iff rs y z 0).1 ⟨x, h⟩⟩
    · rintro ⟨y, z, h⟩
      obtain ⟨x, hx⟩ := (eliminate_iff rs y z 0).2 h
      exact ⟨x, y, z, hx⟩
  have h₂ : (∃ y z, Holds (eliminate rs) y z 0) ↔ ∃ z, Holds (eliminate (eliminate rs)) z 0 0 := by
    constructor
    · rintro ⟨y, z, h⟩
      exact ⟨z, (eliminate_iff (eliminate rs) z 0 0).1 ⟨y, h⟩⟩
    · rintro ⟨z, h⟩
      obtain ⟨y, hy⟩ := (eliminate_iff (eliminate rs) z 0 0).2 h
      exact ⟨y, z, hy⟩
  rw [h₁, h₂, eliminate_iff _ _ _ 0]
  unfold feasible
  generalize eliminate (eliminate (eliminate rs)) = ts
  cases ts with
  | nil => simp [Holds]
  | cons r rs =>
    constructor
    · intro h
      simp at h
    · intro h
      have hh := h r (List.mem_cons_self)
      simp [restValue] at hh


end HexProof473013

namespace HexProof473013
open Hex473013

def gateRows (c u : Grid) : List Row :=
  let L := vertex c u (-1)
  let R := vertex c u 1
  [(-L.1, -L.2, -1), (R.1, R.2, 1)]

def mirrorGrid (c u p : Grid) : Grid :=
  let k := 1 - dot u (p.1-c.1,p.2-c.2)
  (p.1+k*u.1, p.2+k*u.2)

/-- The current cell, the accumulated affine map, and the gate constraints. -/
abbrev ScanState := Grid × Element × List Row

def scanStep (s : ScanState) (u : Grid) : ScanState :=
  let c := s.1
  let w := s.2.1
  (addGrid c u, (mirrorGrid c u w.1, mirrorGrid c u w.2.1, mirrorGrid c u w.2.2),
    gateRows c u ++ s.2.2)

def scan (s : ScanState) (us : List Grid) : ScanState := us.foldl scanStep s

lemma holds_gateRows (c u : Grid) (A B C : ℝ) (rs : List Row) :
    Holds (gateRows c u ++ rs) A B C ↔
      affineValue A B C (castPoint (vertex c u (-1))) < 0 ∧
      0 < affineValue A B C (castPoint (vertex c u 1)) ∧ Holds rs A B C := by
  let L := vertex c u (-1)
  let R := vertex c u 1
  change (∀ r ∈ ((-L.1,-L.2,-1) :: (R.1,R.2,1) :: rs), _) ↔ _
  simp only [List.forall_mem_cons, restValue, Int.cast_neg, Int.cast_one]
  change (0 < -(L.1 : ℝ)*A + (-(L.2 : ℝ)*B + -1*C) ∧
    0 < (R.1 : ℝ)*A + ((R.2 : ℝ)*B + 1*C) ∧ Holds rs A B C) ↔ _
  simp only [affineValue, castPoint]
  constructor <;> rintro ⟨hl, hr, hs⟩ <;>
    exact ⟨by linarith only [hl], by linarith only [hr], hs⟩

lemma scan_step_dir (c : Grid) (w : Element) (rs : List Row) (d : Dir) :
    scanStep (c,w,rs) (step d) = (next c d, applyMirror c d w, gateRows c (step d) ++ rs) := rfl

lemma scan_transport (c : Grid) (w : Element) (ds : List Dir) (rs : List Row) :
    (scan (c,w,rs) (ds.map step)).2.1 = transport c w ds := by
  induction ds generalizing c w rs with
  | nil => rfl
  | cons d ds ih =>
    simp only [scan, List.map_cons, List.foldl_cons, scan_step_dir, transport]
    exact ih (next c d) (applyMirror c d w) (gateRows c (step d) ++ rs)

lemma scan_holds (c : Grid) (w : Element) (ds : List Dir) (rs : List Row) (A B C : ℝ) :
    Holds (scan (c,w,rs) (ds.map step)).2.2 A B C ↔
      Holds rs A B C ∧ LinePass A B C c ds := by
  induction ds generalizing c w rs with
  | nil => simp [scan, LinePass]
  | cons d ds ih =>
    change Holds (scan (scanStep (c,w,rs) (step d)) (ds.map step)).2.2 A B C ↔ _
    rw [scan_step_dir, ih, holds_gateRows]
    simp only [LinePass]
    tauto

def movements : List Grid := [step .e, step .ne, step .nw, step .w, step .sw, step .se]

def galleries : ℕ → List (List Grid)
  | 0 => [[]]
  | n+1 => [] :: movements.flatMap (fun u => (galleries n).map (List.cons u))

lemma movements_iff (u : Grid) : u ∈ movements ↔ ∃ d : Dir, step d = u := by
  constructor
  · simp only [movements, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨.e, rfl⟩
    · exact ⟨.ne, rfl⟩
    · exact ⟨.nw, rfl⟩
    · exact ⟨.w, rfl⟩
    · exact ⟨.sw, rfl⟩
    · exact ⟨.se, rfl⟩
  · rintro ⟨d, rfl⟩
    cases d <;> simp [movements]

lemma galleries_iff (n : ℕ) (us : List Grid) :
    us ∈ galleries n ↔ ∃ ds : List Dir, ds.length ≤ n ∧ ds.map step = us := by
  induction n generalizing us with
  | zero =>
    simp [galleries]
  | succ n ih =>
    simp only [galleries, List.mem_cons, List.mem_flatMap, List.mem_map, movements_iff, ih]
    constructor
    · rintro (rfl | ⟨u, ⟨d, rfl⟩, _, ⟨ds, hn, rfl⟩, rfl⟩)
      · exact ⟨[], Nat.zero_le _, rfl⟩
      · exact ⟨d :: ds, Nat.succ_le_succ hn, rfl⟩
    · rintro ⟨ds, hn, rfl⟩
      cases ds with
      | nil => exact .inl rfl
      | cons d ds =>
        exact .inr ⟨step d, ⟨d, rfl⟩, ds.map step, ⟨ds, Nat.le_of_succ_le_succ hn, rfl⟩, rfl⟩

def acceptsGallery (us : List Grid) (w : Element) : Bool :=
  let s := scan ((0,0),ident,[]) us
  decide (s.2.1 = w) && feasible s.2.2

def checkElement (w : Element) : Bool :=
  (galleries (galleryBound w.1)).any (fun us => acceptsGallery us w)

lemma checkElement_iff (w : Element) : checkElement w = true ↔ Realized w := by
  simp only [checkElement, List.any_eq_true, galleries_iff]
  constructor
  · rintro ⟨_, ⟨ds, _, rfl⟩, hc⟩
    simp only [acceptsGallery, Bool.and_eq_true, decide_eq_true_eq, scan_transport, feasible_iff,
      scan_holds] at hc
    obtain ⟨hw, A, B, C, _, hp⟩ := hc
    exact realize_pass ds w hw A B C hp
  · rintro ⟨p, q, ds, _, _, htrace, hw⟩
    refine ⟨ds.map step, ⟨ds, gallery_bound htrace hw, rfl⟩, ?_⟩
    simp only [acceptsGallery, Bool.and_eq_true, decide_eq_true_eq, scan_transport, feasible_iff,
      scan_holds]
    exact ⟨hw, _, _, _, by simp [Holds], pass_of_trace p q (0,0) 0 ds htrace⟩


end HexProof473013

namespace HexProof473013
open Encodable

lemma encode_int_pos (n : ℕ) : encode (Int.ofNat n) = 2*n := by rfl
lemma encode_int_neg (n : ℕ) : encode (Int.negSucc n) = 2*n+1 := by rfl

/-- Integer codes record the sign in the least significant bit. -/
lemma primToNat : Primrec Int.toNat := by
  have hmod := Primrec.nat_mod.comp (Primrec.id : Primrec (@id ℕ)) (Primrec.const 2)
  have hdiv := Primrec.nat_div.comp (Primrec.id : Primrec (@id ℕ)) (Primrec.const 2)
  have h : Primrec (fun n : ℕ => if n % 2 = 0 then n / 2 else 0) :=
    Primrec.ite (Primrec.eq.comp hmod (Primrec.const 0)) hdiv (Primrec.const 0)
  exact (h.comp (Primrec.encode : Primrec (@encode ℤ _))).of_eq (by
    intro x
    cases x with
    | ofNat a =>
      rw [encode_int_pos]
      change (if 2*a % 2 = 0 then 2*a / 2 else 0) = a
      split <;> omega
    | negSucc a =>
      rw [encode_int_neg]
      change (if (2*a+1) % 2 = 0 then (2*a+1) / 2 else 0) = 0
      split <;> omega)

lemma primNegToNat : Primrec (fun x : ℤ => (-x).toNat) := by
  have hmod := Primrec.nat_mod.comp (Primrec.id : Primrec (@id ℕ)) (Primrec.const 2)
  have hdiv := Primrec.nat_div.comp (Primrec.id : Primrec (@id ℕ)) (Primrec.const 2)
  have h : Primrec (fun n : ℕ => if n % 2 = 0 then 0 else n / 2 + 1) :=
    Primrec.ite (Primrec.eq.comp hmod (Primrec.const 0)) (Primrec.const 0)
      (Primrec.nat_add.comp hdiv (Primrec.const 1))
  exact (h.comp (Primrec.encode : Primrec (@encode ℤ _))).of_eq (by
    intro x
    cases x with
    | ofNat a =>
      rw [encode_int_pos]
      change (if (2*a) % 2 = 0 then 0 else (2*a) / 2 + 1) = (-(a : ℤ)).toNat
      split <;> omega
    | negSucc a =>
      rw [encode_int_neg]
      change (if (2*a+1) % 2 = 0 then 0 else (2*a+1) / 2 + 1) = a+1
      split <;> omega)

lemma int_parts (x : ℤ) : (x.toNat : ℤ) - ((-x).toNat : ℤ) = x := by omega

lemma primIntDiff : Primrec₂ (fun a b : ℕ => (a : ℤ) - b) := by
  change Primrec (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)
  apply Primrec.encode_iff.1
  have hl : Primrec (fun p : ℕ × ℕ => 2 * (p.1-p.2)) :=
    Primrec.nat_mul.comp (.const 2) Primrec.nat_sub
  have hr : Primrec (fun p : ℕ × ℕ => 2 * (p.2-p.1-1) + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp .snd .fst) (.const 1))) (.const 1)
  exact (Primrec.ite (Primrec.nat_le.comp .snd .fst) hl hr).of_eq (by
    rintro ⟨a,b⟩
    dsimp only
    split_ifs with h
    · rw [show (a : ℤ) - b = Int.ofNat (a-b) by exact (Int.ofNat_sub h).symm, encode_int_pos]
    · rw [show (a : ℤ) - b = Int.negSucc (b-a-1) by omega, encode_int_neg])

lemma primIntAbs : Primrec Int.natAbs :=
  (Primrec.nat_add.comp primToNat primNegToNat).of_eq (by intro x; omega)

lemma primIntNeg : Primrec (fun a : ℤ => -a) :=
  (primIntDiff.comp primNegToNat primToNat).of_eq (by intro a; omega)

lemma primIntAdd : Primrec₂ (fun a b : ℤ => a+b) := by
  have hp := Primrec.nat_add.comp (primToNat.comp (Primrec.fst : Primrec (@Prod.fst ℤ ℤ)))
    (primToNat.comp Primrec.snd)
  have hn := Primrec.nat_add.comp (primNegToNat.comp (Primrec.fst : Primrec (@Prod.fst ℤ ℤ)))
    (primNegToNat.comp Primrec.snd)
  exact (primIntDiff.comp hp hn).to₂.of_eq (by intro a b; push_cast; omega)

lemma primIntSub : Primrec₂ (fun a b : ℤ => a-b) :=
  (primIntAdd.comp Primrec.fst (primIntNeg.comp Primrec.snd)).to₂.of_eq (by
    intro a b
    exact (sub_eq_add_neg a b).symm)

lemma primIntMul : Primrec₂ (fun a b : ℤ => a*b) := by
  have pa := primToNat.comp (Primrec.fst : Primrec (@Prod.fst ℤ ℤ))
  have pb := primToNat.comp (Primrec.snd : Primrec (@Prod.snd ℤ ℤ))
  have na := primNegToNat.comp (Primrec.fst : Primrec (@Prod.fst ℤ ℤ))
  have nb := primNegToNat.comp (Primrec.snd : Primrec (@Prod.snd ℤ ℤ))
  exact (primIntDiff.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp pa pb) (Primrec.nat_mul.comp na nb))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp pa nb) (Primrec.nat_mul.comp na pb))).to₂.of_eq (by
      intro a b
      dsimp only
      push_cast
      calc
        _ = ((a.toNat : ℤ) - (-a).toNat) * ((b.toNat : ℤ) - (-b).toNat) := by ring
        _ = a*b := by rw [int_parts, int_parts])

lemma primIntLt : PrimrecRel (fun a b : ℤ => a < b) := by
  have pa := primToNat.comp (Primrec.fst : Primrec (@Prod.fst ℤ ℤ))
  have pb := primToNat.comp (Primrec.snd : Primrec (@Prod.snd ℤ ℤ))
  have na := primNegToNat.comp (Primrec.fst : Primrec (@Prod.fst ℤ ℤ))
  have nb := primNegToNat.comp (Primrec.snd : Primrec (@Prod.snd ℤ ℤ))
  exact (Primrec.nat_lt.comp (Primrec.nat_add.comp pa nb)
    (Primrec.nat_add.comp pb na)).primrecRel.of_eq (by intro a b; omega)

end HexProof473013

namespace HexProof473013
open Hex473013

lemma primNx : Primrec nx :=
  primIntAdd.comp (primIntMul.comp (.const 2) .fst) .snd

lemma primNy : Primrec ny :=
  primIntAdd.comp .fst (primIntMul.comp (.const 2) .snd)

lemma primDot : Primrec₂ dot := by
  have hx : Primrec (fun p : Grid × Grid => p.2.1) := Primrec.fst.comp .snd
  have hy : Primrec (fun p : Grid × Grid => p.2.2) := Primrec.snd.comp .snd
  exact (primIntAdd.comp (primIntMul.comp (primNx.comp .fst) hx)
    (primIntMul.comp (primNy.comp .fst) hy)).to₂

lemma primAddGrid : Primrec₂ addGrid := by
  have h₁ : Primrec (@Prod.fst Grid Grid) := .fst
  have h₂ : Primrec (@Prod.snd Grid Grid) := .snd
  exact ((primIntAdd.comp (Primrec.fst.comp h₁) (Primrec.fst.comp h₂)).pair
    (primIntAdd.comp (Primrec.snd.comp h₁) (Primrec.snd.comp h₂))).to₂

lemma primVertex : Primrec (fun p : Grid × Grid × ℤ => vertex p.1 p.2.1 p.2.2) := by
  have hc : Primrec (fun p : Grid × Grid × ℤ => p.1) := .fst
  have hu : Primrec (fun p : Grid × Grid × ℤ => p.2.1) := Primrec.fst.comp .snd
  have hs : Primrec (fun p : Grid × Grid × ℤ => p.2.2) := Primrec.snd.comp .snd
  exact (primIntSub.comp
      (primIntAdd.comp (primIntMul.comp (.const 6) (Primrec.fst.comp hc))
        (primIntMul.comp (.const 3) (Primrec.fst.comp hu)))
      (primIntMul.comp hs (primNy.comp hu))).pair
    (primIntAdd.comp
      (primIntAdd.comp (primIntMul.comp (.const 6) (Primrec.snd.comp hc))
        (primIntMul.comp (.const 3) (Primrec.snd.comp hu)))
      (primIntMul.comp hs (primNx.comp hu)))

lemma primGateRows : Primrec₂ gateRows := by
  have hl : Primrec (fun p : Grid × Grid => vertex p.1 p.2 (-1)) :=
    primVertex.comp (Primrec.fst.pair (Primrec.snd.pair (.const (-1))))
  have hr : Primrec (fun p : Grid × Grid => vertex p.1 p.2 1) :=
    primVertex.comp (Primrec.fst.pair (Primrec.snd.pair (.const 1)))
  exact (Primrec.list_cons.comp
    ((primIntNeg.comp (Primrec.fst.comp hl)).pair ((primIntNeg.comp (Primrec.snd.comp hl)).pair (.const (-1))))
    (Primrec.list_cons.comp ((Primrec.fst.comp hr).pair ((Primrec.snd.comp hr).pair (.const 1)))
      (.const []))).to₂

lemma primMirrorGrid : Primrec (fun p : Grid × Grid × Grid => mirrorGrid p.1 p.2.1 p.2.2) := by
  have hc : Primrec (fun p : Grid × Grid × Grid => p.1) := .fst
  have hu : Primrec (fun p : Grid × Grid × Grid => p.2.1) := Primrec.fst.comp .snd
  have hp : Primrec (fun p : Grid × Grid × Grid => p.2.2) := Primrec.snd.comp .snd
  have hdiff := (primIntSub.comp (Primrec.fst.comp hp) (Primrec.fst.comp hc)).pair
    (primIntSub.comp (Primrec.snd.comp hp) (Primrec.snd.comp hc))
  have hk := primIntSub.comp (.const 1) (primDot.comp hu hdiff)
  exact (primIntAdd.comp (Primrec.fst.comp hp) (primIntMul.comp hk (Primrec.fst.comp hu))).pair
    (primIntAdd.comp (Primrec.snd.comp hp) (primIntMul.comp hk (Primrec.snd.comp hu)))

lemma primScanLift {α : Type} [Primcodable α] {c u : α → Grid} {w : α → Element}
    {rs : α → List Row} (hc : Primrec c) (hu : Primrec u)
    (hw : Primrec w) (hrs : Primrec rs) :
    Primrec (fun p => (addGrid (c p) (u p),
      (mirrorGrid (c p) (u p) (w p).1, mirrorGrid (c p) (u p) (w p).2.1,
        mirrorGrid (c p) (u p) (w p).2.2),
      gateRows (c p) (u p) ++ rs p)) := by
  have hm {f : α → Grid} (hf : Primrec f) : Primrec (fun p => mirrorGrid (c p) (u p) (f p)) :=
    primMirrorGrid.comp (hc.pair (hu.pair hf))
  have hreflected := (hm (Primrec.fst.comp hw)).pair
    ((hm (Primrec.fst.comp (Primrec.snd.comp hw))).pair (hm (Primrec.snd.comp (Primrec.snd.comp hw))))
  have hrows := Primrec.list_append.comp (primGateRows.comp hc hu) hrs
  exact (primAddGrid.comp hc hu).pair (hreflected.pair hrows)

lemma primScanStep : Primrec₂ scanStep := by
  change Primrec (fun p : ScanState × Grid => scanStep p.1 p.2)
  unfold scanStep
  have hc : Primrec (fun p : ScanState × Grid => p.1.1) := Primrec.fst.comp .fst
  have hu : Primrec (fun p : ScanState × Grid => p.2) := .snd
  have hw : Primrec (fun p : ScanState × Grid => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp .fst)
  have hrs : Primrec (fun p : ScanState × Grid => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp .fst)
  exact primScanLift hc hu hw hrs

lemma primFoldl {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → β → α} (hf : Primrec₂ f) : Primrec₂ (fun s (ds : List β) => ds.foldl f s) := by
  change Primrec (fun p : α × List β => p.2.foldl f p.1)
  have hpair : Primrec (fun p : α × β => f p.1 p.2) := hf
  have h : Primrec₂ (fun (_ : α × List β) (p : α × β) => f p.1 p.2) :=
    Primrec.comp₂ hpair Primrec₂.right
  exact Primrec.list_foldl .snd .fst h

lemma primScan : Primrec₂ scan := primFoldl primScanStep

lemma primShift : Primrec shiftRow := by
  exact (Primrec.fst.comp (Primrec.snd : Primrec (@Prod.snd ℤ (ℤ × ℤ)))).pair
    ((Primrec.snd.comp Primrec.snd).pair (.const 0))

lemma primCombine : Primrec₂ combineRows := by
  have hp : Primrec (@Prod.fst Row Row) := .fst
  have hn : Primrec (@Prod.snd Row Row) := .snd
  have hd {f : Row → ℤ} (hf : Primrec f) :
      Primrec (fun a : Row × Row => a.1.1 * f a.2 - a.2.1 * f a.1) :=
    primIntSub.comp (primIntMul.comp (Primrec.fst.comp hp) (hf.comp hn))
      (primIntMul.comp (Primrec.fst.comp hn) (hf.comp hp))
  exact ((hd (Primrec.fst.comp .snd)).pair ((hd (Primrec.snd.comp .snd)).pair (.const 0))).to₂

lemma primEliminate : Primrec eliminate := by
  have hz : Primrec (fun rs : List Row => rs.filter (fun r => decide (r.1 = 0))) :=
    Primrec.listFilter (Primrec.eq.comp .fst (.const 0))
  have hp : Primrec (fun rs : List Row => rs.filter (fun r => decide (0 < r.1))) :=
    Primrec.listFilter (primIntLt.comp (.const 0) .fst)
  have hn : Primrec (fun rs : List Row => rs.filter (fun r => decide (r.1 < 0))) :=
    Primrec.listFilter (primIntLt.comp .fst (.const 0))
  have hmap : Primrec₂ (fun (rs : List Row) (p : Row) => (rs.filter (fun r => decide (r.1 < 0))).map (combineRows p)) :=
    (Primrec.list_map (hn.comp .fst) (primCombine.comp (Primrec.snd.comp .fst) .snd).to₂).to₂
  exact Primrec.list_append.comp
    (Primrec.list_map hz (primShift.comp .snd).to₂) (Primrec.list_flatMap hp hmap)

lemma primFeasible : Primrec feasible := by
  have h : Primrec (fun rs => eliminate (eliminate (eliminate rs))) :=
    primEliminate.comp (primEliminate.comp primEliminate)
  exact (Primrec.eq.decide.comp (Primrec.list_length.comp h) (Primrec.const 0)).of_eq (by
    intro rs
    unfold feasible
    cases eliminate (eliminate (eliminate rs)) <;> rfl)

lemma primGalleries : Primrec galleries := by
  have hm : Primrec₂ (fun (gs : List (List Grid)) (u : Grid) => gs.map (List.cons u)) :=
    (Primrec.list_map .fst (Primrec.list_cons.comp (Primrec.snd.comp .fst) .snd).to₂).to₂
  have h : Primrec (fun gs : List (List Grid) => [] :: movements.flatMap
      (fun u => gs.map (List.cons u))) :=
    Primrec.list_cons.comp (.const []) (Primrec.list_flatMap (.const movements) hm)
  let f : ℕ → List (List Grid) :=
    Nat.rec [[]] (fun _ gs => [] :: movements.flatMap (fun u => gs.map (List.cons u)))
  have hf : Primrec f := Primrec.nat_rec₁ [[]] (h.comp₂ Primrec₂.right)
  apply hf.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change [] :: movements.flatMap (fun u => (f n).map (List.cons u)) =
      [] :: movements.flatMap (fun u => (galleries n).map (List.cons u))
    rw [ih]

lemma primGalleryBound : Primrec galleryBound :=
  Primrec.nat_mul.comp (.const 2)
    (Primrec.nat_add.comp (primIntAbs.comp .fst) (primIntAbs.comp .snd))

lemma primAcceptsGallery : Primrec₂ acceptsGallery := by
  have hs : Primrec (fun x : List Grid × Element => scan ((0,0),ident,[]) x.1) :=
    primScan.comp (.const _) .fst
  exact (Primrec.and.comp
    (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.snd.comp hs)) .snd)
    (primFeasible.comp (Primrec.snd.comp (Primrec.snd.comp hs)))).to₂

lemma primCheckElement : Primrec checkElement := by
  have hp : PrimrecRel (fun us w => acceptsGallery us w = true) :=
    Primrec.eq.comp primAcceptsGallery (.const true)
  exact (hp.exists_mem_list.comp (primGalleries.comp (primGalleryBound.comp .fst)) .id).decide.of_eq
    (by
      intro w
      apply Bool.eq_iff_iff.mpr
      simp only [checkElement, decide_eq_true_eq, List.any_eq_true, id_eq])

def test (n : ℕ) : Bool := checkElement ((Encodable.decode n).getD ident)

lemma test_prim : Primrec test :=
  primCheckElement.comp (Primrec.option_getD.comp Primrec.decode (.const ident))

lemma test_correct (w : Element) : test (Encodable.encode w) = true ↔ Realized w := by
  unfold test
  rw [Encodable.encodek]
  exact checkElement_iff w

end HexProof473013

theorem OMA.solution : type_of% @OMA.S_mo_473013.main := by
  exact ⟨⟨HexProof473013.test, HexProof473013.test_prim.to_comp,
    fun g _ => HexProof473013.test_correct g⟩⟩
