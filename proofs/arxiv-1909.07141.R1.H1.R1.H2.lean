import OMAReductions.R_arxiv_1909_07141_R1_H1_R1

/-!
# Disproportionate division by reversible scheduling

We prove H2 of the three-color split by @pmcao. We use the balanced-word
formulation and the connection to cake cutting established in the merged
reduction by @ryansolves. The underlying question is due to Segal-Halevi
(https://arxiv.org/abs/1803.05470) and Crew, Narayanan and Spirkl
(https://arxiv.org/abs/1909.07141).

## Counting starting positions

For each color choose one of its N beads as a start. A color aims to
collect d i + 1 of its own beads, where d i = a i − 1 in natural numbers.
The first is always collected at its start. Serve unfinished colors as
a stack, so that every start preempts the current color and a completed
color hands control back. Unrequested beads can be ignored.

If this fails, take the latest failing suffix, ignoring all earlier starts.
Its first position b must be a start. Removing that start leaves a successful
suffix, so exactly one frame (i,r) remains at the end. Its color is the one
at b and it has received r + 1 beads with r < d i.

Record (i,r). Keep the starts before b, and in the suffix replace the starts
by the corresponding terminal beads. There is now exactly one marked bead
of every color other than i, and none of i. No position for b is recorded.

This encoding is injective. A step is reversible given its output stack and
terminal bit. For two inputs writing the same code, run backwards from the
common final frame to the later of the two proposed suffix starts. That
position must be a start of i in both inputs. As both already started i
at their respective suffix starts, those positions are equal. The entire
suffix has now been recovered and the earlier starts were kept unchanged.

There are N^n inputs and only (∑ i, d i) N^(n−1) codes. The latter is
strictly smaller since N is positive and ∑ i, a i ≤ N.

## Cuts

In a successful schedule we have one start and one terminal per color.
Use as boundaries the positions just before starts and just after terminals.
Between consecutive boundaries every collected bead belongs to the same
color. Shift the outer two boundaries to the ends and pad with empty pieces
as needed. This leaves at most 2n−2 cuts. The proof of this part uses
prefix counts, so it also covers adjacent starts, simultaneous start and
completion, and coinciding cuts.
-/

namespace QuotaStack

variable {I : Type} [DecidableEq I]

/-- A frame (i,r) records that r+1 beads of color i have been collected.
The target is d i + 1. -/
abbrev Pile (I : Type) := List (I × ℕ)

/-- The second component flags a terminal bead. -/
def fill (d : I → ℕ) (c : I) (r : ℕ) (s : Pile I) : Pile I × Bool :=
  if r = d c then (s, true) else ((c,r) :: s, false)

/-- A start always preempts. Otherwise only the top frame may collect. -/
def step (d : I → ℕ) (c : I) : Bool → Pile I → Pile I × Bool
  | true, s => fill d c 0 s
  | false, [] => ([], false)
  | false, (i,r) :: s =>
    if c = i then fill d c (r+1) s else ((i,r) :: s, false)

/-- Restore the frame before its most recent bead. -/
def unfill (c : I) (r : ℕ) (s : Pile I) : Pile I × Bool :=
  if r = 0 then (s, true) else ((c,r-1) :: s, false)

/-- Reading backwards, a terminal is interpreted as a frame at capacity. -/
def rewind (d : I → ℕ) (c : I) : Pile I × Bool → Pile I × Bool
  | (s, true) => unfill c (d c) s
  | ([], false) => ([], false)
  | ((i,r) :: s, false) =>
    if c = i then unfill c r s else ((i,r) :: s, false)

lemma rewind_fill (d : I → ℕ) (c : I) (r : ℕ) (s : Pile I) :
    rewind d c (fill d c r s) = unfill c r s := by
  by_cases h : r = d c
  · simp [h, fill, rewind]
  · simp [h, fill, rewind]

lemma reversible (d : I → ℕ) (c : I) (b : Bool) (s : Pile I) :
    rewind d c (step d c b s) = (s,b) := by
  cases b
  · rcases s with _|⟨⟨i,r⟩,s⟩
    · rfl
    by_cases h : c = i
    · subst i
      simp [step, rewind_fill, unfill]
    · simp [step,h,rewind]
  · simp [step, rewind_fill, unfill]

/-- One extra earlier arrival can only contribute a single additional
bottom frame. It cannot change the later frames. -/
def Extends (d : I → ℕ) (i : I) (x y : Pile I) : Prop :=
  x = y ∨ ∃ r < d i, x = y ++ [(i,r)]

lemma first_extra (d : I → ℕ) (i : I) :
    Extends d i (step d i true []).1 (step d i false []).1 := by
  by_cases h : 0 = d i
  · exact Or.inl (by simp [step,fill,h])
  exact Or.inr ⟨0,by omega,by simp [step,fill,h]⟩

lemma keep_extra (d : I → ℕ) (i c : I) (b : Bool) {x y : Pile I}
    (h : Extends d i x y) : Extends d i (step d c b x).1 (step d c b y).1 := by
  rcases h with rfl|⟨r,hr,rfl⟩
  · exact Or.inl rfl
  cases b
  · rcases y with _|⟨⟨j,t⟩,s⟩
    · by_cases h : c = i
      · subst c
        by_cases e : r+1 = d i
        · exact Or.inl (by simp [step,fill,e])
        · exact Or.inr ⟨r+1,by omega,by simp [step,fill,e]⟩
      · exact Or.inr ⟨r,hr,by simp [step,h]⟩
    · refine Or.inr ⟨r,hr,?_⟩
      simp only [List.cons_append, step, fill]
      split_ifs <;> rfl
  · refine Or.inr ⟨r,hr,?_⟩
    simp only [step, fill]
    split_ifs <;> rfl

end QuotaStack

namespace QuotaStack

open Finset

variable {I : Type} [DecidableEq I] (d : I → ℕ) (w : ℕ → I)

def pile (x : ℕ → Bool) : ℕ → Pile I
  | 0 => []
  | t+1 => (step d (w t) (x t) (pile x t)).1

def terminal (x : ℕ → Bool) (t : ℕ) : Bool :=
  (step d (w t) (x t) (pile d w x t)).2

def suffix (x : ℕ → Bool) (b t : ℕ) : Bool := if b ≤ t then x t else false

lemma dormant {x : ℕ → Bool} {b t : ℕ} (h : t ≤ b) :
    pile d w (suffix x b) t = [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pile, ih (by omega), show suffix x b t = false by simp [suffix, show ¬ b ≤ t by omega]]
    rfl

lemma back_step {x y : ℕ → Bool} {t : ℕ}
    (h : pile d w x (t+1) = pile d w y (t+1))
    (he : terminal d w x t = terminal d w y t) :
    pile d w x t = pile d w y t ∧ x t = y t := by
  have hh : step d (w t) (x t) (pile d w x t) =
      step d (w t) (y t) (pile d w y t) := Prod.ext h he
  have h' := congrArg (rewind d (w t)) hh
  rwa [reversible,reversible,Prod.mk.injEq] at h'

lemma backtrack {x y : ℕ → Bool} {b L : ℕ} (h : pile d w x L = pile d w y L)
    (he : ∀ t, b ≤ t → t < L → terminal d w x t = terminal d w y t) :
    ∀ t, b ≤ t → t < L → x t = y t := by
  induction L with
  | zero => intro t _ ht; omega
  | succ L ih =>
    intro t ht hL
    obtain ⟨hp,hx⟩ := back_step d w h (he L (by omega) (by omega))
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hL) with rfl | h'
    · exact hx
    · exact ih hp (fun j hj h₁ => he j hj (by omega)) t ht h'

lemma append_arrival {x : ℕ → Bool} {b L : ℕ} (hb : b < L)
    (hnext : pile d w (suffix x (b+1)) L = [])
    (hfail : pile d w (suffix x b) L ≠ []) :
    x b = true ∧ ∃ r < d (w b), pile d w (suffix x b) L = [(w b, r)] := by
  have hstart : x b = true := by
    by_contra! hh
    have he : suffix x b = suffix x (b+1) := by
      funext j
      rcases lt_trichotomy j b with h|rfl|h
      · simp [suffix, show ¬b ≤ j by omega,show ¬b+1 ≤ j by omega]
      · simp [suffix, Bool.eq_false_iff.mpr hh]
      · simp [suffix, show b ≤ j by omega,show b+1 ≤ j by omega]
    exact hfail (he ▸ hnext)
  have extension (t : ℕ) (h : b < t) :
      Extends d (w b) (pile d w (suffix x b) t) (pile d w (suffix x (b+1)) t) := by
    induction t with
    | zero => omega
    | succ t ih =>
      rw [pile,pile]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|h'
      · rw [dormant d w (le_refl b), dormant d w (Nat.le_succ b)]
        simpa [suffix,hstart] using first_extra d (w b)
      · rw [show suffix x b t = x t by simp [suffix,h'.le],
          show suffix x (b+1) t = x t by simp [suffix,show b+1 ≤ t by omega]]
        exact keep_extra d _ _ _ (ih h')
  have he := extension L hb
  rw [hnext] at he
  exact ⟨hstart,he.resolve_left hfail⟩

lemma failing_suffix {x : ℕ → Bool} {L : ℕ} (h : pile d w x L ≠ []) :
    ∃ b < L, x b = true ∧ ∃ r < d (w b), pile d w (suffix x b) L = [(w b,r)] := by
  let S := (range (L+1)).filter fun t => pile d w (suffix x t) L ≠ []
  have hz : 0 ∈ S := by
    have he : suffix x 0 = x := by ext; simp [suffix]
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),he.symm ▸ h⟩
  let b := S.max' ⟨0,hz⟩
  have hb : b ∈ S := S.max'_mem _
  have hbad := (mem_filter.mp hb).2
  have hlt : b < L := lt_of_not_ge fun hge => hbad (dormant d w hge)
  have hnext : pile d w (suffix x (b+1)) L = [] := by
    by_contra hh
    have he : b+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩
    have hle : b+1 ≤ b := le_max' S _ he
    omega
  exact ⟨b,hlt,append_arrival d w hlt hnext hbad⟩

end QuotaStack

namespace QuotaStack

open Finset

variable {I : Type} [DecidableEq I]

def frames (i : I) : Pile I → ℕ
  | [] => 0
  | (c,_) :: s => (if c = i then 1 else 0) + frames i s

def partialCount (i : I) : Pile I → ℕ
  | [] => 0
  | (c,r) :: s => (if c = i then r+1 else 0) + partialCount i s

def top (c : I) : Pile I → Bool
  | [] => false
  | (i,_) :: _ => decide (c = i)

def mark (i c : I) (b : Bool) : ℕ := if c = i ∧ b = true then 1 else 0

lemma step_balance (d : I → ℕ) (i c : I) (b : Bool) (s : Pile I) :
    frames i s + mark i c b =
        frames i (step d c b s).1 + mark i c (step d c b s).2 ∧
    partialCount i s + mark i c (b || top c s) =
        partialCount i (step d c b s).1 + mark i c (step d c b s).2 * (d i + 1) := by
  by_cases h : c = i
  · subst c
    cases b
    · rcases s with _|⟨⟨j,r⟩,s⟩
      · simp [frames, partialCount, step, top, mark]
      by_cases h' : i = j
      · subst j
        simp only [step, fill, if_true, top, decide_true, Bool.false_or]
        split_ifs <;> simp [frames, partialCount, mark] <;> omega
      · simp [step, top, h', mark]
    · simp only [step,fill]
      split_ifs <;> simp [frames,partialCount,mark] <;> omega
  · cases b
    · rcases s with _|⟨⟨j,r⟩,s⟩
      · simp [step,mark,h]
      by_cases h' : c = j
      · subst j
        simp only [step,fill,if_true]
        split_ifs <;> simp [frames,partialCount,mark,h]
      · simp [step,h',mark,h]
    · simp only [step,fill]
      split_ifs <;> simp [frames,partialCount,mark,h]

variable (d : I → ℕ) (w : ℕ → I)

def earned (x : ℕ → Bool) (t : ℕ) : Bool :=
  x t || top (w t) (pile d w x t)

def tally (x : ℕ → Bool) (i : I) (L : ℕ) : ℕ :=
  ∑ t ∈ range L, mark i (w t) (x t)

lemma tally_card (x : ℕ → Bool) (i : I) (L : ℕ) :
    tally w x i L = ((range L).filter fun t => w t = i ∧ x t = true).card := by
  simp only [tally, mark, sum_boole, Nat.cast_id]

lemma balance (x : ℕ → Bool) (i : I) (L : ℕ) :
    tally w x i L = frames i (pile d w x L) + tally w (terminal d w x) i L ∧
    tally w (earned d w x) i L =
      partialCount i (pile d w x L) + tally w (terminal d w x) i L * (d i + 1) := by
  induction L with
  | zero => simp [tally, pile, frames, partialCount]
  | succ t ih =>
    have h := step_balance d i (w t) (x t) (pile d w x t)
    simp only [tally] at ih
    simp only [tally, sum_range_succ, add_mul]
    change ( _ + _ = frames i (step d (w t) (x t) (pile d w x t)).1 +
        (_ + mark i (w t) (step d (w t) (x t) (pile d w x t)).2)) ∧
      (_ + mark i (w t) (x t || top (w t) (pile d w x t)) =
        partialCount i (step d (w t) (x t) (pile d w x t)).1 +
          (_ + mark i (w t) (step d (w t) (x t) (pile d w x t)).2 * (d i + 1)))
    omega

end QuotaStack

namespace QuotaStack

open Finset

variable {I : Type} {L : ℕ} {w : ℕ → I}

abbrev Site (w : ℕ → I) (L : ℕ) (i : I) := {j : Fin L // w j.val = i}
abbrev Choice (w : ℕ → I) (L : ℕ) := ∀ i, Site w L i
abbrev Omit (w : ℕ → I) (L : ℕ) (i : I) := ∀ j : {j // j ≠ i}, Site w L j.val
abbrev Code (d : I → ℕ) (w : ℕ → I) (L : ℕ) :=
  Σ i, Fin (d i) × Omit w L i

def starts (X : Choice w L) (t : ℕ) : Bool := decide ((X (w t)).val.val = t)

lemma starts_iff (X : Choice w L) {i : I} {t : ℕ} (h : w t = i) :
    starts X t = true ↔ (X i).val.val = t := by
  subst i
  simp [starts]

lemma start_at (X : Choice w L) (i : I) : starts X (X i).val.val = true :=
  (starts_iff X (X i).property).mpr rfl

lemma unique_start (X : Choice w L) {t u : ℕ} (ht : starts X t = true)
    (hu : starts X u = true) (he : w t = w u) : t = u :=
  ((starts_iff X he).mp ht).symm.trans ((starts_iff X (i := w u) rfl).mp hu)

lemma recover (X Y : Choice w L) (h : ∀ t, t < L → starts X t = starts Y t) : X = Y := by
  funext i
  apply Subtype.ext
  apply Fin.ext
  apply Eq.symm
  apply (starts_iff Y (X i).property).mp
  rw [← h _ (X i).val.isLt]
  exact start_at X i

variable [DecidableEq I]

lemma one_start (X : Choice w L) (i : I) : tally w (starts X) i L = 1 := by
  rw [tally_card,card_eq_one]
  refine ⟨(X i).val.val, ?_⟩
  ext t
  rw [mem_filter,mem_range,mem_singleton]
  constructor
  · rintro ⟨_,he,ht⟩
    exact ((starts_iff X he).mp ht).symm
  rintro rfl
  exact ⟨(X i).val.isLt,(X i).property,start_at X i⟩

lemma site_of_one {x : ℕ → Bool} {i : I} (h : tally w x i L = 1) :
    ∃ p : Site w L i, ∀ t, t < L → w t = i → (x t = true ↔ p.val.val = t) := by
  rw [tally_card, card_eq_one] at h
  obtain ⟨a,ha⟩ := h
  have law (t : ℕ) : (t < L ∧ w t = i ∧ x t = true) ↔ t = a := by
    simpa only [mem_filter,mem_range,mem_singleton] using
      (show t ∈ (range L).filter (fun t => w t = i ∧ x t = true) ↔ t ∈ ({a} : Finset ℕ)
        by rw [ha])
  obtain ⟨hlt,hw,_⟩ := (law a).mpr rfl
  refine ⟨⟨⟨a,hlt⟩,hw⟩,fun t ht he => ?_⟩
  change x t = true ↔ a = t
  simpa only [ht,he,true_and,eq_comm (a := t) (b := a)] using law t

variable (d : I → ℕ)

/-- Before b keep the start marks. From b on write terminal marks of
the suffix run. -/
def splice (w : ℕ → I) (x : ℕ → Bool) (b t : ℕ) : Bool :=
  if b ≤ t then terminal d w (suffix x b) t else x t

lemma splice_balance (X : Choice w L) (b : ℕ) (i : I) :
    tally w (splice d w (starts X) b) i L +
      frames i (pile d w (suffix (starts X) b) L) = 1 := by
  let x := starts X
  let y := suffix x b
  have h : tally w (splice d w x b) i L + tally w y i L =
      tally w x i L + tally w (terminal d w y) i L := by
    unfold tally
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    by_cases hb : b ≤ t
    · simp [splice,y,suffix,hb,add_comm]
    have e : terminal d w y t = false := by
      unfold terminal y
      rw [dormant d w (by omega),show suffix x b t = false by simp [suffix,hb]]
      rfl
    rw [e]
    simp [splice,y,suffix,hb]
  have hy := (balance d w y i L).1
  have hx : tally w x i L = 1 := one_start X i
  change tally w (splice d w x b) i L + frames i (pile d w y L) = 1
  omega

end QuotaStack

namespace QuotaStack

open Finset

variable {I : Type} [DecidableEq I] {L : ℕ} {w : ℕ → I} {d : I → ℕ}

def encodedMark (z : Code d w L) (t : ℕ) : Bool :=
  if h : w t ≠ z.1 then decide (((z.2.2 ⟨w t,h⟩).val.val) = t) else false

/-- A code omits one color i, records the unfinished counter for that
color, and specifies one marked site for every other color. -/
def Writes (X : Choice w L) (z : Code d w L) (b : ℕ) : Prop :=
  b < L ∧ w b = z.1 ∧ starts X b = true ∧
    pile d w (suffix (starts X) b) L = [(z.1,z.2.1.val)] ∧
    ∀ t, t < L → splice d w (starts X) b t = encodedMark z t

lemma can_write (X : Choice w L) (h : pile d w (starts X) L ≠ []) :
    ∃ z : Code d w L, ∃ b, Writes X z b := by
  obtain ⟨b,hb,hx,r,hr,hh⟩ := failing_suffix d w h
  let u := splice d w (starts X) b
  have hist (i : I) : tally w u i L + (if w b = i then 1 else 0) = 1 := by
    simpa only [u,hh,frames,add_zero] using splice_balance d X b i
  have counts (j : {j // j ≠ w b}) : tally w u j.val L = 1 := by
    simpa [j.property.symm] using hist j.val
  choose P hP using fun j => site_of_one (counts j)
  refine ⟨⟨w b,⟨r,hr⟩,P⟩,b,hb,rfl,hx,hh,fun t ht => ?_⟩
  change u t = (if h : w t ≠ w b then decide ((P ⟨w t,h⟩).val.val = t) else false)
  by_cases hne : w t ≠ w b
  · rw [dif_pos hne]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact hP ⟨w t,hne⟩ t ht rfl
  · rw [dif_neg hne]
    have he : w t = w b := not_ne_iff.mp hne
    have hz : tally w u (w b) L = 0 := by simpa using hist (w b)
    rw [tally_card, card_eq_zero] at hz
    apply Bool.eq_false_iff.mpr
    intro hs
    have hm : t ∈ (range L).filter (fun j => w j = w b ∧ u j = true) :=
      mem_filter.mpr ⟨mem_range.mpr ht,he,hs⟩
    rw [hz] at hm
    exact notMem_empty _ hm

/-- Compare two claimed encodings from the end of the line. Both suffixes
end in the same one-frame stack. Terminal bits agree after the later start,
so reverse simulation identifies that start in both inputs. -/
lemma read_ordered {X Y : Choice w L} {z : Code d w L} {b c : ℕ}
    (hx : Writes X z b) (hy : Writes Y z c) (h : b ≤ c) : X = Y := by
  obtain ⟨_,hbi,hxb,px,ex⟩ := hx
  obtain ⟨hc,hci,hyc,py,ey⟩ := hy
  have back : ∀ t, c ≤ t → t < L →
      suffix (starts X) b t = suffix (starts Y) c t := by
    refine backtrack d w (px.trans py.symm) fun t ht hL => ?_
    simpa only [splice, if_pos ht, if_pos (h.trans ht)] using
      (ex t hL).trans (ey t hL).symm
  have hxc : starts X c = true := by
    simpa only [suffix, if_pos h, if_pos (le_refl c), hyc] using back c (le_refl c) hc
  have eq := unique_start X hxb hxc (hbi.trans hci.symm)
  subst c
  apply recover
  intro t ht
  by_cases hbt : b ≤ t
  · simpa [suffix,hbt] using back t hbt ht
  · simpa [splice,hbt] using (ex t ht).trans (ey t ht).symm

lemma read_code {X Y : Choice w L} {z : Code d w L}
    (hx : ∃ b, Writes X z b) (hy : ∃ b, Writes Y z b) : X = Y := by
  obtain ⟨b,hb⟩ := hx
  obtain ⟨c,hc⟩ := hy
  rcases le_total b c with h|h
  · exact read_ordered hb hc h
  · exact (read_ordered hc hb h).symm

end QuotaStack

namespace QuotaStack

open Finset

variable {n N L : ℕ} {w : ℕ → Fin n}

lemma omit_size (hc : ∀ i, Fintype.card (Site w L i) = N) (i : Fin n) :
    Fintype.card (Omit w L i) = N ^ (n-1) := by
  have hn : Fintype.card {j : Fin n // j ≠ i} = n-1 := by
    rw [Fintype.card_subtype_compl (· = i), Fintype.card_subtype]
    have he : (univ.filter (fun j : Fin n => j = i)) = {i} := by ext; simp
    rw [he,card_singleton,Fintype.card_fin]
  unfold Omit
  rw [Fintype.card_pi]
  simp only [hc, prod_const, card_univ, hn]

lemma code_size (hc : ∀ i, Fintype.card (Site w L i) = N) (d : Fin n → ℕ) :
    Fintype.card (Code d w L) = (∑ i, d i) * N ^ (n-1) := by
  unfold Code
  rw [Fintype.card_sigma,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.card_prod, Fintype.card_fin, omit_size hc i]

lemma start_size (hc : ∀ i, Fintype.card (Site w L i) = N) :
    Fintype.card (Choice w L) = N ^ n := by
  unfold Choice
  rw [Fintype.card_pi]
  simp only [hc, prod_const, card_univ,Fintype.card_fin]

lemma total_decrements (hN : 0 < N) (a : Fin n → ℕ) (ha : ∑ i, a i ≤ N) :
    ∑ i, (a i - 1) < N := by
  by_cases h : ∃ i, 0 < a i
  · obtain ⟨i,hi⟩ := h
    exact lt_of_lt_of_le (sum_lt_sum (fun j _ => Nat.sub_le (a j) 1)
      ⟨i,mem_univ _,by omega⟩) ha
  push Not at h
  have hz (i) : a i = 0 := by have := h i; omega
  simpa [hz] using hN

/-- The number of possible failure codes is strictly smaller than the
number of choices of one start per color. -/
lemma schedule (hn : 0 < n) (hN : 0 < N) (hc : ∀ i, Fintype.card (Site w L i) = N)
    (d : Fin n → ℕ) (hd : ∑ i, d i < N) :
    ∃ X : Choice w L, pile d w (starts X) L = [] := by
  by_contra! h
  choose f hf using fun X => can_write X (h X)
  have inj : Function.Injective f := by
    intro X Y e
    exact read_code (hf X) (e.symm ▸ hf Y)
  have hh := Fintype.card_le_of_injective f inj
  rw [code_size hc d,start_size hc] at hh
  have eq : N ^ n = N * N ^ (n-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [Nat.pow_succ']
  rw [eq] at hh
  exact (Nat.mul_lt_mul_of_pos_right hd (Nat.pow_pos hN)).not_ge hh

end QuotaStack

namespace QuotaStack

open Finset

variable {I : Type} [DecidableEq I] (d : I → ℕ) (w : ℕ → I) (x : ℕ → Bool)

lemma pay_head {s : Pile I} {c : I} {b : Bool} (e : (b || top c s) = true)
    (h : (step d c b s).2 = false) : top c (step d c b s).1 = true := by
  cases b
  · rcases s with _|⟨⟨i,r⟩,s⟩
    · simp [top] at e
    have hi : c = i := by simpa [top] using e
    subst i
    simp only [step,if_true,fill] at h ⊢
    split_ifs at h ⊢; simp_all [top]
  · simp only [step,fill] at h ⊢
    split_ifs at h ⊢; simp_all [top]

lemma stays_head {s : Pile I} {i c : I} (e : top i s = true)
    (h : (step d c false s).2 = false) : top i (step d c false s).1 = true := by
  rcases s with _|⟨⟨j,r⟩,s⟩
  · simp [top] at e
  have hi : i = j := by simpa [top] using e
  subst j
  by_cases h' : c = i
  · subst c
    exact pay_head d (by simpa using e) h
  · simpa [step,h'] using e

lemma cannot_empty {s : Pile I} {c : I} {b : Bool} (e : s ≠ [])
    (h : (step d c b s).2 = false) : (step d c b s).1 ≠ [] := by
  rcases s with _|⟨⟨j,r⟩,s⟩
  · exact (e rfl).elim
  cases b <;> simp only [step,fill] at h ⊢ <;> split_ifs at h ⊢ <;> simp_all

lemma paid_after_start {t : ℕ} (e : earned d w x t = true) :
    ∃ b ≤ t, x b = true := by
  by_contra! h
  have he : ∀ u ≤ t, pile d w x u = [] := by
    intro u hu
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [pile, ih (by omega),Bool.eq_false_iff.mpr (h u (by omega))]
      rfl
  simp [earned,he t le_rfl,top,Bool.eq_false_iff.mpr (h t le_rfl)] at e

lemma paid_before_end {L t : ℕ} (hs : pile d w x L = []) (ht : t < L)
    (e : earned d w x t = true) : ∃ u, t ≤ u ∧ u < L ∧ terminal d w x u = true := by
  by_contra! h
  have stays (u : ℕ) (tu : t < u) (ul : u ≤ L) : pile d w x u ≠ [] := by
    induction u with
    | zero => omega
    | succ u ih =>
      have he := Bool.eq_false_iff.mpr (h u (by omega) (by omega))
      rw [pile]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ tu) with hu|hu
      · subst u
        have hh := pay_head d (c := w t) (b := x t) (s := pile d w x t) e he
        intro hnil
        rw [hnil] at hh
        contradiction
      · exact cannot_empty d (ih hu (by omega)) he
  exact stays L ht le_rfl hs

/-- If there is no cut after position r and up to position t, the two
credited beads belong to the same color. -/
lemma same_owner {r t : ℕ} (hr : r < t) (er : earned d w x r = true)
    (et : earned d w x t = true) (h₁ : ∀ j, r < j → j ≤ t → x j = false)
    (h₂ : ∀ j, r ≤ j → j < t → terminal d w x j = false) : w r = w t := by
  have stays (u : ℕ) (ru : r < u) (ut : u ≤ t) : top (w r) (pile d w x u) = true := by
    induction u with
    | zero => omega
    | succ u ih =>
      rw [pile]
      have he := h₂ u (by omega) (by omega)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ru) with hu|hu
      · subst u
        exact pay_head d er he
      · have hx := h₁ u hu (by omega)
        unfold terminal at he
        rw [hx] at he ⊢
        exact stays_head d (ih hu (by omega)) he
  have h := stays t hr le_rfl
  rw [earned, h₁ t hr le_rfl, Bool.false_or] at et
  rcases hh : pile d w x t with _|⟨⟨i,a⟩,s⟩ <;> simp [hh,top] at et h
  exact h.trans et.symm

end QuotaStack

namespace QuotaStack

open Finset

variable {n L : ℕ} {w : ℕ → Fin n} {d : Fin n → ℕ}

/-- Some event time between the two beads is strictly internal among
all event times. -/
def separated (B : Finset ℕ) (r t : ℕ) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≤ r ∧ r < b ∧ b ≤ t ∧ t < c

lemma times (X : Choice w L) (hs : pile d w (starts X) L = []) :
    ∃ B : Finset ℕ, B.card ≤ 2*n ∧ (∀ z ∈ B, z ≤ L) ∧
      ∀ r t, r < t → t < L → earned d w (starts X) r = true →
        earned d w (starts X) t = true → w r ≠ w t → separated B r t := by
  have ends (i) : tally w (terminal d w (starts X)) i L = 1 := by
    have h := (balance d w (starts X) i L).1
    rw [hs,frames,zero_add,one_start] at h
    exact h.symm
  choose Y hy using fun i => site_of_one (ends i)
  let P := univ.image fun i => (X i).val.val
  let Q := univ.image fun i => (Y i).val.val + 1
  let B := P ∪ Q
  have bound : B.card ≤ 2*n := by
    have hp : P.card ≤ n := card_image_le.trans (card_fin n).le
    have hq : Q.card ≤ n := card_image_le.trans (card_fin n).le
    exact (card_union_le P Q).trans (by omega)
  have input (t) (h : starts X t = true) : t ∈ B :=
    mem_union_left _ (mem_image.mpr ⟨w t,mem_univ _,(starts_iff X rfl).mp h⟩)
  have output (t) (ht : t < L) (h : terminal d w (starts X) t = true) : t+1 ∈ B :=
    mem_union_right _ (mem_image.mpr
      ⟨w t,mem_univ _,congrArg (· + 1) ((hy (w t) t ht rfl).mp h)⟩)
  refine ⟨B,bound,?_,?_⟩
  · intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (X i).val.isLt.le
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (Y i).val.isLt
  intro r t hr ht er et hne
  obtain ⟨a,har,ha⟩ := paid_after_start d w _ er
  obtain ⟨u,htu,hu,he⟩ := paid_before_end d w _ hs ht et
  have hmid : ∃ b ∈ B, r < b ∧ b ≤ t := by
    by_contra! h
    apply hne
    refine same_owner d w (starts X) hr er et ?_ ?_
    · intro j hj hj'
      exact Bool.eq_false_iff.mpr fun hx => (h j (input j hx) hj).not_ge hj'
    · intro j hj hj'
      apply Bool.eq_false_iff.mpr
      intro hx
      have := h (j+1) (output j (hj'.trans ht) hx) (by omega)
      omega
  obtain ⟨b,hb,hrb,hbt⟩ := hmid
  exact ⟨a,input a ha,b,hb,u+1,output u hu he,har,hrb,hbt,by omega⟩

end QuotaStack

namespace QuotaStack

open Finset

variable {m L : ℕ}

/-- Keep the internal event times, move the two extreme ones to the ends
of the word, and pad any unused cuts at the right endpoint. -/
lemma make_cuts {B : Finset ℕ} (hsize : B.card ≤ m+2) (hB : ∀ z ∈ B, z ≤ L) :
    ∃ q : Fin (m+2) → Fin (L+1), Monotone q ∧ q 0 = 0 ∧
      q (Fin.last (m+1)) = Fin.last L ∧
      ∀ r t, separated B r t → ∃ j, r < (q j).val ∧ (q j).val ≤ t := by
  let e := B.orderEmbOfFin rfl
  have hval (i : Fin B.card) : e i ≤ L := hB _ (B.orderEmbOfFin_mem rfl i)
  have rep (z : ℕ) (hz : z ∈ B) : ∃ i, e i = z := by
    have hm : z ∈ univ.map e.toEmbedding := by
      rw [show univ.map e.toEmbedding = B from B.map_orderEmbOfFin_univ rfl]
      exact hz
    obtain ⟨i,_,hi⟩ := mem_map.mp hm
    exact ⟨i, hi⟩
  let q (j : Fin (m+2)) : Fin (L+1) :=
    if j.val = 0 then 0 else if h : j.val+1 < B.card then
      ⟨e ⟨j.val,by omega⟩,Nat.lt_succ_of_le (hval _)⟩ else Fin.last L
  refine ⟨q,?_,by simp [q],?_,?_⟩
  · intro i j hij
    have h : i.val ≤ j.val := hij
    simp only [q]
    split_ifs
    all_goals first
      | exact Fin.zero_le _
      | exact Fin.le_last _
      | exact e.monotone (show (⟨i.val,by omega⟩ : Fin B.card) ≤ ⟨j.val,by omega⟩ from h)
      | omega
  · have h : ¬ m+1+1 < B.card := by omega
    simp [q,Fin.val_last,h]
  · rintro r t ⟨a,ha,b,hb,c,hc,har,hrb,hbt,htc⟩
    obtain ⟨i,rfl⟩ := rep a ha
    obtain ⟨j,rfl⟩ := rep b hb
    obtain ⟨k,rfl⟩ := rep c hc
    have hij : i < j := e.lt_iff_lt.mp (har.trans_lt hrb)
    have hjk : j < k := e.lt_iff_lt.mp (hbt.trans_lt htc)
    let v : Fin (m+2) := ⟨j.val,by omega⟩
    have hv : (q v).val = e j := by
      simp [q,v,show j.val ≠ 0 by omega,show j.val+1 < B.card by omega]
    exact ⟨v,hv.symm ▸ hrb,hv.symm ▸ hbt⟩

def inside (q : Fin (m+2) → Fin (L+1)) (j : Fin (m+1)) (t : ℕ) : Prop :=
  (q j.castSucc).val ≤ t ∧ t < (q j.succ).val

lemma locate {q : Fin (m+2) → Fin (L+1)} (h₀ : q 0 = 0)
    (h₁ : q (Fin.last (m+1)) = Fin.last L) {t : ℕ} (ht : t < L) :
    ∃ j, inside q j t := by
  let S := univ.filter fun j => (q j).val ≤ t
  have h : (0 : Fin (m+2)) ∈ S := mem_filter.mpr ⟨mem_univ _,by simp [h₀]⟩
  let k := S.max' ⟨0,h⟩
  have hk : (q k).val ≤ t := (mem_filter.mp (S.max'_mem ⟨0,h⟩)).2
  have hne : k ≠ Fin.last (m+1) := by
    intro he
    rw [he,h₁,Fin.val_last] at hk
    omega
  have hkval : k.val ≠ m+1 := fun h => hne (Fin.ext h)
  let j : Fin (m+1) := ⟨k.val, by omega⟩
  have eq : j.castSucc = k := Fin.ext rfl
  refine ⟨j,eq.symm ▸ hk,lt_of_not_ge ?_⟩
  intro hle
  have hh : j.succ ≤ k := le_max' S _ (mem_filter.mpr ⟨mem_univ _,hle⟩)
  rw [← eq] at hh
  exact (Nat.not_succ_le_self j.val) hh

lemma no_inside_cut {q : Fin (m+2) → Fin (L+1)} (hq : Monotone q)
    {j : Fin (m+1)} {r t : ℕ} (hr : inside q j r) (ht : inside q j t)
    (h : ∃ k, r < (q k).val ∧ (q k).val ≤ t) : False := by
  obtain ⟨k,h₁,h₂⟩ := h
  by_cases hle : k ≤ j.castSucc
  · exact h₁.not_ge (le_trans (hq hle : (q k).val ≤ (q j.castSucc).val) hr.1)
  have hge : j.succ ≤ k := lt_of_not_ge hle
  exact ht.2.not_ge (le_trans (hq hge : (q j.succ).val ≤ (q k).val) h₂)

end QuotaStack

namespace QuotaStack

open Finset

variable {n m L : ℕ} {w : ℕ → Fin n}

/-- Pick the color of any credited bead in each segment. Empty segments
and unclaimed stretches may be assigned arbitrarily. -/
lemma owners [NeZero n] (w : ℕ → Fin n) (e : ℕ → Bool)
    {B : Finset ℕ} (hsize : B.card ≤ m+2) (hB : ∀ z ∈ B, z ≤ L)
    (sep : ∀ r t, r < t → t < L → e r = true → e t = true → w r ≠ w t → separated B r t) :
    ∃ (q : Fin (m+2) → Fin (L+1)) (o : Fin (m+1) → Fin n),
      Monotone q ∧ q 0 = 0 ∧ q (Fin.last (m+1)) = Fin.last L ∧
      ∀ t, t < L → e t = true → ∃ j, o j = w t ∧ inside q j t := by
  obtain ⟨q,hq,h₀,h₁,cut⟩ := make_cuts hsize hB
  have assign (j : Fin (m+1)) : ∃ i, ∀ t, t < L → e t = true → inside q j t → i = w t := by
    by_cases h : ∃ r, r < L ∧ e r = true ∧ inside q j r
    · obtain ⟨r,hr,er,ir⟩ := h
      refine ⟨w r,fun t ht et it => ?_⟩
      by_contra hne
      rcases lt_trichotomy r t with h|rfl|h
      · exact no_inside_cut hq ir it (cut r t (sep r t h ht er et hne))
      · exact hne rfl
      · exact no_inside_cut hq it ir (cut t r (sep t r h hr et er (Ne.symm hne)))
    exact ⟨0,fun t ht et it => (h ⟨t,ht,et,it⟩).elim⟩
  choose o ho using assign
  refine ⟨q,o,hq,h₀,h₁,fun t ht et => ?_⟩
  obtain ⟨j,hj⟩ := locate h₀ h₁ ht
  exact ⟨j,ho j t ht et hj,hj⟩

def seen (w : ℕ → Fin n) (i : Fin n) (p : Fin (L+1)) : ℕ :=
  (univ.filter fun h : Fin L => h.val < p.val ∧ w h.val = i).card

def paid (w : ℕ → Fin n) (i : Fin n) (q : Fin (m+2) → Fin (L+1))
    (o : Fin (m+1) → Fin n) : ℕ :=
  ∑ r, if o r = i then seen w i (q r.succ) - seen w i (q r.castSucc) else 0

lemma segment_count (i : Fin n) {p t : Fin (L+1)} (h : p ≤ t) :
    seen w i t - seen w i p =
      (univ.filter fun x : Fin L => p.val ≤ x.val ∧ x.val < t.val ∧ w x.val = i).card := by
  let T := univ.filter fun x : Fin L => x.val < t.val ∧ w x.val = i
  let P := univ.filter fun x : Fin L => x.val < p.val ∧ w x.val = i
  have hp : P ⊆ T := by
    intro x hx
    obtain ⟨_,hx,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le hx h,hx'⟩
  change T.card - P.card = _
  rw [← card_sdiff_of_subset hp]
  congr 1
  ext x
  simp only [T,P,mem_sdiff,mem_filter,mem_univ,true_and]
  grind

lemma paid_form (i : Fin n) {q : Fin (m+2) → Fin (L+1)} (h : Monotone q)
    (o : Fin (m+1) → Fin n) : paid w i q o = ∑ x : Fin L, ∑ r : Fin (m+1),
      if o r = i ∧ (q r.castSucc).val ≤ x.val ∧ x.val < (q r.succ).val ∧ w x.val = i
      then 1 else 0 := by
  unfold paid
  rw [sum_comm (s := (univ : Finset (Fin L))) (t := (univ : Finset (Fin (m+1))))]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : o r = i
  · rw [if_pos hr, segment_count i (h (Fin.castSucc_le_succ r)), card_filter]
    simp only [hr,true_and]
  · simp [hr]

lemma payment {q : Fin (m+2) → Fin (L+1)} {o : Fin (m+1) → Fin n} {e : ℕ → Bool}
    (hq : Monotone q) (ho : ∀ t, t < L → e t = true → ∃ j, o j = w t ∧ inside q j t)
    (i : Fin n) : tally w e i L ≤ paid w i q o := by
  rw [paid_form i hq, tally, ← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro x _
  unfold mark
  split
  · rename_i h
    obtain ⟨j,hj,h₁,h₂⟩ := ho _ x.isLt h.2
    refine le_trans ?_ (single_le_sum (f := fun r : Fin (m+1) =>
      if o r = i ∧ (q r.castSucc).val ≤ x.val ∧ x.val < (q r.succ).val ∧ w x.val = i
        then (1:ℕ) else 0) (fun _ _ => Nat.zero_le _) (mem_univ j))
    rw [if_pos ⟨hj.trans h.1,h₁,h₂,h.1⟩]
  · exact Nat.zero_le _

end QuotaStack

namespace QuotaStack

open Finset

/-- In fact the same construction works for every positive number of
colors, including quotas zero and one. -/
lemma division {n N L : ℕ} (hn : 0 < n) (hN : 0 < N) (w : ℕ → Fin n)
    (hc : ∀ i, Fintype.card (Site w L i) = N)
    (a : Fin n → ℕ) (ha : ∑ i, a i ≤ N) :
    ∃ (q : Fin (2*n-2+2) → Fin (L+1)) (o : Fin (2*n-2+1) → Fin n),
      Monotone q ∧ q 0 = 0 ∧ q (Fin.last _) = Fin.last L ∧ ∀ i, a i ≤ paid w i q o := by
  have : NeZero n := ⟨hn.ne'⟩
  let d := fun i => a i - 1
  obtain ⟨X,hX⟩ := schedule hn hN hc d (total_decrements hN a ha)
  obtain ⟨B,hsize,hB,sep⟩ := times X hX
  have hs : B.card ≤ 2*n-2+2 := by omega
  obtain ⟨q,o,hq,h₀,h₁,ho⟩ := owners w _ hs hB sep
  refine ⟨q,o,hq,h₀,h₁,fun i => le_trans ?_ (payment hq ho i)⟩
  obtain ⟨hstart,hpaid⟩ := balance d w (starts X) i L
  rw [hX,frames,zero_add,one_start] at hstart
  rw [hX,partialCount,zero_add,← hstart,one_mul] at hpaid
  unfold d at hpaid ⊢
  omega

end QuotaStack

open QuotaStack in
theorem OMA.solution : OMA.R_arxiv_1909_07141_R1_H1_R1.H2 := by
  intro n hn N L w hN cnt hcnt a ha
  have : NeZero n := ⟨by omega⟩
  let v := fun t : ℕ => if h : t < L then w ⟨t,h⟩ else (0 : Fin n)
  have hv (x : Fin L) : v x.val = w x := by simp [v,x.isLt]
  have hc (i : Fin n) : Fintype.card (Site v L i) = N := by
    rw [← hcnt i,Fintype.card_subtype]
    simp [cnt,hv]
  obtain ⟨q,o,hq,h₀,h₁,hp⟩ := division (by omega) hN v hc a ha
  exact ⟨q,o,hq,h₀,h₁,fun i => by simpa only [paid,seen,hv,cnt] using hp i⟩
