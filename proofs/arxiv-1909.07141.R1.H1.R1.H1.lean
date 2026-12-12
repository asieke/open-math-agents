import OMAReductions.R_arxiv_1909_07141_R1_H1_R1

/-!
# Four cuts for three unequal shares

We prove H1 of the three-color reduction of disproportionate division
(Crew, Narayanan and Spirkl, https://arxiv.org/abs/1909.07141).
We use the balanced-word formulation of the merged reductions by
@ryansolves and @pmcao. The earlier circular-window and random-terminal
observations in the problem discussion motivate the choice of arcs.

For each color choose one of its N beads and take the shortest clockwise
closed arc starting there that collects its quota. For a zero quota use the
singleton arc. A fixed foreign bead lies in at most (quota − 1)₊ such arcs.

For a pair of disjoint arcs, score one if the third start is outside both.
For intersecting arcs, score one if the third arc covers the start of a
chosen member of the pair containing the other start. The choice is made
independently of the third arc.

* Every triple scores at least one in total by cyclic order.
* If every disjoint pair leaves too few beads for the remaining color,
  the total score over the N³ triples is at most N² times the sum of the
  truncated decrements of the quotas. This is strictly less than N³.

Thus two disjoint arcs and the remainder suffice. Opening the circle
requires at most four cuts, including when an arc crosses the origin.
-/

namespace ThreeShares

open Finset

/-- Both endpoints of the clockwise interval are included. -/
structure Arc where
  start : ℕ
  stop : ℕ

def Arc.hit (A : Arc) (x : ℕ) : Prop :=
  if A.start ≤ A.stop then A.start ≤ x ∧ x ≤ A.stop
  else A.start ≤ x ∨ x ≤ A.stop

instance (A : Arc) (x : ℕ) : Decidable (A.hit x) := by
  unfold Arc.hit
  infer_instance

/-- When the first two arcs are disjoint, count a point left for the third
player. Otherwise give the third player a point if their arc covers a selected
start among the first two. Prefer the first arc in case of a tie. -/
def vote (A B C : Arc) : ℕ :=
  if A.hit B.start then if C.hit A.start then 1 else 0
  else if B.hit A.start then if C.hit B.start then 1 else 0
  else if ¬A.hit C.start ∧ ¬B.hit C.start then 1 else 0

/-- Each nonempty set of other starts hit by an arc contains the clockwise
successor of its own start. -/
def follows (A B C : Arc) : Prop :=
  (A.hit C.start → A.hit B.start) ∧
  (B.hit A.start → B.hit C.start) ∧
  (C.hit B.start → C.hit A.start)

lemma start_order (A B C : Arc) (hab : A.start ≠ B.start) (hbc : B.start ≠ C.start)
    (hca : C.start ≠ A.start) : follows A B C ∨ follows A C B := by
  unfold follows Arc.hit
  split_ifs <;> omega

/-- With at most one arc hitting another start, the other two vote. With
exactly two, the second along the chain and the terminal arc vote. If all
three reach their successors, a one-way arrow gives the vote, and if every
arrow is reciprocal all three pairs vote. -/
lemma one_vote (A B C : Arc) (hab : A.start ≠ B.start) (hbc : B.start ≠ C.start)
    (hca : C.start ≠ A.start) :
    1 ≤ vote A B C + vote B C A + vote C A B := by
  have h := start_order A B C hab hbc hca
  unfold follows at h
  unfold vote
  grind

variable {N : ℕ}

def countVotes (A B C : Fin N → Arc) : ℕ :=
  ∑ i, ∑ j, ∑ k, vote (A i) (B j) (C k)

lemma sum_rotate (f : Fin N → Fin N → Fin N → ℕ) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ j, ∑ k, ∑ i, f j k i := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma total_votes (A B C : Fin N → Arc)
    (hab : ∀ i j, (A i).start ≠ (B j).start)
    (hbc : ∀ j k, (B j).start ≠ (C k).start)
    (hca : ∀ k i, (C k).start ≠ (A i).start) :
    N * (N * N) ≤ countVotes A B C + countVotes B C A + countVotes C A B := by
  have h : (∑ _i : Fin N, ∑ _j : Fin N, ∑ _k : Fin N, (1:ℕ)) ≤
      ∑ i, ∑ j, ∑ k, (vote (A i) (B j) (C k) + vote (B j) (C k) (A i) +
        vote (C k) (A i) (B j)) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
      one_vote _ _ _ (hab i j) (hbc j k) (hca k i)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [sum_rotate (fun j k i => vote (B j) (C k) (A i)),
    ← sum_rotate (fun i j k => vote (C k) (A i) (B j))] at h
  exact h

end ThreeShares

namespace ThreeShares

open Finset

variable {N : ℕ}

/-- Each color has N possible starts. A fixed foreign start lies in at most
the quota minus one of the other color's closed arcs. -/
def thin (A C : Fin N → Arc) (c : ℕ) : Prop :=
  ∀ i, (univ.filter fun k => (C k).hit (A i).start).card ≤ c - 1

/-- Start with two arcs and leave the uncovered beads for the third color. -/
def good (A B C : Fin N → Arc) (c : ℕ) : Prop :=
  ∃ i j, ¬(A i).hit (B j).start ∧ ¬(B j).hit (A i).start ∧
    c ≤ (univ.filter fun k => ¬(A i).hit (C k).start ∧ ¬(B j).hit (C k).start).card

lemma count_bound {A B C : Fin N → Arc} {c : ℕ} (ha : thin A C c) (hb : thin B C c)
    (h : ¬ good A B C c) : countVotes A B C ≤ N * (N * (c - 1)) := by
  have hpair (i j) : (∑ k, vote (A i) (B j) (C k)) ≤ c - 1 := by
    by_cases ab : (A i).hit (B j).start
    · simpa only [vote, if_pos ab, sum_boole, Nat.cast_id] using ha i
    by_cases ba : (B j).hit (A i).start
    · simpa only [vote, if_neg ab, if_pos ba, sum_boole, Nat.cast_id] using hb j
    have hh : (univ.filter fun k =>
        ¬(A i).hit (C k).start ∧ ¬(B j).hit (C k).start).card < c :=
      lt_of_not_ge fun hc => h ⟨i, j, ab, ba, hc⟩
    simp only [vote, if_neg ab, if_neg ba, sum_boole, Nat.cast_id]
    omega
  have ht : countVotes A B C ≤ ∑ _i : Fin N, ∑ _j : Fin N, (c - 1) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using ht

/-- The simultaneous lower bound is N³. If all choices fail, the upper
bound is N² times the sum of the three truncated decrements, strictly less. -/
lemma some_good {A B C : Fin N → Arc} {a b c : ℕ} (hn : 0 < N) (ht : a + b + c ≤ N)
    (hab : ∀ i j, (A i).start ≠ (B j).start)
    (hbc : ∀ j k, (B j).start ≠ (C k).start)
    (hca : ∀ k i, (C k).start ≠ (A i).start)
    (ab : thin A B b) (ac : thin A C c) (ba : thin B A a)
    (bc : thin B C c) (ca : thin C A a) (cb : thin C B b) :
    good A B C c ∨ good B C A a ∨ good C A B b := by
  by_contra! h
  have h₁ := count_bound ac bc h.1
  have h₂ := count_bound ba ca h.2.1
  have h₃ := count_bound cb ab h.2.2
  have hlt : c - 1 + (a - 1) + (b - 1) < N := by omega
  have hw := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hlt hn) hn
  simp only [mul_add] at hw
  have hle := total_votes A B C hab hbc hca
  omega

end ThreeShares

namespace ThreeShares

open Finset

variable {N L : ℕ} [NeZero N]

/-- Starting at bead r in one color's sorted list, end d steps later,
taking d to be the quota minus one (truncated at zero). -/
def spanArc (e : Fin N ↪o Fin L) (d r : Fin N) : Arc :=
  ⟨(e r).val, (e (r+d)).val⟩

omit [NeZero N] in
lemma smallmod (a : ℕ) (h : a < 2*N) : a % N = if a < N then a else a-N := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

omit [NeZero N] in
lemma self_hit (e : Fin N ↪o Fin L) (d r j : Fin N) (hj : j ≤ d) :
    (spanArc e d r).hit (e (r+j)).val := by
  unfold Arc.hit spanArc
  simp only [← Fin.le_def, OrderEmbedding.le_iff_le]
  simp only [Fin.le_def, Fin.val_add]
  rw [smallmod _ (by omega), smallmod _ (by omega)]
  split_ifs <;> omega

omit [NeZero N] in
lemma own_count (e : Fin N ↪o Fin L) (d r : Fin N) :
    d.val + 1 ≤ (univ.filter fun j => (spanArc e d r).hit (e j).val).card := by
  rw [← Fin.card_Iic d]
  apply card_le_card_of_injOn (fun j => r+j)
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, self_hit e d r j (mem_Iic.mp hj)⟩
  · intro i _ j _ h
    exact add_left_cancel h

omit [NeZero N] in
/-- The first m beads of this color precede the foreign point. The gap
containing the point follows rank m−1, interpreted cyclically. -/
lemma rank_cut (e : Fin N ↪o Fin L) (x : Fin L) :
    ∃ m ≤ N, ∀ i : Fin N, e i < x ↔ i.val < m := by
  let S := univ.filter fun i => e i < x
  refine ⟨S.card, by simpa using S.card_le_univ, fun i => ?_⟩
  constructor
  · intro hi
    have hh : Iic i ⊆ S := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (e.monotone (mem_Iic.mp hj)).trans_lt hi⟩
    simpa [Fin.card_Iic] using card_le_card hh
  · intro hi
    by_contra! he
    have hh : S ⊆ Iio i := by
      intro j hj
      exact mem_Iio.mpr (e.lt_iff_lt.mp ((mem_filter.mp hj).2.trans_le he))
    have := card_le_card hh
    rw [Fin.card_Iio] at this
    omega

lemma gap_hit (d r : Fin N) (m : ℕ) (hm : m ≤ N)
    (h : if r ≤ r + d then r.val < m ∧ m ≤ (r+d).val
      else r.val < m ∨ m ≤ (r+d).val) :
    let q : Fin N := ⟨if m = 0 then N-1 else m-1, by have := NeZero.pos N; split <;> omega⟩
    (q-r).val < d.val := by
  dsimp
  rw [Fin.val_sub, smallmod _ (by omega)]
  simp only [Fin.le_def, Fin.val_add] at h
  rw [smallmod _ (by omega)] at h
  dsimp only
  split_ifs at h ⊢ <;> omega

lemma foreign_count (e : Fin N ↪o Fin L) (d : Fin N) (x : Fin L)
    (hx : ∀ i, e i ≠ x) :
    (univ.filter fun r => (spanArc e d r).hit x.val).card ≤ d.val := by
  obtain ⟨m,hm,hcut⟩ := rank_cut e x
  let q : Fin N := ⟨if m = 0 then N-1 else m-1, by have := NeZero.pos N; split <;> omega⟩
  have left (j : Fin N) : (e j).val ≤ x.val ↔ j.val < m := by
    rw [← hcut, ← Fin.le_def]
    exact ⟨fun h => h.lt_of_ne (hx j), le_of_lt⟩
  have right (j : Fin N) : x.val ≤ (e j).val ↔ m ≤ j.val := by
    rw [← Fin.le_def, ← not_lt, hcut, not_lt]
  rw [← Fin.card_Iio d]
  apply card_le_card_of_injOn (fun r => q-r)
  · intro r hr
    have hh := (mem_filter.mp hr).2
    unfold Arc.hit spanArc at hh
    dsimp only at hh
    simp only [show (e r).val ≤ (e (r + d)).val ↔ r ≤ r + d by
      rw [← Fin.le_def, OrderEmbedding.le_iff_le], left, right] at hh
    exact mem_Iio.mpr (gap_hit d r m hm hh)
  · intro i _ j _ h
    exact sub_right_injective h

end ThreeShares

namespace ThreeShares

variable {L : ℕ}

def receives (q : Fin 6 → Fin (L+1)) (o : Fin 5 → Fin 3) (i : Fin 3) (x : ℕ) : Prop :=
  ∃ r : Fin 5, o r = i ∧ (q r.castSucc).val ≤ x ∧ x < (q r.succ).val

lemma five {p t u v : ℕ} (h₁ : p ≤ t) (h₂ : t ≤ u) (h₃ : u ≤ v) (h₄ : v ≤ L)
    (a b c d e : Fin 3) :
    ∃ (q : Fin 6 → Fin (L+1)) (o : Fin 5 → Fin 3),
      Monotone q ∧ q 0 = 0 ∧ q (Fin.last 5) = Fin.last L ∧
      (∀ x, x < p → receives q o a x) ∧
      (∀ x, p ≤ x → x < t → receives q o b x) ∧
      (∀ x, t ≤ x → x < u → receives q o c x) ∧
      (∀ x, u ≤ x → x < v → receives q o d x) ∧
      (∀ x, v ≤ x → x < L → receives q o e x) := by
  let q : Fin 6 → Fin (L+1) :=
    ![0, ⟨p,by omega⟩, ⟨t,by omega⟩, ⟨u,by omega⟩, ⟨v,by omega⟩, Fin.last L]
  refine ⟨q, ![a,b,c,d,e], ?_, rfl, rfl,
    fun x h => ⟨0,rfl,Nat.zero_le x,h⟩, fun _ h h' => ⟨1,rfl,h,h'⟩,
    fun _ h h' => ⟨2,rfl,h,h'⟩, fun _ h h' => ⟨3,rfl,h,h'⟩,
    fun _ h h' => ⟨4,rfl,h,h'⟩⟩
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  fin_cases i
  · exact Nat.zero_le p
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

def layout (L : ℕ) (A B : Arc) (i j k : Fin 3) : Prop :=
  ∃ (q : Fin 6 → Fin (L+1)) (o : Fin 5 → Fin 3),
    Monotone q ∧ q 0 = 0 ∧ q (Fin.last 5) = Fin.last L ∧
    ∀ x, x < L → (A.hit x → receives q o i x) ∧ (B.hit x → receives q o j x) ∧
      (¬ A.hit x → ¬ B.hit x → receives q o k x)

/-- Open the circle at the original origin. The earlier arc cannot wrap.
If the later one wraps, it gets both end pieces. -/
lemma ordered_layout {A B : Arc} (hb : B.stop < L)
    (hb' : B.start < L) (h : A.start < B.start)
    (ab : ¬ A.hit B.start) (ba : ¬ B.hit A.start) (i j k : Fin 3) :
    layout L A B i j k := by
  unfold Arc.hit at ab ba
  have a : A.start ≤ A.stop := by split at ab <;> omega
  have z : A.stop < B.start := by rw [if_pos a] at ab; omega
  by_cases b : B.start ≤ B.stop
  · obtain ⟨q,o,hq,h₀,h₅,h₁,h₂,h₃,h₄,h₆⟩ :=
      five (show A.start ≤ A.stop+1 by omega) (show A.stop+1 ≤ B.start by omega)
        (show B.start ≤ B.stop+1 by omega) (show B.stop+1 ≤ L by omega) k i k j k
    refine ⟨q,o,hq,h₀,h₅,fun x hx => ?_⟩
    simp only [Arc.hit, if_pos a, if_pos b]
    refine ⟨fun hh => h₂ x hh.1 (by omega), fun hh => h₄ x hh.1 (by omega), ?_⟩
    intro n₁ n₂
    by_cases h₇ : x < A.start
    · exact h₁ x h₇
    by_cases h₈ : x < B.start
    · exact h₃ x (by omega) h₈
    exact h₆ x (by omega) hx
  · rw [if_neg b] at ba
    obtain ⟨q,o,hq,h₀,h₅,h₁,h₂,h₃,h₄,h₆⟩ :=
      five (show B.stop+1 ≤ A.start by omega) (show A.start ≤ A.stop+1 by omega)
        (show A.stop+1 ≤ B.start by omega) hb'.le j k i k j
    refine ⟨q,o,hq,h₀,h₅,fun x hx => ?_⟩
    simp only [Arc.hit, if_pos a, if_neg b]
    refine ⟨fun hh => h₃ x hh.1 (by omega), ?_, ?_⟩
    · rintro (hh|hh)
      · exact h₆ x hh hx
      · exact h₁ x (by omega)
    · intro n₁ n₂
      by_cases h₇ : x < A.start
      · exact h₂ x (by omega) h₇
      exact h₄ x (by omega) (by omega)

lemma make_layout {A B : Arc} (ha : A.stop < L) (hb : B.stop < L)
    (ha' : A.start < L) (hb' : B.start < L) (h : A.start ≠ B.start)
    (ab : ¬ A.hit B.start) (ba : ¬ B.hit A.start) (i j k : Fin 3) :
    layout L A B i j k := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ordered_layout hb hb' h ab ba i j k
  · obtain ⟨q,o,hq,h₀,h₅,hh⟩ := ordered_layout ha ha' h ba ab j i k
    refine ⟨q,o,hq,h₀,h₅,fun x hx => ?_⟩
    obtain ⟨p,r,s⟩ := hh x hx
    exact ⟨r,p,fun u v => s v u⟩

end ThreeShares

namespace ThreeShares

open Finset

variable {L N : ℕ} (w : Fin L → Fin 3)

def seen (i : Fin 3) (p : Fin (L+1)) : ℕ :=
  (univ.filter fun h : Fin L => h.val < p.val ∧ w h = i).card

def paid (i : Fin 3) (q : Fin 6 → Fin (L+1)) (o : Fin 5 → Fin 3) : ℕ :=
  ∑ r, if o r = i then seen w i (q r.succ) - seen w i (q r.castSucc) else 0

def solution (a : Fin 3 → ℕ) : Prop :=
  ∃ (q : Fin 6 → Fin (L+1)) (o : Fin 5 → Fin 3),
    Monotone q ∧ q 0 = 0 ∧ q (Fin.last 5) = Fin.last L ∧ ∀ i, a i ≤ paid w i q o

lemma segment_count (i : Fin 3) {p t : Fin (L+1)} (h : p ≤ t) :
    seen w i t - seen w i p =
      (univ.filter fun x : Fin L => p.val ≤ x.val ∧ x.val < t.val ∧ w x = i).card := by
  let T := univ.filter fun x : Fin L => x.val < t.val ∧ w x = i
  let P := univ.filter fun x : Fin L => x.val < p.val ∧ w x = i
  have hp : P ⊆ T := by
    intro x hx
    obtain ⟨_,hx,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le hx h,hx'⟩
  change T.card - P.card = _
  rw [← card_sdiff_of_subset hp]
  congr 1
  ext x
  simp only [T, P, mem_sdiff, mem_filter, mem_univ, true_and]
  grind

lemma paid_form (i : Fin 3) {q : Fin 6 → Fin (L+1)} (h : Monotone q) (o : Fin 5 → Fin 3) :
    paid w i q o = ∑ x : Fin L, ∑ r : Fin 5,
      if o r = i ∧ (q r.castSucc).val ≤ x.val ∧ x.val < (q r.succ).val ∧ w x = i
      then 1 else 0 := by
  unfold paid
  rw [sum_comm (s := (univ : Finset (Fin L))) (t := (univ : Finset (Fin 5)))]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : o r = i
  · rw [if_pos hr, segment_count w i (h (Fin.castSucc_le_succ r)), card_filter]
    simp only [hr, true_and]
  · simp [hr]

/-- Count any set of correctly assigned occurrences, without needing to
identify the unused beads. -/
lemma collects (i : Fin 3) (e : Fin N ↪o Fin L) (he : ∀ r, w (e r) = i)
    {q : Fin 6 → Fin (L+1)} {o : Fin 5 → Fin 3} (hq : Monotone q)
    (S : Finset (Fin N)) (hs : ∀ r ∈ S, receives q o i (e r).val) :
    S.card ≤ paid w i q o := by
  rw [paid_form w i hq, ← card_map (f := e.toEmbedding) (s := S)]
  let T := S.map e.toEmbedding
  have eq : T.card = ∑ x : Fin L, if x ∈ T then 1 else 0 := by
    rw [sum_boole]
    simp
  rw [eq]
  apply sum_le_sum
  intro x _
  by_cases hx : x ∈ T
  · rw [if_pos hx]
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hx
    obtain ⟨u,hu,h₁,h₂⟩ := hs r hr
    refine le_trans ?_ (single_le_sum (f := fun j : Fin 5 =>
      if o j = i ∧ (q j.castSucc).val ≤ (e r).val ∧ (e r).val < (q j.succ).val ∧ w (e r) = i
        then (1:ℕ) else 0) (fun _ _ => Nat.zero_le _) (mem_univ u))
    rw [if_pos ⟨hu,h₁,h₂,he r⟩]
  · rw [if_neg hx]
    exact Nat.zero_le _

end ThreeShares

namespace ThreeShares

open Finset

variable {N L : ℕ} (w : Fin L → Fin 3) (a : Fin 3 → ℕ)

/-- Label all occurrences of one color in increasing order. -/
lemma list_color (i : Fin 3) (h : seen w i (Fin.last L) = N) :
    ∃ e : Fin N ↪o Fin L, ∀ r, w (e r) = i := by
  let S := univ.filter fun x : Fin L => x.val < (Fin.last L).val ∧ w x = i
  have hs : S.card = N := h
  exact ⟨S.orderEmbOfFin hs, fun r => (mem_filter.mp (S.orderEmbOfFin_mem hs r)).2.2⟩

lemma allocate (e : Fin 3 → Fin N ↪o Fin L) (he : ∀ i r, w (e i r) = i)
    (d : Fin 3 → Fin N) (hd : ∀ i, (d i).val = a i - 1)
    (i j k : Fin 3) (hij : i ≠ j) (all : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k)
    (hg : good (spanArc (e i) (d i)) (spanArc (e j) (d j)) (spanArc (e k) (d k)) (a k)) :
    solution w a := by
  obtain ⟨r,s,ab,ba,hk⟩ := hg
  have hne : (e i r).val ≠ (e j s).val := by
    intro h
    exact hij ((he i r).symm.trans ((congrArg w (Fin.ext h)).trans (he j s)))
  obtain ⟨q,o,hq,h₀,h₅,hh⟩ := make_layout (L := L)
    (A := spanArc (e i) (d i) r) (B := spanArc (e j) (d j) s)
    (e i (r+d i)).isLt (e j (s+d j)).isLt (e i r).isLt (e j s).isLt hne ab ba i j k
  refine ⟨q,o,hq,h₀,h₅,fun l => ?_⟩
  rcases all l with rfl|rfl|rfl
  · have bound := own_count (e l) (d l) r
    rw [hd l] at bound
    refine le_trans (le_trans (show a l ≤ a l - 1 + 1 by omega) bound)
      (collects w l (e l) (he l) hq _ ?_)
    exact fun u hu => (hh _ (e l u).isLt).1 (mem_filter.mp hu).2
  · have bound := own_count (e l) (d l) s
    rw [hd l] at bound
    refine le_trans (le_trans (show a l ≤ a l - 1 + 1 by omega) bound)
      (collects w l (e l) (he l) hq _ ?_)
    exact fun u hu => (hh _ (e l u).isLt).2.1 (mem_filter.mp hu).2
  · refine le_trans hk (collects w l (e l) (he l) hq _ ?_)
    intro u hu
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hu
    exact (hh _ (e l u).isLt).2.2 h₁ h₂

end ThreeShares

open ThreeShares in
theorem OMA.solution : OMA.R_arxiv_1909_07141_R1_H1_R1.H1 := by
  intro N L w hn cnt balanced a ha
  have : NeZero N := ⟨hn.ne'⟩
  choose e he using fun i => list_color w i (N := N) (balanced i)
  have small (i) : a i - 1 < N := by
    have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let d : Fin 3 → Fin N := fun i => ⟨a i - 1,small i⟩
  let A := fun i => spanArc (e i) (d i)
  have diff (i j : Fin 3) (h : i ≠ j) (r s : Fin N) : e i r ≠ e j s :=
    fun h' => h ((he i r).symm.trans ((congrArg w h').trans (he j s)))
  have sep (i j : Fin 3) (h : i ≠ j) (r s : Fin N) : (A i r).start ≠ (A j s).start :=
    fun eq => diff i j h r s (Fin.ext eq)
  have few (i j : Fin 3) (h : i ≠ j) : thin (A i) (A j) (a j) :=
    fun r => foreign_count (e j) (d j) (e i r) (fun s => diff j i h.symm s r)
  rw [Fin.sum_univ_three] at ha
  have hg := some_good (A := A 0) (B := A 1) (C := A 2) hn ha
    (sep 0 1 (by decide)) (sep 1 2 (by decide)) (sep 2 0 (by decide))
    (few 0 1 (by decide)) (few 0 2 (by decide)) (few 1 0 (by decide))
    (few 1 2 (by decide)) (few 2 0 (by decide)) (few 2 1 (by decide))
  rcases hg with h|h|h
  · exact allocate w a e he d (fun _ => rfl) 0 1 2 (by decide) (by decide) h
  · exact allocate w a e he d (fun _ => rfl) 1 2 0 (by decide) (by decide) h
  · exact allocate w a e he d (fun _ => rfl) 2 0 1 (by decide) (by decide) h
