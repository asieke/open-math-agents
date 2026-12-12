import FormalConjectures.ErdosProblems.«902»

/-!
# An exact arithmetic estimate for the Schütte tournament function

For each order m, form a nonnegative integer score by a recursion on bit masks.
The sum of integer reciprocals of the scores plus one, with the initial offset n,
is exactly the desired function. This also gives a stopping rule for evaluating
the sum without its zero tail.

The gain is in computing each term. Let M = m choose 2. Enumerating labelled
tournaments uses 2^M orientation tests. Here the proved worst-case number of
nodes, including all outer assignments and all exceptional subproblems, is at most

    2 ^ (M + 1 − floor(m floor(√m) / (3072 (n+1)²)))

for m ≥ 8 in the summation range. The sharper bound in `work_bound` uses the
block size directly. This is a count of nodes in a combinatorial procedure.
It excludes bit costs, set operations and constructing the small block codes.
The calculation is still very expensive, and gives no simple elementary growth law.

* Leave unassigned the p³ flags of an affine incidence graph over a prime field.
  A pair of columns occurs together in at most one row of this graph.
* For each n-set, shorten its list of possible winning rows to length
  (n choose 2) + b. A solution failing that list forces at least b distinct bits.
  This pays for the separate recursive calls over all choices of a failed list.
* For the shortened system take products of radius-one binary covering codes.
  At an unsatisfied test try correcting one specific bit per listed row.
  Some branch moves one step nearer to a solution whenever one is within reach.

For covering codes and deterministic local correction see Dantsin et al.,
Theoretical Computer Science 289 (2002). For clause shortening see Schuler,
Journal of Algorithms 54 (2005), and Dantsin, Hirsch and Wolpert, ECCC TR05-102.
The incidence graph lets us shorten lists of whole rows in this tournament
problem without distributing their conjunctions into ordinary clauses.
The finite stopping bound adapts the random tournament argument of Erdős (1963),
using the credited formalization by @mattdorman for the union count.
-/

/-
# Covering codes on ordered finite sets
-/

open Finset

namespace TournamentCodes

abbrev Mask := Finset ℕ

def initial (b : ℕ) (S : Mask) : Mask := ((S.sort (· ≤ ·)).take b).toFinset

lemma initial_sub (b : ℕ) (S : Mask) : initial b S ⊆ S := by
  intro i hi
  exact (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hi))

lemma initial_size (b : ℕ) (S : Mask) : (initial b S).card = min b S.card := by
  have h : ((S.sort (· ≤ ·)).take b).Nodup := (sort_nodup S (· ≤ ·)).take
  simp only [initial, List.toFinset_card_of_nodup h, List.length_take, length_sort]

lemma initial_eq (b : ℕ) (S : Mask) (h : S.card ≤ b) : initial b S = S :=
  eq_of_subset_of_card_le (initial_sub b S) (by rw [initial_size, min_eq_right h])

def flipBit (x : Mask) (i : ℕ) : Mask := if i ∈ x then x.erase i else insert i x

@[simp] lemma flipBit_same (x : Mask) (i : ℕ) : i ∈ flipBit x i ↔ i ∉ x := by
  unfold flipBit
  split <;> simp_all

lemma flipBit_ne {i j : ℕ} (hne : i ≠ j) (x : Mask) : i ∈ flipBit x j ↔ i ∈ x := by
  unfold flipBit
  split <;> simp [hne]

lemma flipBit_flipBit (x : Mask) (i : ℕ) : flipBit (flipBit x i) i = x := by
  ext j
  by_cases h : j = i
  · simp [h]
  · rw [flipBit_ne h, flipBit_ne h]

def errors (U x y : Mask) : Mask := U.filter fun i => ¬(i ∈ x ↔ i ∈ y)

@[simp] lemma mem_errors {i : ℕ} {U x y : Mask} : i ∈ errors U x y ↔ i ∈ U ∧ ¬(i ∈ x ↔ i ∈ y) :=
  mem_filter

abbrev Label (s : ℕ) := Fin s → Fin 2

def table (s : ℕ) (U : Mask) (h : U.card = 2 ^ s) : U ≃ Label s :=
  (U.orderIsoOfFin h).symm.toEquiv.trans finFunctionFinEquiv.symm

def lab (s : ℕ) (U : Mask) (h : U.card = 2 ^ s) (i : ℕ) : Label s :=
  if hi : i ∈ U then table s U h ⟨i,hi⟩ else 0

def codes (s : ℕ) (U : Mask) (h : U.card = 2 ^ s) : Finset Mask :=
  U.powerset.filter fun x => (∑ i ∈ x, lab s U h i) = 0

lemma double_label {s : ℕ} (v : Label s) : v + v = 0 := by
  funext i
  exact (by decide : ∀ a : Fin 2, a + a = 0) (v i)

lemma sum_flip {s : ℕ} (l : ℕ → Label s) (x : Mask) (i : ℕ) :
    ∑ j ∈ flipBit x i, l j = l i + ∑ j ∈ x, l j := by
  unfold flipBit
  split
  next hi =>
    conv_rhs => rw [← add_sum_erase x l hi, ← add_assoc, double_label, zero_add]
  next hi => rw [sum_insert hi]

lemma flip_sub {x U : Mask} {i : ℕ} (hx : x ⊆ U) (hi : i ∈ U) : flipBit x i ⊆ U := by
  unfold flipBit
  split
  · exact (erase_subset ..).trans hx
  · exact insert_subset hi hx

lemma codes_cover (s : ℕ) (U : Mask) (h : U.card = 2 ^ s) (y : Mask) :
    ∃ x ∈ codes s U h, (errors U x y).card ≤ 1 := by
  let z := U ∩ y
  obtain ⟨⟨i,hi⟩, he⟩ := (table s U h).surjective (∑ i ∈ z, lab s U h i)
  have hl : lab s U h i = ∑ i ∈ z, lab s U h i := by simpa [lab, hi] using he
  refine ⟨flipBit z i, mem_filter.mpr ⟨mem_powerset.mpr
    (flip_sub (inter_subset_left ..) hi), ?_⟩, ?_⟩
  · rw [sum_flip, hl, double_label]
  · refine (card_le_card (t := {i}) ?_).trans_eq (card_singleton _)
    intro j hj
    obtain ⟨hu, hne⟩ := mem_errors.mp hj
    rw [mem_singleton]
    by_contra hji
    exact hne (by rw [flipBit_ne hji]; simp [z, hu])

lemma codes_size (s : ℕ) (U : Mask) (h : U.card = 2 ^ s) :
    (codes s U h).card * 2 ^ s ≤ 2 ^ U.card := by
  have ha := fun {x : Mask} (hx : x ∈ codes s U h) => (mem_filter.mp hx).2
  rw [← h, ← card_product, ← card_powerset]
  refine card_le_card_of_injOn (fun p : Mask × ℕ => flipBit p.1 p.2) ?_ ?_
  · rintro ⟨x,i⟩ hp
    obtain ⟨hx,hi⟩ := mem_product.mp hp
    exact mem_powerset.mpr (flip_sub (mem_powerset.mp (mem_filter.mp hx).1) hi)
  · rintro ⟨x,i⟩ hp ⟨y,j⟩ hq (he : flipBit x i = flipBit y j)
    obtain ⟨hx,hi⟩ := mem_product.mp hp
    obtain ⟨hy,hj⟩ := mem_product.mp hq
    have hl := congrArg (fun z => ∑ k ∈ z, lab s U h k) he
    rw [sum_flip, sum_flip, ha hx, ha hy, lab, lab, dif_pos hi, dif_pos hj, add_zero, add_zero] at hl
    have hij : i = j := congrArg Subtype.val ((table s U h).injective hl)
    subst j
    have hxy := congrArg (fun t => flipBit t i) he
    simp only [flipBit_flipBit] at hxy
    rw [hxy]

end TournamentCodes

/- Direct products of binary covering codes. -/

open Finset
namespace TournamentCodes

def centers (s : ℕ) : ℕ → Mask → Finset Mask
  | 0, U => U.powerset
  | r + 1, U =>
    let B := initial (2 ^ s) U
    if h : B.card = 2 ^ s then
      ((codes s B h) ×ˢ (centers s r (U \ B))).image (fun p => p.1 ∪ p.2)
    else U.powerset

lemma block_rest (s r : ℕ) (U : Mask) (hr : 2 ^ s * (r + 1) ≤ U.card) :
    (initial (2 ^ s) U).card = 2 ^ s ∧ 2 ^ s * r ≤ (U \ initial (2 ^ s) U).card := by
  rw [Nat.mul_succ] at hr
  rw [card_sdiff_of_subset (initial_sub ..), initial_size]
  omega

lemma centers_cover (s r : ℕ) (U : Mask) (hr : 2 ^ s * r ≤ U.card) (y : Mask) :
    ∃ x ∈ centers s r U, x ⊆ U ∧ (errors U x y).card ≤ r := by
  induction r generalizing U with
  | zero =>
    refine ⟨U ∩ y, mem_powerset.mpr (inter_subset_left ..), inter_subset_left .., ?_⟩
    have h : errors U (U ∩ y) y = ∅ := by ext i; by_cases hi : i ∈ U <;> simp [hi]
    simp [h]
  | succ r ih =>
    let B := initial (2 ^ s) U
    have hb : B ⊆ U := initial_sub ..
    obtain ⟨h, h'⟩ := block_rest s r U hr
    obtain ⟨x,hx,h1⟩ := codes_cover s B h y
    obtain ⟨z,hz,hz',h2⟩ := ih (U \ B) h'
    have hx' : x ⊆ B := mem_powerset.mp (mem_filter.mp hx).1
    refine ⟨x ∪ z, ?_, union_subset (hx'.trans hb) (hz'.trans sdiff_subset), ?_⟩
    · rw [centers, dif_pos h]
      exact mem_image.mpr ⟨(x,z), mem_product.mpr ⟨hx,hz⟩, rfl⟩
    · have hs : errors U (x ∪ z) y ⊆ errors B x y ∪ errors (U \ B) z y := by
        intro i hi
        obtain ⟨hu,he⟩ := mem_errors.mp hi
        by_cases hi : i ∈ B
        · have hn : i ∉ z := fun his => (mem_sdiff.mp (hz' his)).2 hi
          exact mem_union_left _ (mem_errors.mpr ⟨hi, by simpa [hn] using he⟩)
        · have hn : i ∉ x := fun his => hi (hx' his)
          exact mem_union_right _ (mem_errors.mpr ⟨mem_sdiff.mpr ⟨hu,hi⟩, by simpa [hn] using he⟩)
      have h3 := (card_le_card hs).trans (card_union_le ..)
      omega

lemma centers_size (s r : ℕ) (U : Mask) (hr : 2 ^ s * r ≤ U.card) :
    (centers s r U).card * (2 ^ s) ^ r ≤ 2 ^ U.card := by
  induction r generalizing U with
  | zero => simp [centers]
  | succ r ih =>
    let B := initial (2 ^ s) U
    obtain ⟨h,h'⟩ := block_rest s r U hr
    rw [centers, dif_pos h]
    have h0 := Nat.mul_le_mul (codes_size s B h) (ih _ h')
    rw [← pow_add, Nat.add_comm B.card, card_sdiff_add_card_eq_card (initial_sub ..)] at h0
    refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
    rw [card_product, pow_succ]
    exact (le_of_eq (by dsimp [B]; ring)).trans h0

end TournamentCodes

/- Bounded-radius correction on short lists of rows. -/

open Finset
namespace TournamentCodes

abbrev Family := Finset Mask
abbrev Rows := Mask → Mask

def edge (i j : ℕ) : ℕ := Nat.pair (min i j) (max i j)

lemma edge_swap (i j : ℕ) : edge i j = edge j i := by
  simp [edge, min_comm, max_comm]

lemma edge_eq {i j x y : ℕ} : edge i j = edge x y ↔ (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  rw [edge, edge, Nat.pair_eq_pair]
  omega

def win (y E : Mask) (v : ℕ) : Prop := ∀ i ∈ E, edge v i ∈ y ↔ v < i

instance (y E : Mask) (v : ℕ) : Decidable (win y E v) := by unfold win; infer_instance

def sat (F : Family) (W : Rows) (y : Mask) : Prop :=
  ∀ E ∈ F, ∃ v ∈ W E, win y E v

def bad (F : Family) (W : Rows) (y : Mask) : Family :=
  F.filter fun E => ¬ ∃ v ∈ W E, win y E v

lemma bad_iff (F : Family) (W : Rows) (y : Mask) :
    ¬(bad F W y).Nonempty ↔ sat F W y := by
  simp [bad, sat, Finset.Nonempty]

def select (T : Family) (h : T.Nonempty) : Mask :=
  (Encodable.decode (α := Mask) ((T.image Encodable.encode).min' (h.image _))).getD ∅

lemma select_mem (T : Family) (h : T.Nonempty) : select T h ∈ T := by
  unfold select
  obtain ⟨E,hE,he⟩ := mem_image.mp ((T.image Encodable.encode).min'_mem (h.image _))
  rw [← he, Encodable.encodek]
  exact hE

def misses (y E : Mask) (v : ℕ) : Mask :=
  E.filter fun i => ¬(edge v i ∈ y ↔ v < i)

def wrong (y E : Mask) (v : ℕ) : ℕ :=
  if h : (misses y E v).Nonempty then edge v ((misses y E v).min' h) else 0

lemma wrong_ineq {y z E : Mask} {v : ℕ} (hy : ¬win y E v) (hz : win z E v) :
    ¬(wrong y E v ∈ y ↔ wrong y E v ∈ z) := by
  have h : (misses y E v).Nonempty := by
    simpa [misses, Finset.Nonempty, win] using hy
  obtain ⟨ha,hb⟩ := mem_filter.mp ((misses y E v).min'_mem h)
  rw [wrong, dif_pos h]
  exact fun e => hb (e.trans (hz _ ha))

def agree (U y z : Mask) : Prop := ∀ i ∉ U, i ∈ y ↔ i ∈ z

lemma agree.trans {U x y z : Mask} (h : agree U x y) (h' : agree U y z) :
    agree U x z := fun i hi => (h i hi).trans (h' i hi)

lemma agree.symm {U x y : Mask} (h : agree U x y) : agree U y x :=
  fun i hi => (h i hi).symm

lemma agree_flip {U y : Mask} {i : ℕ} (hi : i ∈ U) : agree U (flipBit y i) y :=
  fun j hj => flipBit_ne (show j ≠ i from fun he => hj (he ▸ hi)) _

lemma errors_flip {U y z : Mask} {i : ℕ} (he : ¬(i ∈ y ↔ i ∈ z)) :
    errors U (flipBit y i) z = (errors U y z).erase i := by
  ext j
  by_cases hj : j = i
  · subst j; simp; tauto
  · simp [hj, flipBit_ne hj]

/-- With charge zero, count successful correction paths. With charge one, count all nodes. -/
def walk (charge : ℕ) (F : Family) (W : Rows) (U : Mask) : ℕ → Mask → ℕ
  | 0, y => if (bad F W y).Nonempty then charge else 1
  | r+1, y =>
    if h : (bad F W y).Nonempty then
      let E := select _ h
      charge + ∑ v ∈ W E, if wrong y E v ∈ U then
        walk charge F W U r (flipBit y (wrong y E v)) else 0
    else 1

lemma walk_cost {K : ℕ} {F : Family} {W : Rows} (hk : ∀ E ∈ F, (W E).card ≤ K)
    (U : Mask) (r : ℕ) (y : Mask) : walk 1 F W U r y ≤ (K+1)^r := by
  induction r generalizing y with
  | zero => simp [walk]
  | succ r ih =>
    rw [walk]
    split
    next h =>
      let E := select _ h
      have hc := hk E (mem_filter.mp (select_mem _ h)).1
      have hl : 1 ≤ (K+1)^r := by exact Nat.one_le_pow r _ (by omega)
      refine (Nat.add_le_add hl (sum_le_card_nsmul _ _ ((K+1)^r) ?_)).trans ?_
      · intro v _
        split
        · exact ih _
        · omega
      · rw [smul_eq_mul, pow_succ]
        change _ + (W E).card * _ ≤ _
        nlinarith
    next => exact Nat.one_le_pow _ _ (by omega)

lemma walk_sound {F : Family} {W : Rows} {U : Mask} {r : ℕ} {y : Mask}
    (hy : 0 < walk 0 F W U r y) : ∃ z, agree U y z ∧ sat F W z := by
  induction r generalizing y with
  | zero =>
    rw [walk] at hy
    split at hy
    · omega
    next h => exact ⟨y,fun _ _ => Iff.rfl,(bad_iff ..).mp h⟩
  | succ r ih =>
    rw [walk] at hy
    split at hy
    next h =>
      rw [zero_add] at hy
      obtain ⟨v,_,hv⟩ := sum_pos_iff.mp hy
      split at hv
      next ha =>
        obtain ⟨z,hz,hz'⟩ := ih hv
        exact ⟨z,(agree_flip ha).symm.trans hz,hz'⟩
      · omega
    next h => exact ⟨y,fun _ _ => Iff.rfl,(bad_iff ..).mp h⟩

lemma walk_complete {F : Family} {W : Rows} {U z : Mask} (hz : sat F W z)
    (r : ℕ) (y : Mask) (ha : agree U y z) (he : (errors U y z).card ≤ r) :
    0 < walk 0 F W U r y := by
  induction r generalizing y with
  | zero =>
    have h : y = z := by
      ext i
      by_cases hi : i ∈ U
      · by_contra hn
        exact (not_lt_of_ge he) (card_pos.mpr ⟨i,mem_errors.mpr ⟨hi,hn⟩⟩)
      · exact ha i hi
    simp [walk,h,(bad_iff ..).mpr hz]
  | succ r ih =>
    rw [walk]
    split
    next h =>
      let E := select _ h
      obtain ⟨hE,hb⟩ := mem_filter.mp (select_mem _ h)
      obtain ⟨v,hv,hw⟩ := hz E hE
      have hn : ¬win y E v := fun hw' => hb ⟨v,hv,hw'⟩
      have hi := wrong_ineq hn hw
      have hu : wrong y E v ∈ U := by_contra fun hu => hi (ha _ hu)
      rw [zero_add]
      refine (show 0 < if wrong y E v ∈ U then walk 0 F W U r
         (flipBit y (wrong y E v)) else 0 from ?_).trans_le (single_le_sum (f := fun w =>
           if wrong y E w ∈ U then walk 0 F W U r (flipBit y (wrong y E w)) else 0)
             (fun _ _ => Nat.zero_le _) hv)
      rw [if_pos hu]
      apply ih _ ((agree_flip hu).trans ha)
      rw [errors_flip hi, card_erase_of_mem (mem_errors.mpr ⟨hu,hi⟩)]
      omega
    · exact Nat.one_pos

end TournamentCodes

/- Checking all rows in a bounded list, with some coordinates already fixed. -/
open Finset
namespace TournamentCodes

def localScore (charge s : ℕ) (F : Family) (W : Rows) (U x : Mask) : ℕ :=
  let r := U.card / 2 ^ s
  ∑ y ∈ centers s r U, walk charge F W U r ((x \ U) ∪ y)

lemma localScore_pos (s : ℕ) (F : Family) (W : Rows) (U x : Mask) :
    0 < localScore 0 s F W U x ↔ ∃ z, agree U x z ∧ sat F W z := by
  unfold localScore
  simp only [sum_pos_iff]
  constructor
  · rintro ⟨y,hy,hw⟩
    obtain ⟨z,ha,hs⟩ := walk_sound hw
    have hs' : y ⊆ U := by
      suffices hh : ∀ r, ∀ V : Mask, ∀ w ∈ centers s r V, w ⊆ V from hh _ _ _ hy
      intro r
      induction r with
      | zero => exact fun _ _ hw => mem_powerset.mp hw
      | succ r ih =>
        intro V w hw
        rw [centers] at hw
        split at hw
        · obtain ⟨⟨v,z⟩,hp,rfl⟩ := mem_image.mp hw
          obtain ⟨hv,hz⟩ := mem_product.mp hp
          exact union_subset ((mem_powerset.mp (mem_filter.mp hv).1).trans (initial_sub ..))
            ((ih _ _ hz).trans sdiff_subset)
        · exact mem_powerset.mp hw
    refine ⟨z, ?_, hs⟩
    intro i hi
    have hn : i ∉ y := fun he => hi (hs' he)
    simpa [hi, hn] using ha i hi
  · rintro ⟨z,ha,hs⟩
    obtain ⟨y,hy,hs',he⟩ := centers_cover s (U.card / 2 ^ s) U (Nat.mul_div_le ..) z
    refine ⟨y,hy,walk_complete hs _ _ ?_ ?_⟩
    · intro i hi
      have hn : i ∉ y := fun he => hi (hs' he)
      simpa [hi, hn] using ha i hi
    · have hd : errors U ((x \ U) ∪ y) z = errors U y z := by
        ext i
        by_cases hi : i ∈ U <;> simp [hi]
      rwa [hd]

lemma localScore_cost {s K : ℕ} {F : Family} {W : Rows}
    (hk : ∀ E ∈ F, (W E).card ≤ K) (hs : (K + 1) * 2 ≤ 2 ^ s) (U x : Mask) :
    localScore 1 s F W U x ≤ 2 ^ (U.card - U.card / 2 ^ s) := by
  let r := U.card / 2 ^ s
  have hr : r ≤ U.card := Nat.div_le_self ..
  have hc := centers_size s r U (Nat.mul_div_le ..)
  have hh : localScore 1 s F W U x * 2 ^ r ≤ 2 ^ U.card := by
    refine (Nat.mul_le_mul_right _ (sum_le_card_nsmul _ _ ((K+1)^r)
      (fun _ _ => walk_cost hk _ _ _))).trans ?_
    rw [smul_eq_mul, mul_assoc, ← mul_pow]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs r)).trans hc
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ r by positivity)
  rw [← pow_add, Nat.sub_add_cancel hr]
  exact hh

end TournamentCodes

/- Removing short lists which fail. -/
open Finset
namespace TournamentCodes

def full (m : ℕ) : Rows := fun E => range m \ E

def fits (U x E : Mask) (v : ℕ) : Prop :=
  ∀ i ∈ E, edge v i ∉ U → (edge v i ∈ x ↔ v < i)

instance (U x E : Mask) (v : ℕ) : Decidable (fits U x E v) := by unfold fits; infer_instance

def possible (m : ℕ) (U x : Mask) : Rows :=
  fun E => (full m E).filter (fits U x E)

def short (m K : ℕ) (U x : Mask) : Rows :=
  fun E => initial K (possible m U x E)

lemma short_sub {m K : ℕ} {U x E : Mask} {v : ℕ} (hv : v ∈ short m K U x E) :
    v ∈ full m E ∧ fits U x E v :=
  mem_filter.mp (initial_sub K (possible m U x E) hv)

lemma full_of_short {m K : ℕ} {F : Family} {U x z : Mask} (hs : sat F (short m K U x) z) :
    sat F (full m) z := by
  intro E hE
  obtain ⟨v,hv,hw⟩ := hs E hE
  exact ⟨v,(short_sub hv).1,hw⟩

def sites (U E : Mask) (v : ℕ) : Mask := E.filter fun i => edge v i ∈ U

def forced (U : Mask) (W : Rows) (E : Mask) : Mask :=
  ((W E).filter fun v => (sites U E v).card ≤ 1).biUnion fun v =>
    (sites U E v).image (edge v)

lemma forced_sub (U : Mask) (W : Rows) (E : Mask) : forced U W E ⊆ U := by
  intro e he
  obtain ⟨v,_,hm⟩ := mem_biUnion.mp he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  exact (mem_filter.mp hi).2

def freeze (x D E : Mask) : Mask :=
  (x \ D) ∪ (D.filter fun e => e.unpair.1 ∈ E)

lemma agree_of_freeze {x D E U z : Mask} (hs : D ⊆ U)
    (ha : agree (U \ D) (freeze x D E) z) : agree U x z := by
  intro i hi
  have hn : i ∉ D := fun he => hi (hs he)
  simpa [freeze, hn] using ha i (by simp [hi])

lemma miss_site {U x E z : Mask} {v : ℕ} (ha : agree U x z)
    (hf : fits U x E v) (hn : ¬win z E v) :
    ∃ i ∈ sites U E v, ¬(edge v i ∈ z ↔ v < i) := by
  unfold win at hn
  simp only [not_forall] at hn
  obtain ⟨i,hi,he⟩ := hn
  refine ⟨i, mem_filter.mpr ⟨hi,?_⟩, he⟩
  exact by_contra fun ho => he ((ha _ ho).symm.trans (hf _ hi ho))

lemma agree_freeze {m K : ℕ} {U x E z : Mask} (ha : agree U x z)
    (hb : ¬∃ v ∈ short m K U x E, win z E v) :
    let D := forced U (short m K U x) E
    agree (U \ D) (freeze x D E) z := by
  intro D i hi
  by_cases h : i ∈ D
  · have : i.unpair.1 ∈ E ↔ i ∈ z := by
      obtain ⟨v,hv,hf⟩ := mem_biUnion.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
      obtain ⟨hw,hc⟩ := mem_filter.mp hv
      obtain ⟨hu,hfit⟩ := short_sub hw
      have hvE := (mem_sdiff.mp hu).2
      have hjE := (mem_filter.mp hj).1
      obtain ⟨k,hk,hne⟩ := miss_site ha hfit (fun he => hb ⟨v,hw,he⟩)
      have heq := card_le_one.mp hc j hj k hk
      subst k
      have hvj : v ≠ j := by rintro rfl; contradiction
      rcases lt_or_gt_of_ne hvj with hlt|hlt
      · simp only [edge, min_eq_left hlt.le, Nat.unpair_pair]
        simpa [edge, min_eq_left hlt.le, hvE, hlt] using hne
      · simp only [edge, min_eq_right hlt.le, Nat.unpair_pair]
        simpa [edge, min_eq_right hlt.le, hjE, not_lt.mpr hlt.le] using hne
    simpa [freeze, h] using this
  · have hn : i ∉ U := fun he => hi (mem_sdiff.mpr ⟨he,h⟩)
    simpa [freeze,h] using ha i hn

def sparseAt (U E : Mask) (m a : ℕ) : Prop :=
  ((full m E).filter fun v => 1 < (sites U E v).card).card ≤ a

lemma forced_large {m a b : ℕ} {U x E z : Mask} (ha : agree U x z)
    (hf : ∃ v ∈ full m E, win z E v) (hs : sparseAt U E m a)
    (hb : ¬∃ v ∈ short m (a+b) U x E, win z E v) :
    b ≤ (forced U (short m (a+b) U x) E).card := by
  let W := short m (a+b) U x
  have hc : (W E).card = a+b := by
    obtain ⟨v,hv,hw⟩ := hf
    have hm : v ∈ possible m U x E := mem_filter.mpr
      ⟨hv, fun i hi hn => (ha _ hn).trans (hw i hi)⟩
    have h : a+b ≤ (possible m U x E).card := by
      by_contra! hl
      exact hb ⟨v, by rw [short, initial_eq _ _ hl.le]; exact hm, hw⟩
    exact (initial_size ..).trans (min_eq_left h)
  let L := (W E).filter fun v => (sites U E v).card ≤ 1
  let R := (full m E).filter fun v => 1 < (sites U E v).card
  have h0 : W E ⊆ L ∪ R := by
    intro v hv
    rcases le_or_gt (sites U E v).card 1 with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(short_sub hv).1,he⟩)
  have hL : b ≤ L.card := by
    have h1 := (card_le_card h0).trans (card_union_le ..)
    have h2 : R.card ≤ a := hs
    omega
  have hne : ∀ v ∈ L, (sites U E v).Nonempty := by
    intro v hv
    have hw := (mem_filter.mp hv).1
    obtain ⟨i,hi,_⟩ := miss_site ha (short_sub hw).2 (fun he => hb ⟨v,hw,he⟩)
    exact ⟨i,hi⟩
  let idx (v : ℕ) := if hv : v ∈ L then (sites U E v).min' (hne v hv) else 0
  have hi (v : ℕ) (hv : v ∈ L) : idx v ∈ sites U E v := by
    simp only [idx, dif_pos hv]
    exact min'_mem ..
  refine hL.trans (card_le_card_of_injOn (fun v => edge v (idx v)) ?_ ?_)
  · exact fun v hv => mem_biUnion.mpr ⟨v,hv,mem_image_of_mem (edge v) (hi v hv)⟩
  · intro v hv w hw he
    rcases edge_eq.mp he with h|h
    · exact h.1
    · have hvE := (mem_sdiff.mp (short_sub (mem_filter.mp hv).1).1).2
      exact False.elim (hvE (h.1 ▸ (mem_filter.mp (hi w hw)).1))

end TournamentCodes

/- Alternating correction and elimination. -/
open Finset
namespace TournamentCodes

lemma sparseAt.mono {m a : ℕ} {U V E : Mask} (h : sparseAt U E m a) (hs : V ⊆ U) :
    sparseAt V E m a := by
  apply le_trans _ h
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨(mem_filter.mp hv).1,
    (mem_filter.mp hv).2.trans_le (card_le_card (monotone_filter_right E (fun _ _ he => hs he)))⟩

def score (charge s m a b : ℕ) (F : Family) : ℕ → Mask → Mask → ℕ
  | 0, U, x => localScore charge s F (short m (a+b) U x) U x
  | t+1, U, x =>
    let W := short m (a+b) U x
    localScore charge s F W U x +
      ∑ E ∈ F, let D := forced U W E
               if b ≤ D.card then score charge s m a b F t (U \ D) (freeze x D E) else 0

lemma score_sound {s m a b : ℕ} {F : Family} {t : ℕ} {U x : Mask}
    (h : 0 < score 0 s m a b F t U x) :
    ∃ z, agree U x z ∧ sat F (full m) z := by
  induction t generalizing U x with
  | zero =>
    rw [score] at h
    obtain ⟨z,ha,hz⟩ := (localScore_pos ..).mp h
    exact ⟨z,ha,full_of_short hz⟩
  | succ t ih =>
    simp only [score, show ∀ u v : ℕ, 0 < u+v ↔ 0 < u ∨ 0 < v by omega] at h
    rcases h with h|h
    · obtain ⟨z,ha,hz⟩ := (localScore_pos ..).mp h
      exact ⟨z,ha,full_of_short hz⟩
    · obtain ⟨E,_,he⟩ := sum_pos_iff.mp h
      split at he
      · obtain ⟨z,ha,hz⟩ := ih he
        exact ⟨z, agree_of_freeze (forced_sub ..) ha,hz⟩
      · omega

lemma score_complete {s m a b : ℕ} {F : Family} {t : ℕ} {U x z : Mask}
    (hb : 0 < b) (hs : ∀ E ∈ F, sparseAt U E m a) (ht : U.card ≤ t)
    (ha : agree U x z) (hz : sat F (full m) z) :
    0 < score 0 s m a b F t U x := by
  induction t generalizing U x with
  | zero =>
    have he : sat F (short m (a+b) U x) z := by
      intro E hE
      by_contra hn
      have hD := forced_large ha (hz E hE) (hs E hE) hn
      have hU := card_le_card (forced_sub U (short m (a+b) U x) E)
      omega
    exact (localScore_pos ..).mpr ⟨z, ha, he⟩
  | succ t ih =>
    let W := short m (a+b) U x
    simp only [score, show ∀ u v : ℕ, 0 < u+v ↔ 0 < u ∨ 0 < v by omega]
    by_cases h : sat F W z
    · exact Or.inl ((localScore_pos ..).mpr ⟨z,ha,h⟩)
    right
    unfold sat at h
    simp only [not_forall] at h
    obtain ⟨E,hE,hn⟩ := h
    have hD := forced_large ha (hz E hE) (hs E hE) hn
    refine sum_pos_iff.mpr ⟨E,hE,?_⟩
    simp only [if_pos hD]
    refine ih (fun A hA => (hs A hA).mono sdiff_subset) ?_ (agree_freeze ha hn)
    rw [card_sdiff_of_subset (forced_sub ..)]
    omega

lemma budget {d N j b : ℕ} (hd : 0 < d) (hd' : b ≤ d) (hb : 2 ≤ b)
    (h : j + b ≤ N) :
    b - 2 + (j - j / d + 1) ≤ N - N / d := by
  have hm : j/d ≤ j := Nat.div_le_self ..
  have hm' : N/d ≤ N := Nat.div_le_self ..
  have he : N/d ≤ j/d + (N-j-b) + 1 := by
    have hq := Nat.mod_add_div j d
    have hr := Nat.mod_lt j hd
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd]
    have hpos := Nat.mul_le_mul_left (N-j-b) hd
    rw [Nat.mul_one] at hpos
    have hsum : j + b + (N-j-b) = N := by omega
    nlinarith
  omega

lemma score_cost {s m a b : ℕ} {F : Family} (hs : (a+b+1)*2 ≤ 2 ^ s)
    (hb : 2 ≤ b) (hf : F.card ≤ 2 ^ (b-2)) (t : ℕ) (U x : Mask) :
    score 1 s m a b F t U x ≤ 2 ^ (U.card - U.card / 2 ^ s + 1) := by
  have hl (V y : Mask) : localScore 1 s F (short m (a+b) V y) V y ≤
      2 ^ (V.card - V.card / 2 ^ s) :=
    localScore_cost (K := a+b) (fun E _ => by rw [short, initial_size]; exact min_le_left _ _) hs V y
  induction t generalizing U x with
  | zero =>
    refine (hl U x).trans ?_
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ ..)
  | succ t ih =>
    let W := short m (a+b) U x
    let k := U.card - U.card / 2 ^ s
    rw [score, pow_succ, mul_two]
    refine Nat.add_le_add (hl U x) ?_
    by_cases h : b ≤ U.card
    · have hk := budget (d := 2 ^ s) (by positivity) (by omega) hb
        (show 0+b ≤ U.card by omega)
      have hkb : b-2 ≤ k := by dsimp [k]; omega
      refine (sum_le_card_nsmul _ _ (2 ^ (k - (b-2))) ?_).trans ?_
      · intro E _
        dsimp only
        split
        next hD =>
          refine (ih _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
          have hu := card_sdiff_add_card_eq_card (forced_sub U W E)
          have h0 : (U \ forced U W E).card + b ≤ U.card :=
            (Nat.add_le_add_left hD _).trans_eq hu
          have hh := budget (d := 2 ^ s) (by positivity) (by omega) hb h0
          change (U \ forced U W E).card - (U \ forced U W E).card / 2 ^ s + 1 ≤ k - (b-2)
          dsimp [k]; omega
        · exact Nat.zero_le _
      · rw [smul_eq_mul]
        refine (Nat.mul_le_mul_right _ hf).trans_eq ?_
        rw [← pow_add, Nat.add_sub_of_le hkb]
    · have hlt (E : Mask) : ¬b ≤ (forced U W E).card :=
        fun he => h (he.trans (card_le_card (forced_sub ..)))
      simp only [show short m (a+b) U x = W from rfl, if_neg (hlt _), sum_const_zero]
      exact Nat.zero_le _

end TournamentCodes

/- Affine point-line masks. -/
open Finset
namespace TournamentCodes

def SquareFreeMask (U : Mask) : Prop :=
  ∀ v w i j, i ≠ j → edge v i ∈ U → edge v j ∈ U → edge w i ∈ U → edge w j ∈ U → v = w

lemma sparse_of_squareFree {U : Mask} (hs : SquareFreeMask U) (E : Mask) (m : ℕ) :
    sparseAt U E m (E.card.choose 2) := by
  unfold sparseAt
  rw [← card_powersetCard]
  let B (v : ℕ) := initial 2 (sites U E v)
  have hb (v : ℕ) (hv : 1 < (sites U E v).card) : (B v).card = 2 :=
    (initial_size ..).trans (min_eq_left hv)
  have hp (v : ℕ) {i : ℕ} (hi : i ∈ B v) : edge v i ∈ U :=
    (mem_filter.mp (initial_sub 2 (sites U E v) hi)).2
  refine card_le_card_of_injOn B ?_ ?_
  · intro v hv
    exact mem_powersetCard.mpr ⟨(initial_sub ..).trans (filter_subset _ _),
      hb v (mem_filter.mp hv).2⟩
  · intro v hv w _ he
    obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp
      (show 1 < (B v).card by rw [hb v (mem_filter.mp hv).2]; decide)
    exact hs _ _ i j hn (hp v hi) (hp v hj) (hp w (he ▸ hi)) (hp w (he ▸ hj))

/-- Encode the two disjoint parts by consecutive intervals of integers. -/
def point {p : ℕ} (x y : ZMod p) : ℕ := x.val + p*y.val

def line {p : ℕ} (a b : ZMod p) : ℕ := p*p + point a b

section PrimeField

variable {p : ℕ} [Fact p.Prime]

lemma point_lt (x y : ZMod p) : point x y < p*p := by
  have h := Nat.mul_le_mul_left p (show y.val + 1 ≤ p from y.val_lt)
  unfold point
  nlinarith [x.val_lt]

lemma point_inj {x y x' y' : ZMod p} (h : point x y = point x' y') : x = x' ∧ y = y' := by
  have hm := congrArg (· % p) h
  have hd := congrArg (· / p) h
  simp only [point, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.val_lt,
    Nat.mod_eq_of_lt x'.val_lt] at hm
  simp only [point, Nat.add_mul_div_left _ _ (Fact.out : Nat.Prime p).pos,
    Nat.div_eq_of_lt x.val_lt, Nat.div_eq_of_lt x'.val_lt, zero_add] at hd
  exact ⟨ZMod.val_injective p hm, ZMod.val_injective p hd⟩

lemma line_inj {a b c d : ZMod p} (h : line a b = line c d) : a = c ∧ b = d :=
  point_inj (Nat.add_left_cancel h)

lemma pt_ne_line (x y a b : ZMod p) : point x y ≠ line a b := by
  have := point_lt x y
  unfold line
  omega

def link (z : ZMod p × ZMod p × ZMod p) : ℕ :=
  edge (point z.1 (z.2.1 * z.1 + z.2.2)) (line z.2.1 z.2.2)

def grid (p : ℕ) [Fact p.Prime] : Mask :=
  (univ : Finset (ZMod p × ZMod p × ZMod p)).image link

lemma grid_card : (grid p).card = p ^ 3 := by
  have hinj : Function.Injective (link (p := p)) := by
    rintro ⟨x,a,b⟩ ⟨y,c,d⟩ h
    rcases edge_eq.mp h with h|h
    · have hx := (point_inj h.1).1
      have hab := line_inj h.2
      exact Prod.ext hx (Prod.ext hab.1 hab.2)
    · exact False.elim (pt_ne_line _ _ _ _ h.1)
  rw [grid,card_image_of_injective _ hinj,card_univ,Fintype.card_prod,Fintype.card_prod,
    ZMod.card]
  ring

lemma grid_low {v i : ℕ} (hv : v < p*p) (hi : edge v i ∈ grid p) :
    ∃ x a b : ZMod p, v = point x (a*x+b) ∧ i = line a b := by
  obtain ⟨⟨x,a,b⟩,_,he⟩ := mem_image.mp hi
  rcases edge_eq.mp he with h|h
  · exact ⟨x,a,b,h.1.symm,h.2.symm⟩
  · have : p*p + point a b = v := h.2
    omega

lemma grid_high {v i : ℕ} (hv : p*p ≤ v) (hi : edge v i ∈ grid p) :
    ∃ x a b : ZMod p, i = point x (a*x+b) ∧ v = line a b := by
  obtain ⟨⟨x,a,b⟩,_,he⟩ := mem_image.mp hi
  rcases edge_eq.mp he with h|h
  · exact False.elim ((not_lt.mpr hv) (h.1 ▸ point_lt x (a*x+b)))
  · exact ⟨x,a,b,h.1.symm,h.2.symm⟩

lemma grid_line {x y a b : ZMod p} (h : edge (point x y) (line a b) ∈ grid p) :
    y = a*x+b := by
  obtain ⟨u,c,d,h1,h2⟩ := grid_low (point_lt ..) h
  obtain ⟨rfl,rfl⟩ := line_inj h2
  obtain ⟨rfl,h3⟩ := point_inj h1
  exact h3

lemma distinct_point_intersection {a b c d x y : ZMod p}
    (hac : line a b ≠ line c d)
    (hx : a*x+b = c*x+d) (hy : a*y+b = c*y+d) : x = y := by
  have hn : a ≠ c := by
    rintro rfl
    exact hac (congrArg (line a) (add_left_cancel hx))
  have h : (a-c)*(x-y) = 0 := by linear_combination hx - hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn))

lemma grid_squareFree : SquareFreeMask (grid p) := by
  intro v w i j hne hvi hvj hwi hwj
  by_cases hv : v < p*p
  · obtain ⟨x,a,b,rfl,rfl⟩ := grid_low hv hvi
    obtain ⟨_,c,d,_,rfl⟩ := grid_low hv hvj
    have hw : w < p*p := by
      by_contra! h
      obtain ⟨_,_,_,he,_⟩ := grid_high h hwi
      exact pt_ne_line _ _ _ _ he.symm
    obtain ⟨y,e,f,rfl,he⟩ := grid_low hw hwi
    obtain ⟨rfl,rfl⟩ := line_inj he
    exact congrArg (fun t => point t (a*t+b))
      (distinct_point_intersection hne (grid_line hvj) (grid_line hwj))
  · obtain ⟨x,a,b,rfl,rfl⟩ := grid_high (not_lt.mp hv) hvi
    obtain ⟨y,c,d,rfl,he⟩ := grid_high (not_lt.mp hv) hvj
    obtain ⟨rfl,rfl⟩ := line_inj he
    have hw : p*p ≤ w := by
      by_contra! h
      obtain ⟨_,_,_,_,he⟩ := grid_low h hwi
      exact pt_ne_line _ _ _ _ he
    obtain ⟨_,e,f,_,rfl⟩ := grid_high hw hwi
    by_contra hl
    rw [edge_swap] at hwi hwj
    have hxy := distinct_point_intersection hl (grid_line hwi) (grid_line hwj)
    exact hne (congrArg (fun t => point t (a*t+b)) hxy)

end PrimeField
end TournamentCodes

/- An explicit mask for each order, and the total number of correction nodes. -/
open Finset
namespace TournamentCodes

def pool : ℕ → Mask
  | 0 => ∅
  | m+1 => pool m ∪ ((range m).image fun i => edge i m)

lemma mem_pool {m i j : ℕ} : edge i j ∈ pool m ↔ i < m ∧ j < m ∧ i ≠ j := by
  induction m with
  | zero => simp [pool]
  | succ m ih =>
    rw [pool, mem_union, ih, mem_image]
    simp only [mem_range, edge_eq]
    constructor
    · rintro (h|⟨k,hk,he⟩) <;> omega
    · rintro ⟨hi,hj,he⟩
      by_cases h : i = m
      · exact Or.inr ⟨j,by omega⟩
      by_cases h : j = m
      · exact Or.inr ⟨i,by omega⟩
      left
      omega

lemma card_pool (m : ℕ) : (pool m).card = m.choose 2 := by
  induction m with
  | zero => simp [pool]
  | succ m ih =>
    have hd : Disjoint (pool m) ((range m).image fun i => edge i m) := by
      rw [disjoint_left]
      intro e he he'
      obtain ⟨i,_,rfl⟩ := mem_image.mp he'
      exact (lt_irrefl _ (mem_pool.mp he).2.1)
    have hinj : Function.Injective (fun i => edge i m) := by
      intro i j h
      rcases edge_eq.mp h with h|h <;> omega
    rw [pool,card_union_of_disjoint hd,card_image_of_injective _ hinj,card_range,ih,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

lemma step_exists (k : ℕ) (hk : k ≠ 0) : ((Ioc k (2*k)).filter Nat.Prime).Nonempty := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul k hk
  exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,hp⟩⟩

def stepPrime (k : ℕ) (hk : k ≠ 0) := ((Ioc k (2*k)).filter Nat.Prime).min' (step_exists k hk)

lemma step_prime (k : ℕ) (hk : k ≠ 0) : Nat.Prime (stepPrime k hk) :=
  (mem_filter.mp (min'_mem _ (step_exists k hk))).2

lemma step_size (k : ℕ) (hk : k ≠ 0) : k < stepPrime k hk ∧ stepPrime k hk ≤ 2*k :=
  mem_Ioc.mp (mem_filter.mp (min'_mem _ (step_exists k hk))).1

def holes (m : ℕ) : Mask :=
  let k := Nat.sqrt (m/8)
  if hk : k ≠ 0 then
    letI : Fact (stepPrime k hk).Prime := ⟨step_prime k hk⟩
    grid (stepPrime k hk)
  else ∅

lemma holes_props (m : ℕ) :
    holes m ⊆ pool m ∧ SquareFreeMask (holes m) ∧ Nat.sqrt (m/8) ^ 3 ≤ (holes m).card := by
  unfold holes
  dsimp only
  split
  next hk =>
    let k := Nat.sqrt (m/8)
    let p := stepPrime k hk
    let : Fact p.Prime := ⟨step_prime k hk⟩
    obtain ⟨hl,hu⟩ := step_size k hk
    refine ⟨?_,grid_squareFree,by rw [grid_card]; exact Nat.pow_le_pow_left hl.le 3⟩
    have hp : p*p + p*p ≤ m := by
      have h1 : k*k*8 ≤ m := Nat.mul_le_of_le_div _ _ _ (Nat.sqrt_le _)
      have h2 : p*p ≤ (2*k)*(2*k) := Nat.mul_le_mul hu hu
      nlinarith
    intro e he
    obtain ⟨⟨x,a,b⟩,_,rfl⟩ := mem_image.mp he
    exact mem_pool.mpr ⟨(point_lt x (a*x+b)).trans_le ((Nat.le_add_right _ _).trans hp),
      show p*p+point a b < m from (Nat.add_lt_add_left (point_lt a b) _).trans_le hp,
      pt_ne_line _ _ _ _⟩
  next hk =>
    have he := not_not.mp hk
    exact ⟨empty_subset _, by intro _ _ _ _ _ h; exact False.elim (notMem_empty _ h), by simp [he]⟩

def tests (m n : ℕ) : Family := powersetCard n (range m)

def forcedBits (m n : ℕ) : ℕ := Nat.clog 2 m * n + 2

def codeBits (m n : ℕ) : ℕ := Nat.clog 2 ((n.choose 2 + forcedBits m n + 1)*2)

def work (charge m n : ℕ) : ℕ :=
  let U := holes m
  ∑ x ∈ (pool m \ U).powerset,
    score charge (codeBits m n) m (n.choose 2) (forcedBits m n) (tests m n) U.card U x

lemma work_pos {m n : ℕ} : 0 < work 0 m n ↔ ∃ z, sat (tests m n) (full m) z := by
  simp only [work, sum_pos_iff]
  constructor
  · rintro ⟨_,_,hx⟩
    obtain ⟨z,_,hz⟩ := score_sound hx
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    refine ⟨(pool m \ holes m) ∩ z,mem_powerset.mpr (inter_subset_left ..),
      score_complete (z := pool m ∩ z) (by unfold forcedBits; omega) ?_ le_rfl ?_ ?_⟩
    · intro E hE
      have he := sparse_of_squareFree (holes_props m).2.1 E m
      rwa [(mem_powersetCard.mp hE).2] at he
    · intro i hi
      simp [hi]
    · intro E hE
      obtain ⟨v,hv,hw⟩ := hz E hE
      refine ⟨v,hv,fun i hi => ?_⟩
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
      have hp : edge v i ∈ pool m := mem_pool.mpr
        ⟨mem_range.mp hm, mem_range.mp ((mem_powersetCard.mp hE).1 hi), by rintro rfl; contradiction⟩
      simpa [hp] using hw i hi

lemma tests_size (m n : ℕ) : (tests m n).card ≤ 2 ^ (forcedBits m n - 2) := by
  rw [tests,card_powersetCard,card_range,forcedBits,Nat.add_sub_cancel,pow_mul]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) m) n)

/-- Worst-case node count, including every outer assignment and every exceptional list. -/
theorem work_bound (m n : ℕ) :
    work 1 m n ≤ 2 ^ (m.choose 2 + 1 - (Nat.sqrt (m/8)) ^ 3 / 2 ^ codeBits m n) := by
  let U := holes m
  let d := 2 ^ codeBits m n
  have hu := (holes_props m).1
  have he : U.card ≤ m.choose 2 := (card_le_card hu).trans_eq (card_pool m)
  have hd := Nat.div_le_div_right (c := d) (holes_props m).2.2
  have hn : U.card / d ≤ U.card := Nat.div_le_self ..
  refine (sum_le_card_nsmul _ _ (2 ^ (U.card - U.card / d + 1))
    (fun _ _ => score_cost (Nat.le_pow_clog (by decide) _) (by unfold forcedBits; omega)
      (tests_size m n) _ _ _)).trans ?_
  rw [smul_eq_mul,card_powerset,card_sdiff_of_subset hu,card_pool,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change m.choose 2 - U.card + (U.card - U.card / d + 1) ≤ m.choose 2 + 1 - _ / d
  unfold U at *
  omega

end TournamentCodes

/- The scoring rule detects tournaments. -/
open Finset
namespace TournamentCodes

lemma block_bound (m n : ℕ) :
    2 ^ codeBits m n < 4 * (n.choose 2 + Nat.clog 2 m * n + 3) := by
  let t := n.choose 2 + forcedBits m n + 1
  have ht : 1 < t*2 := by dsimp [t,forcedBits]; omega
  have h0 := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) ht
  have h1 := Nat.le_pow_clog (by decide : 1 < 2) (t*2)
  have h2 : Nat.clog 2 (t*2) ≠ 0 := by
    intro h; rw [h,pow_zero] at h1; omega
  have h3 := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero h2)
  have h4 : 2 ^ (Nat.clog 2 (t*2)) < (t*2)*2 := by
    calc
      _ = 2 ^ (Nat.clog 2 (t*2)).pred * 2 := by rw [← pow_succ]; exact congrArg (2 ^ ·) h3.symm
      _ < _ := Nat.mul_lt_mul_of_pos_right h0 (by decide)
  exact h4.trans_eq (by dsimp [t,forcedBits]; ring)

lemma work_to_graph {m n : ℕ} (hw : 0 < work 0 m n) :
    ∃ G : Digraph (Fin m), G.IsTournament ∧ Erdos902.HasPropertyS G n := by
  obtain ⟨z,hz⟩ := work_pos.mp hw
  let G : Digraph (Fin m) := ⟨fun v i => v ≠ i ∧ (edge v.val i.val ∈ z ↔ v.val < i.val)⟩
  refine ⟨G, ⟨fun _ h => h.1 rfl, ?_⟩, ?_⟩
  · intro v i hne
    change (v ≠ i ∧ (edge v.val i.val ∈ z ↔ v.val < i.val)) ↔
      ¬(i ≠ v ∧ (edge i.val v.val ∈ z ↔ i.val < v.val))
    rw [edge_swap v.val i.val]
    rcases lt_or_gt_of_ne (show v.val ≠ i.val from fun h => hne (Fin.ext h)) with h | h <;>
      simp [hne,hne.symm,h,not_lt.mpr h.le]
  · intro E he
    have hE : E.image Fin.val ∈ tests m n := by
      refine mem_powersetCard.mpr ⟨?_, (card_image_of_injective _ Fin.val_injective).trans he⟩
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr j.isLt
    obtain ⟨v,hv,hw⟩ := hz _ hE
    obtain ⟨hv',hn⟩ := mem_sdiff.mp hv
    let w : Fin m := ⟨v,mem_range.mp hv'⟩
    have hn' : w ∉ E := fun h => hn (mem_image_of_mem Fin.val h)
    refine ⟨w,hn',?_⟩
    intro i hi
    exact ⟨fun he => hn' (he ▸ hi), hw i.val (mem_image_of_mem Fin.val hi)⟩

lemma graph_to_work {m n : ℕ} (G : Digraph (Fin m)) (ht : G.IsTournament)
    (hs : Erdos902.HasPropertyS G n) : 0 < work 0 m n := by
  classical
  let R := (univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2
  let z := R.image fun p => edge p.1.val p.2.val
  have hw {v i : Fin m} (hne : v ≠ i) (he : G.Adj v i) : edge v.val i.val ∈ z ↔ v.val < i.val := by
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,hp,hp'⟩ := mem_image.mp h
      obtain ⟨hab,hg⟩ := (mem_filter.mp hp).2
      change a.val < b.val at hab
      rcases edge_eq.mp hp' with hp'|hp'
      · exact hp'.1 ▸ hp'.2 ▸ hab
      · have h1 : a = i := Fin.ext hp'.1
        have h2 : b = v := Fin.ext hp'.2
        subst a; subst b
        exact False.elim ((ht.2 _ _ hne).mp he hg)
    · intro h
      exact mem_image.mpr ⟨(v,i),mem_filter.mpr ⟨mem_univ _,h,he⟩,rfl⟩
  refine work_pos.mpr ⟨z,?_⟩
  intro E hE
  obtain ⟨hm,hc⟩ := mem_powersetCard.mp hE
  let A := (univ : Finset (Fin m)).filter fun v => v.val ∈ E
  have hval : A.image Fin.val = E := by
    ext i
    constructor
    · intro hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hv).2
    · intro hi
      exact mem_image.mpr ⟨⟨i,mem_range.mp (hm hi)⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  have ha : A.card = n := by rw [← card_image_of_injective A Fin.val_injective,hval,hc]
  obtain ⟨v,hv,hd⟩ := hs A ha
  refine ⟨v.val,mem_sdiff.mpr ⟨mem_range.mpr v.isLt,fun h => hv
    (mem_filter.mpr ⟨mem_univ _,h⟩)⟩,?_⟩
  intro i hi
  let j : Fin m := ⟨i,mem_range.mp (hm hi)⟩
  have hj : j ∈ A := mem_filter.mpr ⟨mem_univ _,hi⟩
  exact hw (show v ≠ j from fun h => hv (h ▸ hj)) (hd j hj)

end TournamentCodes

/- An explicit stopping bound from the random tournament method. -/
open Finset Real
namespace TournamentCodes

def extra (n : ℕ) : ℕ := 4 * (n+1)^2 * 2^n

/-- A uniform, deliberately generous stopping guarantee. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos902.erdos_902.variants.erdos_upper.lean#L6-L27 (via LTS Wiki)
lemma can_stop (n : ℕ) (hn : 0 < n) :
    ∃ G : Digraph (Fin (n+extra n)), G.IsTournament ∧ Erdos902.HasPropertyS G n := by
  let k := extra n
  have hP : (2:ℝ) ≤ 2^n := le_self_pow₀ one_le_two hn.ne'
  have h1 : (0:ℝ) < n := by positivity
  have hk : (k:ℝ) = 4 * ((n:ℝ)+1)^2 * 2^n := by simp [k,extra]
  have hM : (↑(n+k) : ℝ) ≤ 5 * ((n:ℝ)+1)^2 * 2^n := by
    rw [Nat.cast_add,hk]
    nlinarith [mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ((n:ℝ)+1)^2)]
  change ∃ G : Digraph (Fin (n+k)), G.IsTournament ∧ Erdos902.HasPropertyS G n
  refine (exists_mem_notMem_of_card_lt_card (t := univ) ((card_biUnion_le_card_mul (powersetCard n univ) (fun E => {ω : _ → Finset _ | ∀ x ∉ E, ¬∀ e ∈ E, (e ∈ ω x ↔ x ∈ ω e) ↔ e < x}) ((2^(n+k))^n * (2^(n+k) - 2^k)^k) fun E hE => le_trans (card_le_card_of_injOn (fun ω a => {b | b ∈ ω a ↔ (b ∈ E → a ∉ E → (a ∈ ω b ↔ a < b))}) (t := Fintype.piFinset fun x => if x ∈ E then univ else univ \ (univ \ E).powerset) (fun ω hω => by simp at hω ⊢; intro i; split_ifs <;> simp [subset_iff]; grind) (Function.Involutive.injective fun ω => by ext; simp; tauto).injOn) (by simp_all [apply_ite, prod_ite, filter_not, card_univ_sdiff])).trans_lt ?_)).elim fun ω ⟨_, hω⟩ => ⟨⟨fun u v => (v ∈ ω u ↔ u ∈ ω v) ↔ v < u⟩, ⟨by simp, by simp; grind⟩, by simp at hω; exact hω⟩
  simp
  rify [Nat.pow_le_pow_right two_pos le_add_self]
  rw [show (2:ℝ)^(n+k) - 2^k = 2^(n+k) * (1 - 1/2^n) by field_simp; ring, mul_pow]
  have hu : 0 < 1 - 1/(2:ℝ)^n := by field_simp; linarith
  refine (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hM n).trans'
    (by exact_mod_cast Nat.choose_le_pow _ _)) (by positivity)).trans_lt ?_
  rw [← log_lt_log_iff] <;> try positivity
  have hq : (k:ℝ) * log (1-1/(2:ℝ)^n) ≤ -(4 * ((n:ℝ)+1)^2) := by
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hu) k.cast_nonneg).trans_eq ?_
    rw [hk]
    field_simp
    ring
  simp (disch := positivity) only [log_mul,log_pow,Nat.cast_ofNat,Nat.cast_add]
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h5 : log 5 ≤ 4 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  have h3 : log ((n:ℝ)+1) ≤ n := by linarith [log_le_sub_one_of_pos (by positivity : (0:ℝ) < n+1)]
  have hl : log 5 + 2*log ((n:ℝ)+1) + n*log 2 ≤ 4 + 3*n := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hl h1.le]

end TournamentCodes

/- An elementary lower estimate on the saving in the exponent. -/
namespace TournamentCodes

lemma block_linear_log {m n : ℕ} (hm : m ≤ n + extra n) :
    2 ^ codeBits m n ≤ 16 * (n+1)^2 := by
  have hn : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have hm' : m ≤ 2 ^ (3*n+3) := by
    calc
      _ ≤ n + 4 * (n+1)^2 * 2^n := hm
      _ ≤ 5 * (2^n)^2 * 2^n := by
        have h1 : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
        have h2 := Nat.mul_le_mul_right (2^n) (Nat.pow_le_pow_left hn 2)
        have h3 := Nat.mul_le_mul_right (2^n) (show 1 ≤ (2^n)^2 from one_le_pow₀ h1)
        nlinarith
      _ ≤ 2 ^ (3*n+3) := by
        rw [pow_add, Nat.mul_comm 3 n, pow_mul]
        nlinarith [Nat.zero_le ((2^n)^3)]
  have hlog := Nat.clog_le_of_le_pow hm'
  have hc := Nat.choose_le_pow n 2
  have he := Nat.mul_le_mul_right n hlog
  exact (block_bound m n).le.trans (by nlinarith)

lemma root_estimate {m : ℕ} (hm : 8 ≤ m) :
    m * Nat.sqrt m ≤ 192 * Nat.sqrt (m/8)^3 := by
  let k := Nat.sqrt (m/8)
  have hk : 1 ≤ k := Nat.le_sqrt.mpr (by omega)
  have hm' : m ≤ 32*k^2 := by
    have h : m/8 < (k+1)*(k+1) := Nat.lt_succ_sqrt _
    have h' : (k+1)*(k+1) ≤ 4*k^2 := by nlinarith
    omega
  have hs : Nat.sqrt m ≤ 6*k := by
    apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt]
    nlinarith
  exact (Nat.mul_le_mul hm' hs).trans_eq (by change _ = 192 * k^3; ring)

/-- Throughout the range actually used, at least a constant times
m^(3/2)/(n+1)^2 bits are saved, up to rounding. -/
theorem uniform_work_bound {m n : ℕ} (hm : m ≤ n + extra n) (h8 : 8 ≤ m) :
    work 1 m n ≤ 2 ^ (m.choose 2 + 1 - m * Nat.sqrt m / (3072 * (n+1)^2)) := by
  refine (work_bound m n).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left ?_ _))
  rw [Nat.le_div_iff_mul_le (by positivity)]
  let q := m * Nat.sqrt m / (3072 * (n+1)^2)
  have h : q * (3072 * (n+1)^2) ≤ 192 * Nat.sqrt (m/8)^3 :=
    (Nat.div_mul_le_self ..).trans (root_estimate h8)
  refine (Nat.mul_le_mul_left q (block_linear_log hm)).trans ?_
  nlinarith

end TournamentCodes

/- Exact evaluation and short-circuiting. -/
open Finset Filter Asymptotics

namespace TournamentCodes

/-- All later orders work by adding vertices which lose to every earlier vertex. -/
lemma work_mono {n r m : ℕ} (hr : n ≤ r) (hm : r ≤ m) (hw : 0 < work 0 r n) :
    0 < work 0 m n := by
  obtain ⟨z,hz⟩ := work_pos.mp hw
  refine work_pos.mpr ⟨z ∪ (pool m \ pool r),?_⟩
  intro E hE
  obtain ⟨he,hc⟩ := mem_powersetCard.mp hE
  obtain ⟨A,ha,hb,hn⟩ := exists_subsuperset_card_eq
    (inter_subset_right (s₁ := E) (s₂ := range r)) ((card_le_card (inter_subset_left ..)).trans_eq hc)
    (by simpa using hr)
  obtain ⟨v,hv,hwin⟩ := hz A (mem_powersetCard.mpr ⟨hb,hn⟩)
  obtain ⟨hvr,hva⟩ := mem_sdiff.mp hv
  have hvm := (mem_range.mp hvr).trans_le hm
  have hvE : v ∉ E := fun h => hva (ha (mem_inter.mpr ⟨h,hvr⟩))
  refine ⟨v,mem_sdiff.mpr ⟨mem_range.mpr hvm,hvE⟩,?_⟩
  intro i hi
  have hne : v ≠ i := by rintro rfl; contradiction
  have hm' := mem_pool.mpr ⟨hvm, mem_range.mp (he hi), hne⟩
  by_cases hir : i < r
  · have hr' := mem_pool.mpr ⟨mem_range.mp hvr, hir, hne⟩
    simpa [hr'] using hwin i (ha (mem_inter.mpr ⟨hi,mem_range.mpr hir⟩))
  · have hr' : edge v i ∉ pool r := fun h => hir (mem_pool.mp h).2.1
    have hlt : v < i := (mem_range.mp hvr).trans_le (not_lt.mp hir)
    simp [hm',hr',hlt]

lemma f_bounds (n : ℕ) :
    n ≤ Erdos902.f n ∧ Erdos902.f n ≤ n + extra n ∧ 0 < work 0 (Erdos902.f n) n := by
  have h : ∃ G : Digraph (Fin (n+extra n)), G.IsTournament ∧ Erdos902.HasPropertyS G n := by
    by_cases hn : 0 < n
    · exact can_stop n hn
    · have hn' : n = 0 := by omega
      subst n
      refine ⟨⟨fun x y => x < y⟩, ⟨lt_irrefl, fun x y hne => ?_⟩, ?_⟩
      · exact ⟨fun h => not_lt.mpr h.le, fun h => (not_lt.mp h).lt_of_ne hne⟩
      · intro E hE
        rw [card_eq_zero.mp hE]
        exact ⟨⟨0,by decide⟩,by simp,by simp⟩
  let T := {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ Erdos902.HasPropertyS G n}
  have hm : n + extra n ∈ T := ⟨Nat.le_add_right ..,h⟩
  have hmem : Erdos902.f n ∈ T := Nat.sInf_mem ⟨_,hm⟩
  obtain ⟨hl,G,ht,hs⟩ := hmem
  exact ⟨hl,Nat.sInf_le hm,graph_to_work G ht hs⟩

lemma positive_iff {n m : ℕ} (hm : n ≤ m) :
    0 < work 0 m n ↔ Erdos902.f n ≤ m := by
  constructor
  · intro h
    exact Nat.sInf_le ⟨hm,work_to_graph h⟩
  · intro h
    obtain ⟨hl,_,hw⟩ := f_bounds n
    exact work_mono hl h hw

/-- A finite sum of integer zero indicators for the compressed scores. -/
def arithmetic (n : ℕ) : ℕ :=
  n + ∑ m ∈ Ico n (n + extra n), 1 / (1 + work 0 m n)

theorem arithmetic_exact (n : ℕ) : arithmetic n = Erdos902.f n := by
  obtain ⟨hl,hu,_⟩ := f_bounds n
  have hsum : ∀ m ∈ Ico n (n+extra n), 1 / (1 + work 0 m n) =
      if m < Erdos902.f n then (1:ℕ) else 0 := by
    intro m hm
    have hh := positive_iff (mem_Ico.mp hm).1
    split
    next h =>
      have hz : work 0 m n = 0 := by omega
      simp [hz]
    next => exact Nat.div_eq_of_lt (by omega)
  rw [arithmetic,sum_congr rfl hsum,sum_boole,Nat.cast_id,Ico_filter_lt,min_eq_right hu,
    Nat.card_Ico,Nat.add_sub_of_le hl]

/-- The vanishing tail may be omitted. -/
def evaluate (n : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | i+1, m => if 0 < work 0 m n then m else evaluate n i (m+1)

theorem evaluate_exact (n : ℕ) : evaluate n (extra n) n = arithmetic n := by
  rw [arithmetic_exact]
  suffices h : ∀ t m : ℕ, n ≤ m → m ≤ Erdos902.f n → Erdos902.f n ≤ m+t →
      evaluate n t m = Erdos902.f n from h _ _ le_rfl (f_bounds n).1 (f_bounds n).2.1
  intro t
  induction t with
  | zero => intro m _ hl hu; rw [evaluate]; omega
  | succ t ih =>
    intro m hm hl hu
    simp only [evaluate,positive_iff hm]
    split
    · omega
    · exact ih _ (by omega) (by omega) (by omega)

end TournamentCodes

noncomputable def OMA.answer : ℕ → ℝ := fun n => (TournamentCodes.arithmetic n : ℝ)

theorem OMA.solution : Erdos902.erdos_902.answer = OMA.answer → type_of% @Erdos902.erdos_902 := by
  intro h
  rw [h]
  exact EventuallyEq.isTheta (Eventually.of_forall fun n => by
    simp only [OMA.answer,TournamentCodes.arithmetic_exact])
