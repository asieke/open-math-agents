import FormalConjectures.ErdosProblems.«787»

/-!
# An exact finite formula for the Erdős–Moser sum-avoiding function

The formula uses integer arithmetic. List sparse certificates, decode each to an incidence
diagram, and use an independence-polynomial recurrence on its conflict graph. At each positive
degree up to n, test if the product of the truncated coefficients is nonzero. Repeated diagrams can be processed independently.
The sum of these indicators
gives the exact value, including at zero. No ambient real or integer sets are enumerated.

For n ≥ 2 we need at most n−1 pivots, each chosen from a canonical list with one row
per equation up to commutativity and cancellation. In particular, the number of inputs
is bounded by the sum of binomial(n³,m) for m ≤ n. This improves on
enumerating n points in a box of exponential side length. We also prove a matching lower
bound in logarithmic order for listing all labelled diagrams, via rectangular addition
tables. In fact the logarithm of the diagram count is asymptotic to 2n log n.
The formula is computationally expensive. It gives no simple elementary growth law.

Background: Choi (1971) and the integrated integer variant of this problem establish
the real-to-integer transfer. The desk note of @mariebks from 2 December 2026 gives a
finite exponential box using signed linear systems. Here we enumerate the pivots directly.
-/

/-
## Encoding additive incidences by short certificates

An input to the decoder is an unordered set of at most n triples, not a list of n numbers.
Sweep the n columns, pivoting on the first nonzero residual in each column and using
fraction-free elimination. The pivots suffice to reconstruct the entire incidence pattern.
Conversely, a finite separation argument realizes every decoded pattern on the integer line.
-/

open Finset

namespace TripleSweep

abbrev Row (n : ℕ) := Fin n ×ₗ Fin n ×ₗ Fin n
abbrev Table (n : ℕ) := Fin n → Fin n → ℤ
variable {n : ℕ}

def row (i j k : Fin n) : Row n := toLex (i, toLex (j, k))

def resid {G : Type*} [Add G] [Sub G] (x : Fin n → G) (r : Row n) : G :=
  x (ofLex r).1 + x (ofLex (ofLex r).2).1 - x (ofLex (ofLex r).2).2

def active (S : Finset (Row n)) (P : Table n) (t : Fin n) : Finset (Row n) :=
  S.filter fun r => resid P r t ≠ 0

def cache (P : Table n) : Table n :=
  let z := Vector.ofFn fun i => Vector.ofFn (P i)
  fun i j => (z.get i).get j

lemma cache_eq (P : Table n) : cache P = P := by
  funext i j
  simp [cache]

def cancel (P : Table n) (t : Fin n) (v : Fin n → ℤ) : Table n :=
  cache fun i j => v t * P i j - P i t * v j

def step (S : Finset (Row n)) (P : Table n) (t : Fin n) : Table n :=
  if h : (active S P t).Nonempty then cancel P t (resid P ((active S P t).min' h))
  else P

def sweep (S : Finset (Row n)) (P : Table n) (L : List (Fin n)) : Table n :=
  L.foldl (step S) P

def decode (S : Finset (Row n)) : Table n :=
  sweep S (fun i j => if i = j then 1 else 0) (List.finRange n)

/-- Only one input row per column needs to be retained, even for exact reproduction
of the integer output, independently of the linear dependencies among the rows. -/
lemma compress_step (S : Finset (Row n)) (P : Table n) (t : Fin n) :
    ∃ U ⊆ S, U.card ≤ 1 ∧ (U.card = 1 → ∀ i, step S P t i t = 0) ∧
      ∀ V, U ⊆ V → V ⊆ S → step V P t = step S P t := by
  have mono : ∀ V ⊆ S, active V P t ⊆ active S P t :=
    fun _ h => filter_subset_filter _ h
  unfold step
  by_cases h : (active S P t).Nonempty
  · let a := (active S P t).min' h
    have ha : a ∈ active S P t := min'_mem _ h
    refine ⟨{a}, singleton_subset_iff.mpr (mem_filter.mp ha).1, by simp, ?_, ?_⟩
    · intro _ i
      rw [dif_pos h, cancel, cache_eq]
      ring
    intro V hV hVS
    have hv : a ∈ active V P t :=
      mem_filter.mpr ⟨singleton_subset_iff.mp hV, (mem_filter.mp ha).2⟩
    have hne : (active V P t).Nonempty := ⟨a, hv⟩
    have he : (active V P t).min' hne = (active S P t).min' h :=
      le_antisymm (min'_le _ a hv) (min'_subset hne (mono V hVS))
    rw [dif_pos hne, dif_pos h, he]
  · refine ⟨∅, empty_subset _, by simp, by simp, ?_⟩
    intro V _ hVS
    have hv : ¬ (active V P t).Nonempty := fun hv => h (hv.mono (mono V hVS))
    rw [dif_neg hv, dif_neg h]

lemma keep_blank (S : Finset (Row n)) (P : Table n) (L : List (Fin n)) (j : Fin n)
    (h : ∀ i, P i j = 0) : ∀ i, sweep S P L i j = 0 := by
  induction L generalizing P with
  | nil => exact h
  | cons t L ih =>
    apply ih (step S P t)
    intro i
    unfold step
    split
    · simp [cancel, cache_eq, resid, h]
    · exact h i

lemma compress (S : Finset (Row n)) (P : Table n) (L : List (Fin n)) :
    ∃ U ⊆ S, U.card ≤ L.length ∧
      (U.card = L.length → ∀ j ∈ L, ∀ i, sweep S P L i j = 0) ∧
      ∀ V, U ⊆ V → V ⊆ S → sweep V P L = sweep S P L := by
  induction L generalizing P with
  | nil => exact ⟨∅, empty_subset _, by simp, by simp, fun _ _ _ => rfl⟩
  | cons t L ih =>
    obtain ⟨A, hA, ha, za, ea⟩ := compress_step S P t
    obtain ⟨B, hB, hb, zb, eb⟩ := ih (step S P t)
    refine ⟨A ∪ B, union_subset hA hB, ?_, ?_, ?_⟩
    · have := card_union_le A B
      simp only [List.length_cons]
      omega
    · intro he j hj
      have := card_union_le A B
      simp only [List.length_cons] at he
      rcases List.mem_cons.mp hj with rfl|hj
      · exact keep_blank S _ L _ (za (by omega))
      · exact zb (by omega) j hj
    · intro V hV hv
      change sweep V (step V P t) L = sweep S (step S P t) L
      rw [ea V (union_subset_iff.mp hV).1 hv, eb V (union_subset_iff.mp hV).2 hv]

lemma resid_cancel (P : Table n) (t : Fin n) (v : Fin n → ℤ) (r : Row n) (j : Fin n) :
    resid (cancel P t v) r j = v t * resid P r j - resid P r t * v j := by
  simp only [resid, Pi.sub_apply, Pi.add_apply, cancel, cache_eq]
  ring

lemma step_zero (S : Finset (Row n)) (P : Table n) (t : Fin n) :
    ∀ r ∈ S, resid (step S P t) r t = 0 := by
  intro r hr
  unfold step
  split
  · rw [resid_cancel, mul_comm, sub_self]
  · by_contra hn
    exact (by assumption : ¬ (active S P t).Nonempty) ⟨r, mem_filter.mpr ⟨hr,hn⟩⟩

lemma step_keeps (S : Finset (Row n)) (P : Table n) (t j : Fin n)
    (h : ∀ r ∈ S, resid P r j = 0) :
    ∀ r ∈ S, resid (step S P t) r j = 0 := by
  intro r hr
  unfold step
  split
  next hv =>
    have hm := (mem_filter.mp (min'_mem (active S P t) hv)).1
    rw [resid_cancel, h r hr, h _ hm, mul_zero, mul_zero, sub_zero]
  · exact h r hr

lemma sweep_zero (S : Finset (Row n)) (P : Table n) (L : List (Fin n)) (j : Fin n)
    (h : j ∈ L ∨ ∀ r ∈ S, resid P r j = 0) :
    ∀ r ∈ S, resid (sweep S P L) r j = 0 := by
  induction L generalizing P with
  | nil => exact h.resolve_left (by simp)
  | cons t L ih =>
    apply ih (step S P t)
    rcases h with h|h
    · rcases List.mem_cons.mp h with rfl|h
      · exact Or.inr (step_zero _ _ _)
      · exact Or.inl h
    · exact Or.inr (step_keeps S P t j h)

lemma decode_zero (S : Finset (Row n)) (r : Row n) (hr : r ∈ S) : resid (decode S) r = 0 := by
  funext j
  exact sweep_zero S _ _ j (Or.inl (List.mem_finRange j)) r hr

def dot (x : Fin n → ℝ) (u : Fin n → ℤ) := ∑ j, (u j : ℝ) * x j

lemma dot_resid (x : Fin n → ℝ) (P : Table n) (r : Row n) :
    dot x (resid P r) = resid (fun i => dot x (P i)) r := by
  simp only [dot, resid, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, sub_mul,
    add_mul, sum_sub_distrib, sum_add_distrib]

lemma dot_cancel (x : Fin n → ℝ) (P : Table n) (t : Fin n) (v : Fin n → ℤ) (i : Fin n) :
    dot x (cancel P t v i) = (v t : ℝ) * dot x (P i) - (P i t : ℝ) * dot x v := by
  simp only [dot, cancel, cache_eq, Int.cast_sub, Int.cast_mul, sub_mul, mul_assoc, sum_sub_distrib,
    mul_sum]

def Models (x : Fin n → ℝ) (P : Table n) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ∀ i, dot x (P i) = c * x i

lemma models_step {x : Fin n → ℝ} {S : Finset (Row n)} {P : Table n} (t : Fin n)
    (hS : ∀ r ∈ S, resid x r = 0) (hP : Models x P) : Models x (step S P t) := by
  unfold step
  split
  next h =>
    let r := (active S P t).min' h
    obtain ⟨hr, hn⟩ : r ∈ S ∧ resid P r t ≠ 0 := mem_filter.mp (min'_mem _ h)
    obtain ⟨c, hc, he⟩ := hP
    have hv : dot x (resid P r) = 0 := by
      rw [dot_resid]
      simp only [resid, he, ← mul_add, ← mul_sub]
      rw [show x (ofLex r).1 + x (ofLex (ofLex r).2).1 - x (ofLex (ofLex r).2).2 = 0
        from hS r hr, mul_zero]
    refine ⟨(resid P r t : ℝ) * c, mul_ne_zero (by exact_mod_cast hn) hc, fun i => ?_⟩
    rw [dot_cancel, he i, hv, mul_zero, sub_zero, mul_assoc]
  · exact hP

lemma models_sweep {x : Fin n → ℝ} {S : Finset (Row n)} {P : Table n} (L : List (Fin n))
    (hS : ∀ r ∈ S, resid x r = 0) (hP : Models x P) : Models x (sweep S P L) := by
  induction L generalizing P with
  | nil => exact hP
  | cons t L ih => exact ih (models_step t hS hP)

lemma model_decode {x : Fin n → ℝ} {S : Finset (Row n)} (hS : ∀ r ∈ S, resid x r = 0) :
    Models x (decode S) := by
  apply models_sweep _ hS
  exact ⟨1, one_ne_zero, fun i => by simp [dot, ite_mul]⟩

end TripleSweep

/- Exact characterization of incidence tables. -/
open Finset

namespace TripleSweep

variable {n : ℕ}

def idot (w v : Fin n → ℤ) : ℤ := ∑ j, w j * v j

/-- Choose one of m+1 distinct integers away from at most m forbidden values. -/
lemma slope (S : Finset (Fin n → ℤ)) (w : Fin n → ℤ) (t : Fin n) :
    ∃ k : ℕ, k ≤ S.card ∧ ∀ v ∈ S, v t ≠ 0 → idot w v + (k : ℤ) * v t ≠ 0 := by
  by_contra! h
  have hh (k : Fin (S.card + 1)) := h k.val (by omega)
  choose v hv hn he using hh
  let f : Fin (S.card + 1) → S := fun k => ⟨v k, hv k⟩
  obtain ⟨a,b,hab,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hva : v a = v b := congrArg Subtype.val eq
  have e := he a
  rw [hva] at e
  have em : (a.val : ℤ) * v b t = (b.val : ℤ) * v b t :=
    add_left_cancel (e.trans (he b).symm)
  exact hab (Fin.ext (by exact_mod_cast mul_right_cancel₀ (hn b) em))

/-- In particular, there is no denominator or genericity assumption on an integer
specialization. The coefficients may all be chosen between zero and the number of tests. -/
lemma avoid (S : Finset (Fin n → ℤ)) (T : Finset (Fin n)) :
    ∃ w : Fin n → ℤ, (∀ i, 0 ≤ w i ∧ w i ≤ S.card) ∧ (∀ i ∉ T, w i = 0) ∧
      ∀ v ∈ S, (∃ i ∈ T, v i ≠ 0) → idot w v ≠ 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert t T ht ih =>
    obtain ⟨w,hb,hz,ha⟩ := ih
    obtain ⟨k,hk,hv⟩ := slope S w t
    refine ⟨fun i => w i + if i = t then (k : ℤ) else 0, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = t
      · simp [hi, hz t ht, hk]
      · simpa [hi] using hb i
    · intro i hi
      simp only [mem_insert, not_or] at hi
      simp [hi.1, hz i hi.2]
    · intro v hmem he
      simp only [idot, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
        mem_univ, if_true]
      by_cases hh : v t = 0
      · rw [hh, mul_zero, add_zero]
        apply ha v hmem
        obtain ⟨j,hj,hne⟩ := he
        rcases mem_insert.mp hj with rfl|hj
        · exact (hne hh).elim
        · exact ⟨j,hj,hne⟩
      · exact hv v hmem hh

def tests (P : Table n) : Finset (Fin n → ℤ) :=
  (univ.image (resid P)) ∪ (univ.image (fun ij : Fin n × Fin n => P ij.1 - P ij.2))

lemma test_bound (P : Table n) : (tests P).card ≤ n^3 + n^2 := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  simp [Row, pow_succ, mul_assoc]

def diagram {G : Type*} [Add G] [Sub G] [Zero G] [DecidableEq G]
    (x : Fin n → G) : Finset (Row n) :=
  univ.filter fun r => resid x r = 0

lemma mem_diagram {G : Type*} [Add G] [Sub G] [Zero G] [DecidableEq G]
    {x : Fin n → G} {r : Row n} : r ∈ diagram x ↔ resid x r = 0 := by
  simp [diagram]

lemma mem_row {G : Type*} [AddGroup G] [DecidableEq G] {x : Fin n → G}
    {i j k : Fin n} : row i j k ∈ diagram x ↔ x i + x j = x k := by
  rw [mem_diagram, resid, sub_eq_zero]
  rfl

lemma diagram_cast (x : Fin n → ℤ) : diagram (fun i => (x i : ℝ)) = diagram x := by
  ext r
  simp only [mem_diagram, resid, ← Int.cast_add, ← Int.cast_sub, Int.cast_eq_zero]

lemma specialize (P : Table n) (hp : Function.Injective P) :
    ∃ w : Fin n → ℤ, (∀ i, 0 ≤ w i ∧ w i ≤ (n:ℤ)^3 + (n:ℤ)^2) ∧
      Function.Injective (fun i => idot w (P i)) ∧
      diagram (fun i => idot w (P i)) = diagram P := by
  obtain ⟨w,hb,_,ha⟩ := avoid (tests P) univ
  have h (v) (hv : v ∈ tests P) : idot w v = 0 ↔ v = 0 := by
    refine ⟨fun he => ?_, fun he => by simp [he, idot]⟩
    funext j
    by_contra hh
    exact ha v hv ⟨j, mem_univ _, hh⟩ he
  refine ⟨w, fun i => ⟨(hb i).1, (hb i).2.trans (by exact_mod_cast test_bound P)⟩, ?_, ?_⟩
  · intro i j he
    have hm : P i - P j ∈ tests P :=
      mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
    apply hp
    rw [← sub_eq_zero, ← h _ hm]
    simpa only [idot, Pi.sub_apply, mul_sub, sum_sub_distrib, sub_eq_zero] using he
  · ext r
    rw [mem_diagram, mem_diagram, ← h _ (mem_union_left _ (mem_image_of_mem _ (mem_univ r)))]
    simp only [idot, resid, Pi.sub_apply, Pi.add_apply, mul_sub, mul_add, sum_sub_distrib,
      sum_add_distrib]

def canon (n : ℕ) : Finset (Row n) :=
  univ.filter fun r =>
    let i := (ofLex r).1
    let j := (ofLex (ofLex r).2).1
    let k := (ofLex (ofLex r).2).2
    i ≤ j ∧ ((k ≠ i ∧ k ≠ j) ∨ (i = j ∧ j = k))

lemma canon_suffices (x : Fin n → ℝ) (r : Row n) (hr : r ∈ diagram x) :
    r ∈ diagram (decode (diagram x ∩ canon n)) := by
  let P := decode (diagram x ∩ canon n)
  have rowOK (i j k : Fin n) (h : x i + x j = x k) (hord : i ≤ j)
      (hk : (k ≠ i ∧ k ≠ j) ∨ (i = j ∧ j = k)) : P i + P j = P k := by
    have hmem : row i j k ∈ diagram x ∩ canon n :=
      mem_inter.mpr ⟨mem_row.mpr h, mem_filter.mpr ⟨mem_univ _,hord,hk⟩⟩
    exact mem_row.mp (mem_diagram.mpr (decode_zero _ _ hmem))
  have hz (i : Fin n) (h : x i = 0) : P i = 0 := by
    have hh := rowOK i i i (by simp [h]) le_rfl (Or.inr ⟨rfl,rfl⟩)
    exact add_left_cancel (hh.trans (add_zero _).symm)
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, r = row i j k :=
    ⟨(ofLex r).1,(ofLex (ofLex r).2).1,(ofLex (ofLex r).2).2,rfl⟩
  have h := mem_row.mp hr
  apply mem_row.mpr
  change P i + P j = P k
  by_cases hi : k = i
  · subst k
    rw [hz j (add_left_cancel (h.trans (add_zero _).symm)), add_zero]
  by_cases hj : k = j
  · subst k
    rw [hz i (add_right_cancel (h.trans (zero_add _).symm)), zero_add]
  rcases le_total i j with hl|hl
  · exact rowOK i j k h hl (Or.inl ⟨hi,hj⟩)
  · rw [add_comm]
    exact rowOK j i k ((add_comm _ _).trans h) hl (Or.inl ⟨hj,hi⟩)

def depth (n : ℕ) := if 2 ≤ n then n else n+1

def inputs (n : ℕ) : Finset (Finset (Row n)) :=
  (range (depth n)).biUnion fun m => powersetCard m (canon n)

def diagrams (n : ℕ) : Finset (Finset (Row n)) :=
  ((inputs n).filter fun U => Function.Injective (decode U)).image fun U => diagram (decode U)

lemma input_count (n : ℕ) : (inputs n).card ≤ ∑ m ∈ range (n+1), (n^3).choose m := by
  unfold inputs
  apply card_biUnion_le.trans
  have hc : (canon n).card ≤ n^3 := by
    simpa [Row, pow_succ,mul_assoc] using card_le_univ (canon n)
  have hd : depth n ≤ n+1 := by unfold depth; split <;> omega
  simp only [card_powersetCard]
  exact (sum_le_sum (fun m _ => Nat.choose_le_choose m hc)).trans
    (sum_le_sum_of_subset (range_mono hd))

lemma diagram_count (n : ℕ) : (diagrams n).card ≤ ∑ m ∈ range (n+1), (n^3).choose m := by
  exact card_image_le.trans ((card_filter_le _ _).trans (input_count n))

lemma complete (x : Fin n → ℝ) (hx : Function.Injective x) : diagram x ∈ diagrams n := by
  let S := diagram x ∩ canon n
  have hm : Models x (decode S) := model_decode fun _ h => mem_diagram.mp (mem_inter.mp h).1
  obtain ⟨c,hc,h⟩ := hm
  have hi : Function.Injective (decode S) := by
    intro i j he
    apply hx
    apply mul_left_cancel₀ hc
    rw [← h i, ← h j, he]
  have hd : diagram (decode S) = diagram x := by
    ext r
    rw [mem_diagram, mem_diagram]
    refine ⟨fun e => ?_, fun e => mem_diagram.mp (canon_suffices x r (mem_diagram.mpr e))⟩
    have ed := dot_resid x (decode S) r
    rw [e] at ed
    simp only [resid, h, ← mul_add, ← mul_sub] at ed
    apply (mul_eq_zero.mp (show c * resid x r = 0 by
      rw [← show dot x 0 = c * resid x r from ed]
      simp [dot])).resolve_left hc
  obtain ⟨U,hU,hu,hz,e⟩ := compress S (fun i j => if i = j then 1 else 0) (List.finRange n)
  have he : decode U = decode S := e U (Subset.refl _) hU
  have hl : U.card ≤ n := by simpa using hu
  have hdpt : U.card < depth n := by
    unfold depth
    split
    next hn =>
      by_contra! hh
      have hfull : U.card = (List.finRange n).length := by rw [List.length_finRange]; omega
      have h0 (i : Fin n) : decode S i = 0 := by
        funext j
        exact hz hfull j (List.mem_finRange _) i
      have hbad := hi ((h0 ⟨0,by omega⟩).trans (h0 ⟨1,by omega⟩).symm)
      exact absurd (congrArg Fin.val hbad) (by simp)
    · omega
  exact mem_image.mpr ⟨U, mem_filter.mpr ⟨mem_biUnion.mpr ⟨U.card, mem_range.mpr
    hdpt, mem_powersetCard.mpr ⟨hU.trans inter_subset_right,rfl⟩⟩, he.symm ▸ hi⟩,
    by rw [he, hd]⟩

lemma exact_diagram {D : Finset (Row n)} : D ∈ diagrams n ↔
    ∃ x : Fin n → ℤ, Function.Injective x ∧ diagram x = D := by
  constructor
  · intro h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    obtain ⟨w,_,hi,he⟩ := specialize (decode S) (mem_filter.mp hs).2
    exact ⟨_,hi,he⟩
  · rintro ⟨x,hx,rfl⟩
    rw [← diagram_cast x]
    exact complete _ (Int.cast_injective.comp hx)

end TripleSweep

/- Lower bounds from freely choosing labelled cells of an addition table. -/
open Finset
namespace TripleSweep

variable {a b n : ℕ}
abbrev Indices (a b : ℕ) := Fin a ⊕ Fin a ⊕ Fin b
abbrev Cell (a b : ℕ) := Fin b ↪ (Fin a × Fin a)

def grid (p : Cell a b) : Indices a b → Fin (a+1) × Fin (a+1)
  | .inl i => (i.succ, 0)
  | .inr (.inl j) => (0, j.succ)
  | .inr (.inr t) => ((p t).1.succ, (p t).2.succ)

lemma grid_inj (p : Cell a b) : Function.Injective (grid p) := by
  have hs (i : Fin a) : (0 : Fin (a+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  rintro (i|j|t) (i'|j'|t') <;> simp [grid, hs]
  exact fun ha hb => p.injective (Prod.ext ha hb)

def place (e : Indices a b ≃ Fin n) (p : Cell a b) (i : Fin n) : ℤ :=
  (finProdFinEquiv (grid p (e.symm i))).val

lemma place_inj (e : Indices a b ≃ Fin n) (p : Cell a b) : Function.Injective (place e p) :=
  Nat.cast_injective.comp (Fin.val_injective.comp
    (finProdFinEquiv.injective.comp ((grid_inj p).comp e.symm.injective)))

lemma cell_sum (e : Indices a b ≃ Fin n) (p : Cell a b) (t : Fin b) :
    place e p (e (.inl (p t).1)) + place e p (e (.inr (.inl (p t).2))) =
      place e p (e (.inr (.inr t))) := by
  simp [place,grid,finProdFinEquiv,add_comm]

lemma place_diagram_inj (e : Indices a b ≃ Fin n) :
    Function.Injective (fun p : Cell a b => diagram (place e p)) := by
  intro p q he
  apply Function.Embedding.ext
  intro t
  have h : row (e (.inl (p t).1)) (e (.inr (.inl (p t).2))) (e (.inr (.inr t))) ∈
      diagram (place e q) := by
    rw [← show diagram (place e p) = diagram (place e q) from he,mem_row]
    exact cell_sum e p t
  have ht := (mem_row.mp h).trans (cell_sum e q t).symm
  simp only [place, Equiv.symm_apply_apply, grid] at ht
  have hh : finProdFinEquiv ((p t).1.succ, (p t).2.succ) =
      finProdFinEquiv ((q t).1.succ, (q t).2.succ) := by
    rw [Fin.ext_iff]
    simp [finProdFinEquiv, add_comm] at ht ⊢
    rw [add_comm _ (_ * _), add_comm _ ((_ + 1) * (1 + (q t).1.val))]
    exact_mod_cast ht
  have hq := finProdFinEquiv.injective hh
  simp only [Prod.mk.injEq, Fin.succ_inj] at hq
  exact Prod.ext hq.1 hq.2

/-- A family of distinct labelled diagrams, one per injection of b points
into an a-by-a table. The two extra sets of a labels are the two axes. -/
lemma table_bound (h : a + (a + b) = n) :
    (a^2).descFactorial b ≤ (diagrams n).card := by
  let e : Indices a b ≃ Fin n := Fintype.equivFinOfCardEq (by simpa [Indices] using h)
  have hc := card_le_card_of_injOn (s := (univ : Finset (Cell a b))) (t := diagrams n)
    (fun p => diagram (place e p)) (fun p _ => exact_diagram.mpr ⟨_, place_inj e p,rfl⟩)
    (place_diagram_inj e).injOn
  simpa [Cell, Fintype.card_embedding_eq, pow_two] using hc

open Real

lemma count_upper (n : ℕ) (hn : 1 ≤ n) :
    ((diagrams n).card : ℝ) ≤ (n+1 : ℝ) * ((n:ℝ)^(2*n) * exp n) := by
  have hs := (diagram_count n)
  apply (show ((diagrams n).card : ℝ) ≤ ↑(∑ m ∈ range (n+1), (n^3).choose m) from
    by exact_mod_cast hs).trans
  push_cast
  calc
    _ ≤ ∑ _m ∈ range (n+1), (n:ℝ)^(2*n) * exp n := by
      apply sum_le_sum
      intro m hm
      have hmn := Nat.le_of_lt_succ (mem_range.mp hm)
      calc
        _ ≤ ((↑(n^3 : ℕ) : ℝ)^m / m.factorial) := Nat.choose_le_pow_div m (n^3)
        _ = (n:ℝ)^(2*m) * ((n:ℝ)^m / m.factorial) := by
          rw [← mul_div_assoc, ← pow_add, Nat.cast_pow, ← pow_mul, show 2*m + m = 3*m by omega]
        _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hn)
          (Nat.mul_le_mul_left 2 hmn)) (pow_div_factorial_le_exp _ (Nat.cast_nonneg n) m)
            (by positivity) (by positivity)
    _ = _ := by simp

end TripleSweep

/- Sharp logarithmic order of the number of distinct incidence patterns. -/

open Finset Filter Real
open scoped Topology
namespace TripleSweep

lemma estimates (n d : ℕ) (hd : 3 ≤ d) (hn : 8*d^2 ≤ n) :
    let a := n/d
    let b := n - (a+a)
    a + (a + b) = n ∧ (n:ℝ)^2 ≤ 8 * (d:ℝ)^2 * ((a^2 + 1 - b : ℕ) : ℝ) ∧
    (1 - 2 / (d:ℝ)) * n ≤ (b:ℝ) := by
  let a := n/d
  let b := n-(a+a)
  have dp : 0 < d := by omega
  have da : d*a ≤ n := Nat.mul_div_le n d
  have le : a+a ≤ n := by nlinarith
  have eb : a + (a + b) = n := by dsimp [b]; omega
  refine ⟨eb,?_,?_⟩
  · have h1 : n ≤ 2*d*a := by
      have hf : n < d * (a+1) := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self (n/d)) |>.trans_eq
        (Nat.mul_comm _ _)
      have hab : 1 ≤ a := (Nat.le_div_iff_mul_le dp).mpr (by nlinarith)
      nlinarith
    have h2 : n^2 ≤ 4*d^2*a^2 := by nlinarith [Nat.pow_le_pow_left h1 2]
    have h3 : 8*d^2*b ≤ n^2 := by
      rw [sq n]
      exact Nat.mul_le_mul hn (Nat.sub_le n (a+a))
    have h4 : a^2 ≤ a^2 + 1 - b + b := by omega
    have h5 : n^2 ≤ 8*d^2 * (a^2 + 1 - b) := by
      nlinarith [Nat.mul_le_mul_left (8*d^2) h4]
    exact_mod_cast h5
  · have dp' : 0 < (d:ℝ) := by exact_mod_cast dp
    rw [sub_mul, one_mul, div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ dp']
    have ea : (a:ℝ) + (a+b : ℝ) = n := by exact_mod_cast eb
    have ea' : (d:ℝ) * a ≤ n := by exact_mod_cast da
    change ((n:ℝ) - b) * d ≤ 2 * n
    nlinarith

lemma log_lower (n d : ℕ) (hd : 3 ≤ d) (hn : 8*d^2 ≤ n) :
    (1-2/(d:ℝ)) * (2 - log (8*(d:ℝ)^2) / log n) ≤
      log (diagrams n).card / (n * log n) := by
  have ho : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by nlinarith)
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let a := n/d
  let b := n-(a+a)
  let t := a^2 + 1 - b
  obtain ⟨he,h1,h2⟩ := estimates n d hd hn
  have ht : (0:ℝ) < t := by
    change (n:ℝ)^2 ≤ 8 * (d:ℝ)^2 * t at h1
    by_contra! h
    have hv := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 8*(d:ℝ)^2 by positivity) h
    nlinarith
  have h3 : 2 * log n - log (8*(d:ℝ)^2) ≤ log t := by
    have hh := log_le_log (by positivity : (0:ℝ) < (n:ℝ)^2) h1
    rw [log_pow, log_mul (by positivity) ht.ne'] at hh
    norm_num at hh
    exact sub_le_iff_le_add'.mpr hh
  have h4 : t^b ≤ (diagrams n).card :=
    (Nat.pow_sub_le_descFactorial (a^2) b).trans (table_bound he)
  have h5 := log_le_log (by positivity : (0:ℝ) < (t:ℝ)^b)
    (show (t:ℝ)^b ≤ (diagrams n).card by exact_mod_cast h4)
  rw [log_pow] at h5
  have hl := log_pos ho
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h6 : 0 ≤ 1 - 2/(d:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have h7 : 0 ≤ log t := log_nonneg (by
    have : 0 < t := by exact_mod_cast ht
    exact_mod_cast this)
  apply (le_div_iff₀ (by positivity : (0:ℝ) < n * log n)).mpr
  calc
    _ = (1-2/(d:ℝ)) * n * (2 * log n - log (8*(d:ℝ)^2)) := by field_simp
    _ ≤ (1-2/(d:ℝ)) * n * log t := by gcongr
    _ ≤ (b:ℝ) * log t := mul_le_mul_of_nonneg_right h2 h7
    _ ≤ _ := h5

lemma diagram_pos (n : ℕ) : 0 < (diagrams n).card := by
  apply card_pos.mpr
  exact ⟨_, exact_diagram.mpr ⟨fun i => (i.val : ℤ), Nat.cast_injective.comp
    Fin.val_injective,rfl⟩⟩

lemma log_upper (n : ℕ) (hn : 2 ≤ n) :
    log (diagrams n).card / (n * log n) ≤ 2 + 2 / log n := by
  have ho : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hp : (0:ℝ) < n := by linarith
  have hl := log_pos ho
  have h := log_le_log (by exact_mod_cast diagram_pos n) (count_upper n (by omega))
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp] at h
  push_cast at h
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n * log n)]
  have hh := log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)
  calc
    _ ≤ 2 * (n:ℝ) * log n + 2 * n := by linarith
    _ = _ := by field_simp

/-- The certificate count is optimal in its leading logarithmic term for
algorithms listing every labelled incidence diagram. -/
theorem diagram_entropy :
    Tendsto (fun n : ℕ => log (diagrams n).card / (n * log n)) atTop (𝓝 2) := by
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_order.2
  constructor
  · intro c hc
    have hlim : Tendsto (fun d : ℕ => (1 - 2 / (d:ℝ)) * 2) atTop (𝓝 2) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)).mul_const 2
    obtain ⟨d,hd,he⟩ := ((eventually_ge_atTop 3).and (hlim.eventually (lt_mem_nhds hc))).exists
    have ht : Tendsto (fun n : ℕ => (1-2/(d:ℝ)) * (2 - log (8*(d:ℝ)^2) / log n))
        atTop (𝓝 ((1-2/(d:ℝ)) * 2)) := by
      simpa using ((tendsto_const_nhds (x := (2:ℝ))).sub
        ((tendsto_const_nhds (x := log (8*(d:ℝ)^2))).div_atTop hl)).const_mul (1-2/(d:ℝ))
    filter_upwards [eventually_ge_atTop (8*d^2), ht.eventually (lt_mem_nhds he)] with n hn hn'
    exact hn'.trans_le (log_lower n d hd hn)
  · intro c hc
    have ht : Tendsto (fun n : ℕ => 2 + 2 / log n) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2:ℝ))).add
        ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hl)
    filter_upwards [eventually_ge_atTop 2, ht.eventually (gt_mem_nhds hc)] with n hn hn'
    exact (log_upper n hn).trans_lt hn'

end TripleSweep

/- Independence coefficients by deleting the initial segment and the neighbors
of the first chosen vertex. -/
open Finset

namespace AvoidPairs
open TripleSweep
variable {n : ℕ}

def after (D : Finset (Row n)) (i : Fin n) (V : Finset (Fin n)) : Finset (Fin n) :=
  V.filter fun j => i < j ∧ ∀ k, row i j k ∉ D

def coeff (D : Finset (Row n)) : ℕ → Finset (Fin n) → ℕ
  | 0, _ => 1
  | k+1, V => ∑ i ∈ V, coeff D k (after D i V)

def Good (D : Finset (Row n)) (B : Finset (Fin n)) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, i < j → ∀ t, row i j t ∉ D

lemma coeff_pos (D : Finset (Row n)) (k : ℕ) (V : Finset (Fin n)) :
    0 < coeff D k V ↔ ∃ B ⊆ V, k ≤ B.card ∧ Good D B := by
  induction k generalizing V with
  | zero =>
    exact iff_of_true (by simp [coeff]) ⟨∅,empty_subset _,Nat.zero_le _,by simp [Good]⟩
  | succ k ih =>
    rw [coeff, sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    constructor
    · rintro ⟨i, hi, hc⟩
      obtain ⟨B,hB,hk,hg⟩ := (ih _).mp hc
      have he (j) (hj : j ∈ B) := mem_filter.mp (hB hj)
      have hn : i ∉ B := fun hh => lt_irrefl i (he i hh).2.1
      refine ⟨insert i B, insert_subset hi (fun j hj => (he j hj).1), ?_, ?_⟩
      · rw [card_insert_of_notMem hn]
        exact Nat.succ_le_succ hk
      · intro a ha b hb hab
        rcases mem_insert.mp hb with rfl|hbTail
        · rcases mem_insert.mp ha with rfl|ha
          · exact (lt_irrefl _ hab).elim
          · exact (not_lt_of_ge (he a ha).2.1.le hab).elim
        · rcases mem_insert.mp ha with rfl|ha
          · exact (he b hbTail).2.2
          · exact hg a ha b hbTail hab
    · rintro ⟨B,hB,hk,hg⟩
      have hn : B.Nonempty := card_pos.mp (by omega)
      let i := B.min' hn
      have hi : i ∈ B := min'_mem _ _
      refine ⟨i,hB hi,(ih _).mpr ⟨B.erase i, ?_, ?_, ?_⟩⟩
      · intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        have hl : i < j := lt_of_le_of_ne (min'_le _ j hj) (Ne.symm hne)
        exact mem_filter.mpr ⟨hB hj,hl,hg i hi j hj hl⟩
      · rw [card_erase_of_mem hi]
        omega
      · exact fun a ha b hb => hg a (mem_erase.mp ha).2 b (mem_erase.mp hb).2

lemma image_good (x : Fin n → ℝ) (hx : Function.Injective x) (B : Finset (Fin n)) :
    Good (diagram x) B ↔ Disjoint (B.image x).restrictedSumset (univ.image x) := by
  rw [Erdos787.disjoint_restrictedSumset_iff]
  constructor
  · intro h a ha b hb he hab
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨t,_,ht⟩ := mem_image.mp hab
    rcases lt_or_gt_of_ne (show i ≠ j from fun h => he (congrArg _ h)) with hlt|hlt
    · exact h i hi j hj hlt t (mem_row.mpr ht.symm)
    · exact h j hj i hi hlt t (mem_row.mpr ((add_comm _ _).trans ht.symm))
  · intro h i hi j hj hlt t ht
    exact h _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) (hx.ne hlt.ne)
      (mem_image.mpr ⟨t, mem_univ _, (mem_row.mp ht).symm⟩)

def Guarantee (n : ℕ) : Set ℕ :=
  {m | ∀ A : Finset ℝ, A.card = n → ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A}

lemma guarantee_bound (m : ℕ) (hm : m ∈ Guarantee n) : m ≤ n := by
  obtain ⟨A,ha⟩ := Infinite.exists_subset_card_eq ℝ n
  obtain ⟨B,hb,hk,_⟩ := hm A ha
  exact hk.trans ((card_le_card hb).trans_eq ha)

lemma guaranteed (k : ℕ) : k ≤ Erdos787.g ℝ n ↔ k ∈ Guarantee n := by
  have b : BddAbove (Guarantee n) := ⟨n, fun m hm => guarantee_bound m hm⟩
  have z : (Guarantee n).Nonempty :=
    ⟨0,fun A _ => ⟨∅,empty_subset _, le_rfl, by simp [Erdos787.disjoint_restrictedSumset_iff]⟩⟩
  change k ≤ sSup (Guarantee n) ↔ _
  refine ⟨?_, le_csSup b⟩
  intro h A ha
  obtain ⟨B,hb,hk,hg⟩ := Nat.sSup_mem z b A ha
  exact ⟨B,hb,h.trans hk,hg⟩

lemma test (k : ℕ) :
    (∏ D ∈ diagrams n, coeff D k univ) ≠ 0 ↔ k ≤ Erdos787.g ℝ n := by
  rw [guaranteed, prod_ne_zero_iff]
  constructor
  · intro h A ha
    let e := (equivFinOfCardEq ha).symm
    let x : Fin n → ℝ := fun i => e i
    have hx : Function.Injective x := Subtype.val_injective.comp e.injective
    have he : univ.image x = A := by
      ext a
      constructor
      · intro hm
        obtain ⟨i,_,rfl⟩ := mem_image.mp hm
        exact (e i).property
      · intro hm
        exact mem_image.mpr ⟨e.symm ⟨a,hm⟩,mem_univ _,by simp [x]⟩
    obtain ⟨B,_,hk,hB⟩ := (coeff_pos _ k _).mp (Nat.pos_of_ne_zero (h _ (complete x hx)))
    rw [← he]
    exact ⟨B.image x,image_mono x (subset_univ _), by rwa [card_image_of_injective B hx],
      (image_good x hx B).mp hB⟩
  · intro h D hd
    obtain ⟨z,hz,rfl⟩ := exact_diagram.mp hd
    let x : Fin n → ℝ := fun i => z i
    have hx : Function.Injective x := Int.cast_injective.comp hz
    have ha : (univ.image x).card = n := by simp [card_image_of_injective _ hx]
    obtain ⟨B,hb,hk,hg⟩ := h _ ha
    obtain ⟨C,hc,rfl⟩ := subset_image_iff.mp hb
    rw [← diagram_cast z]
    exact ((coeff_pos _ k _).mpr ⟨C,hc,hk.trans card_image_le,(image_good x hx C).mpr hg⟩).ne'

end AvoidPairs
/- Store the intermediate tables before iterating or comparing coordinates. -/

open Finset
namespace TripleSweep
abbrev Block (n : ℕ) := Vector (Vector ℤ n) n

variable {n : ℕ}

def pack (P : Table n) : Block n := Vector.ofFn fun i => Vector.ofFn (P i)
def read (M : Block n) : Table n := fun i j => (M.get i).get j

lemma read_pack (P : Table n) : read (pack P) = P := cache_eq P

def update (S : Finset (Row n)) (M : Block n) (t : Fin n) : Block n :=
  let P := read M
  let A := active S P t
  if h : A.Nonempty then
    let v := resid P (A.min' h)
    pack fun i j => v t * P i j - P i t * v j
  else M

lemma read_update (S : Finset (Row n)) (M : Block n) (t : Fin n) :
    read (update S M t) = step S (read M) t := by
  unfold step update
  dsimp only
  split
  · rw [read_pack, cancel, cache_eq]
  · rfl

lemma read_iter (S : Finset (Row n)) (M : Block n) (L : List (Fin n)) :
    read (L.foldl (update S) M) = sweep S (read M) L := by
  induction L generalizing M with
  | nil => rfl
  | cons t L ih =>
    rw [List.foldl_cons, ih, read_update]
    rfl

def matrix (S : Finset (Row n)) : Block n :=
  (List.finRange n).foldl (update S) (pack (fun i j => if i = j then 1 else 0))

lemma read_matrix (S : Finset (Row n)) : read (matrix S) = decode S := by
  rw [matrix,read_iter,read_pack,decode]

end TripleSweep

namespace AvoidPairs
open TripleSweep
variable {n : ℕ}

def term (m : ℕ) (M : Block n) : ℕ :=
  if Function.Injective (read M) then min 1 (coeff (diagram (read M)) m univ) else 1

def digit (n m : ℕ) : ℕ :=
  ∏ k ∈ range (depth n), ∏ U ∈ powersetCard k (canon n), term m (matrix U)

lemma digit_spec (n m : ℕ) : digit n m ≠ 0 ↔ m ≤ Erdos787.g ℝ n := by
  rw [← test, prod_ne_zero_iff]
  simp only [digit, prod_ne_zero_iff, term, read_matrix]
  constructor
  · intro h D hd
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hd
    obtain ⟨hS,hi⟩ := mem_filter.mp hs
    obtain ⟨k,hk,hc⟩ := mem_biUnion.mp hS
    specialize h k hk S hc
    rw [if_pos hi] at h
    intro hz
    exact h (by rw [hz]; simp)
  · intro h k hk S hS
    split
    next hi =>
      have ht := h _ (mem_image.mpr ⟨S,mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨k,hk,hS⟩,hi⟩,rfl⟩)
      exact (lt_min zero_lt_one (Nat.pos_of_ne_zero ht)).ne'
    · exact one_ne_zero

def formula (n : ℕ) : ℕ :=
  ∑ j ∈ range n, if digit n (j+1) ≠ 0 then 1 else 0

theorem formula_eq (n : ℕ) : formula n = Erdos787.g ℝ n := by
  have hb := guarantee_bound (Erdos787.g ℝ n) ((guaranteed _).mp le_rfl)
  have he : (range n).filter (fun j => digit n (j+1) ≠ 0) =
      range (Erdos787.g ℝ n) := by
    ext j
    simp only [mem_filter, mem_range, digit_spec]
    omega
  rw [formula, sum_boole, he, card_range, Nat.cast_id]

end AvoidPairs

noncomputable def OMA.answer : ℕ → ℝ := fun n => (AvoidPairs.formula n : ℝ)

theorem OMA.solution : Erdos787.erdos_787.answer = OMA.answer →
    type_of% @Erdos787.erdos_787 := by
  intro h
  rw [h]
  change (fun n => (Erdos787.g ℝ n : ℝ)) =Θ[Filter.atTop] fun n => (AvoidPairs.formula n : ℝ)
  simp only [AvoidPairs.formula_eq]
  exact Asymptotics.isTheta_refl _ _
