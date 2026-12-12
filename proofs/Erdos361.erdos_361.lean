import FormalConjectures.ErdosProblems.«361»
import Mathlib

/-!
# Two compressed formulas for the forbidden subset sum problem

The formulas apply at finite N and n, including the unsimplified range N < n.
For context, Mateo Matijasevick, *Forbidden subset sums in a linear range*
(https://arxiv.org/abs/2611.17205), proves the irregularity result, the closed
formula for N ≥ n and several asymptotics. We use the classical complementary
pairs observation. The two encodings here concern exact finite sizes.

First eliminate the upper half by completing it from a subset sum support.
Minimize the number of lower terms among optima. Each selected term which has
a partner must already be obtainable from its predecessors, since otherwise
one can exchange it for that partner. This turns the low decisions into a
deterministic recurrence with a bounded list of exceptions.

For shorter intervals we use a different formula. In the upper half of the
input interval a forbidden sum needs only a bounded number of terms. At each
step either the entire remainder is safe or a full block can be excluded,
reducing the branching factor. All the transforms use finite sumsets.

For each threshold, cases_bound caps the terminal count by both a polynomial
in n for fixed n-N and an exponentially discounted 2^N for fixed c > 0
(see block_saving and width_uniform). Here a safe suffix evaluated by the
binomial identity is one terminal case. Internal nodes require only polynomial
work in N and n with sumsets tabulated, since their entries are between zero
and the sum of the first N integers. The proved bounds count cases.
-/

open Finset
open scoped Pointwise

namespace Forbidden

def reach (A : Finset ℕ) := ∑ x ∈ A, ({0,x} : Finset ℕ)

lemma reach_union {A B : Finset ℕ} (hd : Disjoint A B) :
    reach (A ∪ B) = reach A + reach B := sum_union hd

lemma mem_reach {x : ℕ} {A : Finset ℕ} :
    x ∈ reach A ↔ ∃ B ⊆ A, ∑ y ∈ B, y = x := by
  induction A using Finset.induction_on generalizing x with
  | empty => simp [reach, eq_comm]
  | @insert a A ha ih =>
    rw [show reach (insert a A) = ({0,a} : Finset ℕ) + reach A from sum_insert ha, mem_add]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨B, hB, rfl⟩ := ih.mp hv
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨B, hB.trans (subset_insert _ _), by simp⟩
      · obtain rfl := mem_singleton.mp hu
        exact ⟨insert u B, insert_subset_insert u hB, sum_insert (fun hm ↦ ha (hB hm))⟩
    · rintro ⟨B, hB, rfl⟩
      by_cases hm : a ∈ B
      · have he : B.erase a ⊆ A := by
          intro v hv
          obtain ⟨hne, hv⟩ := mem_erase.mp hv
          exact (mem_insert.mp (hB hv)).resolve_left hne
        exact ⟨a, by simp, ∑ v ∈ B.erase a, v, ih.mpr ⟨_, he, rfl⟩,
          by rw [add_comm, sum_erase_add _ _ hm]⟩
      · have he : B ⊆ A := by
          intro v hv
          exact (mem_insert.mp (hB hv)).resolve_left (by rintro rfl; contradiction)
        exact ⟨0, by simp, _, ih.mpr ⟨_, he, rfl⟩, zero_add _⟩

lemma reach_mono {A B : Finset ℕ} (h : A ⊆ B) : reach A ⊆ reach B := by
  intro x hx
  obtain ⟨S, hS, rfl⟩ := mem_reach.mp hx
  exact mem_reach.mpr ⟨_, hS.trans h, rfl⟩

lemma zero_mem (A : Finset ℕ) : 0 ∈ reach A :=
  mem_reach.mpr ⟨∅, empty_subset _, by simp⟩

lemma self_mem {x : ℕ} {A : Finset ℕ} (hx : x ∈ A) : x ∈ reach A :=
  mem_reach.mpr ⟨{x}, singleton_subset_iff.mpr hx, by simp⟩

lemma avoids {A : Finset ℕ} {n : ℕ} :
    Erdos361.AvoidsSubsetSum n A ↔ n ∉ reach A := by
  rw [mem_reach]
  constructor
  · rintro h ⟨B, hB, hs⟩
    exact h B (mem_powerset.mpr hB) hs.symm
  · intro h B hB hs
    exact h ⟨B, mem_powerset.mp hB, hs.symm⟩

abbrev M (n N : ℕ) := Erdos361.maxSubsetSumAvoidingCard N n

lemma feasible {A : Finset ℕ} {n N : ℕ} (hs : A ⊆ Icc 1 N) (hn : n ∉ reach A) :
    A.card ≤ M n N :=
  le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hs, avoids.mpr hn⟩)

lemma attained {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ∃ A ⊆ Icc 1 N, n ∉ reach A ∧ A.card = M n N := by
  let s := (Icc 1 N).powerset.filter (Erdos361.AvoidsSubsetSum n)
  have hem : (∅ : Finset ℕ) ∈ s := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), avoids.mpr (by simp [reach, hn.ne'])⟩
  obtain ⟨A, hA, he⟩ := exists_mem_eq_sup s ⟨_, hem⟩ Finset.card
  obtain ⟨hS, hN⟩ := mem_filter.mp hA
  exact ⟨A, mem_powerset.mp hS, avoids.mp hN, he.symm⟩

def low (n N : ℕ) := Icc 1 (min N (n/2))
def high (n N : ℕ) := (Ioc (n/2) N).erase n
def loose (n N : ℕ) := (low n N).filter fun x ↦ n-x ∉ high n N
def free (n N : ℕ) (T : Finset ℕ) :=
  (high n N).filter fun y ↦ ∀ z ∈ T, z + y ≠ n

def score (n N : ℕ) (S : Finset ℕ) := S.card + (free n N (reach S)).card

lemma split_low {x n N : ℕ} (hx : x ∈ low n N) :
    1 ≤ x ∧ x ≤ N ∧ x ≤ n/2 := by simpa [low, le_min_iff] using hx

lemma split_high {y n N : ℕ} (hy : y ∈ high n N) :
    y ≠ n ∧ n/2 < y ∧ y ≤ N := by simpa [high] using hy

lemma low_high {n N : ℕ} {S B : Finset ℕ} (hs : S ⊆ low n N) (hb : B ⊆ high n N) :
    Disjoint S B := by
  refine disjoint_left.mpr fun x hx hx' ↦ ?_
  exact (not_lt_of_ge (split_low (hs hx)).2.2) (split_high (hb hx')).2.1

lemma complete_safe {n N : ℕ} {S : Finset ℕ} (hs : S ⊆ low n N) (hn : n ∉ reach S) :
    n ∉ reach (S ∪ free n N (reach S)) := by
  have hf : free n N (reach S) ⊆ high n N := filter_subset _ _
  rw [reach_union (low_high hs hf), mem_add]
  rintro ⟨z,hz,b,hb,he⟩
  obtain ⟨B,hB,rfl⟩ := mem_reach.mp hb
  have hsize : B.card ≤ 1 := by
    have hsum : B.card * (n/2+1) ≤ ∑ x ∈ B, x := calc
      _ = ∑ _ ∈ B, (n/2+1) := by simp
      _ ≤ _ := sum_le_sum fun x hx ↦ (split_high (hf (hB hx))).2.1
    by_contra! h
    have := Nat.mul_le_mul_right (n/2+1) (show 2 ≤ B.card by omega)
    omega
  rcases Nat.eq_zero_or_pos B.card with hem | hpos
  · rw [card_eq_zero.mp hem, sum_empty, add_zero] at he
    exact hn (he ▸ hz)
  · obtain ⟨y,rfl⟩ := card_eq_one.mp (show B.card = 1 by omega)
    rw [sum_singleton] at he
    exact (mem_filter.mp (hB (mem_singleton_self y))).2 _ hz he

lemma score_le {n N : ℕ} {S : Finset ℕ} (hs : S ⊆ low n N) (hn : n ∉ reach S) :
    score n N S ≤ M n N := by
  have hf : free n N (reach S) ⊆ high n N := filter_subset _ _
  rw [score, ← card_union_of_disjoint (low_high hs hf)]
  apply feasible _ (complete_safe hs hn)
  intro x hx
  rw [mem_Icc]
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨h1,h2,_⟩ := split_low (hs hx)
    exact ⟨h1,h2⟩
  · obtain ⟨_,h1,h2⟩ := split_high (hf hx)
    exact ⟨by omega,h2⟩

lemma score_attained {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ∃ S ⊆ low n N, n ∉ reach S ∧ score n N S = M n N := by
  obtain ⟨A,hA,ha,he⟩ := attained hn N
  let S := A ∩ low n N
  have hs : S ⊆ low n N := inter_subset_right
  have hsa : S ⊆ A := inter_subset_left
  have hsafe : n ∉ reach S := fun h ↦ ha (reach_mono hsa h)
  refine ⟨S, hs, hsafe, le_antisymm (score_le hs hsafe) ?_⟩
  have hu : A \ low n N ⊆ free n N (reach S) := by
    intro y hy
    obtain ⟨hya, hyl⟩ := mem_sdiff.mp hy
    obtain ⟨hy1,hyN⟩ := mem_Icc.mp (hA hya)
    have hne : y ≠ n := fun h ↦ ha (h ▸ self_mem hya)
    have hhi : n/2 < y := by
      by_contra! h
      exact hyl (mem_Icc.mpr ⟨hy1, le_min hyN h⟩)
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne, mem_Ioc.mpr ⟨hhi,hyN⟩⟩, ?_⟩
    intro z hz heq
    obtain ⟨B,hB,rfl⟩ := mem_reach.mp hz
    have hnot : y ∉ B := fun h ↦ hyl (hs (hB h))
    apply ha
    exact mem_reach.mpr ⟨insert y B, insert_subset hya (hB.trans hsa),
      by rw [sum_insert hnot, add_comm, heq]⟩
  have hc : (A \ low n N).card + S.card = A.card := card_sdiff_add_card_inter _ _
  have := card_le_card hu
  unfold score
  omega

def before (S : Finset ℕ) (x : ℕ) := S.filter (· < x)

lemma reach_earlier {x : ℕ} {S : Finset ℕ} (h : x ∈ reach (S.erase x)) :
    x ∈ reach (before S x) := by
  obtain ⟨B,hB,he⟩ := mem_reach.mp h
  refine mem_reach.mpr ⟨B, ?_, he⟩
  intro y hy
  obtain ⟨hne,hm⟩ := mem_erase.mp (hB hy)
  have hle : y ≤ ∑ z ∈ B, z := single_le_sum (f := fun z : ℕ ↦ z) (fun _ _ ↦ Nat.zero_le _) hy
  exact mem_filter.mpr ⟨hm, by omega⟩

def Tight (n N : ℕ) (S : Finset ℕ) :=
  ∀ x ∈ S, n-x ∈ high n N → x ∈ reach (before S x)

lemma tight_optimum {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ∃ S ⊆ low n N, n ∉ reach S ∧ score n N S = M n N ∧ Tight n N S := by
  let F := (low n N).powerset.filter fun S ↦ n ∉ reach S ∧ score n N S = M n N
  have hne : F.Nonempty := by
    obtain ⟨S,hs,hh⟩ := score_attained hn N
    exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,hh⟩⟩
  obtain ⟨S,hS,hm⟩ := exists_min_image F Finset.card hne
  obtain ⟨hsl,hsafe,hopt⟩ := mem_filter.mp hS
  have hs := mem_powerset.mp hsl
  refine ⟨S,hs,hsafe,hopt,?_⟩
  intro x hx hy
  apply reach_earlier
  by_contra hmiss
  have hsmall := (split_low (hs hx)).2.2
  have hsub := (erase_subset x S).trans hs
  have hmon := reach_mono (erase_subset x S)
  have hnot : n ∉ reach (S.erase x) := fun h ↦ hsafe (hmon h)
  have hunused : n-x ∉ free n N (reach S) := fun h ↦
    (mem_filter.mp h).2 x (self_mem hx) (by omega)
  have hgain : insert (n-x) (free n N (reach S)) ⊆ free n N (reach (S.erase x)) := by
    intro y h
    rcases mem_insert.mp h with rfl | hv
    · refine mem_filter.mpr ⟨hy, ?_⟩
      intro z hz he
      exact hmiss (show z = x by omega ▸ hz)
    · obtain ⟨hh,hr⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hh,fun z hz ↦ hr z (hmon hz)⟩
  have hg := card_le_card hgain
  rw [card_insert_of_notMem hunused] at hg
  have hcard := card_erase_add_one hx
  have he : score n N (S.erase x) = M n N := by
    refine le_antisymm (score_le hsub hnot) ?_
    unfold score at *
    omega
  have hc := hm _ (mem_filter.mpr ⟨mem_powerset.mpr hsub,hnot,he⟩)
  omega

def active (n N : ℕ) (S : Finset ℕ) :=
  (low n N).filter fun x ↦ n-x ∉ high n N ∨ x ∈ reach (before S x)
def code (n N : ℕ) (S : Finset ℕ) := active n N S \ S

lemma active_sub {n N : ℕ} {S : Finset ℕ} (hs : S ⊆ low n N) (ht : Tight n N S) :
    S ⊆ active n N S := by
  intro x hx
  refine mem_filter.mpr ⟨hs hx, ?_⟩
  exact or_iff_not_imp_left.mpr fun h ↦ ht x hx (not_not.mp h)

lemma code_bound {n N : ℕ} {S : Finset ℕ} (hn : 0 < n) (hs : S ⊆ low n N)
    (ho : score n N S = M n N) (ht : Tight n N S) :
    (code n N S).card ≤ (loose n N).card := by
  have base : (high n N).card ≤ M n N := by
    have hem : free n N (reach ∅) = high n N := by
      apply filter_true_of_mem
      intro y hy z hz
      have he : z = 0 := by simpa [reach] using hz
      simpa [he] using (split_high hy).1
    have h := score_le (n := n) (N := N) (empty_subset _) (by simp [reach, hn.ne'])
    simpa [score,hem] using h
  have block : (active n N S \ loose n N).card ≤
      (high n N \ free n N (reach S)).card := by
    apply card_le_card_of_injOn (fun x ↦ n-x)
    · intro x hx
      obtain ⟨ha,hl⟩ := mem_sdiff.mp hx
      obtain ⟨hm,hx⟩ := mem_filter.mp ha
      have hhigh : n-x ∈ high n N := by
        by_contra h
        exact hl (mem_filter.mpr ⟨hm,h⟩)
      have hr := hx.resolve_left (not_not.mpr hhigh)
      have hx2 := (split_low hm).2.2
      refine mem_sdiff.mpr ⟨hhigh,fun hf ↦ ?_⟩
      exact (mem_filter.mp hf).2 x (reach_mono (filter_subset _ S) hr)
        (show x + (n-x) = n by omega)
    · intro x hx y hy he
      have hx2 := (split_low (mem_filter.mp (mem_sdiff.mp hx).1).1).2.2
      have hy2 := (split_low (mem_filter.mp (mem_sdiff.mp hy).1).1).2.2
      dsimp at he
      omega
  have hcov : loose n N ⊆ active n N S := by
    intro x hx
    obtain ⟨hm,hn'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm, Or.inl hn'⟩
  have hf : free n N (reach S) ⊆ high n N := filter_subset _ _
  have hf' := card_le_card hf
  rw [card_sdiff_of_subset hcov, card_sdiff_of_subset hf] at block
  rw [code, card_sdiff_of_subset (active_sub hs ht)]
  unfold score at ho
  omega

lemma loose_bound (n N : ℕ) : (loose n N).card ≤ n-N+1 := by
  have hs : loose n N ⊆ insert (n/2) (Icc 1 (n-N)) := by
    intro x hx
    obtain ⟨hm,hh⟩ := mem_filter.mp hx
    obtain ⟨hl,_,hu⟩ := split_low hm
    simp only [high, mem_erase, mem_Ioc, not_and] at hh
    rw [mem_insert, mem_Icc]
    omega
  have h := (card_le_card hs).trans (card_insert_le _ _)
  rw [Nat.card_Icc] at h
  omega

abbrev State := Finset ℕ × ℕ
def mark (S : Finset ℕ) : State := (reach S,S.card)
def extend (v : State) (x : ℕ) : State := (({0,x} : Finset ℕ) + v.1,v.2+1)

lemma mark_insert {x : ℕ} {S : Finset ℕ} (hx : x ∉ S) :
    mark (insert x S) = extend (mark S) x := by
  simp only [mark, extend, reach, sum_insert hx, card_insert_of_notMem hx]

def replay (n N : ℕ) (W : Finset ℕ) : ℕ → State
  | 0 => (0,0)
  | j+1 =>
    let v := replay n N W j
    if j+1 ∉ W ∧ (n-(j+1) ∉ high n N ∨ j+1 ∈ v.1) then extend v (j+1) else v

lemma replay_witness (n N : ℕ) (W : Finset ℕ) (j : ℕ) :
    ∃ S ⊆ Icc 1 j, replay n N W j = mark S := by
  induction j with
  | zero => exact ⟨∅, empty_subset _, by simp [replay, mark, reach]⟩
  | succ j ih =>
    obtain ⟨S,hs,he⟩ := ih
    have hs' : S ⊆ Icc 1 (j+1) := hs.trans (Icc_subset_Icc le_rfl (by omega))
    rw [replay]
    split
    · have hx : j+1 ∉ S := fun h ↦ (by have := (mem_Icc.mp (hs h)).2; omega)
      exact ⟨insert (j+1) S, insert_subset (mem_Icc.mpr ⟨by omega,le_rfl⟩) hs',
        by rw [he,mark_insert hx]⟩
    · exact ⟨S,hs',he⟩

lemma replay_correct {n N : ℕ} {S : Finset ℕ} (hs : S ⊆ low n N) (ht : Tight n N S)
    (j : ℕ) (hj : j ≤ min N (n/2)) :
    replay n N (code n N S) j = mark (before S (j+1)) := by
  induction j with
  | zero =>
    have hem : before S 1 = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro x hx
      exact not_lt.mpr (split_low (hs hx)).1
    simp [replay, hem, mark, reach]
  | succ j ih =>
    have hl : j+1 ∈ low n N := mem_Icc.mpr ⟨by omega, hj⟩
    have hstep : (j+1 ∉ code n N S ∧
        (n-(j+1) ∉ high n N ∨ j+1 ∈ (mark (before S (j+1))).1)) ↔ j+1 ∈ S := by
      change (j+1 ∉ active n N S \ S ∧
        (n-(j+1) ∉ high n N ∨ j+1 ∈ reach (before S (j+1)))) ↔ _
      rw [mem_sdiff]
      constructor
      · rintro ⟨hne,hm⟩
        exact by_contra fun h ↦ hne ⟨mem_filter.mpr ⟨hl,hm⟩, h⟩
      · intro hm
        exact ⟨fun h ↦ h.2 hm,(mem_filter.mp (active_sub hs ht hm)).2⟩
    rw [replay, ih (by omega)]
    by_cases h : j+1 ∈ S
    · have hnew : before S (j+1+1) = insert (j+1) (before S (j+1)) := by
        ext x
        simp only [before, mem_insert, mem_filter]
        grind
      have hnot : j+1 ∉ before S (j+1) := by simp [before]
      rw [if_pos (hstep.mpr h), hnew, mark_insert hnot]
    · have hnew : before S (j+1+1) = before S (j+1) := by
        ext x
        simp only [before, mem_filter]
        grind
      rw [if_neg (mt hstep.mp h), hnew]

def words (n N : ℕ) := (range ((loose n N).card+1)).biUnion
  fun i ↦ powersetCard i (low n N)

lemma code_mem {n N : ℕ} {S : Finset ℕ} (hn : 0 < n) (hs : S ⊆ low n N)
    (ho : score n N S = M n N) (ht : Tight n N S) :
    code n N S ∈ words n N := by
  have hc := code_bound hn hs ho ht
  have hc' : code n N S ⊆ low n N := sdiff_subset.trans (filter_subset _ _)
  exact mem_biUnion.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le hc),
    mem_powersetCard.mpr ⟨hc',rfl⟩⟩

def wordPrice (n N : ℕ) :=
  ∑ i ∈ range ((loose n N).card+1), (low n N).card.choose i

theorem word_cost (n N : ℕ) : (words n N).card ≤ wordPrice n N := by
  unfold words wordPrice
  refine card_biUnion_le.trans ?_
  simp only [card_powersetCard, le_refl]

theorem word_price_bound (n N : ℕ) :
    wordPrice n N ≤ (n-N+2)*(n+1)^(n-N+1) := by
  let q := (loose n N).card
  have hq : q ≤ n-N+1 := loose_bound n N
  have hl : (low n N).card ≤ n+1 := by rw [low,Nat.card_Icc]; omega
  calc
    wordPrice n N = ∑ i ∈ range (q+1), #(powersetCard i (low n N)) := by
      simp only [card_powersetCard, wordPrice, q]
    _ ≤ ∑ _ ∈ range (q+1), (n+1)^(n-N+1) := by
      apply sum_le_sum
      intro i hi
      rw [card_powersetCard]
      refine (Nat.choose_le_pow _ _).trans ?_
      have := mem_range.mp hi
      gcongr <;> omega
    _ = (q+1)*(n+1)^(n-N+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

def checkWord (n N t : ℕ) (W : Finset ℕ) :=
  let v := replay n N W (min N (n/2))
  if n ∉ v.1 ∧ t ≤ v.2 + (free n N v.1).card then 1 else 0

def longCoeff (n N t : ℕ) := ∑ W ∈ words n N, checkWord n N t W

theorem longCoeff_pos {n : ℕ} (hn : 0 < n) (N t : ℕ) :
    0 < longCoeff n N t ↔ t ≤ M n N := by
  rw [longCoeff, sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  constructor
  · rintro ⟨W,_,hw⟩
    obtain ⟨S,hs,he⟩ := replay_witness n N W (min N (n/2))
    simp only [checkWord,he,mark] at hw
    split at hw
    next h => exact h.2.trans (score_le hs h.1)
    · omega
  · intro h
    obtain ⟨S,hs,hn',ho,ht⟩ := tight_optimum hn N
    have he := replay_correct hs ht (min N (n/2)) le_rfl
    have hem : before S (min N (n/2)+1) = S := by
      apply filter_true_of_mem
      intro x hx
      exact Nat.lt_succ_of_le (mem_Icc.mp (hs hx)).2
    rw [hem] at he
    refine ⟨_,code_mem hn hs ho ht,?_⟩
    have hle : t ≤ S.card + (free n N (reach S)).card := h.trans_eq ho.symm
    simp [checkWord, he, mark, hn', hle]

/- An obstruction in a suffix can be located using only polynomially many
tests of membership in a sumset. The bound r is on the number of suffix
coordinates which a single obstruction needs. -/

def removable (n : ℕ) (T V : Finset ℕ) :=
  V.filter fun x ↦ n ∈ T + reach (V.erase x)

def peel (n : ℕ) (T : Finset ℕ) : ℕ → Finset ℕ → Finset ℕ
  | 0, V => V
  | k+1, V =>
    let D := removable n T V
    if h : D.Nonempty then peel n T k (V.erase (D.min' h)) else V

lemma removable_ne {n r d : ℕ} {T V : Finset ℕ} (hd : ∀ x ∈ V, d ≤ x)
    (hsmall : n < (r+1)*d) (hbig : r < V.card) (hbad : n ∈ T + reach V) :
    (removable n T V).Nonempty := by
  obtain ⟨z,hz,b,hb,he⟩ := mem_add.mp hbad
  obtain ⟨B,hB,rfl⟩ := mem_reach.mp hb
  have hsize : B.card ≤ r := by
    have hsum : B.card * d ≤ ∑ x ∈ B, x := calc
      _ = ∑ _ ∈ B, d := by simp
      _ ≤ _ := sum_le_sum fun x hx ↦ hd x (hB hx)
    by_contra! h
    have hm : (r+1)*d ≤ B.card*d := Nat.mul_le_mul_right d h
    omega
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card (hsize.trans_lt hbig)
  have hsub := subset_erase.mpr ⟨hB,hx'⟩
  exact ⟨x,mem_filter.mpr ⟨hx, mem_add.mpr ⟨z,hz,_,mem_reach.mpr ⟨B,hsub,rfl⟩,he⟩⟩⟩

lemma peel_spec {n r d : ℕ} {T V : Finset ℕ} (hd : ∀ x ∈ V, d ≤ x)
    (hsmall : n < (r+1)*d) (hbad : n ∈ T + reach V) (k : ℕ) (hk : V.card = k+r) :
    peel n T k V ⊆ V ∧ (peel n T k V).card = r ∧ n ∈ T + reach (peel n T k V) := by
  induction k generalizing V with
  | zero => simpa only [peel,zero_add,subset_refl,true_and] using And.intro hk hbad
  | succ k ih =>
    have hne := removable_ne hd hsmall (by omega) hbad
    let x := (removable n T V).min' hne
    have hx := mem_filter.mp (min'_mem (removable n T V) hne)
    have he : (V.erase x).card = k+r := by rw [card_erase_of_mem hx.1]; omega
    obtain ⟨hs,hh⟩ := ih (fun y hy ↦ hd y (erase_subset _ _ hy)) hx.2 he
    rw [peel,dif_pos hne]
    exact ⟨hs.trans (erase_subset _ _),hh⟩

lemma sum_by_size (V : Finset ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (V.card+1), V.card.choose i * f i = ∑ A ∈ V.powerset, f A.card := by
  have hmem (A : Finset ℕ) (ha : A ∈ V.powerset) : A.card ∈ range (V.card+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp ha)))
  rw [← sum_fiberwise_of_maps_to hmem]
  apply sum_congr rfl
  intro i _
  have he : V.powerset.filter (fun A ↦ A.card = i) = powersetCard i V := by
    ext A
    simp only [mem_filter, mem_powerset, mem_powersetCard]
  rw [he]
  calc
    _ = ∑ _ ∈ powersetCard i V, f i := by simp
    _ = _ := sum_congr rfl fun A ha ↦ by rw [(mem_powersetCard.mp ha).2]

lemma powerset_split {B V : Finset ℕ} (hs : B ⊆ V) (f : Finset ℕ → ℕ) :
    ∑ A ∈ V.powerset, f A =
      ∑ Y ∈ B.powerset, ∑ Z ∈ (V \ B).powerset, f (Y ∪ Z) := by
  symm
  rw [← sum_product']
  apply sum_bij (fun z _ ↦ z.1 ∪ z.2)
  · rintro ⟨Y,Z⟩ h
    obtain ⟨hy,hz⟩ := mem_product.mp h
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp hy).trans hs)
      ((mem_powerset.mp hz).trans sdiff_subset))
  · rintro ⟨Y,Z⟩ h ⟨Y',Z'⟩ h' he
    simp only [mem_product,mem_powerset,subset_iff,mem_sdiff] at h h'
    change Y ∪ Z = Y' ∪ Z' at he
    have parts (x : ℕ) : x ∈ Y ∨ x ∈ Z ↔ x ∈ Y' ∨ x ∈ Z' := by
      rw [← mem_union, ← mem_union, he]
    exact Prod.ext (by ext x; have := parts x; grind) (by ext x; have := parts x; grind)
  · intro A ha
    have hsA := mem_powerset.mp ha
    have hsub : A \ B ⊆ V \ B := by
      intro x hx
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hsA hm,hn⟩
    exact ⟨(A ∩ B,A \ B), mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr hsub⟩, by rw [union_comm,sdiff_union_inter]⟩
  · exact fun _ _ ↦ rfl

def terminal (n : ℕ) (T V : Finset ℕ) (f : ℕ → ℕ) :=
  ∑ A ∈ V.powerset, if n ∈ T + reach A then 0 else f A.card

/-- Summation against arbitrary size weights. The depth is the number
of full r-blocks remaining. The last mask has fewer than r positions. -/
def transfer (n r : ℕ) : ℕ → Finset ℕ → Finset ℕ → (ℕ → ℕ) → ℕ
  | 0, T, V, f => terminal n T V f
  | k+1, T, V, f =>
    if n ∈ T + reach V then
      let B := peel n T (V.card-r) V
      ∑ Y ∈ B.powerset.erase B,
        transfer n r k (T + reach Y) (V \ B) (fun i ↦ f (Y.card+i))
    else ∑ i ∈ range (V.card+1), V.card.choose i * f i

lemma terminal_split {n : ℕ} {T B V : Finset ℕ} (hs : B ⊆ V) (hb : n ∈ T + reach B)
    (f : ℕ → ℕ) : terminal n T V f =
      ∑ Y ∈ B.powerset.erase B, terminal n (T + reach Y) (V \ B) (fun i ↦ f (Y.card+i)) := by
  rw [terminal, powerset_split hs]
  let g := fun Y : Finset ℕ ↦ ∑ Z ∈ (V \ B).powerset,
      if n ∈ T + reach (Y ∪ Z) then 0 else f (Y ∪ Z).card
  have hzero : g B = 0 := by
    apply sum_eq_zero
    intro Z _
    exact if_pos (add_subset_add_left (reach_mono subset_union_left) hb)
  rw [← sum_erase_add B.powerset g (mem_powerset.mpr (Subset.refl B)), hzero,add_zero]
  apply sum_congr rfl
  intro Y hy
  have hY := mem_powerset.mp (mem_of_mem_erase hy)
  unfold g terminal
  apply sum_congr rfl
  intro Z hz
  have hZ := mem_powerset.mp hz
  have hd : Disjoint Y Z := disjoint_sdiff.mono hY hZ
  rw [reach_union hd,card_union_of_disjoint hd,add_assoc]

lemma transfer_spec {n r d : ℕ} (hsmall : n < (r+1)*d)
    (k : ℕ) (T V : Finset ℕ) (f : ℕ → ℕ) (hd : ∀ x ∈ V, d ≤ x)
    (hk : k*r ≤ V.card) : transfer n r k T V f = terminal n T V f := by
  induction k generalizing T V f with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    rw [transfer]
    split
    next hbad =>
      let B := peel n T (V.card-r) V
      obtain ⟨hs,hc,hb⟩ := peel_spec hd hsmall hbad (V.card-r) (by omega)
      rw [terminal_split hs hb]
      refine sum_congr rfl fun Y _ ↦ ih _ _ _ (fun x hx ↦ hd x (sdiff_subset hx)) ?_
      rw [card_sdiff_of_subset hs,hc]
      omega
    next hgood =>
      rw [sum_by_size,terminal]
      refine sum_congr rfl fun A ha ↦ (if_neg ?_).symm
      exact fun h ↦ hgood (add_subset_add_left (reach_mono (mem_powerset.mp ha)) h)

def width (n N : ℕ) := max 1 (n/(N/2+1))
def lower (N : ℕ) := Icc 1 (N/2)
def upper (N : ℕ) := Ioc (N/2) N

lemma width_good (n N : ℕ) : n < (width n N + 1)*(N/2+1) := by
  rw [mul_comm]
  exact (Nat.lt_mul_div_succ n (Nat.succ_pos (N/2))).trans_le
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_right _ _)))

lemma lower_sub (N : ℕ) : lower N ⊆ Icc 1 N :=
  Icc_subset_Icc le_rfl (Nat.div_le_self _ _)

lemma upper_eq (N : ℕ) : Icc 1 N \ lower N = upper N := by
  ext x
  simp only [lower, upper, mem_sdiff, mem_Icc, mem_Ioc]
  omega

def moments (n N : ℕ) (f : ℕ → ℕ) :=
  let r := width n N
  ∑ A ∈ (lower N).powerset, transfer n r ((upper N).card/r) (reach A) (upper N)
    (fun i ↦ f (A.card+i))

theorem moments_spec (n N : ℕ) (f : ℕ → ℕ) :
    moments n N f = ∑ A ∈ (Icc 1 N).powerset, if n ∈ reach A then 0 else f A.card := by
  rw [powerset_split (lower_sub N),upper_eq]
  unfold moments
  apply sum_congr rfl
  intro A ha
  have hd : ∀ x ∈ upper N, N/2+1 ≤ x := fun _ hx ↦ (mem_Ioc.mp hx).1
  rw [transfer_spec (width_good n N) _ _ _ _ hd (Nat.div_mul_le_self _ _),terminal]
  apply sum_congr rfl
  intro B hb
  have hs : B ⊆ Icc 1 N \ lower N := by rw [upper_eq]; exact mem_powerset.mp hb
  have hdis : Disjoint A B := disjoint_sdiff.mono (mem_powerset.mp ha) hs
  rw [reach_union hdis, card_union_of_disjoint hdis]

/-- Count a binomial shortcut as one terminal case. In the last incomplete
block count each mask separately. -/
def leaves (n r : ℕ) : ℕ → Finset ℕ → Finset ℕ → ℕ
  | 0, _, V => 2^V.card
  | k+1, T, V =>
    if n ∈ T + reach V then
      let B := peel n T (V.card-r) V
      ∑ Y ∈ B.powerset.erase B, leaves n r k (T + reach Y) (V \ B)
    else 1

lemma leaves_bound {n r d : ℕ} (hr : 0 < r) (hsmall : n < (r+1)*d)
    (k : ℕ) (T V : Finset ℕ) (hd : ∀ x ∈ V, d ≤ x) (hk : k*r ≤ V.card) :
    leaves n r k T V ≤ (2^r-1)^k * 2^(V.card-k*r) := by
  induction k generalizing T V with
  | zero => simp [leaves]
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    rw [leaves,Nat.succ_mul]
    split
    next hbad =>
      let B := peel n T (V.card-r) V
      obtain ⟨hs,hc,hb⟩ := peel_spec hd hsmall hbad (V.card-r) (by omega)
      have hdiff : (V \ B).card = V.card-r := by rw [card_sdiff_of_subset hs,hc]
      have hsize : (B.powerset.erase B).card = 2^r-1 := by
        rw [card_erase_of_mem (mem_powerset.mpr (Subset.refl B)),card_powerset,hc]
      calc
        _ ≤ ∑ _ ∈ B.powerset.erase B, (2^r-1)^k * 2^((V \ B).card-k*r) := by
          apply sum_le_sum
          intro Y _
          exact ih _ _ (fun x hx ↦ hd x (sdiff_subset hx)) (by rw [hdiff]; omega)
        _ = _ := by
          rw [sum_const,nsmul_eq_mul,hsize,hdiff,show V.card-r-k*r = V.card-(k*r+r) by omega,
            Nat.cast_id, ← mul_assoc, ← pow_succ']
    next =>
      have htwo : 1 < (2:ℕ)^r := Nat.one_lt_pow hr.ne' (by decide)
      have hp : 0 < (2:ℕ)^r-1 := by omega
      exact Nat.mul_pos (pow_pos hp _) (by positivity)

def leafCount (n N : ℕ) :=
  let r := width n N
  ∑ A ∈ (lower N).powerset, leaves n r ((upper N).card/r) (reach A) (upper N)

def blockPrice (n N : ℕ) :=
  let r := width n N
  let k := (N-N/2)/r
  2^(N/2) * ((2^r-1)^k * 2^(N-N/2-k*r))

lemma lower_card (N : ℕ) : (lower N).card = N/2 := by simp [lower, Nat.card_Icc]
lemma upper_card (N : ℕ) : (upper N).card = N-N/2 := Nat.card_Ioc _ _

theorem block_cost (n N : ℕ) : leafCount n N ≤ blockPrice n N := by
  let r := width n N
  let k := (upper N).card/r
  have hr : 0 < r := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  calc
    _ ≤ ∑ _ ∈ (lower N).powerset, (2^r-1)^k * 2^((upper N).card-k*r) := by
      unfold leafCount
      refine sum_le_sum fun A _ ↦ leaves_bound hr (width_good n N) _ _ _
        (fun _ hx ↦ (mem_Ioc.mp hx).1) (Nat.div_mul_le_self _ _)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_powerset,lower_card]
      simp only [k,r,upper_card,blockPrice,Nat.cast_id]

lemma gain {r R k j : ℕ} (hR : r ≤ R) (hj : j ≤ k) :
    (2^r-1)^k * (2^R)^j ≤ (2^r)^k * (2^R-1)^j := by
  have hr' : 0 < (2:ℕ)^r := by positivity
  have hR' : 0 < (2:ℕ)^R := by positivity
  have hle : (2:ℕ)^r ≤ 2^R := Nat.pow_le_pow_right (by decide) hR
  have hcross : (2^r-1)*2^R ≤ (2^r)*(2^R-1) := by
    rw [Nat.sub_mul, Nat.mul_sub, one_mul,mul_one]
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  calc
    _ = ((2^r-1)*2^R)^j * (2^r-1)^m := by rw [mul_pow,pow_add]; ring
    _ ≤ (2^r*(2^R-1))^j * (2^r)^m :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hcross j)
        (Nat.pow_le_pow_left (Nat.sub_le _ _) m)
    _ = _ := by rw [mul_pow,pow_add]; ring

/-- For fixed c > 0 one can take any fixed positive R ≥ 2/c. Relative
to 2^N masks the count saves a factor of (1-2^(-R)) per R suffix positions. -/
theorem block_saving {n N R : ℕ} (hR : 0 < R) (hcap : n ≤ R*(N/2+1)) :
    blockPrice n N * (2^R)^((N-N/2)/R) ≤ 2^N * (2^R-1)^((N-N/2)/R) := by
  let r := width n N
  let k := (N-N/2)/r
  let j := (N-N/2)/R
  have hr : 0 < r := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  have hrR : r ≤ R := max_le hR ((Nat.div_le_iff_le_mul (by omega : 0 < N/2+1)).mpr (by omega))
  have hj : j ≤ k :=
    (Nat.le_div_iff_mul_le hr).mpr ((Nat.mul_le_mul_left j hrR).trans (Nat.div_mul_le_self _ _))
  have hk : k*r ≤ N-N/2 := Nat.div_mul_le_self _ _
  have he : 2^(N/2) * ((2^r)^k * 2^(N-N/2-k*r)) = (2:ℕ)^N := by
    rw [← pow_mul,← pow_add,← pow_add, Nat.mul_comm r k,
      show N/2 + (k*r+(N-N/2-k*r)) = N by omega]
  calc
    _ = 2^(N/2) * (((2^r-1)^k*(2^R)^j)*2^(N-N/2-k*r)) := by
      change 2^(N/2) * ((2^r-1)^k * 2^(N-N/2-k*r)) * (2^R)^j = _
      ring
    _ ≤ 2^(N/2) * (((2^r)^k*(2^R-1)^j)*2^(N-N/2-k*r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (gain hrR hj))
    _ = 2^N * (2^R-1)^j := by rw [← he]; ring

lemma width_uniform {c : ℝ} {R n : ℕ} (hc : 0 < c) (hR : 2/c ≤ R) :
    n ≤ R*(⌊c*n⌋₊/2+1) := by
  have h : 2 ≤ (R:ℝ)*c := (div_le_iff₀ hc).mp hR
  have hfloor := Nat.lt_floor_add_one (c*n)
  have hi : ⌊c*n⌋₊+1 ≤ 2*(⌊c*n⌋₊/2+1) := by omega
  have hi' : (⌊c*n⌋₊:ℝ)+1 ≤ 2*((↑(⌊c*n⌋₊/2 : ℕ):ℝ)+1) := by exact_mod_cast hi
  have hle : (2:ℝ)*n ≤ R*(2*((↑(⌊c*n⌋₊/2 : ℕ):ℝ)+1)) := calc
    _ ≤ (R:ℝ)*c*n := mul_le_mul_of_nonneg_right h (by positivity)
    _ = R*(c*n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hfloor.le.trans hi') (by positivity)
  have fin : (n:ℝ) ≤ R*((↑(⌊c*n⌋₊/2 : ℕ):ℝ)+1) := by linarith
  exact_mod_cast fin

def shortCoeff (n N t : ℕ) := moments n N (fun j ↦ if t ≤ j then 1 else 0)

lemma shortCoeff_pos {n : ℕ} (hn : 0 < n) (N t : ℕ) :
    0 < shortCoeff n N t ↔ t ≤ M n N := by
  rw [shortCoeff, moments_spec, sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  constructor
  · rintro ⟨A,hA,h⟩
    by_cases hb : n ∈ reach A
    · simp [hb] at h
    have ha := feasible (mem_powerset.mp hA) hb
    have ht : t ≤ A.card := by
      by_contra hh
      simp [hb,hh] at h
    exact ht.trans ha
  · intro ht
    obtain ⟨A,hA,ha,he⟩ := attained hn N
    exact ⟨A,mem_powerset.mpr hA,by simp [ha,he,ht]⟩

/-- The cheaper budget is chosen before constructing the tables. -/
def coefficient (n N t : ℕ) :=
  if wordPrice n N ≤ blockPrice n N then longCoeff n N t else shortCoeff n N t

def casesUsed (n N : ℕ) :=
  if wordPrice n N ≤ blockPrice n N then (words n N).card else leafCount n N

theorem cases_bound (n N : ℕ) :
    casesUsed n N ≤ min ((n-N+2)*(n+1)^(n-N+1)) (blockPrice n N) := by
  have h := word_cost n N
  have h' := word_price_bound n N
  have h'' := block_cost n N
  unfold casesUsed
  split <;> omega

def result (n N : ℕ) :=
  if n = 0 then 0 else ∑ t ∈ Icc 1 N, if 0 < coefficient n N t then 1 else 0

theorem value (n N : ℕ) : M n N = result n N := by
  by_cases hn : n = 0
  · subst n
    have hem : (Icc 1 N).powerset.filter (Erdos361.AvoidsSubsetSum 0) = ∅ := by
      exact filter_eq_empty_iff.mpr fun A _ h ↦ avoids.mp h (zero_mem A)
    simp [M, Erdos361.maxSubsetSumAvoidingCard, result, hem]
  have hp := Nat.pos_of_ne_zero hn
  obtain ⟨A,hA,_,he⟩ := attained hp N
  have hle := card_le_card hA
  rw [he,Nat.card_Icc] at hle
  have hiff (t : ℕ) : 0 < coefficient n N t ↔ t ≤ M n N := by
    unfold coefficient
    split
    · exact longCoeff_pos hp _ _
    · exact shortCoeff_pos hp _ _
  have hf : (Icc 1 N).filter (fun t ↦ 0 < coefficient n N t) = Icc 1 (M n N) := by
    ext t
    simp only [mem_filter,mem_Icc,hiff]
    omega
  rw [result,if_neg hn,← card_filter,hf,Nat.card_Icc]
  omega

end Forbidden

noncomputable def OMA.answer (c : ℝ) (n : ℕ) : ℕ := Forbidden.result n ⌊c*n⌋₊

theorem OMA.solution : Erdos361.erdos_361.answer = OMA.answer →
    type_of% @Erdos361.erdos_361 := by
  intro h
  rw [h]
  intro c _
  funext n
  exact Forbidden.value n ⌊c*n⌋₊
