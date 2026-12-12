import FormalConjectures.ErdosProblems.«36»
import Mathlib

/-!
# The minimum overlap constant as an absolutely convergent rational series

Use the following integer walks, with no partition or balance constraints.
At stage j put h = 2^j and N = h². Take all paths of 2N heights in {0,...,h}
with successive steps −1, 0 or 1. Write u(i) for the height divided by h.
Price a path by adding

* the absolute difference between the sum of u and N,
* the largest lag sum of u(i)(1−u(i−k)), over indices in range for both
  arguments, including k = 0.

Let a(j) be the cheapest price divided by N. The answer is

    a(0) + ∑_{j ≥ 0} (a(j+1) − a(j)).

The error after j differences lies between 0 and 8/2^j, with the partial
sum on the high side. Each term requires only rational arithmetic on finite
walks. There are at most (h+1)·3^(2N−1) of them. This is an exact series
with a computable error bound, impractical for high precision. It gives
neither an elementary closed form nor a new numerical record.

The main point is a discrete sliding-window estimate. Compress a balanced
word of length 2NL using windows of h blocks of length L. Slice the first
coordinate of each pair according to its block within the window. For each
fixed slice the first-coordinate blocks are disjoint, and all differences
lie in an interval of (h+1)L integers. This costs a factor of 1+1/h.
Taking the complement of the second colour's window average charges all
boundary losses to a single mass deficit. Neighbouring averages differ by
at most 1/h. Quantizing them gives the three allowed steps.

Conversely, replicate an arbitrary path at all finer resolutions. For each
residue modulo the replication factor its mean correlation is exactly a
coarse lag sum. Fourth-moment rounding and rebalancing prove the lower
inequality. See also the separate quantitative finite-word bound in rate.

The proof adapts two credited earlier formalizations of convergence and
probabilistic rounding. The window, path and series arguments are separate.
-/

open Filter
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5e07323acb014d3f3247126fad38cf597ece004/proofs/Erdos36.erdos_36.variants.exists.lean (via LTS Wiki)
-- Block replication argument for convergence.

open Filter Finset
open scoped Topology BigOperators

namespace OL

def blocks (b : ℤ) (A : Finset ℤ) : Finset ℤ :=
  (A.product (Ico 0 b)).image fun p => 1 + b * p.1 + p.2

lemma bDv {b x r : ℤ} (hb : 0 < b) (hr : 0 ≤ r ∧ r < b) :
    (1 + b * x + r - 1) / b = x := by
  rw [show 1 + b * x + r - 1 = r + b * x by omega,
    Int.add_mul_ediv_left _ _ hb.ne', Int.ediv_eq_zero_of_lt hr.1 hr.2, zero_add]

lemma bMd {b x r : ℤ} (hr : 0 ≤ r ∧ r < b) :
    (1 + b * x + r - 1) % b = r := by
  rw [show 1 + b * x + r - 1 = r + b * x by omega,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr.1 hr.2]

lemma mBl {b z : ℤ} (hb : 0 < b) {A : Finset ℤ} :
    z ∈ blocks b A ↔ (z - 1) / b ∈ A := by
  constructor
  · intro hz
    obtain ⟨⟨x, r⟩, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨hx, hr⟩ := mem_product.mp hp
    rw [bDv hb (mem_Ico.mp hr)]
    exact hx
  · intro hz
    refine mem_image.mpr ⟨((z - 1) / b, (z - 1) % b), ?_, ?_⟩
    · exact mem_product.mpr ⟨hz,
        mem_Ico.mpr ⟨Int.emod_nonneg _ hb.ne', Int.emod_lt_of_pos _ hb⟩⟩
    · change 1 + b * ((z - 1) / b) + (z - 1) % b = z
      have h := Int.emod_add_mul_ediv (z - 1) b
      omega

lemma cBl {b : ℤ} (hb : 0 < b) (A : Finset ℤ) :
    (blocks b A).card = A.card * b.toNat := by
  unfold blocks
  have hInj : Set.InjOn (fun p : ℤ × ℤ => 1 + b * p.1 + p.2)
      (↑(A.product (Ico 0 b)) : Set (ℤ × ℤ)) := by
    intro p hp q hq h
    have hp' := mem_Ico.mp (mem_product.mp (mem_coe.mp hp)).2
    have hq' := mem_Ico.mp (mem_product.mp (mem_coe.mp hq)).2
    exact Prod.ext
      ((bDv hb hp').symm.trans ((congrArg (fun z : ℤ => (z - 1) / b) h).trans
        (bDv hb hq')))
      ((bMd hp').symm.trans ((congrArg (fun z : ℤ => (z - 1) % b) h).trans
        (bMd hq')))
  rw [card_image_of_injOn hInj, product_eq_sprod, card_product, Int.card_Ico, sub_zero]

lemma bPrt {b : ℤ} (hb : 0 < b) {ones zeros : Finset ℤ}
    {L : ℤ} (hdisj : Disjoint ones zeros) (hpartition : ones ∪ zeros = Ico 0 L) :
    Disjoint (blocks b ones) (blocks b zeros) ∧
    blocks b ones ∪ blocks b zeros = Icc 1 (L * b) := by
  constructor
  · rw [disjoint_left]
    intro z hz₁ hz₂
    exact disjoint_left.mp hdisj
      ((mBl hb).mp hz₁) ((mBl hb).mp hz₂)
  · ext z
    rw [mem_union, mBl hb, mBl hb, ← mem_union,
      hpartition, mem_Ico, mem_Icc,
      Int.le_ediv_iff_mul_le hb, Int.ediv_lt_iff_lt_mul hb, zero_mul]
    omega

lemma bOvl {b : ℤ} (hb : 0 < b) {ones zeros : Finset ℤ} {c : ℕ}
    (word_overlap : ∀ k : ℤ, Erdos36.Overlap ones zeros k ≤ c) (k : ℤ) :
    Erdos36.Overlap (blocks b ones) (blocks b zeros) k ≤ c * b.toNat := by
  let pairs := ((blocks b ones).product (blocks b zeros)).filter fun p => p.1 - p.2 = k
  let residue := fun p : ℤ × ℤ => (p.1 - 1) % b
  let quotients := fun p : ℤ × ℤ => ((p.1 - 1) / b, (p.2 - 1) / b)
  change pairs.card ≤ c * b.toNat
  rw [card_eq_sum_card_fiberwise (f := residue)
    (t := Ico 0 b) (fun _ _ =>
      mem_Ico.mpr ⟨Int.emod_nonneg _ hb.ne', Int.emod_lt_of_pos _ hb⟩)]
  calc
    _ ≤ ∑ _r ∈ Ico 0 b, c := by
      apply sum_le_sum
      intro r _
      -- The residue and shift determine a single difference between the block indices.
      let d := -((r - k) / b)
      have hCard : (pairs.filter fun p => residue p = r).card ≤ Erdos36.Overlap ones zeros d := by
        apply card_le_card_of_injOn quotients
        · intro p hp
          have ⟨hp', hr⟩ := mem_filter.mp (mem_coe.mp hp)
          have ⟨hmem, hk⟩ := mem_filter.mp hp'
          have ⟨ha, hc⟩ := mem_product.mp hmem
          apply mem_filter.mpr
          refine ⟨mem_product.mpr ⟨(mBl hb).mp ha, (mBl hb).mp hc⟩, ?_⟩
          have h := Int.emod_add_mul_ediv (p.1 - 1) b
          change (p.1 - 1) % b = r at hr
          have hRight : p.2 - 1 = (r - k) + b * ((p.1 - 1) / b) := by omega
          change (p.1 - 1) / b - (p.2 - 1) / b = d
          rw [hRight, Int.add_mul_ediv_left _ _ hb.ne']
          dsimp [d]
          omega
        · intro p hp q hq hpq
          have ⟨hp', hrp⟩ := mem_filter.mp (mem_coe.mp hp)
          have ⟨hq', hrq⟩ := mem_filter.mp (mem_coe.mp hq)
          have hpDiff := (mem_filter.mp hp').2
          have hqDiff := (mem_filter.mp hq').2
          have hDiv : (p.1 - 1) / b = (q.1 - 1) / b := congrArg Prod.fst hpq
          have hpEd := Int.emod_add_mul_ediv (p.1 - 1) b
          have hqEd := Int.emod_add_mul_ediv (q.1 - 1) b
          change (p.1 - 1) % b = r at hrp
          change (q.1 - 1) % b = r at hrq
          rw [hDiv] at hpEd
          exact Prod.ext (by omega) (by omega)
      exact hCard.trans (word_overlap d)
    _ = c * b.toNat := by simp [Int.card_Ico, Nat.mul_comm]

lemma eOvl (A B C D : Finset ℤ) (k : ℤ) :
    Erdos36.Overlap (A ∪ C) (B ∪ D) k ≤ Erdos36.Overlap A B k + C.card + D.card := by
  let cut := fun X Y : Finset ℤ => (X.product Y).filter fun p => p.1 - p.2 = k
  have hsub : cut (A ∪ C) (B ∪ D) ⊆
      (cut A B ∪ cut C (B ∪ D)) ∪ cut (A ∪ C) D := by
    intro p hp
    obtain ⟨hmem, hk⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hmem
    rcases mem_union.mp ha with ha' | hc
    · rcases mem_union.mp hb with hb' | hd
      · exact mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_product.mpr ⟨ha', hb'⟩, hk⟩))
      · exact mem_union_right _
          (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hd⟩, hk⟩)
    · exact mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨mem_product.mpr ⟨hc, hb⟩, hk⟩))
  have hC : (cut C (B ∪ D)).card ≤ C.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro p hp q hq h
      have hpDiff := (mem_filter.mp hp).2
      have hqDiff := (mem_filter.mp hq).2
      exact Prod.ext h (by omega)
  have hD : (cut (A ∪ C) D).card ≤ D.card := by
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).2
    · intro p hp q hq h
      have hpDiff := (mem_filter.mp hp).2
      have hqDiff := (mem_filter.mp hq).2
      exact Prod.ext (by omega) h
  change (cut (A ∪ C) (B ∪ D)).card ≤ (cut A B).card + C.card + D.card
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left hC _)) hD))

lemma fBd {m n c : ℕ} (hm : 0 < m) (hn : m ≤ n)
    {ones zeros : Finset ℤ} (hdisj : Disjoint ones zeros)
    (hpartition : ones ∪ zeros = Ico 0 (2 * m : ℤ)) (hsame : ones.card = zeros.card)
    (word_overlap : ∀ k : ℤ, Erdos36.Overlap ones zeros k ≤ c) :
    Erdos36.M n ≤ c * (n / m) + 2 * (n % m) := by
  let b := n / m
  let s := n % m
  let B : ℤ := b
  let S : ℤ := s
  have hb : 0 < B := by
    change 0 < (b : ℤ)
    exact_mod_cast (Nat.div_pos hn hm : 0 < b)
  have hn' : n = m * b + s := (Nat.div_add_mod n m).symm
  have hnZ : (n : ℤ) = (m : ℤ) * B + S := by
    change (n : ℤ) = (m : ℤ) * (b : ℤ) + (s : ℤ)
    exact_mod_cast hn'
  have hS : 0 ≤ S := by
    change (0 : ℤ) ≤ (s : ℤ)
    exact_mod_cast (Nat.zero_le s)
  let L := (2 * (m : ℤ)) * B
  have hL : 2 * (n : ℤ) = L + 2 * S := by rw [hnZ]; dsimp [L]; ring
  let A := blocks B ones
  let C := blocks B zeros
  -- Append the same number of positions to each side of the partition.
  let P := Ioc (L) (L + S)
  let Q := Ioc (L + S) (L + 2 * S)
  have hcardP : P.card = s := by
    simp [P, Int.card_Ioc, show L + S - L = S by omega, S]
  have hcardQ : Q.card = s := by
    simp [Q, Int.card_Ioc, show L + 2 * S - (L + S) = S by omega, S]
  have hAc : A.card = ones.card * b := by
    simp [A, cBl hb, B]
  have hCc : C.card = ones.card * b := by
    simp [C, cBl hb, B, hsame]
  have hU : A ∪ C = Icc 1 (L) := (bPrt hb hdisj hpartition).2
  have hA {z : ℤ} (hz : z ∈ A) : 1 ≤ z ∧ z ≤ L :=
    mem_Icc.mp (hU ▸ mem_union_left _ hz)
  have hC {z : ℤ} (hz : z ∈ C) : 1 ≤ z ∧ z ≤ L :=
    mem_Icc.mp (hU ▸ mem_union_right _ hz)
  have hAP : Disjoint A P := disjoint_left.mpr fun _ hz hp => by
    have := hA hz
    have := mem_Ioc.mp hp
    omega
  have hCQ : Disjoint C Q := disjoint_left.mpr fun _ hz hq => by
    have := hC hz
    have := mem_Ioc.mp hq
    omega
  have hPart : Disjoint (A ∪ P) (C ∪ Q) := by
    rw [disjoint_left]
    intro z hz₁ hz₂
    rcases mem_union.mp hz₁ with ha | hp <;>
      rcases mem_union.mp hz₂ with hc | hq
    · exact disjoint_left.mp (bPrt hb hdisj hpartition).1 ha hc
    · have := hA ha
      have := mem_Ioc.mp hq
      omega
    · have := hC hc
      have := mem_Ioc.mp hp
      omega
    · have := mem_Ioc.mp hp
      have := mem_Ioc.mp hq
      omega
  have hFull : (A ∪ P) ∪ (C ∪ Q) = Icc (1 : ℤ) (2 * n) := by
    ext z
    rw [show (A ∪ P) ∪ (C ∪ Q) = (A ∪ C) ∪ (P ∪ Q) by
      ac_rfl, hU, mem_union, mem_union, mem_Icc,
      mem_Ioc, mem_Ioc, mem_Icc]
    omega
  have hEqual : (A ∪ P).card = (C ∪ Q).card := by
    rw [card_union_of_disjoint hAP, card_union_of_disjoint hCQ,
      hAc, hCc, hcardP, hcardQ]
  have hMin : Erdos36.M n ≤ Erdos36.MaxOverlap (A ∪ P) (C ∪ Q) :=
    Nat.sInf_le ⟨A ∪ P, C ∪ Q, hPart, hFull, hEqual, rfl⟩
  have hMax : Erdos36.MaxOverlap (A ∪ P) (C ∪ Q) ≤ c * b + s + s := by
    apply ciSup_le
    intro k
    calc
      _ ≤ Erdos36.Overlap A C k + P.card + Q.card := eOvl A C P Q k
      _ ≤ _ := by
        rw [hcardP, hcardQ]
        exact Nat.add_le_add_right (Nat.add_le_add_right (by
          simpa [A, C, B] using bOvl hb word_overlap k) s) s
  exact (hMin.trans hMax).trans_eq (by change c * b + s + s = c * b + 2 * s; omega)

lemma eql {m c : ℕ} (hm : 0 < m)
    {ones zeros : Finset ℤ} (hdisj : Disjoint ones zeros)
    (hpartition : ones ∪ zeros = Ico 0 (2 * m : ℤ)) (hsame : ones.card = zeros.card)
    (word_overlap : ∀ k : ℤ, Erdos36.Overlap ones zeros k ≤ c)
    {y : ℝ} (hy : (c : ℝ) / m < y) :
    ∀ᶠ n in atTop, Erdos36.MinOverlapQuotient n < y := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (m : ℝ) / (y - (c : ℝ) / m))
  filter_upwards [eventually_ge_atTop (max m N)] with n hn
  have hnm : m ≤ n := (le_max_left ..).trans hn
  have hnN : N ≤ n := (le_max_right ..).trans hn
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hm.trans_le hnm
  have hBound : (Erdos36.M n : ℝ) ≤ c * (↑(n / m) : ℝ) + 2 * (↑(n % m) : ℝ) := by
    exact_mod_cast fBd hm hnm hdisj hpartition hsame word_overlap
  have hRem : (↑(n % m) : ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt n hm).le
  have hMul : (↑(n / m) : ℝ) * m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
  have hProd : (c : ℝ) * (↑(n / m) : ℝ) ≤ (c : ℝ) / m * n := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hmR).mpr
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hMul (Nat.cast_nonneg c : 0 ≤ (c : ℝ))
  have hErr : 2 * (m : ℝ) < (n : ℝ) * (y - (c : ℝ) / m) :=
    (div_lt_iff₀ (sub_pos.mpr hy)).mp (hN.trans_le (by exact_mod_cast hnN))
  unfold Erdos36.MinOverlapQuotient
  apply (div_lt_iff₀ hnR).mpr
  linarith [show (n : ℝ) * (y - (c : ℝ) / m) =
    (n : ℝ) * y - (c : ℝ) / m * n by ring]

def sDn : ℤ ↪ ℤ where
  toFun x := x - 1
  inj' := by
    intro x y he
    change x - 1 = y - 1 at he
    omega

lemma oSd (A B : Finset ℤ) (k : ℤ) :
    Erdos36.Overlap (A.map sDn) (B.map sDn) k = Erdos36.Overlap A B k := by
  unfold Erdos36.Overlap
  refine card_bij'
    (fun p _ => (p.1 + 1, p.2 + 1)) (fun p _ => (p.1 - 1, p.2 - 1)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hpa, hpb⟩ := mem_product.mp hp
    obtain ⟨a, ha, hea⟩ := Finset.mem_map.mp hpa
    obtain ⟨b, hb, heb⟩ := Finset.mem_map.mp hpb
    change a - 1 = p.1 at hea
    change b - 1 = p.2 at heb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨by
      rwa [show p.1 + 1 = a by omega], by rwa [show p.2 + 1 = b by omega]⟩, by dsimp; omega⟩
  · intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨
      Finset.mem_map.mpr ⟨p.1, ha, rfl⟩, Finset.mem_map.mpr ⟨p.2, hb, rfl⟩⟩, by dsimp; omega⟩
  · intro p _
    exact Prod.ext (by simp) (by simp)
  · intro p _
    exact Prod.ext (by simp) (by simp)

lemma bOv (A B : Finset ℤ) : BddAbove (Set.range (Erdos36.Overlap A B)) := by
  use (A.product B).card
  rintro x ⟨k, rfl⟩
  exact card_filter_le _ _

lemma emp (m : ℕ) :
    ∃ A B : Finset ℤ, Disjoint A B ∧ A ∪ B = Icc 1 (2 * m : ℤ) ∧
      A.card = B.card ∧ Erdos36.MaxOverlap A B = Erdos36.M m := by
  let T : Set ℕ := {Erdos36.MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B) (_union : A ∪ B = Icc 1 (2 * m : ℤ))
    (_same_card : A.card = B.card)}
  have hT : T.Nonempty := by
    refine ⟨_, Icc 1 (m : ℤ), Ioc (m : ℤ) (2 * m : ℤ), ?_, ?_, ?_, rfl⟩
    · rw [disjoint_left]
      intro z hz hz'
      obtain ⟨_, hz⟩ := mem_Icc.mp hz
      obtain ⟨hz', _⟩ := mem_Ioc.mp hz'
      omega
    · ext z
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    · rw [Int.card_Icc, Int.card_Ioc]
      congr 1
      omega
  obtain ⟨A, B, hd, hu, hc, he⟩ := (show Erdos36.M m ∈ T from csInf_mem hT)
  exact ⟨A, B, hd, hu, hc, he⟩

lemma elvl {m : ℕ} (hm : 0 < m) {y : ℝ}
    (hy : Erdos36.MinOverlapQuotient m < y) : ∀ᶠ n in atTop, Erdos36.MinOverlapQuotient n < y := by
  obtain ⟨A, B, hdisj, hparts, hsame, hmin⟩ := emp m
  have hpartShift : A.map sDn ∪ B.map sDn = Ico 0 (2 * m : ℤ) := by
    rw [← map_union, hparts]
    ext x
    simp only [Finset.mem_map, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨z, hz, hzx⟩
      change z - 1 = x at hzx
      omega
    · intro hx
      exact ⟨x + 1, by omega, by change x + 1 - 1 = x; omega⟩
  apply eql hm ((disjoint_map sDn).mpr hdisj) hpartShift
    (by simpa only [card_map] using hsame) (c := Erdos36.M m) _ hy
  intro k
  rw [oSd, ← hmin]
  exact le_ciSup (bOv A B) k

noncomputable def limit : ℝ := sInf {y | ∃ n : ℕ, 0 < n ∧ Erdos36.MinOverlapQuotient n = y}

lemma lBd :
    BddBelow {y | ∃ n : ℕ, 0 < n ∧ Erdos36.MinOverlapQuotient n = y} := by
  refine ⟨0, ?_⟩
  rintro y ⟨n, _, rfl⟩
  unfold Erdos36.MinOverlapQuotient
  positivity

lemma tLm : atTop.Tendsto Erdos36.MinOverlapQuotient (𝓝 limit) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact ha.trans_le (csInf_le lBd ⟨n, hn, rfl⟩)
  · intro b hb
    have hne : {y | ∃ n : ℕ, 0 < n ∧ Erdos36.MinOverlapQuotient n = y}.Nonempty :=
      ⟨_, 1, by decide, rfl⟩
    obtain ⟨y, ⟨m, hm, hmy⟩, hyb⟩ := (csInf_lt_iff lBd hne).mp hb
    exact elvl hm (hmy ▸ hyb)


end OL

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5e07323acb014d3f3247126fad38cf597ece004/proofs/Erdos36.erdos_36.variants.upper.lean (via LTS Wiki)
-- Generalized fourth-moment argument for arbitrary, possibly unbalanced,
-- Bernoulli parameters and variable tolerance.
namespace Window36
noncomputable def meanOverlap (N : ℕ) (p : Fin (2*N) → ℝ)  (k : ℤ) : ℝ :=
  ∑ x : Fin (2 * N),
    if h : 0 ≤ (x.1 : ℤ) - k ∧ (x.1 : ℤ) - k < (2 * N : ℤ) then
      p x * (1 - p ⟨((x.1 : ℤ) - k).toNat, by omega⟩)
    else 0

private abbrev Conf (M : ℕ) := Fin M → Bool

private def wt {M : ℕ} (p : Fin M → ℝ) (S : Conf M) : ℝ :=
  ∏ x : Fin M, if S x then p x else 1 - p x

private def exp {M : ℕ} (p : Fin M → ℝ) (f : Conf M → ℝ) : ℝ :=
  ∑ S : Conf M, wt p S * f S

private lemma wt_nonneg {M : ℕ} (p : Fin M → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (S : Conf M) :
    0 ≤ wt p S := by
  unfold wt
  refine Finset.prod_nonneg fun x _ => ?_
  have := hp x
  cases S x <;> simp <;> linarith

private lemma sum_wt_gen {α : Type*} [Fintype α] [DecidableEq α] (q : α → ℝ) :
    ∑ S : α → Bool, ∏ x : α, (if S x then q x else 1 - q x) = 1 := by
  rw [← Fintype.prod_sum (fun x (b : Bool) => if b then q x else 1 - q x)]
  simp

private lemma sum_wt {M : ℕ} (p : Fin M → ℝ) : ∑ S : Conf M, wt p S = 1 :=
  sum_wt_gen p

private lemma exp_const {M : ℕ} (p : Fin M → ℝ) (c : ℝ) : exp p (fun _ => c) = c := by
  unfold exp
  rw [← Finset.sum_mul, sum_wt, one_mul]

private lemma exp_add {M : ℕ} (p : Fin M → ℝ) (f g : Conf M → ℝ) :
    exp p (fun S => f S + g S) = exp p f + exp p g := by
  unfold exp
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

private lemma exp_sub {M : ℕ} (p : Fin M → ℝ) (f g : Conf M → ℝ) :
    exp p (fun S => f S - g S) = exp p f - exp p g := by
  unfold exp
  simp_rw [mul_sub]
  exact Finset.sum_sub_distrib (f := fun S => wt p S * f S) (g := fun S => wt p S * g S)

private lemma exp_smul {M : ℕ} (p : Fin M → ℝ) (c : ℝ) (f : Conf M → ℝ) :
    exp p (fun S => c * f S) = c * exp p f := by
  unfold exp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

private lemma exp_sum {M : ℕ} {ι : Type*} (p : Fin M → ℝ) (s : Finset ι) (f : ι → Conf M → ℝ) :
    exp p (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, exp p (f i) := by
  unfold exp
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private lemma exp_mono {M : ℕ} (p : Fin M → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (f g : Conf M → ℝ) (hfg : ∀ S, f S ≤ g S) : exp p f ≤ exp p g := by
  unfold exp
  refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hfg S) (wt_nonneg p hp S)

private lemma exp_le_const {M : ℕ} (p : Fin M → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (f : Conf M → ℝ) (c : ℝ) (hf : ∀ S, f S ≤ c) : exp p f ≤ c := by
  calc exp p f ≤ exp p (fun _ => c) := exp_mono p hp f (fun _ => c) hf
    _ = c := exp_const p c

private lemma exists_lt_of_exp_lt {M : ℕ} (p : Fin M → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (f : Conf M → ℝ) (c : ℝ) (h : exp p f < c) : ∃ S : Conf M, f S < c := by
  by_contra hall
  push Not at hall
  have hge : c ≤ exp p f := by
    calc c = exp p (fun _ => c) := (exp_const p c).symm
      _ ≤ exp p f := exp_mono p hp (fun _ => c) f hall
  linarith

private lemma exp_mul_of_disjoint {M : ℕ} (p : Fin M → ℝ)
    (T₁ T₂ : Finset (Fin M)) (hdisj : Disjoint T₁ T₂)
    (f g : Conf M → ℝ)
    (hf : ∀ S₁ S₂, (∀ x ∈ T₁, S₁ x = S₂ x) → f S₁ = f S₂)
    (hg : ∀ S₁ S₂, (∀ x ∈ T₂, S₁ x = S₂ x) → g S₁ = g S₂) :
    exp p (fun S => f S * g S) = exp p f * exp p g := by
  let e : Conf M ≃ ({x : Fin M // x ∈ T₁} → Bool) × ({x : Fin M // x ∉ T₁} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun x : Fin M => x ∈ T₁) (fun _ => Bool)
  let w₁ : ({x : Fin M // x ∈ T₁} → Bool) → ℝ :=
    fun u => ∏ x : {x : Fin M // x ∈ T₁}, if u x then p x.1 else 1 - p x.1
  let w₂ : ({x : Fin M // x ∉ T₁} → Bool) → ℝ :=
    fun v => ∏ x : {x : Fin M // x ∉ T₁}, if v x then p x.1 else 1 - p x.1
  have hw_split : ∀ u v, wt p (e.symm (u, v)) = w₁ u * w₂ v := by
    intro u v
    unfold wt
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun x : Fin M => x ∈ T₁)]
    dsimp only [w₁, w₂]
    congr 1
    · convert Fintype.prod_congr
        (fun x : {x : Fin M // x ∈ T₁} => if (e.symm (u, v)) x.1 then p x.1 else 1 - p x.1)
        (fun x : {x : Fin M // x ∈ T₁} => if u x then p x.1 else 1 - p x.1)
        (fun x => by
          have h1 : (e.symm (u, v)) x.1 = u x :=
            congrFun (congrArg Prod.fst (e.apply_symm_apply (u, v))) x
          rw [h1])
    · convert Fintype.prod_congr
        (fun x : {x : Fin M // x ∉ T₁} => if (e.symm (u, v)) x.1 then p x.1 else 1 - p x.1)
        (fun x : {x : Fin M // x ∉ T₁} => if v x then p x.1 else 1 - p x.1)
        (fun x => by
          have h2 : (e.symm (u, v)) x.1 = v x :=
            congrFun (congrArg Prod.snd (e.apply_symm_apply (u, v))) x
          rw [h2])
  have hw₁_sum : ∑ u, w₁ u = 1 := sum_wt_gen (fun x : {x : Fin M // x ∈ T₁} => p x.1)
  have hw₂_sum : ∑ v, w₂ v = 1 := sum_wt_gen (fun x : {x : Fin M // x ∉ T₁} => p x.1)
  let f' : ({x : Fin M // x ∈ T₁} → Bool) → ℝ := fun u => f (e.symm (u, fun _ => false))
  let g' : ({x : Fin M // x ∉ T₁} → Bool) → ℝ := fun v => g (e.symm (fun _ => false, v))
  have hf_eq : ∀ u v, f (e.symm (u, v)) = f' u := by
    intro u v
    apply hf
    intro x hx
    have h1 : (e.symm (u, v)) x = u ⟨x, hx⟩ :=
      congrFun (congrArg Prod.fst (e.apply_symm_apply (u, v))) ⟨x, hx⟩
    have h2 : (e.symm (u, fun _ => false)) x = u ⟨x, hx⟩ :=
      congrFun (congrArg Prod.fst (e.apply_symm_apply (u, fun _ => false))) ⟨x, hx⟩
    rw [h1, h2]
  have hg_eq : ∀ u v, g (e.symm (u, v)) = g' v := by
    intro u v
    apply hg
    intro x hx
    have hx1 : x ∉ T₁ := Finset.disjoint_right.mp hdisj hx
    have h1 : (e.symm (u, v)) x = v ⟨x, hx1⟩ :=
      congrFun (congrArg Prod.snd (e.apply_symm_apply (u, v))) ⟨x, hx1⟩
    have h2 : (e.symm (fun _ => false, v)) x = v ⟨x, hx1⟩ :=
      congrFun (congrArg Prod.snd (e.apply_symm_apply (fun _ => false, v))) ⟨x, hx1⟩
    rw [h1, h2]
  have hfg_sum : exp p (fun S => f S * g S) = (∑ u, w₁ u * f' u) * (∑ v, w₂ v * g' v) := by
    unfold exp
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [hw_split, hf_eq, hg_eq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  have hf_sum : exp p f = ∑ u, w₁ u * f' u := by
    unfold exp
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [hw_split, hf_eq]
    have : (∑ u, ∑ v, w₁ u * w₂ v * f' u) = (∑ u, w₁ u * f' u) * (∑ v, w₂ v) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [this, hw₂_sum, mul_one]
  have hg_sum : exp p g = ∑ v, w₂ v * g' v := by
    unfold exp
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [hw_split, hg_eq]
    have : (∑ u, ∑ v, w₁ u * w₂ v * g' v) = (∑ u, w₁ u) * (∑ v, w₂ v * g' v) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [this, hw₁_sum, one_mul]
  rw [hfg_sum, hf_sum, hg_sum]

private lemma exp_single_bool {M : ℕ} (p : Fin M → ℝ) (x : Fin M) (h : Bool → ℝ) :
    exp p (fun S => h (S x)) = p x * h true + (1 - p x) * h false := by
  unfold exp wt
  have h1 : ∀ S : Conf M,
      (∏ y : Fin M, if S y then p y else 1 - p y) * h (S x) =
      ∏ y : Fin M, (if S y then p y else 1 - p y) * (if y = x then h (S y) else 1) := by
    intro S
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq' Finset.univ x (fun y => h (S y))]
    simp
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun y (b : Bool) => (if b then p y else 1 - p y) * (if y = x then h b else 1))]
  rw [Finset.prod_eq_single x]
  · simp
  · intro y _ hyx
    simp [hyx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma exp_ind_true {M : ℕ} (p : Fin M → ℝ) (x : Fin M) :
    exp p (fun S => if S x then (1 : ℝ) else 0) = p x := by
  have := exp_single_bool p x (fun b => if b then (1 : ℝ) else 0)
  simpa using this

private lemma exp_ind_false {M : ℕ} (p : Fin M → ℝ) (x : Fin M) :
    exp p (fun S => if S x then (0 : ℝ) else 1) = 1 - p x := by
  have := exp_single_bool p x (fun b => if b then (0 : ℝ) else 1)
  simpa using this

-- ============================================================================
-- Section 4: 2nd-moment and 4th-moment bounds
-- ============================================================================

private lemma exp_sq_sum_centered_le {M : ℕ} (p : Fin M → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    exp p (fun S => (∑ x : Fin M, ((if S x then (1 : ℝ) else 0) - p x)) ^ 2) ≤ (M : ℝ) := by
  let X : Fin M → Conf M → ℝ := fun x S => (if S x then (1 : ℝ) else 0) - p x
  have hmean : ∀ x, exp p (X x) = 0 := by
    intro x
    dsimp only [X]
    rw [exp_sub, exp_ind_true, exp_const, sub_self]
  have hsq : ∀ S, (∑ x : Fin M, X x S) ^ 2 = ∑ x : Fin M, ∑ y : Fin M, X x S * X y S := by
    intro S
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  simp_rw [show (fun S => (∑ x : Fin M, ((if S x then (1 : ℝ) else 0) - p x)) ^ 2) =
      (fun S => ∑ x : Fin M, ∑ y : Fin M, X x S * X y S) from funext hsq]
  rw [exp_sum]
  calc ∑ x : Fin M, exp p (fun S => ∑ y : Fin M, X x S * X y S)
      = ∑ x : Fin M, ∑ y : Fin M, exp p (fun S => X x S * X y S) := by
        refine Finset.sum_congr rfl fun x _ => exp_sum p _ _
    _ ≤ ∑ x : Fin M, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · refine exp_le_const p hp _ 1 fun S => ?_
          have hpx := hp x
          dsimp only [X]
          cases S x <;> simp <;> nlinarith
        · intro y _ hyx
          have hmul := exp_mul_of_disjoint p {x} {y}
            (Finset.disjoint_singleton.mpr (Ne.symm hyx)) (X x) (X y)
            (fun S₁ S₂ h => by dsimp only [X]; rw [h x (by simp)])
            (fun S₁ S₂ h => by dsimp only [X]; rw [h y (by simp)])
          rw [hmul, hmean x, zero_mul]
        · intro hx; exact absurd (Finset.mem_univ x) hx
    _ = (M : ℝ) := by simp

private lemma exp_pow_four_sum_le {M : ℕ} {ι : Type*} [DecidableEq ι]
    (p : Fin M → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (J : Finset ι) (Y : ι → Conf M → ℝ) (supp : ι → Finset (Fin M))
    (hsupp : ∀ i ∈ J, ∀ S₁ S₂, (∀ x ∈ supp i, S₁ x = S₂ x) → Y i S₁ = Y i S₂)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (supp i) (supp j))
    (hmean : ∀ i ∈ J, exp p (Y i) = 0)
    (hbdd : ∀ i ∈ J, ∀ S, |Y i S| ≤ 1) :
    exp p (fun S => (∑ i ∈ J, Y i S) ^ 4) ≤ 3 * (J.card : ℝ) ^ 2 := by
  have hexp4 : ∀ S, (∑ i ∈ J, Y i S) ^ 4 =
      ∑ i₁ ∈ J, ∑ i₂ ∈ J, ∑ i₃ ∈ J, ∑ i₄ ∈ J, Y i₁ S * Y i₂ S * Y i₃ S * Y i₄ S := by
    intro S
    rw [show (∑ i ∈ J, Y i S) ^ 4 =
      (∑ i ∈ J, Y i S) * ((∑ i ∈ J, Y i S) * ((∑ i ∈ J, Y i S) * (∑ i ∈ J, Y i S))) by ring]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₃ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₄ _ => ?_
    ring
  simp_rw [show (fun S => (∑ i ∈ J, Y i S) ^ 4) =
      (fun S => ∑ i₁ ∈ J, ∑ i₂ ∈ J, ∑ i₃ ∈ J, ∑ i₄ ∈ J, Y i₁ S * Y i₂ S * Y i₃ S * Y i₄ S)
      from funext hexp4]
  rw [exp_sum]
  have hswap :
      (∑ i₁ ∈ J, exp p (fun S => ∑ i₂ ∈ J, ∑ i₃ ∈ J, ∑ i₄ ∈ J, Y i₁ S * Y i₂ S * Y i₃ S * Y i₄ S)) =
      ∑ i₁ ∈ J, ∑ i₂ ∈ J, ∑ i₃ ∈ J, ∑ i₄ ∈ J, exp p (fun S => Y i₁ S * Y i₂ S * Y i₃ S * Y i₄ S) := by
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [exp_sum]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [exp_sum]
    refine Finset.sum_congr rfl fun i₃ _ => ?_
    rw [exp_sum]
  rw [hswap]
  have hsingle_zero : ∀ a b c d, a ∈ J → b ∈ J → c ∈ J → d ∈ J →
      a ≠ b → a ≠ c → a ≠ d →
      exp p (fun S => Y a S * (Y b S * Y c S * Y d S)) = 0 := by
    intro a b c d ha hb hc hd hab hac had
    have hd_u : Disjoint (supp a) (supp b ∪ (supp c ∪ supp d)) :=
      Finset.disjoint_union_right.mpr
        ⟨hdisj a ha b hb hab,
         Finset.disjoint_union_right.mpr ⟨hdisj a ha c hc hac, hdisj a ha d hd had⟩⟩
    have hdep : ∀ S₁ S₂, (∀ x ∈ supp b ∪ (supp c ∪ supp d), S₁ x = S₂ x) →
        Y b S₁ * Y c S₁ * Y d S₁ = Y b S₂ * Y c S₂ * Y d S₂ := by
      intro S₁ S₂ hS
      rw [hsupp b hb S₁ S₂ (fun x hx => hS x (by simp [hx])),
          hsupp c hc S₁ S₂ (fun x hx => hS x (by simp [hx])),
          hsupp d hd S₁ S₂ (fun x hx => hS x (by simp [hx]))]
    rw [exp_mul_of_disjoint p (supp a) (supp b ∪ (supp c ∪ supp d)) hd_u
      (Y a) (fun S => Y b S * Y c S * Y d S) (hsupp a ha) hdep, hmean a ha, zero_mul]
  have hterm_le : ∀ i₁ ∈ J, ∀ i₂ ∈ J, ∀ i₃ ∈ J, ∀ i₄ ∈ J,
      exp p (fun S => Y i₁ S * Y i₂ S * Y i₃ S * Y i₄ S) ≤
        (if i₁ = i₂ ∧ i₃ = i₄ then (1 : ℝ) else 0) +
        (if i₁ = i₃ ∧ i₂ = i₄ then (1 : ℝ) else 0) +
        (if i₁ = i₄ ∧ i₂ = i₃ then (1 : ℝ) else 0) := by
    intro i₁ h1 i₂ h2 i₃ h3 i₄ h4
    by_cases hpair : (i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃)
    · have hexp_le1 : exp p (fun S => Y i₁ S * Y i₂ S * Y i₃ S * Y i₄ S) ≤ 1 := by
        refine exp_le_const p hp _ 1 fun S => ?_
        have habs : |Y i₁ S * Y i₂ S * Y i₃ S * Y i₄ S| ≤ 1 := by
          rw [abs_mul, abs_mul, abs_mul]
          have b1 := hbdd i₁ h1 S; have b2 := hbdd i₂ h2 S
          have b3 := hbdd i₃ h3 S; have b4 := hbdd i₄ h4 S
          have a1 := abs_nonneg (Y i₁ S); have a2 := abs_nonneg (Y i₂ S)
          have a3 := abs_nonneg (Y i₃ S); have a4 := abs_nonneg (Y i₄ S)
          have p12 : |Y i₁ S| * |Y i₂ S| ≤ 1 := by nlinarith
          have p123 : |Y i₁ S| * |Y i₂ S| * |Y i₃ S| ≤ 1 := by nlinarith
          nlinarith
        exact (abs_le.mp habs).2
      have hrhs_ge1 : (1 : ℝ) ≤
          (if i₁ = i₂ ∧ i₃ = i₄ then (1 : ℝ) else 0) +
          (if i₁ = i₃ ∧ i₂ = i₄ then (1 : ℝ) else 0) +
          (if i₁ = i₄ ∧ i₂ = i₃ then (1 : ℝ) else 0) := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> split_ifs <;> norm_num
      exact le_trans hexp_le1 hrhs_ge1
    · have hrhs_nn : 0 ≤
          (if i₁ = i₂ ∧ i₃ = i₄ then (1 : ℝ) else 0) +
          (if i₁ = i₃ ∧ i₂ = i₄ then (1 : ℝ) else 0) +
          (if i₁ = i₄ ∧ i₂ = i₃ then (1 : ℝ) else 0) := by positivity
      have hzero : exp p (fun S => Y i₁ S * Y i₂ S * Y i₃ S * Y i₄ S) = 0 := by
        by_cases h12 : i₁ = i₂
        · subst h12
          have h34 : i₃ ≠ i₄ := fun h => hpair (Or.inl ⟨rfl, h⟩)
          by_cases h13 : i₁ = i₃
          · subst h13
            have h41 : i₄ ≠ i₁ := Ne.symm h34
            have hrew : (fun S => Y i₁ S * Y i₁ S * Y i₁ S * Y i₄ S) =
                (fun S => Y i₄ S * (Y i₁ S * Y i₁ S * Y i₁ S)) := funext fun S => by ring
            rw [hrew]
            exact hsingle_zero i₄ i₁ i₁ i₁ h4 h1 h1 h1 h41 h41 h41
          · have h31 : i₃ ≠ i₁ := Ne.symm h13
            have hrew : (fun S => Y i₁ S * Y i₁ S * Y i₃ S * Y i₄ S) =
                (fun S => Y i₃ S * (Y i₁ S * Y i₁ S * Y i₄ S)) := funext fun S => by ring
            rw [hrew]
            exact hsingle_zero i₃ i₁ i₁ i₄ h3 h1 h1 h4 h31 h31 h34
        · by_cases h13 : i₁ = i₃
          · subst h13
            have h24 : i₂ ≠ i₄ := fun h => hpair (Or.inr (Or.inl ⟨rfl, h⟩))
            by_cases h14 : i₁ = i₄
            · subst h14
              have h21 : i₂ ≠ i₁ := Ne.symm h12
              have hrew : (fun S => Y i₁ S * Y i₂ S * Y i₁ S * Y i₁ S) =
                  (fun S => Y i₂ S * (Y i₁ S * Y i₁ S * Y i₁ S)) := funext fun S => by ring
              rw [hrew]
              exact hsingle_zero i₂ i₁ i₁ i₁ h2 h1 h1 h1 h21 h21 h21
            · have h41 : i₄ ≠ i₁ := Ne.symm h14
              have h42 : i₄ ≠ i₂ := Ne.symm h24
              have hrew : (fun S => Y i₁ S * Y i₂ S * Y i₁ S * Y i₄ S) =
                  (fun S => Y i₄ S * (Y i₁ S * Y i₂ S * Y i₁ S)) := funext fun S => by ring
              rw [hrew]
              exact hsingle_zero i₄ i₁ i₂ i₁ h4 h1 h2 h1 h41 h42 h41
          · by_cases h14 : i₁ = i₄
            · subst h14
              have h23 : i₂ ≠ i₃ := fun h => hpair (Or.inr (Or.inr ⟨rfl, h⟩))
              have h21 : i₂ ≠ i₁ := Ne.symm h12
              have hrew : (fun S => Y i₁ S * Y i₂ S * Y i₃ S * Y i₁ S) =
                  (fun S => Y i₂ S * (Y i₁ S * Y i₃ S * Y i₁ S)) := funext fun S => by ring
              rw [hrew]
              exact hsingle_zero i₂ i₁ i₃ i₁ h2 h1 h3 h1 h21 h23 h21
            · have hrew : (fun S => Y i₁ S * Y i₂ S * Y i₃ S * Y i₄ S) =
                  (fun S => Y i₁ S * (Y i₂ S * Y i₃ S * Y i₄ S)) := funext fun S => by ring
              rw [hrew]
              exact hsingle_zero i₁ i₂ i₃ i₄ h1 h2 h3 h4 h12 h13 h14
      rw [hzero]
      exact hrhs_nn
  calc ∑ i₁ ∈ J, ∑ i₂ ∈ J, ∑ i₃ ∈ J, ∑ i₄ ∈ J,
        exp p (fun S => Y i₁ S * Y i₂ S * Y i₃ S * Y i₄ S)
      ≤ ∑ i₁ ∈ J, ∑ i₂ ∈ J, ∑ i₃ ∈ J, ∑ i₄ ∈ J,
        ((if i₁ = i₂ ∧ i₃ = i₄ then (1 : ℝ) else 0) +
         (if i₁ = i₃ ∧ i₂ = i₄ then (1 : ℝ) else 0) +
         (if i₁ = i₄ ∧ i₂ = i₃ then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun i₁ h1 => Finset.sum_le_sum fun i₂ h2 =>
          Finset.sum_le_sum fun i₃ h3 => Finset.sum_le_sum fun i₄ h4 =>
            hterm_le i₁ h1 i₂ h2 i₃ h3 i₄ h4
    _ = (∑ i₁ ∈ J, ∑ i₂ ∈ J, ∑ i₃ ∈ J, ∑ i₄ ∈ J, if i₁ = i₂ ∧ i₃ = i₄ then (1 : ℝ) else 0) +
        (∑ i₁ ∈ J, ∑ i₂ ∈ J, ∑ i₃ ∈ J, ∑ i₄ ∈ J, if i₁ = i₃ ∧ i₂ = i₄ then (1 : ℝ) else 0) +
        (∑ i₁ ∈ J, ∑ i₂ ∈ J, ∑ i₃ ∈ J, ∑ i₄ ∈ J, if i₁ = i₄ ∧ i₂ = i₃ then (1 : ℝ) else 0) := by
        simp_rw [Finset.sum_add_distrib]
    _ = (J.card : ℝ) ^ 2 + (J.card : ℝ) ^ 2 + (J.card : ℝ) ^ 2 := by
        have hsum1 : (∑ i₁ ∈ J, ∑ i₂ ∈ J, ∑ i₃ ∈ J, ∑ i₄ ∈ J,
            if i₁ = i₂ ∧ i₃ = i₄ then (1 : ℝ) else 0) = (J.card : ℝ) ^ 2 := by
          have : ∀ i₁ ∈ J, (∑ i₂ ∈ J, ∑ i₃ ∈ J, ∑ i₄ ∈ J,
              if i₁ = i₂ ∧ i₃ = i₄ then (1 : ℝ) else 0) = (J.card : ℝ) := by
            intro i₁ h1
            rw [Finset.sum_eq_single i₁]
            · simp only [true_and]
              have : ∀ i₃ ∈ J, (∑ i₄ ∈ J, if i₃ = i₄ then (1 : ℝ) else 0) = 1 := by
                intro i₃ h3
                rw [Finset.sum_eq_single i₃]
                · simp
                · intro i₄ _ hne; simp [Ne.symm hne]
                · intro hnot; exact absurd h3 hnot
              rw [Finset.sum_congr rfl this]; simp
            · intro i₂ _ hne; simp [Ne.symm hne]
            · intro hnot; exact absurd h1 hnot
          rw [Finset.sum_congr rfl this]; simp [sq]
        have hsum2 : (∑ i₁ ∈ J, ∑ i₂ ∈ J, ∑ i₃ ∈ J, ∑ i₄ ∈ J,
            if i₁ = i₃ ∧ i₂ = i₄ then (1 : ℝ) else 0) = (J.card : ℝ) ^ 2 := by
          have : ∀ i₁ ∈ J, ∀ i₂ ∈ J, (∑ i₃ ∈ J, ∑ i₄ ∈ J,
              if i₁ = i₃ ∧ i₂ = i₄ then (1 : ℝ) else 0) = 1 := by
            intro i₁ h1 i₂ h2
            rw [Finset.sum_eq_single i₁]
            · simp only [true_and]
              rw [Finset.sum_eq_single i₂]
              · simp
              · intro i₄ _ hne; simp [Ne.symm hne]
              · intro hnot; exact absurd h2 hnot
            · intro i₃ _ hne; simp [Ne.symm hne]
            · intro hnot; exact absurd h1 hnot
          trans ∑ i₁ ∈ J, ∑ i₂ ∈ J, (1 : ℝ)
          · exact Finset.sum_congr rfl fun i₁ h1 => Finset.sum_congr rfl fun i₂ h2 => this i₁ h1 i₂ h2
          · simp [sq]
        have hsum3 : (∑ i₁ ∈ J, ∑ i₂ ∈ J, ∑ i₃ ∈ J, ∑ i₄ ∈ J,
            if i₁ = i₄ ∧ i₂ = i₃ then (1 : ℝ) else 0) = (J.card : ℝ) ^ 2 := by
          have : ∀ i₁ ∈ J, ∀ i₂ ∈ J, (∑ i₃ ∈ J, ∑ i₄ ∈ J,
              if i₁ = i₄ ∧ i₂ = i₃ then (1 : ℝ) else 0) = 1 := by
            intro i₁ h1 i₂ h2
            rw [Finset.sum_eq_single i₂]
            · rw [Finset.sum_eq_single i₁]
              · simp
              · intro i₄ _ hne; simp [Ne.symm hne]
              · intro hnot; exact absurd h1 hnot
            · intro i₃ _ hne; simp [Ne.symm hne]
            · intro hnot; exact absurd h2 hnot
          trans ∑ i₁ ∈ J, ∑ i₂ ∈ J, (1 : ℝ)
          · exact Finset.sum_congr rfl fun i₁ h1 => Finset.sum_congr rfl fun i₂ h2 => this i₁ h1 i₂ h2
          · simp [sq]
        rw [hsum1, hsum2, hsum3]
    _ = 3 * (J.card : ℝ) ^ 2 := by ring

-- ============================================================================
-- Section 5: Shift overlap deviations, potential Z(S), rebalancing, and limsup
-- ============================================================================

private def setA {N : ℕ} (S : Conf (2 * N)) : Finset ℤ :=
  (Finset.univ.filter fun x : Fin (2 * N) => S x = true).image (fun x : Fin (2 * N) => (x.1 : ℤ) + 1)

private def setB {N : ℕ} (S : Conf (2 * N)) : Finset ℤ :=
  (Finset.univ.filter fun x : Fin (2 * N) => S x = false).image (fun x : Fin (2 * N) => (x.1 : ℤ) + 1)

private lemma setA_disj_setB {N : ℕ} (S : Conf (2 * N)) : Disjoint (setA S) (setB S) := by
  rw [Finset.disjoint_left]
  intro z hzA hzB
  simp only [setA, setB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hzA hzB
  obtain ⟨x, hx, rfl⟩ := hzA
  obtain ⟨y, hy, hxy⟩ := hzB
  have hxy' : x = y := by ext; omega
  rw [hxy'] at hx
  rw [hx] at hy
  exact Bool.noConfusion hy

private lemma setA_union_setB {N : ℕ} (S : Conf (2 * N)) :
    setA S ∪ setB S = Finset.Icc (1 : ℤ) (2 * N) := by
  ext z
  simp only [Finset.mem_union, setA, setB, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> have := x.2 <;> omega
  · intro ⟨h1, h2⟩
    let x : Fin (2 * N) := ⟨(z - 1).toNat, by omega⟩
    have hx : (x.1 : ℤ) + 1 = z := by dsimp [x]; omega
    cases hSx : S x
    · right; exact ⟨x, hSx, hx⟩
    · left; exact ⟨x, hSx, hx⟩

private lemma setA_card_eq_sum {N : ℕ} (S : Conf (2 * N)) :
    ((setA S).card : ℝ) = ∑ x : Fin (2 * N), if S x then (1 : ℝ) else 0 := by
  unfold setA
  rw [Finset.card_image_of_injective _ (fun x y h => by ext; omega)]
  rw [Finset.sum_boole]

private lemma overlap_setA_setB_pos {N : ℕ} (S : Conf (2 * N)) (k : ℕ) (hk : 1 ≤ k) (hkm : k < 2 * N) :
    (Erdos36.Overlap (setA S) (setB S) (k : ℤ) : ℝ) =
      ∑ b ∈ Finset.range (2 * N - k),
        (if h : b + k < 2 * N then
          (if S ⟨b + k, h⟩ then (1 : ℝ) else 0) * (if S ⟨b, by omega⟩ then (0 : ℝ) else 1)
         else 0) := by
  have hcard :
      Erdos36.Overlap (setA S) (setB S) (k : ℤ) =
        ((Finset.range (2 * N - k)).filter fun b =>
          if h : b + k < 2 * N then S ⟨b + k, h⟩ = true ∧ S ⟨b, by omega⟩ = false else False).card := by
    unfold Erdos36.Overlap
    rw [Finset.product_eq_sprod]
    refine Finset.card_nbij'
      (fun p => (p.2 - 1).toNat)
      (fun b => ((b : ℤ) + k + 1, (b : ℤ) + 1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, setA, setB, Finset.mem_image,
        Finset.mem_univ, true_and] at hp
      obtain ⟨⟨⟨x, hx, hxp⟩, ⟨y, hy, hyp⟩⟩, hdiff⟩ := hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      have hy_eq : (p.2 - 1).toNat = y.1 := by omega
      have hx_eq : y.1 + k = x.1 := by omega
      have hlt : y.1 + k < 2 * N := by rw [hx_eq]; exact x.2
      refine ⟨by omega, ?_⟩
      rw [dif_pos (by omega : (p.2 - 1).toNat + k < 2 * N)]
      constructor
      · have : (⟨(p.2 - 1).toNat + k, by omega⟩ : Fin (2 * N)) = x := by ext; dsimp; omega
        rw [this]; exact hx
      · have : (⟨(p.2 - 1).toNat, by omega⟩ : Fin (2 * N)) = y := by ext; dsimp; omega
        rw [this]; exact hy
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hb
      obtain ⟨hb1, hb2⟩ := hb
      rw [dif_pos (by omega : b + k < 2 * N)] at hb2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, setA, setB, Finset.mem_image,
        Finset.mem_univ, true_and]
      refine ⟨⟨⟨⟨b + k, by omega⟩, hb2.1, by push_cast; ring⟩,
               ⟨⟨b, by omega⟩, hb2.2, rfl⟩⟩, by ring⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, setA, setB, Finset.mem_image,
        Finset.mem_univ, true_and] at hp
      obtain ⟨⟨⟨x, _, _⟩, ⟨y, _, _⟩⟩, hdiff⟩ := hp
      ext <;> dsimp <;> omega
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hb
      dsimp; omega
  rw [hcard, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range] at hb
  have hlt : b + k < 2 * N := by omega
  simp only [dif_pos hlt]
  cases S ⟨b + k, hlt⟩ <;> cases S ⟨b, by omega⟩ <;> simp

private lemma overlap_setA_setB_neg {N : ℕ} (S : Conf (2 * N)) (k : ℕ) (hk : 1 ≤ k) (hkm : k < 2 * N) :
    (Erdos36.Overlap (setA S) (setB S) (-(k : ℤ)) : ℝ) =
      ∑ b ∈ Finset.range (2 * N - k),
        (if h : b + k < 2 * N then
          (if S ⟨b, by omega⟩ then (1 : ℝ) else 0) * (if S ⟨b + k, h⟩ then (0 : ℝ) else 1)
         else 0) := by
  have hcard :
      Erdos36.Overlap (setA S) (setB S) (-(k : ℤ)) =
        ((Finset.range (2 * N - k)).filter fun b =>
          if h : b + k < 2 * N then S ⟨b, by omega⟩ = true ∧ S ⟨b + k, h⟩ = false else False).card := by
    unfold Erdos36.Overlap
    rw [Finset.product_eq_sprod]
    refine Finset.card_nbij'
      (fun p => (p.1 - 1).toNat)
      (fun b => ((b : ℤ) + 1, (b : ℤ) + k + 1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, setA, setB, Finset.mem_image,
        Finset.mem_univ, true_and] at hp
      obtain ⟨⟨⟨x, hx, hxp⟩, ⟨y, hy, hyp⟩⟩, hdiff⟩ := hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      have hx_eq : (p.1 - 1).toNat = x.1 := by omega
      have hy_eq : x.1 + k = y.1 := by omega
      have hlt : x.1 + k < 2 * N := by rw [hy_eq]; exact y.2
      refine ⟨by omega, ?_⟩
      rw [dif_pos (by omega : (p.1 - 1).toNat + k < 2 * N)]
      constructor
      · have : (⟨(p.1 - 1).toNat, by omega⟩ : Fin (2 * N)) = x := by ext; dsimp; omega
        rw [this]; exact hx
      · have : (⟨(p.1 - 1).toNat + k, by omega⟩ : Fin (2 * N)) = y := by ext; dsimp; omega
        rw [this]; exact hy
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hb
      obtain ⟨hb1, hb2⟩ := hb
      rw [dif_pos (by omega : b + k < 2 * N)] at hb2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, setA, setB, Finset.mem_image,
        Finset.mem_univ, true_and]
      refine ⟨⟨⟨⟨b, by omega⟩, hb2.1, rfl⟩,
               ⟨⟨b + k, by omega⟩, hb2.2, by push_cast; ring⟩⟩, by ring⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, setA, setB, Finset.mem_image,
        Finset.mem_univ, true_and] at hp
      obtain ⟨⟨⟨x, _, _⟩, ⟨y, _, _⟩⟩, hdiff⟩ := hp
      ext <;> dsimp <;> omega
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hb
      dsimp; omega
  rw [hcard, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range] at hb
  have hlt : b + k < 2 * N := by omega
  simp only [dif_pos hlt]
  cases S ⟨b, by omega⟩ <;> cases S ⟨b + k, hlt⟩ <;> simp

private lemma meanOverlap_pos_eq (N : ℕ) (p : Fin (2*N) → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkm : k < 2 * N) :
    meanOverlap N p (k : ℤ) =
      ∑ b ∈ Finset.range (2 * N - k),
        if h : b + k < 2 * N then p ⟨b + k, h⟩ * (1 - p ⟨b, by omega⟩) else 0 := by
  unfold meanOverlap
  let f : ℕ → ℝ := fun x =>
    if hx : x < 2 * N then
      if h : 0 ≤ (x : ℤ) - (k : ℤ) ∧ (x : ℤ) - (k : ℤ) < (2 * N : ℤ) then
        p ⟨x, hx⟩ * (1 - p ⟨((x : ℤ) - (k : ℤ)).toNat, by omega⟩)
      else 0
    else 0
  have h1 : (∑ x : Fin (2 * N),
      if h : 0 ≤ (x.1 : ℤ) - (k : ℤ) ∧ (x.1 : ℤ) - (k : ℤ) < (2 * N : ℤ) then
        p x * (1 - p ⟨((x.1 : ℤ) - (k : ℤ)).toNat, by omega⟩)
      else 0) = ∑ x ∈ Finset.range (2 * N), f x := by
    rw [← Fin.sum_univ_eq_sum_range f]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [f]
    rw [dif_pos x.2]
  rw [h1, ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * N)) (fun x => k ≤ x)]
  have hzero : ∑ x ∈ (Finset.range (2 * N)).filter (fun x => ¬ k ≤ x), f x = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    dsimp only [f]
    rw [dif_pos hx.1, dif_neg (by omega)]
  rw [hzero, add_zero]
  refine Finset.sum_nbij' (fun x => x - k) (fun b => b + k) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; omega
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢; omega
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx; omega
  · intro b _; omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    have hc : 0 ≤ (x : ℤ) - (k : ℤ) ∧ (x : ℤ) - (k : ℤ) < (2 * N : ℤ) := by omega
    have hlt : x - k + k < 2 * N := by omega
    dsimp only [f]
    rw [dif_pos hx.1, dif_pos hc, dif_pos hlt]
    have heq1 : (⟨x, hx.1⟩ : Fin (2 * N)) = ⟨x - k + k, hlt⟩ := by ext; dsimp; omega
    have heq2 : (⟨((x : ℤ) - (k : ℤ)).toNat, by omega⟩ : Fin (2 * N)) = ⟨x - k, by omega⟩ := by
      ext; dsimp; omega
    rw [heq1, heq2]

private lemma meanOverlap_neg_eq (N : ℕ) (p : Fin (2*N) → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkm : k < 2 * N) :
    meanOverlap N p (-(k : ℤ)) =
      ∑ b ∈ Finset.range (2 * N - k),
        if h : b + k < 2 * N then p ⟨b, by omega⟩ * (1 - p ⟨b + k, h⟩) else 0 := by
  unfold meanOverlap
  let f : ℕ → ℝ := fun x =>
    if hx : x < 2 * N then
      if h : 0 ≤ (x : ℤ) - (-(k : ℤ)) ∧ (x : ℤ) - (-(k : ℤ)) < (2 * N : ℤ) then
        p ⟨x, hx⟩ * (1 - p ⟨((x : ℤ) - (-(k : ℤ))).toNat, by omega⟩)
      else 0
    else 0
  have h1 : (∑ x : Fin (2 * N),
      if h : 0 ≤ (x.1 : ℤ) - (-(k : ℤ)) ∧ (x.1 : ℤ) - (-(k : ℤ)) < (2 * N : ℤ) then
        p x * (1 - p ⟨((x.1 : ℤ) - (-(k : ℤ))).toNat, by omega⟩)
      else 0) = ∑ x ∈ Finset.range (2 * N), f x := by
    rw [← Fin.sum_univ_eq_sum_range f]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [f]
    rw [dif_pos x.2]
  rw [h1, ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * N)) (fun x => x < 2 * N - k)]
  have hzero : ∑ x ∈ (Finset.range (2 * N)).filter (fun x => ¬ x < 2 * N - k), f x = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    dsimp only [f]
    rw [dif_pos hx.1, dif_neg (by omega)]
  rw [hzero, add_zero]
  have hfilt : (Finset.range (2 * N)).filter (fun x => x < 2 * N - k) = Finset.range (2 * N - k) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range] at hb
  have hc : 0 ≤ (b : ℤ) - (-(k : ℤ)) ∧ (b : ℤ) - (-(k : ℤ)) < (2 * N : ℤ) := by omega
  have hlt : b + k < 2 * N := by omega
  dsimp only [f]
  rw [dif_pos (by omega : b < 2 * N), dif_pos hc, dif_pos hlt]
  have heq2 : (⟨((b : ℤ) - (-(k : ℤ))).toNat, by omega⟩ : Fin (2 * N)) = ⟨b + k, hlt⟩ := by
    ext; dsimp; omega
  rw [heq2]

private lemma rebalance_partition (N : ℕ) (A B : Finset ℤ)
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N)) :
    ∃ A' B' : Finset ℤ,
      Disjoint A' B' ∧
      A' ∪ B' = Finset.Icc (1 : ℤ) (2 * N) ∧
      A'.card = B'.card ∧
      ∀ k : ℤ, (Erdos36.Overlap A' B' k : ℝ) ≤
        (Erdos36.Overlap A B k : ℝ) + |(A.card : ℝ) - (N : ℝ)| := by
  have htot : A.card + B.card = 2 * N := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Int.card_Icc]
    omega
  by_cases hle : A.card ≤ N
  · have hsub_le : N - A.card ≤ B.card := by omega
    obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq hsub_le
    refine ⟨A ∪ T, B \ T, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj, Finset.disjoint_sdiff⟩
    · rw [Finset.union_assoc, Finset.union_sdiff_of_subset hTB, hunion]
    · have hdisjAT : Disjoint A T := Finset.disjoint_of_subset_right hTB hdisj
      rw [Finset.card_union_of_disjoint hdisjAT, Finset.card_sdiff, Finset.inter_eq_left.mpr hTB, hTcard]
      omega
    · intro k
      have hcard_ov : Erdos36.Overlap (A ∪ T) (B \ T) k ≤ Erdos36.Overlap A B k + T.card := by
        unfold Erdos36.Overlap
        rw [Finset.product_eq_sprod, Finset.product_eq_sprod]
        let P_new := (((A ∪ T) ×ˢ (B \ T)).filter fun p => p.1 - p.2 = k)
        let P_old := ((A ×ˢ B).filter fun p => p.1 - p.2 = k)
        let P_extra := P_new.filter (fun p => p.1 ∈ T)
        have hsub_u : P_new ⊆ P_old ∪ P_extra := by
          intro p hp
          rw [Finset.mem_union]
          by_cases hpT : p.1 ∈ T
          · right; exact Finset.mem_filter.mpr ⟨hp, hpT⟩
          · left
            simp only [P_new, P_old, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
              Finset.mem_sdiff] at hp ⊢
            exact ⟨⟨hp.1.1.resolve_right hpT, hp.1.2.1⟩, hp.2⟩
        have hextra_le : P_extra.card ≤ T.card := by
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro p hp
            exact (Finset.mem_filter.mp hp).2
          · intro p hp q hq heq
            have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
            exact Prod.ext heq (by omega)
        calc P_new.card ≤ (P_old ∪ P_extra).card := Finset.card_le_card hsub_u
          _ ≤ P_old.card + P_extra.card := Finset.card_union_le _ _
          _ ≤ P_old.card + T.card := Nat.add_le_add_left hextra_le _
      have hTreal : (T.card : ℝ) = |(A.card : ℝ) - (N : ℝ)| := by
        rw [hTcard, Nat.cast_sub hle, abs_of_nonpos (by
          have : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
          linarith)]
        ring
      have hreal : (Erdos36.Overlap (A ∪ T) (B \ T) k : ℝ) ≤
          (Erdos36.Overlap A B k : ℝ) + (T.card : ℝ) := by exact_mod_cast hcard_ov
      linarith
  · have hge : N ≤ A.card := by omega
    have hsub_le : A.card - N ≤ A.card := by omega
    obtain ⟨T, hTA, hTcard⟩ := Finset.exists_subset_card_eq hsub_le
    refine ⟨A \ T, B ∪ T, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_union_right]
      exact ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj, Finset.sdiff_disjoint⟩
    · rw [← Finset.union_assoc, Finset.union_comm (A \ T) B, Finset.union_assoc,
        Finset.sdiff_union_of_subset hTA, Finset.union_comm, hunion]
    · have hdisjBT : Disjoint B T := Finset.disjoint_of_subset_right hTA hdisj.symm
      rw [Finset.card_union_of_disjoint hdisjBT, Finset.card_sdiff, Finset.inter_eq_left.mpr hTA, hTcard]
      omega
    · intro k
      have hcard_ov : Erdos36.Overlap (A \ T) (B ∪ T) k ≤ Erdos36.Overlap A B k + T.card := by
        unfold Erdos36.Overlap
        rw [Finset.product_eq_sprod, Finset.product_eq_sprod]
        let P_new := (((A \ T) ×ˢ (B ∪ T)).filter fun p => p.1 - p.2 = k)
        let P_old := ((A ×ˢ B).filter fun p => p.1 - p.2 = k)
        let P_extra := P_new.filter (fun p => p.2 ∈ T)
        have hsub_u : P_new ⊆ P_old ∪ P_extra := by
          intro p hp
          rw [Finset.mem_union]
          by_cases hpT : p.2 ∈ T
          · right; exact Finset.mem_filter.mpr ⟨hp, hpT⟩
          · left
            simp only [P_new, P_old, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
              Finset.mem_sdiff] at hp ⊢
            exact ⟨⟨hp.1.1.1, hp.1.2.resolve_right hpT⟩, hp.2⟩
        have hextra_le : P_extra.card ≤ T.card := by
          refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
          · intro p hp
            exact (Finset.mem_filter.mp hp).2
          · intro p hp q hq heq
            have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
            exact Prod.ext (by omega) heq
        calc P_new.card ≤ (P_old ∪ P_extra).card := Finset.card_le_card hsub_u
          _ ≤ P_old.card + P_extra.card := Finset.card_union_le _ _
          _ ≤ P_old.card + T.card := Nat.add_le_add_left hextra_le _
      have hTreal : (T.card : ℝ) = |(A.card : ℝ) - (N : ℝ)| := by
        rw [hTcard, Nat.cast_sub hge, abs_of_nonneg (by
          have : (N : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hge
          linarith)]
      have hreal : (Erdos36.Overlap (A \ T) (B ∪ T) k : ℝ) ≤
          (Erdos36.Overlap A B k : ℝ) + (T.card : ℝ) := by exact_mod_cast hcard_ov
      linarith

-- Modular shift-deviation definitions and 4th-moment lemmas (keeps contexts small and fast)
private noncomputable def Ypos (N : ℕ) (p : Fin (2*N) → ℝ) (k b : ℕ) (S : Conf (2 * N)) : ℝ :=
  if h : b + k < 2 * N then
    (if S ⟨b + k, h⟩ then (1 : ℝ) else 0) * (if S ⟨b, by omega⟩ then (0 : ℝ) else 1) -
      p ⟨b + k, h⟩ * (1 - p ⟨b, by omega⟩)
  else 0

private noncomputable def Yneg (N : ℕ) (p : Fin (2*N) → ℝ) (k b : ℕ) (S : Conf (2 * N)) : ℝ :=
  if h : b + k < 2 * N then
    (if S ⟨b, by omega⟩ then (1 : ℝ) else 0) * (if S ⟨b + k, h⟩ then (0 : ℝ) else 1) -
      p ⟨b, by omega⟩ * (1 - p ⟨b + k, h⟩)
  else 0

private def Ipar (N k r : ℕ) : Finset ℕ :=
  (Finset.range (2 * N - k)).filter (fun b => (b / k) % 2 = r)

private noncomputable def Dpos (N : ℕ) (p : Fin (2*N) → ℝ) (k r : ℕ) (S : Conf (2 * N)) : ℝ :=
  ∑ b ∈ Ipar N k r, Ypos N p k b S

private noncomputable def Dneg (N : ℕ) (p : Fin (2*N) → ℝ) (k r : ℕ) (S : Conf (2 * N)) : ℝ :=
  ∑ b ∈ Ipar N k r, Yneg N p k b S

private lemma fourth_moment_pos (N : ℕ) (p : Fin (2*N) → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k r : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 * N) :
    exp (p) (fun S => (Dpos N p k r S) ^ 4) ≤ 12 * (N : ℝ) ^ 2 := by
  have hk_pos : 0 < k := by omega
  let supp : ℕ → Finset (Fin (2 * N)) := fun b =>
    if h : b + k < 2 * N then {⟨b + k, h⟩, ⟨b, by omega⟩} else ∅
  have hle := exp_pow_four_sum_le (p) (hp) (Ipar N k r) (Ypos N p k) supp
    (by
      intro b hb S₁ S₂ hS
      simp only [Ipar, Finset.mem_filter, Finset.mem_range] at hb
      have hlt : b + k < 2 * N := by omega
      simp only [Ypos, dif_pos hlt]
      dsimp only [supp] at hS
      rw [dif_pos hlt] at hS
      rw [hS ⟨b + k, hlt⟩ (by simp), hS ⟨b, by omega⟩ (by simp)])
    (by
      intro b₁ h1 b₂ h2 hne
      simp only [Ipar, Finset.mem_filter, Finset.mem_range] at h1 h2
      have hlt1 : b₁ + k < 2 * N := by omega
      have hlt2 : b₂ + k < 2 * N := by omega
      dsimp only [supp]
      rw [dif_pos hlt1, dif_pos hlt2, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · have : b₁ + k = b₂ + k := congrArg Fin.val h; omega
      · have heq : b₁ + k = b₂ := congrArg Fin.val h
        have hdiv : b₂ / k = b₁ / k + 1 := by rw [← heq, Nat.add_div_right _ hk_pos]
        omega
      · have heq : b₁ = b₂ + k := congrArg Fin.val h
        have hdiv : b₁ / k = b₂ / k + 1 := by rw [heq, Nat.add_div_right _ hk_pos]
        omega
      · have : b₁ = b₂ := congrArg Fin.val h; exact hne this)
    (by
      intro b hb
      simp only [Ipar, Finset.mem_filter, Finset.mem_range] at hb
      have hlt : b + k < 2 * N := by omega
      have hfun : Ypos N p k b = fun S =>
          (if S ⟨b + k, hlt⟩ then (1 : ℝ) else 0) * (if S ⟨b, by omega⟩ then (0 : ℝ) else 1) -
            p ⟨b + k, hlt⟩ * (1 - p ⟨b, by omega⟩) := by
        funext S; simp only [Ypos, dif_pos hlt]
      rw [hfun, exp_sub, exp_const]
      have hne_fin : (⟨b + k, hlt⟩ : Fin (2 * N)) ≠ ⟨b, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [exp_mul_of_disjoint (p) {⟨b + k, hlt⟩} {⟨b, by omega⟩}
        (Finset.disjoint_singleton.mpr hne_fin)
        (fun S => if S ⟨b + k, hlt⟩ then (1 : ℝ) else 0)
        (fun S => if S ⟨b, by omega⟩ then (0 : ℝ) else 1)
        (fun S₁ S₂ h => by rw [h _ (by simp)])
        (fun S₁ S₂ h => by rw [h _ (by simp)]),
        exp_ind_true, exp_ind_false, sub_self])
    (by
      intro b hb S
      simp only [Ipar, Finset.mem_filter, Finset.mem_range] at hb
      have hlt : b + k < 2 * N := by omega
      simp only [Ypos, dif_pos hlt]
      have hp1 := hp ⟨b + k, hlt⟩; have hp2 := hp ⟨b, by omega⟩
      rw [abs_le]
      cases S ⟨b + k, hlt⟩ <;> cases S ⟨b, by omega⟩ <;> simp <;> constructor <;> nlinarith)
  have hcard_le : ((Ipar N k r).card : ℝ) ≤ 2 * (N : ℝ) := by
    have : (Ipar N k r).card ≤ 2 * N :=
      le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range]; exact Nat.sub_le _ _)
    exact_mod_cast this
  calc exp (p) (fun S => (Dpos N p k r S) ^ 4)
      ≤ 3 * ((Ipar N k r).card : ℝ) ^ 2 := hle
    _ ≤ 3 * (2 * (N : ℝ)) ^ 2 := by gcongr
    _ = 12 * (N : ℝ) ^ 2 := by ring

private lemma fourth_moment_neg (N : ℕ) (p : Fin (2*N) → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k r : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 * N) :
    exp (p) (fun S => (Dneg N p k r S) ^ 4) ≤ 12 * (N : ℝ) ^ 2 := by
  have hk_pos : 0 < k := by omega
  let supp : ℕ → Finset (Fin (2 * N)) := fun b =>
    if h : b + k < 2 * N then {⟨b, by omega⟩, ⟨b + k, h⟩} else ∅
  have hle := exp_pow_four_sum_le (p) (hp) (Ipar N k r) (Yneg N p k) supp
    (by
      intro b hb S₁ S₂ hS
      simp only [Ipar, Finset.mem_filter, Finset.mem_range] at hb
      have hlt : b + k < 2 * N := by omega
      simp only [Yneg, dif_pos hlt]
      dsimp only [supp] at hS
      rw [dif_pos hlt] at hS
      rw [hS ⟨b, by omega⟩ (by simp), hS ⟨b + k, hlt⟩ (by simp)])
    (by
      intro b₁ h1 b₂ h2 hne
      simp only [Ipar, Finset.mem_filter, Finset.mem_range] at h1 h2
      have hlt1 : b₁ + k < 2 * N := by omega
      have hlt2 : b₂ + k < 2 * N := by omega
      dsimp only [supp]
      rw [dif_pos hlt1, dif_pos hlt2, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · have : b₁ = b₂ := congrArg Fin.val h; exact hne this
      · have heq : b₁ = b₂ + k := congrArg Fin.val h
        have hdiv : b₁ / k = b₂ / k + 1 := by rw [heq, Nat.add_div_right _ hk_pos]
        omega
      · have heq : b₁ + k = b₂ := congrArg Fin.val h
        have hdiv : b₂ / k = b₁ / k + 1 := by rw [← heq, Nat.add_div_right _ hk_pos]
        omega
      · have : b₁ + k = b₂ + k := congrArg Fin.val h; omega)
    (by
      intro b hb
      simp only [Ipar, Finset.mem_filter, Finset.mem_range] at hb
      have hlt : b + k < 2 * N := by omega
      have hfun : Yneg N p k b = fun S =>
          (if S ⟨b, by omega⟩ then (1 : ℝ) else 0) * (if S ⟨b + k, hlt⟩ then (0 : ℝ) else 1) -
            p ⟨b, by omega⟩ * (1 - p ⟨b + k, hlt⟩) := by
        funext S; simp only [Yneg, dif_pos hlt]
      rw [hfun, exp_sub, exp_const]
      have hne_fin : (⟨b, by omega⟩ : Fin (2 * N)) ≠ ⟨b + k, hlt⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [exp_mul_of_disjoint (p) {⟨b, by omega⟩} {⟨b + k, hlt⟩}
        (Finset.disjoint_singleton.mpr hne_fin)
        (fun S => if S ⟨b, by omega⟩ then (1 : ℝ) else 0)
        (fun S => if S ⟨b + k, hlt⟩ then (0 : ℝ) else 1)
        (fun S₁ S₂ h => by rw [h _ (by simp)])
        (fun S₁ S₂ h => by rw [h _ (by simp)]),
        exp_ind_true, exp_ind_false, sub_self])
    (by
      intro b hb S
      simp only [Ipar, Finset.mem_filter, Finset.mem_range] at hb
      have hlt : b + k < 2 * N := by omega
      simp only [Yneg, dif_pos hlt]
      have hp1 := hp ⟨b, by omega⟩; have hp2 := hp ⟨b + k, hlt⟩
      rw [abs_le]
      cases S ⟨b, by omega⟩ <;> cases S ⟨b + k, hlt⟩ <;> simp <;> constructor <;> nlinarith)
  have hcard_le : ((Ipar N k r).card : ℝ) ≤ 2 * (N : ℝ) := by
    have : (Ipar N k r).card ≤ 2 * N :=
      le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range]; exact Nat.sub_le _ _)
    exact_mod_cast this
  calc exp (p) (fun S => (Dneg N p k r S) ^ 4)
      ≤ 3 * ((Ipar N k r).card : ℝ) ^ 2 := hle
    _ ≤ 3 * (2 * (N : ℝ)) ^ 2 := by gcongr
    _ = 12 * (N : ℝ) ^ 2 := by ring


private lemma exists_good_conf (N : ℕ) (p : Fin (2*N) → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (δ : ℝ) (hδ_pos : 0 < δ) (hN : 0 < N)
    (hnum : 2 / (δ ^ 2 * (N : ℝ)) + 1536 / (δ ^ 4 * (N : ℝ)) < 1) :
    ∃ S : Conf (2 * N),
      |((setA S).card : ℝ) - ∑ i, p i| < δ * (N : ℝ) ∧
      ∀ k ∈ Finset.Ico 1 (2 * N),
        |Dpos N p k 0 S| < δ * (N : ℝ) / 2 ∧ |Dpos N p k 1 S| < δ * (N : ℝ) / 2 ∧
        |Dneg N p k 0 S| < δ * (N : ℝ) / 2 ∧ |Dneg N p k 1 S| < δ * (N : ℝ) / 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hδN_pos : 0 < δ * (N : ℝ) := by positivity
  have hδN2_pos : 0 < δ * (N : ℝ) / 2 := by positivity
  let Z (S : Conf (2 * N)) : ℝ :=
    ((setA S).card - ∑ i, p i) ^ 2 / (δ * (N : ℝ)) ^ 2 +
      ∑ k ∈ Finset.Ico 1 (2 * N),
        ((Dpos N p k 0 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
         (Dpos N p k 1 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
         (Dneg N p k 0 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
         (Dneg N p k 1 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4)
  have hEZ_lt : exp (p) Z < 1 := by
    dsimp only [Z]
    rw [exp_add, exp_sum]
    have hcard_exp : exp (p) (fun S => ((setA S).card - ∑ i, p i) ^ 2 / (δ * (N : ℝ)) ^ 2) ≤
        2 / (δ ^ 2 * (N : ℝ)) := by
      have hrew : (fun S => ((setA S).card - ∑ i, p i) ^ 2 / (δ * (N : ℝ)) ^ 2) =
          (fun S => ((δ * (N : ℝ)) ^ 2)⁻¹ *
            (∑ x : Fin (2 * N), ((if S x then (1 : ℝ) else 0) - p x)) ^ 2) := by
        funext S
        rw [div_eq_inv_mul, setA_card_eq_sum, Finset.sum_sub_distrib]
      rw [hrew, exp_smul]
      have h2 := exp_sq_sum_centered_le (p) (hp)
      have hinv_nn : 0 ≤ ((δ * (N : ℝ)) ^ 2)⁻¹ := by positivity
      calc ((δ * (N : ℝ)) ^ 2)⁻¹ *
            exp (p) (fun S => (∑ x : Fin (2 * N), ((if S x then (1 : ℝ) else 0) - p x)) ^ 2)
          ≤ ((δ * (N : ℝ)) ^ 2)⁻¹ * ((2 * N : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2 hinv_nn
        _ = 2 / (δ ^ 2 * (N : ℝ)) := by push_cast; field_simp
    have hshift_exp :
        (∑ k ∈ Finset.Ico 1 (2 * N),
          exp (p) (fun S =>
            (Dpos N p k 0 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
            (Dpos N p k 1 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
            (Dneg N p k 0 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
            (Dneg N p k 1 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4)) ≤
        1536 / (δ ^ 4 * (N : ℝ)) := by
      have hper_k : ∀ k ∈ Finset.Ico 1 (2 * N),
          exp (p) (fun S =>
            (Dpos N p k 0 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
            (Dpos N p k 1 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
            (Dneg N p k 0 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
            (Dneg N p k 1 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4) ≤
          768 / (δ ^ 4 * (N : ℝ) ^ 2) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [exp_add, exp_add, exp_add]
        have hdiv : ∀ f : Conf (2 * N) → ℝ,
            exp (p) (fun S => f S / (δ * (N : ℝ) / 2) ^ 4) =
              ((δ * (N : ℝ) / 2) ^ 4)⁻¹ * exp (p) f := fun f => by
          simp_rw [div_eq_inv_mul]; exact exp_smul (p) _ f
        rw [hdiv, hdiv, hdiv, hdiv]
        have hinv_nn : 0 ≤ ((δ * (N : ℝ) / 2) ^ 4)⁻¹ := by positivity
        have b1 := mul_le_mul_of_nonneg_left (fourth_moment_pos N p hp k 0 hk.1 hk.2) hinv_nn
        have b2 := mul_le_mul_of_nonneg_left (fourth_moment_pos N p hp k 1 hk.1 hk.2) hinv_nn
        have b3 := mul_le_mul_of_nonneg_left (fourth_moment_neg N p hp k 0 hk.1 hk.2) hinv_nn
        have b4 := mul_le_mul_of_nonneg_left (fourth_moment_neg N p hp k 1 hk.1 hk.2) hinv_nn
        have hsum4 : ((δ * (N : ℝ) / 2) ^ 4)⁻¹ * (12 * (N : ℝ) ^ 2) * 4 =
            768 / (δ ^ 4 * (N : ℝ) ^ 2) := by field_simp; ring
        linarith
      calc (∑ k ∈ Finset.Ico 1 (2 * N), _)
          ≤ ∑ _k ∈ Finset.Ico 1 (2 * N), (768 / (δ ^ 4 * (N : ℝ) ^ 2)) :=
            Finset.sum_le_sum hper_k
        _ = ((Finset.Ico 1 (2 * N)).card : ℝ) * (768 / (δ ^ 4 * (N : ℝ) ^ 2)) := by simp
        _ ≤ (2 * (N : ℝ)) * (768 / (δ ^ 4 * (N : ℝ) ^ 2)) := by
            have hcard : ((Finset.Ico 1 (2 * N)).card : ℝ) ≤ 2 * (N : ℝ) := by
              rw [Nat.card_Ico]; exact_mod_cast (by omega : 2 * N - 1 ≤ 2 * N)
            have hr_nn : 0 ≤ 768 / (δ ^ 4 * (N : ℝ) ^ 2) := by positivity
            exact mul_le_mul_of_nonneg_right hcard hr_nn
        _ = 1536 / (δ ^ 4 * (N : ℝ)) := by field_simp; ring
    linarith
  obtain ⟨S, hZS⟩ := exists_lt_of_exp_lt (p) (hp) Z 1 hEZ_lt
  refine ⟨S, ?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico 1 (2 * N),
        ((Dpos N p k 0 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
         (Dpos N p k 1 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
         (Dneg N p k 0 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
         (Dneg N p k 1 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4) :=
      Finset.sum_nonneg fun k _ => by positivity
    have hsq_lt : ((setA S).card - ∑ i, p i) ^ 2 / (δ * (N : ℝ)) ^ 2 < 1 := by
      dsimp only [Z] at hZS; linarith
    rw [div_lt_one (by positivity)] at hsq_lt
    have := sq_lt_sq.mp hsq_lt
    rwa [abs_of_pos hδN_pos] at this
  · intro k hk
    have hpow4_abs : ∀ x : ℝ, x ^ 4 / (δ * (N : ℝ) / 2) ^ 4 < 1 → |x| < δ * (N : ℝ) / 2 := by
      intro x hx
      rw [div_lt_one (by positivity)] at hx
      by_contra hge
      push Not at hge
      have h1 : (δ * (N : ℝ) / 2) ^ 2 ≤ x ^ 2 := by
        have := mul_le_mul hge hge (le_of_lt hδN2_pos) (abs_nonneg x)
        simpa [sq, abs_mul_abs_self] using this
      have h2 : (δ * (N : ℝ) / 2) ^ 4 ≤ x ^ 4 := by
        have := mul_le_mul h1 h1 (by positivity) (sq_nonneg x)
        linarith [show ((δ * (N : ℝ) / 2) ^ 2) * ((δ * (N : ℝ) / 2) ^ 2) = (δ * (N : ℝ) / 2) ^ 4 by ring,
                  show (x ^ 2) * (x ^ 2) = x ^ 4 by ring]
      linarith
    have hk_le :
        (Dpos N p k 0 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
        (Dpos N p k 1 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
        (Dneg N p k 0 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
        (Dneg N p k 1 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 < 1 := by
      have hsingle := Finset.single_le_sum (f := fun j =>
          (Dpos N p j 0 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
          (Dpos N p j 1 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
          (Dneg N p j 0 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 +
          (Dneg N p j 1 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4)
        (fun j _ => by positivity) hk
      have hcard_nn : 0 ≤ ((setA S).card - ∑ i, p i) ^ 2 / (δ * (N : ℝ)) ^ 2 := by positivity
      dsimp only [Z] at hZS
      linarith
    have nn1 : 0 ≤ (Dpos N p k 0 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 := by positivity
    have nn2 : 0 ≤ (Dpos N p k 1 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 := by positivity
    have nn3 : 0 ≤ (Dneg N p k 0 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 := by positivity
    have nn4 : 0 ≤ (Dneg N p k 1 S) ^ 4 / (δ * (N : ℝ) / 2) ^ 4 := by positivity
    exact ⟨hpow4_abs _ (by linarith), hpow4_abs _ (by linarith),
           hpow4_abs _ (by linarith), hpow4_abs _ (by linarith)⟩


lemma roundBound (N : ℕ) (p : Fin (2*N) → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (δ : ℝ) (hδ_pos : 0 < δ) (hN : 0 < N)
    (hnum : 2 / (δ ^ 2 * (N : ℝ)) + 1536 / (δ ^ 4 * (N : ℝ)) < 1)
    (C E : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hmass : |(∑ i, p i) - (N : ℝ)| ≤ E)
    (hbound : ∀ k : ℤ, meanOverlap N p k ≤ C) :
    (Erdos36.M N : ℝ) ≤ C + E + 2 * (δ * N) := by
  obtain ⟨S, hc, hshift_small⟩ := exists_good_conf N p hp δ hδ_pos hN hnum
  have hcard_lt : |((setA S).card : ℝ) - N| < δ * N + E :=
    lt_of_le_of_lt (abs_sub_le _ (∑ i, p i) _) (add_lt_add_of_lt_of_le hc hmass)
  obtain ⟨A', B', hdisj', hunion', hcard', hov_rebal⟩ :=
    rebalance_partition N (setA S) (setB S) (setA_disj_setB S) (setA_union_setB S)
  have hA'_sub : A' ⊆ Finset.Icc (1 : ℤ) (2 * N) := hunion' ▸ Finset.subset_union_left
  have hB'_sub : B' ⊆ Finset.Icc (1 : ℤ) (2 * N) := hunion' ▸ Finset.subset_union_right
  have hov_all : ∀ k : ℤ, (Erdos36.Overlap A' B' k : ℝ) ≤ (C + E + 2 * (δ * N)) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have hzero : Erdos36.Overlap A' B' 0 = 0 := by
        unfold Erdos36.Overlap
        rw [Finset.product_eq_sprod, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp heq
        rw [Finset.mem_product] at hp
        have : p.1 = p.2 := by dsimp at heq; omega
        exact Finset.disjoint_left.mp hdisj' hp.1 (this ▸ hp.2)
      rw [hzero, Nat.cast_zero]; positivity
    · by_cases hrange : 0 < k ∧ k < (2 * N : ℤ)
      · let kn : ℕ := k.toNat
        have hkn_eq : (kn : ℤ) = k := Int.toNat_of_nonneg (by omega)
        have hkn1 : 1 ≤ kn := by omega
        have hkn2 : kn < 2 * N := by omega
        have hkn_mem : kn ∈ Finset.Ico 1 (2 * N) := Finset.mem_Ico.mpr ⟨hkn1, hkn2⟩
        have hs := hshift_small kn hkn_mem
        have hsplit_eo : Dpos N p kn 0 S + Dpos N p kn 1 S =
            (Erdos36.Overlap (setA S) (setB S) (kn : ℤ) : ℝ) - meanOverlap N p (kn : ℤ) := by
          unfold Dpos Ipar
          have hcomp : ((Finset.range (2 * N - kn)).filter (fun b => (b / kn) % 2 = 1)) =
              (Finset.range (2 * N - kn)).filter (fun b => ¬ (b / kn) % 2 = 0) := by
            ext b; simp only [Finset.mem_filter]
            constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
          rw [hcomp, Finset.sum_filter_add_sum_filter_not]
          rw [overlap_setA_setB_pos S kn hkn1 hkn2, meanOverlap_pos_eq N p kn hkn1 hkn2,
              ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [Finset.mem_range] at hb
          have hlt : b + kn < 2 * N := by omega
          simp only [Ypos, dif_pos hlt]
        have hov_S : (Erdos36.Overlap (setA S) (setB S) k : ℝ) ≤
            C + δ * (N : ℝ) := by
          rw [← hkn_eq]
          have h1 : Dpos N p kn 0 S < δ * (N : ℝ) / 2 := (abs_lt.mp hs.1).2
          have h2 : Dpos N p kn 1 S < δ * (N : ℝ) / 2 := (abs_lt.mp hs.2.1).2
          have h3 : meanOverlap N p (kn : ℤ) ≤ C :=
            hbound (kn : ℤ)
          linarith
        have hrb := hov_rebal k
        linarith
      · by_cases hrange_neg : -(2 * N : ℤ) < k ∧ k < 0
        · let kn : ℕ := (-k).toNat
          have hkn_eq : -(kn : ℤ) = k := by
            have := Int.toNat_of_nonneg (by omega : 0 ≤ -k); dsimp [kn]; omega
          have hkn1 : 1 ≤ kn := by omega
          have hkn2 : kn < 2 * N := by omega
          have hkn_mem : kn ∈ Finset.Ico 1 (2 * N) := Finset.mem_Ico.mpr ⟨hkn1, hkn2⟩
          have hs := hshift_small kn hkn_mem
          have hsplit_eo : Dneg N p kn 0 S + Dneg N p kn 1 S =
              (Erdos36.Overlap (setA S) (setB S) (-(kn : ℤ)) : ℝ) - meanOverlap N p (-(kn : ℤ)) := by
            unfold Dneg Ipar
            have hcomp : ((Finset.range (2 * N - kn)).filter (fun b => (b / kn) % 2 = 1)) =
                (Finset.range (2 * N - kn)).filter (fun b => ¬ (b / kn) % 2 = 0) := by
              ext b; simp only [Finset.mem_filter]
              constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
            rw [hcomp, Finset.sum_filter_add_sum_filter_not]
            rw [overlap_setA_setB_neg S kn hkn1 hkn2, meanOverlap_neg_eq N p kn hkn1 hkn2,
                ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [Finset.mem_range] at hb
            have hlt : b + kn < 2 * N := by omega
            simp only [Yneg, dif_pos hlt]
          have hov_S : (Erdos36.Overlap (setA S) (setB S) k : ℝ) ≤
              C + δ * (N : ℝ) := by
            rw [← hkn_eq]
            have h1 : Dneg N p kn 0 S < δ * (N : ℝ) / 2 := (abs_lt.mp hs.2.2.1).2
            have h2 : Dneg N p kn 1 S < δ * (N : ℝ) / 2 := (abs_lt.mp hs.2.2.2).2
            have h3 : meanOverlap N p (-(kn : ℤ)) ≤ C :=
              hbound (-(kn : ℤ))
            linarith
          have hrb := hov_rebal k
          linarith
        · have hzero : Erdos36.Overlap A' B' k = 0 := by
            unfold Erdos36.Overlap
            rw [Finset.product_eq_sprod, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p hp heq
            rw [Finset.mem_product] at hp
            have hp1 := Finset.mem_Icc.mp (hA'_sub hp.1)
            have hp2 := Finset.mem_Icc.mp (hB'_sub hp.2)
            dsimp at heq
            omega
          rw [hzero, Nat.cast_zero]; positivity
  let K : ℕ := ⌊(C + E + 2 * (δ * N))⌋₊
  have hMax_le : Erdos36.MaxOverlap A' B' ≤ K := by
    unfold Erdos36.MaxOverlap
    exact ciSup_le fun k => Nat.le_floor (hov_all k)
  have hM_le : Erdos36.M N ≤ K := by
    have hmem : Erdos36.MaxOverlap A' B' ∈
        {Erdos36.MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
          (_disjoint : Disjoint A B)
          (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
          (_same_card : A.card = B.card)} :=
      ⟨A', B', hdisj', hunion', hcard', rfl⟩
    exact le_trans (Nat.sInf_le hmem) hMax_le
  calc (Erdos36.M N : ℝ) ≤ (K : ℝ) := by exact_mod_cast hM_le
    _ ≤ C + E + 2 * (δ * N) := Nat.floor_le (by positivity)

end Window36

namespace Window36

def cell (A : Finset ℤ) (L : ℕ) (i : ℤ) :=
  A ∩ Ioc (i * (L : ℤ)) ((i+1) * (L : ℤ))

def win (A : Finset ℤ) (L h : ℕ) (i : ℤ) :=
  (range h).biUnion fun r => cell A L (i+r)

lemma cell_sep {A : Finset ℤ} {L : ℕ} {i j : ℤ} (hne : i ≠ j) :
    Disjoint (cell A L i) (cell A L j) := by
  apply disjoint_left.mpr
  intro x hx hy
  have h := mem_Ioc.mp (mem_inter.mp hx).2
  have g := mem_Ioc.mp (mem_inter.mp hy).2
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact (not_lt_of_ge (h.2.trans (mul_le_mul_of_nonneg_right
      (show i+1 ≤ j by omega) (by positivity)))) g.1
  · exact (not_lt_of_ge (g.2.trans (mul_le_mul_of_nonneg_right
      (show j+1 ≤ i by omega) (by positivity)))) h.1

lemma win_card (A : Finset ℤ) (L h : ℕ) (i : ℤ) :
    (win A L h i).card = ∑ r ∈ range h, (cell A L (i+r)).card := by
  apply card_biUnion
  intro r _ s _ hrs
  exact cell_sep (by omega)

lemma win_mem {A : Finset ℤ} {L h : ℕ} {x i : ℤ} (hx : x ∈ win A L h i) :
    x ∈ A ∧ i*L < x ∧ x ≤ (i+h)*L := by
  obtain ⟨r,hr,hrx⟩ := mem_biUnion.mp hx
  obtain ⟨hxA,hx'⟩ := mem_inter.mp hrx
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hx'
  have hr' := mem_range.mp hr
  refine ⟨hxA, lt_of_le_of_lt ?_ hlo, hhi.trans ?_⟩ <;>
    apply mul_le_mul_of_nonneg_right _ (by positivity) <;> omega

lemma win_total {A B : Finset ℤ} (hd : Disjoint A B) (L h : ℕ) (i : ℤ) :
    (win A L h i).card + (win B L h i).card ≤ h * L := by
  have hs : win A L h i ∪ win B L h i ⊆ Ioc (i*L) ((i+h)*L) := by
    intro x hx
    rcases mem_union.mp hx with h|h <;> exact mem_Ioc.mpr (win_mem h).2
  have hdis : Disjoint (win A L h i) (win B L h i) :=
    disjoint_left.mpr fun _ ha hb => disjoint_left.mp hd (win_mem ha).1 (win_mem hb).1
  have := card_le_card hs
  rw [card_union_of_disjoint hdis, Int.card_Ioc, add_mul, add_sub_cancel_left,
    ← Nat.cast_mul, Int.toNat_natCast] at this
  exact this

lemma slice_mass {A : Finset ℤ} {N L : ℕ} (hL : 0 < L)
    (ha : A ⊆ Icc (1 : ℤ) (2 * (↑(N*L) : ℤ))) (r : ℕ) :
    A.card ≤ (∑ i : Fin (2*N), (cell A L (↑i.val+r)).card) + r*L := by
  let F (i : Fin (2*N)) := cell A L (↑i.val+r)
  have hl : (0 : ℤ) < L := by omega
  have hs : A ⊆ (univ.biUnion F) ∪ Ioc 0 (↑r*↑L : ℤ) := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_Icc.mp (ha hx)
    by_cases h : x ≤ (r:ℤ)*L
    · exact mem_union_right _ (mem_Ioc.mpr ⟨h1,h⟩)
    let j := (x-1)/(L:ℤ)
    have hlow : (r:ℤ) ≤ j := (Int.le_ediv_iff_mul_le hl).mpr (by omega)
    have hhi : j < 2*(N:ℤ) := (Int.ediv_lt_iff_lt_mul hl).mpr (by
      rw [mul_assoc, ← Nat.cast_mul]; omega)
    let i : Fin (2*N) := ⟨(j-r).toNat, by omega⟩
    have hv : (i.val:ℤ)+r = j := by dsimp [i]; omega
    refine mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,?_⟩)
    unfold F
    rw [hv]
    exact mem_inter.mpr ⟨hx,mem_Ioc.mpr ⟨by
      have := Int.ediv_mul_le (x-1) hl.ne'
      unfold j; omega, by
      have := Int.lt_ediv_add_one_mul_self (x-1) hl
      unfold j; omega⟩⟩
  have hp := (card_le_card hs).trans (card_union_le _ _)
  rw [Int.card_Ioc, sub_zero, ← Nat.cast_mul, Int.toNat_natCast] at hp
  exact hp.trans (Nat.add_le_add_right card_biUnion_le _)

lemma slice_pairs (A B : Finset ℤ) (N L h r : ℕ) (k : ℤ) :
    ∑ i : Fin (2*N), (cell A L (↑i.val+r)).card * (win B L h (↑i.val-k)).card ≤
      (h+1)*L * Erdos36.MaxOverlap A B := by
  let F (i : Fin (2*N)) := cell A L (↑i.val+r) ×ˢ win B L h (↑i.val-k)
  let D := Ioc ((k+r-h)*L) ((k+r+1)*L)
  let G (d : ℤ) := (A.product B).filter fun z => z.1 - z.2 = d
  have hdis : (↑(univ : Finset (Fin (2*N))) : Set (Fin (2*N))).PairwiseDisjoint F := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun z hz hz' => ?_
    have hne : (i.val:ℤ)+r ≠ (j.val:ℤ)+r := by
      intro he; apply hij; exact Fin.ext (by omega)
    exact disjoint_left.mp (cell_sep (A:=A) (L:=L) hne)
      (mem_product.mp hz).1 (mem_product.mp hz').1
  have hs : univ.biUnion F ⊆ D.biUnion G := by
    intro z hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp hi
    obtain ⟨hx,hxa⟩ := mem_inter.mp ha
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hxa
    obtain ⟨hy,hyl,hyu⟩ := win_mem hb
    refine mem_biUnion.mpr ⟨z.1-z.2,mem_Ioc.mpr ⟨?_,?_⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩
    · linarith
    · linarith
  have hd : D.card = (h+1)*L := by
    unfold D
    rw [Int.card_Ioc,
      show (k+r+1)*(L:ℤ)-(k+r-h)*L = ↑((h+1)*L) by push_cast; ring,
      Int.toNat_natCast]
  calc
    _ = (univ.biUnion F).card := by rw [card_biUnion hdis]; simp [F]
    _ ≤ (D.biUnion G).card := card_le_card hs
    _ ≤ ∑ d ∈ D, (G d).card := card_biUnion_le
    _ ≤ ∑ _d ∈ D, Erdos36.MaxOverlap A B := sum_le_sum fun d _ => le_ciSup (OL.bOv A B) d
    _ = _ := by rw [sum_const, hd, smul_eq_mul]

noncomputable def density (A : Finset ℤ) (L h : ℕ) (i : ℤ) :=
  ((win A L h i).card : ℝ) / (h*L : ℝ)

lemma density_total {A B : Finset ℤ} (hd : Disjoint A B) {L h : ℕ}
    (hL : 0 < L) (hh : 0 < h) (i : ℤ) :
    density A L h i + density B L h i ≤ 1 := by
  unfold density
  rw [← add_div, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast win_total hd L h i

lemma density_nn (A : Finset ℤ) (L h : ℕ) (i : ℤ) : 0 ≤ density A L h i := by
  unfold density
  positivity

lemma win_mass {A : Finset ℤ} {N L h : ℕ} (hL : 0 < L) (hh : 0 < h)
    (ha : A ⊆ Icc (1 : ℤ) (2 * (↑(N*L) : ℤ))) (hc : A.card = N*L) :
    (N:ℝ) - h ≤ ∑ i : Fin (2*N), density A L h i.val := by
  have hb : h * (N*L) ≤ (∑ i : Fin (2*N), (win A L h i.val).card) + h*(h*L) := by
    simp_rw [win_card]
    rw [sum_comm]
    have hb := sum_le_sum (s:=range h)
      (f:=fun _ => N*L)
      (g:=fun r : ℕ => (∑ i : Fin (2*N), (cell A L (↑i.val+r)).card) + h*L)
      (fun r hr => by
        rw [← hc]
        exact (slice_mass hL ha r).trans (Nat.add_le_add_left (Nat.mul_le_mul_right L
          (mem_range.mp hr).le) _))
    simpa only [sum_add_distrib,sum_const,card_range,smul_eq_mul] using hb
  have hr : (h:ℝ) * (N*L:ℝ) ≤ (∑ i : Fin (2*N), ((win A L h i.val).card:ℝ)) +
      h * (h*L:ℝ) := by exact_mod_cast hb
  unfold density
  rw [← sum_div, le_div_iff₀ (by positivity)]
  linarith

lemma win_pairs (A B : Finset ℤ) (N : ℕ) {L h : ℕ} (hL : 0 < L) (hh : 0 < h) (k : ℤ) :
    ∑ i : Fin (2*N), density A L h i.val * density B L h (↑i.val-k) ≤
      (1 + 1/(h:ℝ)) * (Erdos36.MaxOverlap A B : ℝ) / L := by
  have hb : (∑ i : Fin (2*N), (win A L h i.val).card * (win B L h (↑i.val-k)).card)
      ≤ h * ((h+1)*L * Erdos36.MaxOverlap A B) := by
    simp_rw [show ∀ i, (win A L h i).card = _ from win_card A L h, sum_mul]
    rw [sum_comm]
    simpa only [sum_const,card_range,smul_eq_mul] using
      sum_le_sum (s:=range h) (fun r _ => slice_pairs A B N L h r k)
  have hr : (∑ i : Fin (2*N), ((win A L h i.val).card:ℝ) * (win B L h (↑i.val-k)).card)
      ≤ (h:ℝ) * (((h:ℝ)+1)*L * Erdos36.MaxOverlap A B) := by exact_mod_cast hb
  unfold density
  simp_rw [div_mul_div_comm]
  rw [← sum_div, div_le_iff₀ (by positivity)]
  apply hr.trans
  apply le_of_eq
  field_simp

end Window36

namespace Window36


lemma win_move (A : Finset ℤ) (L h : ℕ) (i : ℤ) :
    (win A L h i).card + (cell A L (i+h)).card =
      (win A L h (i+1)).card + (cell A L i).card := by
  rw [win_card,win_card,← sum_range_succ (fun r : ℕ => (cell A L (i+r)).card) h,
      sum_range_succ']
  simp only [Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [add_comm (r:ℤ),add_assoc]

lemma cell_small (A : Finset ℤ) (L : ℕ) (i : ℤ) : (cell A L i).card ≤ L := by
  apply le_trans (card_le_card (inter_subset_right (s₁ := A)))
  rw [Int.card_Ioc,add_mul,one_mul,add_sub_cancel_left,Int.toNat_natCast]

lemma variation (A : Finset ℤ) {L h : ℕ} (hL : 0 < L) (hh : 0 < h) (i : ℤ) :
    |(1-density A L h i)*h - (1-density A L h (i+1))*h| ≤ 1 := by
  have hv : ((win A L h i).card:ℝ) + (cell A L (i+h)).card =
      (win A L h (i+1)).card + ((cell A L i).card:ℝ) := by exact_mod_cast win_move A L h i
  have h1 : ((cell A L i).card:ℝ) ≤ L := by exact_mod_cast cell_small A L i
  have h2 : ((cell A L (i+h)).card:ℝ) ≤ L := by exact_mod_cast cell_small A L (i+h)
  have h3 : (0:ℝ) ≤ (cell A L i).card := by positivity
  have h4 : (0:ℝ) ≤ (cell A L (i+h)).card := by positivity
  unfold density
  rw [abs_le]
  constructor <;> field_simp <;> linarith

/-- Group the fine pairs into sliding windows, and take the complement
of the B density so every missing column is charged just once. -/
lemma compressed (N L h : ℕ) (hL : 0 < L) (hh : 0 < h) :
    ∃ p : Fin (2*N) → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
      |(∑ i, p i) - N| ≤ h ∧
      (∀ i j : Fin (2*N), j.val = i.val + 1 → |p i * h - p j * h| ≤ 1) ∧
      ∀ k, meanOverlap N p k ≤
        (1 + 1/(h:ℝ)) * (Erdos36.M (N*L) : ℝ) / L + 2 * h := by
  obtain ⟨A,B,hd,hu,hc,he⟩ := OL.emp (N*L)
  have hab := card_union_of_disjoint hd
  rw [hu,Int.card_Icc] at hab
  have ha : A.card = N*L := by omega
  have hb := hc.symm.trans ha
  have hma := win_mass hL hh (show A ⊆ _ from hu ▸ subset_union_left (s₂ := B)) ha
  have hmb := win_mass hL hh (show B ⊆ _ from hu ▸ subset_union_right (s₁ := A)) hb
  let p := fun i : Fin (2*N) => 1 - density B L h i.val
  have hp : ∀ i, density A L h i.val ≤ p i := fun i => by
    dsimp [p]
    linarith [density_total hd hL hh i.val]
  have hp' : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i =>
    ⟨(density_nn _ _ _ _).trans (hp i), sub_le_self _ (density_nn _ _ _ _)⟩
  have hm : ∑ i, p i ≤ (N:ℝ)+h := by
    dsimp [p]
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    push_cast
    linarith
  refine ⟨p,hp',abs_le.mpr ⟨?_,by linarith⟩,?_,?_⟩
  · linarith [hma.trans (sum_le_sum (s:=univ) (fun i _ => hp i))]
  · intro i j hij
    dsimp [p]
    rw [hij,Nat.cast_add,Nat.cast_one]
    exact variation B hL hh i.val
  intro k
  rw [← he]
  let a := fun i : Fin (2*N) => density A L h i.val
  let b := fun i : Fin (2*N) => density B L h (↑i.val-k)
  calc
    _ ≤ ∑ i, (a i * b i + (p i-a i)) := by
      unfold meanOverlap
      refine sum_le_sum fun i _ => ?_
      have hdif : 0 ≤ p i - a i := sub_nonneg.mpr (hp i)
      split
      next hi =>
        have he' : 1 - p ⟨((i.val:ℤ)-k).toNat,by omega⟩ = b i := by
          simp only [p,b,Int.toNat_of_nonneg hi.1,sub_sub_cancel]
        rw [he']
        have hbi : b i ≤ 1 := by
          rw [← he']
          exact sub_le_self _ (hp' _).1
        nlinarith [mul_nonneg hdif (sub_nonneg.mpr hbi)]
      next =>
        exact add_nonneg (mul_nonneg (density_nn _ _ _ _) (density_nn _ _ _ _)) hdif
    _ ≤ _ := by
      rw [sum_add_distrib,sum_sub_distrib]
      exact add_le_add (win_pairs A B N hL hh k) (by unfold a; linarith)

lemma compare (N h : ℕ) (hN : 0 < N) (hh : 0 < h) (δ : ℝ) (hδ : 0 < δ)
    (hnum : 2 / (δ ^ 2 * (N : ℝ)) + 1536 / (δ ^ 4 * (N : ℝ)) < 1) :
    Erdos36.MinOverlapQuotient N ≤ (1 + 1/(h:ℝ)) * OL.limit + 3*h/(N:ℝ) + 2*δ := by
  have ht : Tendsto (fun L : ℕ => N * L) atTop atTop :=
    tendsto_atTop_mono (fun L => Nat.le_mul_of_pos_left L hN) tendsto_id
  have ht' := (((OL.tLm.comp ht).const_mul (1 + 1/(h:ℝ))).add_const
    (3*h/(N:ℝ))).add_const (2*δ)
  refine ge_of_tendsto ht' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  obtain ⟨p,hp,hm,_,hk⟩ := compressed N L h hL hh
  have hbound := roundBound N p hp δ hδ hN hnum _ _ (by positivity) (by positivity) hm hk
  change Erdos36.MinOverlapQuotient N ≤ (1+1/(h:ℝ)) * Erdos36.MinOverlapQuotient (N*L) + _ + _
  unfold Erdos36.MinOverlapQuotient
  rw [div_le_iff₀ (by positivity)]
  push_cast
  apply hbound.trans
  apply le_of_eq
  field_simp
  ring

lemma limit_small : OL.limit ≤ 1 := by
  apply le_trans (csInf_le OL.lBd ⟨1,by decide,rfl⟩)
  simp [Erdos36.MinOverlapQuotient,Erdos36.M_one]

/-- A uniform effective error, with no assumptions about an extremizer. -/
lemma rate (N h : ℕ) (hh : 1 ≤ h) (hN : 2048*h^4 ≤ N) :
    OL.limit ≤ Erdos36.MinOverlapQuotient N ∧ Erdos36.MinOverlapQuotient N ≤ OL.limit + 6/(h:ℝ) := by
  have hh' : 0 < h := hh
  have hN' : 0 < N := lt_of_lt_of_le (by positivity) hN
  refine ⟨csInf_le OL.lBd ⟨N,hN',rfl⟩,?_⟩
  have hr : 2048*(h:ℝ)^4 ≤ N := by exact_mod_cast hN
  have h2 : (h:ℝ)^2 ≤ (h:ℝ)^4 :=
    pow_le_pow_right₀ (by exact_mod_cast hh) (by decide)
  have hn : 2 / ((1/(h:ℝ)) ^ 2 * N) + 1536 / ((1/(h:ℝ)) ^ 4 * N) < 1 := by
    field_simp
    linarith [pow_pos (show (0:ℝ)<h by positivity) 4]
  apply (compare N h hN' hh' _ (by positivity) hn).trans
  have h3 : (3:ℝ)*h/N ≤ 3/h := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_nonneg (show (0:ℝ) ≤ h by positivity) 4]
  have hc := mul_le_mul_of_nonneg_left limit_small (show 0 ≤ 1/(h:ℝ) by positivity)
  simp only [div_eq_mul_inv] at hc h3 ⊢; linarith

end Window36

namespace Window36

variable {N L : ℕ}

noncomputable def padded (p : Fin (2*N) → ℝ) (x : ℤ) : ℝ :=
  if hx : 0 ≤ x ∧ x < (2*N:ℤ) then 1 - p ⟨x.toNat,by omega⟩ else 0

lemma mean_as (p : Fin (2*N) → ℝ) (k : ℤ) :
    meanOverlap N p k = ∑ i : Fin (2*N), p i * padded p (i.val - k) := by
  unfold meanOverlap padded
  apply sum_congr rfl
  intro i _
  split <;> simp

lemma reindex (hL : 0 < L) (f : Fin (2*(N*L)) → ℝ) :
    ∑ x, f x = ∑ r : Fin L, ∑ i : Fin (2*N), f ⟨i.val*L+r.val,by
      rw [← mul_assoc]
      have := Nat.mul_le_mul_right L i.isLt
      rw [Nat.succ_mul] at this
      omega⟩ := by
  symm
  rw [← Fintype.sum_prod_type']
  refine sum_bij (fun x _ => ⟨x.2.val*L+x.1.val,?_⟩) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · rw [← mul_assoc]
    have := Nat.mul_le_mul_right L x.2.isLt
    rw [Nat.succ_mul] at this
    omega
  · rintro ⟨r,i⟩ _ ⟨s,j⟩ _ he
    have hy := congrArg Fin.val he
    change i.val*L+r.val = j.val*L+s.val at hy
    have hi : i = j := by
      apply Fin.ext
      apply_fun (· / L) at hy
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt r.isLt,
        Nat.add_comm (j.val*L), Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt s.isLt,
        zero_add, zero_add] at hy
    subst j
    simp only [Prod.mk.injEq, and_true]
    exact Fin.ext (Nat.add_left_cancel hy)
  · intro y _
    have hy : y.val < 2*N*L := by rw [mul_assoc]; exact y.isLt
    refine ⟨(⟨y.val%L,Nat.mod_lt _ hL⟩,⟨y.val/L,(Nat.div_lt_iff_lt_mul hL).mpr hy⟩),
      mem_univ _,Fin.ext ?_⟩
    exact Nat.div_add_mod' y.val L

noncomputable def replicateP (p : Fin (2*N) → ℝ) (hL : 0 < L)
    (x : Fin (2*(N*L))) : ℝ :=
  p ⟨x.val/L,(Nat.div_lt_iff_lt_mul hL).mpr (by rw [mul_assoc]; exact x.isLt)⟩

lemma lift_pad (p : Fin (2*N) → ℝ) (hL : 0 < L) (x : ℤ) :
    padded (replicateP p hL) x = padded p (x/L) := by
  have hl : (0:ℤ) < L := by exact_mod_cast hL
  have hg : (0 ≤ x/(L:ℤ) ∧ x/L < (2*N:ℤ)) ↔ (0 ≤ x ∧ x < 2*(↑(N*L):ℤ)) := by
    rw [Int.le_ediv_iff_mul_le hl, zero_mul, Int.ediv_lt_iff_lt_mul hl,
      mul_assoc, Nat.cast_mul]
  unfold padded
  by_cases hx : 0 ≤ x ∧ x < 2*(↑(N*L):ℤ)
  · rw [dif_pos hx,dif_pos (hg.mpr hx)]
    congr 1
    unfold replicateP
    congr 1
    apply Fin.ext
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_ediv,Int.toNat_of_nonneg hx.1,Int.toNat_of_nonneg (hg.mpr hx).1]
  · rw [dif_neg hx,dif_neg (mt hg.mp hx)]

lemma lift_mean (p : Fin (2*N) → ℝ) (hL : 0 < L)
    (C : ℝ) (hf : ∀ d, meanOverlap N p d ≤ C) (k : ℤ) :
    meanOverlap (N*L) (replicateP p hL) k ≤ L*C := by
  have hl : (0:ℤ) < L := by exact_mod_cast hL
  rw [mean_as, reindex hL]
  apply le_trans _ (show ∑ _r : Fin L, C ≤ (L:ℝ)*C by simp)
  apply sum_le_sum
  intro r _
  apply le_trans _ (hf (-(((r.val:ℤ)-k)/L)))
  rw [mean_as]
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  rw [lift_pad]
  congr 1
  · unfold replicateP
    congr 1
    apply Fin.ext
    dsimp
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt r.isLt,zero_add]
  · congr 1
    push_cast
    rw [add_sub_assoc,add_comm, Int.add_mul_ediv_right _ _ hl.ne',sub_neg_eq_add,add_comm]

lemma lift_mass (p : Fin (2*N) → ℝ) (hL : 0 < L) :
    ∑ x, replicateP p hL x = L * ∑ i, p i := by
  rw [reindex hL]
  trans ∑ _r : Fin L, ∑ i, p i
  · refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
    unfold replicateP
    congr 1
    apply Fin.ext
    dsimp
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt r.isLt,zero_add]
  · simp


lemma limit_frac (hN : 0 < N) (p : Fin (2*N) → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ k, meanOverlap N p k ≤ C) :
    OL.limit * N ≤ C + |(∑ i, p i) - N| := by
  by_contra! h
  let δ := (OL.limit * N - (C + |(∑ i, p i) - N|)) / (4 * (N : ℝ))
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by positivity)
  have he : δ * (4 * (N:ℝ)) = OL.limit * N - (C + |(∑ i, p i) - N|) :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt (2/δ^2 + 1536/δ^4)
  have hl : 0 < L := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < _) hL
  have hnl := Nat.mul_pos hN hl
  have hn : 2 / (δ ^ 2 * (↑(N*L):ℝ)) + 1536 / (δ ^ 4 * (↑(N*L):ℝ)) < 1 := by
    rw [← div_div, ← div_div, ← add_div, div_lt_one (by positivity)]
    exact hL.trans_le (by exact_mod_cast Nat.le_mul_of_pos_left L hN)
  have hma : |(∑ i, replicateP p hl i) - ↑(N*L)| ≤ (L:ℝ) * |(∑ i, p i) - N| := by
    rw [lift_mass, Nat.cast_mul, mul_comm (N:ℝ), ← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ)<L)]
  have hr := roundBound (N*L) (replicateP p hl) (fun x => hp _) δ hδ hnl hn
    (L*C) _ (by positivity) (by positivity) hma (lift_mean p hl C hf)
  have hb : OL.limit ≤ Erdos36.MinOverlapQuotient (N*L) :=
    csInf_le OL.lBd ⟨_,hnl,rfl⟩
  rw [Erdos36.MinOverlapQuotient, le_div_iff₀ (by positivity)] at hb
  have hc := hb.trans hr
  rw [Nat.cast_mul] at hc
  have he' := congrArg (fun x : ℝ => x * L) he
  linarith [mul_pos (mul_pos hδ (show (0:ℝ)<N by positivity)) (show (0:ℝ)<L by positivity)]

end Window36

namespace Window36

/-- Quantized paths of heights 0 through h, with steps −1, 0, 1. -/
abbrev PathH (N h : ℕ) := Fin (2*N) → Fin (h+1)

variable {N h : ℕ}

def walks (N h : ℕ) : Finset (PathH N h) :=
  univ.filter fun a => ∀ i j, j.val = i.val + 1 →
    (a i).val ≤ (a j).val + 1 ∧ (a j).val ≤ (a i).val + 1

lemma walks_ne (N h : ℕ) : (walks N h).Nonempty := by
  exact ⟨fun _ => 0, by simp [walks]⟩

def levels (a : PathH N h) (i : Fin (2*N)) : ℚ := (a i).val / (h:ℚ)

def lags (N : ℕ) := Icc (-(2*(N:ℤ))) (2*(N:ℤ))
lemma lags_ne (N : ℕ) : (lags N).Nonempty := ⟨0, mem_Icc.mpr (by omega)⟩

def flux (a : PathH N h) (k : ℤ) : ℚ :=
  ∑ i : Fin (2*N), if hi : 0 ≤ (i.val:ℤ)-k ∧ (i.val:ℤ)-k < 2*N then
    levels a i * (1 - levels a ⟨((i.val:ℤ)-k).toNat,by omega⟩) else 0

def price (a : PathH N h) : ℚ :=
  (lags N).sup' (lags_ne N) (flux a) + |(∑ i, levels a i) - N|

def stepValue (N h : ℕ) : ℚ :=
  (walks N h).inf' (walks_ne N h) price / N

def approxValue (j : ℕ) := stepValue ((2^j)^2) (2^j)

def increment (j : ℕ) := approxValue (j+1) - approxValue j

noncomputable def valR (a : PathH N h) (i : Fin (2*N)) : ℝ := levels a i

lemma flux_cast (a : PathH N h) (k : ℤ) :
    (flux a k : ℝ) = meanOverlap N (valR a) k := by
  unfold flux meanOverlap
  rw [Rat.cast_sum]
  apply sum_congr rfl
  intro i _
  split <;> simp [valR]

lemma mass_cast (a : PathH N h) :
    (↑|(∑ i, levels a i) - N| : ℝ) = |(∑ i, valR a i) - N| := by
  simp [valR]

lemma bounded_level (a : PathH N h) (hh : 0 < h) (i : Fin (2*N)) :
    0 ≤ valR a i ∧ valR a i ≤ 1 := by
  simp only [valR,levels,Rat.cast_div,Rat.cast_natCast]
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast Nat.le_of_lt_succ (a i).isLt

lemma price_lower (hN : 0 < N) (hh : 0 < h) (a : PathH N h) :
    OL.limit * N ≤ (price a : ℝ) := by
  unfold price
  rw [Rat.cast_add,mass_cast]
  have hzero : (0:ℝ) ≤ ↑((lags N).sup' (lags_ne N) (flux a)) := by
    apply le_trans _ (Rat.cast_le.mpr (le_sup' (flux a) (show (0:ℤ) ∈ lags N from
      mem_Icc.mpr (by omega))))
    rw [flux_cast]
    apply sum_nonneg
    intro i _
    split
    · exact mul_nonneg (bounded_level a hh _).1 (sub_nonneg.mpr (bounded_level a hh _).2)
    · exact le_rfl
  apply limit_frac hN _ (bounded_level a hh) _ hzero
  intro k
  by_cases hk : k ∈ lags N
  · rw [← flux_cast]
    exact Rat.cast_le.mpr (le_sup' (flux a) hk)
  · apply le_trans _ hzero
    change (∑ i : Fin (2*N), _) ≤ _
    apply le_of_eq
    refine sum_eq_zero fun i _ => ?_
    rw [lags,mem_Icc] at hk
    split <;> first | omega | rfl

lemma value_lower (hN : 0 < N) (hh : 0 < h) :
    OL.limit ≤ (stepValue N h : ℝ) := by
  unfold stepValue
  obtain ⟨a,_,he⟩ := exists_mem_eq_inf' (walks_ne N h) price
  rw [he,Rat.cast_div,Rat.cast_natCast,le_div_iff₀ (by positivity)]
  exact price_lower hN hh a

lemma quantize (hh : 0 < h) (p : Fin (2*N) → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hv : ∀ i j : Fin (2*N), j.val = i.val + 1 → |p i * h - p j * h| ≤ 1) :
    ∃ a ∈ walks N h, ∀ i, valR a i ≤ p i ∧ p i ≤ valR a i + 1 / h := by
  let a : PathH N h := fun i => ⟨⌊p i * h⌋₊, Nat.lt_succ_of_le
    (Nat.floor_le_of_le (by exact mul_le_of_le_one_left (by positivity) (hp i).2))⟩
  have ha (i : Fin (2*N)) :
      ((a i).val:ℝ) ≤ p i*h ∧ p i*h < ((a i).val:ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg (hp i).1 (by positivity)),Nat.lt_floor_add_one _⟩
  refine ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · intro i j hij
    have hb := abs_le.mp (hv i j hij)
    have h1 : ((a i).val:ℝ) < (a j).val + 2 := by linarith [ha i,ha j]
    have h2 : ((a j).val:ℝ) < (a i).val + 2 := by linarith [ha i,ha j]
    norm_cast at h1 h2
    omega
  · intro i
    simp only [valR,levels,Rat.cast_div,Rat.cast_natCast]
    rw [← add_div,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    exact ⟨(ha i).1,(ha i).2.le⟩


lemma price_upper (hh : 0 < h) (a : PathH N h) (p : Fin (2*N) → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ha : ∀ i, valR a i ≤ p i ∧ p i ≤ valR a i + 1 / h)
    (hm : |(∑ i, p i) - N| ≤ h)
    (C : ℝ) (hc : ∀ k, meanOverlap N p k ≤ C) :
    (price a : ℝ) ≤ C + h + 4*(N:ℝ)/h := by
  have err : (∑ _i : Fin (2*N), 1 / (h:ℝ)) = 2*N/(h:ℝ) := by
    simp [div_eq_mul_inv]
  have h1 := sum_le_sum (s:=univ) (fun i _ => (ha i).1)
  have h2 := sum_le_sum (s:=univ) (fun i _ => (ha i).2)
  rw [sum_add_distrib,err] at h2
  have h3 : |(∑ i, valR a i) - N| ≤ h + 2*N/(h:ℝ) := by
    obtain ⟨ha',hb'⟩ := abs_le.mp hm
    exact abs_le.mpr ⟨by linarith,by linarith [show (0:ℝ) ≤ 2*N/(h:ℝ) by positivity]⟩
  unfold price
  obtain ⟨k,_,he⟩ := exists_mem_eq_sup' (lags_ne N) (flux a)
  rw [he,Rat.cast_add,flux_cast,mass_cast]
  have h4 : meanOverlap N (valR a) k ≤ meanOverlap N p k + 2*N/(h:ℝ) := by
    rw [← err]
    unfold meanOverlap
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    next hi =>
      let j : Fin (2*N) := ⟨((i.val:ℤ)-k).toNat,by omega⟩
      calc
        _ ≤ p i * (1 - valR a j) := mul_le_mul_of_nonneg_right (ha i).1
          (sub_nonneg.mpr (bounded_level a hh j).2)
        _ ≤ p i * (1 - p j) + 1 / h := by
          nlinarith [mul_le_mul_of_nonneg_left (ha j).2 (hp i).1,
            mul_le_of_le_one_left (show (0:ℝ) ≤ 1 / h by positivity) (hp i).2]
    next => simp
  simp only [div_eq_mul_inv] at h3 h4 ⊢
  linarith [hc k]

lemma value_upper (hN : 0 < N) (hh : 0 < h) :
    (stepValue N h : ℝ) ≤ (1 + 1/(h:ℝ))*OL.limit + 3*h/(N:ℝ) + 4/(h:ℝ) := by
  have ht : Tendsto (fun L : ℕ => N * L) atTop atTop :=
    tendsto_atTop_mono (fun L => Nat.le_mul_of_pos_left L hN) tendsto_id
  have ht' := (((OL.tLm.comp ht).const_mul (1 + 1/(h:ℝ))).add_const
    (3*h/(N:ℝ))).add_const (4/(h:ℝ))
  refine ge_of_tendsto ht' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  obtain ⟨p,hp,hm,hv,hk⟩ := compressed N L h hL hh
  obtain ⟨a,ha,hq⟩ := quantize hh p hp hv
  have hbound := price_upper hh a p hp hq hm _ hk
  change (stepValue N h : ℝ) ≤ (1+1/(h:ℝ)) * Erdos36.MinOverlapQuotient (N*L) + _ + _
  unfold stepValue Erdos36.MinOverlapQuotient
  rw [Rat.cast_div,Rat.cast_natCast,div_le_iff₀ (by positivity)]
  push_cast
  refine (Rat.cast_le.mpr (inf'_le price ha)).trans (hbound.trans ?_)
  apply le_of_eq
  field_simp
  ring

lemma certificate (j : ℕ) :
    OL.limit ≤ (approxValue j : ℝ) ∧ (approxValue j : ℝ) ≤ OL.limit + 8 / (2:ℝ)^j := by
  unfold approxValue
  refine ⟨value_lower (by positivity) (by positivity),
    (value_upper (by positivity) (by positivity)).trans ?_⟩
  push_cast
  have h := mul_le_mul_of_nonneg_left limit_small
    (show 0 ≤ 1 / (2:ℝ)^j by positivity)
  have e : (3:ℝ)*2^j/(2^j)^2 = 3/2^j := by field_simp
  rw [e]
  simp only [div_eq_mul_inv] at h ⊢
  linarith

end Window36

namespace Window36

lemma seriesFormula : (approxValue 0 : ℝ) + ∑' j : ℕ, (increment j : ℝ) = OL.limit := by
  have err (j : ℕ) : (approxValue j : ℝ) ≤ OL.limit + 8 * (1 / 2 : ℝ)^j := by
    simpa only [one_div,one_mul,inv_pow,div_eq_mul_inv] using (certificate j).2
  have hs : Summable (fun j : ℕ => (increment j : ℝ)) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 8) ?_
    intro j
    rw [Real.norm_eq_abs,increment,Rat.cast_sub,abs_le]
    have h' := err (j+1)
    rw [pow_succ] at h'
    constructor <;> linarith [(certificate j).1,(certificate (j+1)).1,err j,
      pow_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) j]
  have ht : Tendsto (fun j : ℕ => (approxValue j : ℝ)) atTop (𝓝 OL.limit) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
    have hu : Tendsto (fun j : ℕ => OL.limit + 8 * (1/2:ℝ)^j) atTop (𝓝 OL.limit) := by
      simpa using (h0.const_mul 8).const_add OL.limit
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun i => (certificate i).1) err
  have hsum := hs.hasSum.tendsto_sum_nat
  have he (n : ℕ) : ∑ i ∈ range n, (increment i : ℝ) =
      (approxValue n : ℝ) - approxValue 0 := by
    simp only [increment,Rat.cast_sub]
    exact sum_range_sub (fun i => (approxValue i : ℝ)) n
  simp only [he] at hsum
  rw [tendsto_nhds_unique hsum (ht.sub_const (approxValue 0:ℝ))]
  ring

end Window36

noncomputable def OMA.answer : ℝ :=
  (Window36.approxValue 0 : ℝ) + ∑' j : ℕ, (Window36.increment j : ℝ)

theorem OMA.solution : Erdos36.erdos_36.answer = OMA.answer →
    type_of% @Erdos36.erdos_36 := by
  intro ha
  rw [ha,OMA.answer,Window36.seriesFormula]
  exact OL.tLm
