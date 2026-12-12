import FormalConjectures.ErdosProblems.«876»

/-!
# A convergent series and a block lower bound for the reciprocal-sum constant

For each n start with state {0}, and scan a = 1,...,n. A state B is a
subset of {0,...,n}. There is an unchanged transition of weight 1.
When a ∉ B there is a second transition of weight X^(n!/a) to
B ∪ ((a+B) ∩ [0,n]). Let D(n) be the degree of the sum of the products
of the transition weights over paths. Then the requested constant is

    ∑_{n≥0} ( D(n+1)/(n+1)! − D(n)/n! ).

The series has nonnegative rational terms. The coefficient theorem below
identifies all possible exponents. A doubling extension realizes a larger
or equal infinite mass above every finite certificate. The uniform finite
bound from the merged formalization of Erdős (1962) supplies convergence.

The last section proves a separate numerical consequence for this constant.
Packing arithmetic blocks above the current total preserves the required
missing differences. Two such blocks following the initial certificate
give a strict lower bound of 2.0649402. No rate for the series is claimed.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6c8579ee56d9bb398bcfc5e52273ca97e416faa/proofs/Erdos876.erdos_876.variants.recip_sum_lt.lean
-- The finite bound follows P. Erdős, Some remarks on number theory III (1962), Theorem II.
-- Only the declarations through finset_bound are needed. Names are qualified below.

open Finset

namespace OMAE876
open Classical

noncomputable def F (A : Set ℕ) (x : ℕ) : Finset ℕ := (Icc 1 x).filter (· ∈ A)

lemma mem_F {A : Set ℕ} {x a : ℕ} : a ∈ F A x ↔ 1 ≤ a ∧ a ≤ x ∧ a ∈ A := by
  simp [F, and_assoc]

lemma F_mono (A : Set ℕ) {x y : ℕ} (h : x ≤ y) : F A x ⊆ F A y := by
  intro a ha; rw [mem_F] at ha ⊢; exact ⟨ha.1, by omega, ha.2.2⟩

/-- Erdős's inequality (4). -/
lemma key (A : Set ℕ) (hs : Erdos876.IsSubsetSumFree A) (y x : ℕ) :
    ((F A y).card + 1) * (F A x).card ≤
      x + ((F A y).card + 1) * ((∑ a ∈ F A y, a) + (F A y).card) := by
  set k := (F A y).card
  set S := ∑ a ∈ F A y, a
  let I : Finset ℕ := insert 0 (F A y)
  have h0 : (0 : ℕ) ∉ F A y := by simp [mem_F]
  have hI : I.card = k + 1 := by simp [I, card_insert_of_notMem h0, k]
  let G : ℕ → Finset ℕ := fun c =>
    ((F A x).filter (fun a => c < a ∧ a + ∑ b ∈ F A c, b ≤ x)).image (· + ∑ b ∈ F A c, b)
  -- each G c lies in Icc 1 x
  have hGsub : ∀ c ∈ I, G c ⊆ Icc 1 x := by
    intro c _ z hz
    simp only [G, mem_image, mem_filter, mem_F] at hz
    obtain ⟨a, ⟨⟨ha1, _, _⟩, _, hax⟩, rfl⟩ := hz
    simp only [mem_Icc]; omega
  -- disjointness
  have hdisj : (I : Set ℕ).PairwiseDisjoint G := by
    have main : ∀ c ∈ I, ∀ c' ∈ I, c < c' → Disjoint (G c) (G c') := by
      intro c hc c' hc' hlt
      rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [G, mem_image, mem_filter] at hz hz'
      obtain ⟨a, ⟨haF, hca, _⟩, rfl⟩ := hz
      obtain ⟨b, ⟨hbF, hcb, _⟩, hab⟩ := hz'
      have hc'F : c' ∈ F A y := by
        rcases mem_insert.1 hc' with h | h
        · omega
        · exact h
      have hsub : F A c ⊆ F A c' := F_mono A hlt.le
      have hc'mem : c' ∈ F A c' \ F A c := by
        rw [mem_F] at hc'F
        exact mem_sdiff.2 ⟨mem_F.2 ⟨hc'F.1, le_rfl, hc'F.2.2⟩, fun h => by rw [mem_F] at h; omega⟩
      have hsd : ∑ i ∈ F A c' \ F A c, i + ∑ i ∈ F A c, i = ∑ i ∈ F A c', i := sum_sdiff hsub
      have hpos : 0 < ∑ i ∈ F A c' \ F A c, i := by
        apply Finset.sum_pos' (fun i _ => Nat.zero_le i) ⟨c', hc'mem, by omega⟩
      rw [mem_F] at haF hbF
      have hb_notin : b ∉ F A c' \ F A c := by
        intro h; rw [mem_sdiff, mem_F] at h; omega
      apply (hs a haF.2.2).2
      refine ⟨insert b (F A c' \ F A c), ?_, ?_⟩
      · intro w hw
        simp only [coe_insert, Set.mem_insert_iff, mem_coe, mem_sdiff, mem_F] at hw
        refine ⟨?_, ?_⟩
        · rcases hw with rfl | hw
          · exact hbF.2.2
          · exact hw.1.2.2
        · show w < a
          rcases hw with rfl | hw <;> omega
      · rw [sum_insert hb_notin]; omega
    intro c hc c' hc' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact main c hc c' hc' h
    · exact (main c' hc' c hc h).symm
  -- lower bound on each G c
  have hGcard : ∀ c ∈ I, (F A x).card ≤ (G c).card + S + k := by
    intro c hc
    have hcy : c ≤ y := by
      rcases mem_insert.1 hc with h | h
      · omega
      · exact (mem_F.1 h).2.1
    have hTsub : F A c ⊆ F A y := F_mono A hcy
    have hSc : ∑ b ∈ F A c, b ≤ S := sum_le_sum_of_subset hTsub
    have hkc : (F A c).card ≤ k := card_le_card hTsub
    set Sc := ∑ b ∈ F A c, b
    have hinj : (G c).card = ((F A x).filter (fun a => c < a ∧ a + Sc ≤ x)).card :=
      card_image_of_injective _ (add_left_injective Sc)
    -- complement is covered by F A c and Ioc (x - Sc) x
    have hcov : (F A x) ⊆ ((F A x).filter (fun a => c < a ∧ a + Sc ≤ x)) ∪
        (F A c ∪ Ioc (x - Sc) x) := by
      intro a ha
      rw [mem_F] at ha
      by_cases h1 : c < a ∧ a + Sc ≤ x
      · exact mem_union_left _ (mem_filter.2 ⟨mem_F.2 ha, h1⟩)
      · apply mem_union_right
        rcases not_and_or.1 h1 with h | h
        · exact mem_union_left _ (mem_F.2 ⟨ha.1, by omega, ha.2.2⟩)
        · exact mem_union_right _ (by rw [mem_Ioc]; omega)
    have := card_le_card hcov
    have h2 := card_union_le ((F A x).filter (fun a => c < a ∧ a + Sc ≤ x)) (F A c ∪ Ioc (x - Sc) x)
    have h3 := card_union_le (F A c) (Ioc (x - Sc) x)
    simp only [Nat.card_Ioc] at h3
    omega
  have hsum : ∑ c ∈ I, (G c).card ≤ x := by
    rw [← card_biUnion hdisj]
    calc (I.biUnion G).card ≤ (Icc 1 x).card := card_le_card (biUnion_subset.2 hGsub)
      _ = x := by simp
  have : ∑ c ∈ I, (F A x).card ≤ ∑ c ∈ I, ((G c).card + S + k) := sum_le_sum hGcard
  simp only [sum_const, smul_eq_mul, hI, sum_add_distrib] at this
  nlinarith [this, hsum]


lemma card_F_succ (A : Set ℕ) (z : ℕ) : (F A (z + 1)).card ≤ (F A z).card + 1 := by
  have : F A (z + 1) ⊆ insert (z + 1) (F A z) := by
    intro a ha; rw [mem_F] at ha
    rcases Nat.lt_or_ge a (z + 1) with h | h
    · exact mem_insert_of_mem (mem_F.2 ⟨ha.1, by omega, ha.2.2⟩)
    · rw [show a = z + 1 by omega]; exact mem_insert_self _ _
  exact (card_le_card this).trans (card_insert_le _ _)

lemma ivt (A : Set ℕ) (z m : ℕ) (hm : m ≤ (F A z).card) : ∃ y ≤ z, (F A y).card = m := by
  induction z with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    have : F A 0 = ∅ := by ext a; simp [mem_F]; omega
    rw [this] at hm ⊢; simp at hm ⊢; omega
  | succ z ih =>
    rcases Nat.lt_or_ge (F A z).card m with h | h
    · have := card_F_succ A z
      exact ⟨z + 1, le_rfl, by omega⟩
    · obtain ⟨y, hy, hy'⟩ := ih h
      exact ⟨y, by omega, hy'⟩

/-- Corollary of `key`. -/
lemma cor (A : Set ℕ) (hs : Erdos876.IsSubsetSumFree A) (K t j : ℕ) (hK : K ≤ (F A (2 ^ (t + 1))).card)
    (htj : t ≤ j) (hpow : 2 * (K + 1) ^ 2 ≤ 2 ^ (j - t)) :
    (K + 1) * (F A (2 ^ (j + 1))).card ≤ 2 ^ (j + 2) := by
  obtain ⟨y, hy, hyK⟩ := ivt A _ K hK
  have h := key A hs y (2 ^ (j + 1))
  rw [hyK] at h
  have hS : ∑ a ∈ F A y, a ≤ K * 2 ^ (t + 1) := by
    calc ∑ a ∈ F A y, a ≤ (F A y).card • y := sum_le_card_nsmul _ _ _ (fun a ha => (mem_F.1 ha).2.1)
      _ ≤ K * 2 ^ (t + 1) := by rw [hyK, smul_eq_mul]; exact Nat.mul_le_mul_left _ hy
  have hpj : 2 ^ (j + 1) = 2 ^ (j - t) * 2 ^ (t + 1) := by
    rw [← pow_add]; congr 1; omega
  have h1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
  have h2 : (K + 1) * (∑ a ∈ F A y, a + K) ≤ 2 ^ (j + 1) := by
    calc (K + 1) * (∑ a ∈ F A y, a + K) ≤ (K + 1) * (K * 2 ^ (t + 1) + K * 2 ^ (t + 1)) := by
          apply Nat.mul_le_mul_left; nlinarith
      _ = 2 * (K + 1) * K * 2 ^ (t + 1) := by ring
      _ ≤ 2 * (K + 1) ^ 2 * 2 ^ (t + 1) := by
          apply Nat.mul_le_mul_right; nlinarith
      _ ≤ 2 ^ (j - t) * 2 ^ (t + 1) := Nat.mul_le_mul_right _ hpow
      _ = 2 ^ (j + 1) := hpj.symm
  rw [pow_succ 2 (j + 1)]
  omega

lemma num1 (t : ℕ) (ht : 30 ≤ t) : 32 * (t + 2) ^ 4 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have hn' : (32 : ℕ) ≤ n + 2 := by omega
    have : (n + 1 + 2) ^ 4 ≤ 2 * (n + 2) ^ 4 := by
      have e : n + 1 + 2 = (n + 2) + 1 := by ring
      rw [e]
      set u := n + 2
      nlinarith [pow_le_pow_left₀ (Nat.zero_le _) hn' 2, pow_le_pow_left₀ (Nat.zero_le _) hn' 3,
        Nat.mul_le_mul_right (u ^ 3) hn']
    nlinarith

noncomputable def β (A : Set ℕ) (j : ℕ) : ℝ := ∑ a ∈ F A (2 ^ (j + 1)) \ F A (2 ^ j), (1 : ℝ) / a

noncomputable def D (A : Set ℕ) (j : ℕ) : ℕ := (F A (2 ^ (j + 1)) \ F A (2 ^ j)).card

lemma β_le (A : Set ℕ) (j : ℕ) : β A j ≤ (D A j : ℝ) / 2 ^ j := by
  unfold β D
  rw [div_eq_mul_one_div, mul_comm]
  have := sum_le_card_nsmul (F A (2 ^ (j + 1)) \ F A (2 ^ j)) (fun a : ℕ => (1 : ℝ) / a)
    ((1 : ℝ) / 2 ^ j) (by
      intro a ha
      rw [mem_sdiff, mem_F, mem_F] at ha
      have : 2 ^ j < a := by
        by_contra hc; exact ha.2 ⟨ha.1.1, by omega, ha.1.2.2⟩
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast this.le)
  simpa [nsmul_eq_mul, mul_comm] using this

lemma D_le (A : Set ℕ) (j : ℕ) : D A j ≤ 2 ^ j := by
  unfold D
  have : F A (2 ^ (j + 1)) \ F A (2 ^ j) ⊆ Ioc (2 ^ j) (2 ^ (j + 1)) := by
    intro a ha
    rw [mem_sdiff, mem_F, mem_F] at ha
    rw [mem_Ioc]
    by_contra hc; apply ha.2; refine ⟨ha.1.1, ?_, ha.1.2.2⟩; omega
  have h := card_le_card this
  rw [Nat.card_Ioc] at h
  have h2 : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
  omega

lemma D_le_F (A : Set ℕ) (j : ℕ) : D A j ≤ (F A (2 ^ (j + 1))).card :=
  card_le_card sdiff_subset

lemma β_le_one (A : Set ℕ) (j : ℕ) : β A j ≤ 1 := by
  refine (β_le A j).trans ?_
  rw [div_le_one (by positivity)]
  exact_mod_cast D_le A j

lemma total (A : Set ℕ) (J : ℕ) :
    ∑ a ∈ F A (2 ^ (J + 1)), (1 : ℝ) / a = ∑ a ∈ F A 2, (1 : ℝ) / a + ∑ j ∈ Icc 1 J, β A j := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_Icc_succ_top (by omega), ← add_assoc, ← ih, β]
    have hsub : F A (2 ^ (J + 1)) ⊆ F A (2 ^ (J + 1 + 1)) := F_mono A (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [← sum_sdiff hsub]; ring

lemma small (A : Set ℕ) : ∑ a ∈ F A 2, (1 : ℝ) / a ≤ 3 / 2 := by
  have : F A 2 ⊆ {1, 2} := by
    intro a ha; rw [mem_F] at ha; simp; omega
  calc ∑ a ∈ F A 2, (1 : ℝ) / a ≤ ∑ a ∈ ({1, 2} : Finset ℕ), (1 : ℝ) / a :=
        sum_le_sum_of_subset_of_nonneg this (fun _ _ _ => by positivity)
    _ = 3 / 2 := by norm_num

noncomputable def C (A : Set ℕ) (J : ℕ) : Finset ℕ := (Icc 1 J).filter (fun j => 2 ^ j < j ^ 2 * D A j)

noncomputable def rk (A : Set ℕ) (J j : ℕ) : ℕ := ((C A J).filter (· ≤ j)).card

lemma first_class (A : Set ℕ) (J j : ℕ) (hj : j ∈ Icc 1 J) (hC : j ∉ C A J) :
    β A j ≤ ((j : ℝ) ^ 2)⁻¹ := by
  have h1 : 1 ≤ j := (mem_Icc.1 hj).1
  have hle : j ^ 2 * D A j ≤ 2 ^ j := by
    simp only [C, mem_filter, not_and, not_lt] at hC; exact hC hj
  refine (β_le A j).trans ?_
  have hj0 : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ hj0]
  have : ((j ^ 2 * D A j : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hle
  push_cast at this; linarith

lemma rk_le (A : Set ℕ) (J c : ℕ) : rk A J c ≤ c := by
  unfold rk
  have : (C A J).filter (· ≤ c) ⊆ Icc 1 c := by
    intro a ha; simp only [C, mem_filter, mem_Icc] at ha; rw [mem_Icc]; omega
  simpa using card_le_card this

lemma rk_pos (A : Set ℕ) (J c : ℕ) (hc : c ∈ C A J) : 1 ≤ rk A J c := by
  unfold rk; apply card_pos.2; exact ⟨c, mem_filter.2 ⟨hc, le_rfl⟩⟩

lemma rk_lt (A : Set ℕ) (J c c' : ℕ) (hc' : c' ∈ C A J) (h : c < c') : rk A J c < rk A J c' := by
  unfold rk
  apply card_lt_card
  refine ⟨fun a ha => ?_, fun hsub => ?_⟩
  · simp only [mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩
  · have := hsub (mem_filter.2 ⟨hc', le_rfl⟩); simp only [mem_filter] at this; omega

lemma rk_injOn (A : Set ℕ) (J : ℕ) : Set.InjOn (rk A J) (C A J) := by
  intro c hc c' hc' h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact absurd h (rk_lt A J c c' hc' h').ne
  · exact absurd h (rk_lt A J c' c hc h').ne'

lemma rk_exists (A : Set ℕ) (J j m : ℕ) (hj : j ∈ C A J) (hm1 : 1 ≤ m) (hm : m ≤ rk A J j) :
    ∃ t ∈ C A J, t ≤ j ∧ rk A J t = m := by
  set Cj := (C A J).filter (· ≤ j)
  have hsub : Cj.image (rk A J) ⊆ Icc 1 (rk A J j) := by
    intro i hi
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hi
    rw [mem_filter] at hc
    rw [mem_Icc]; refine ⟨rk_pos A J c hc.1, ?_⟩
    rcases Nat.lt_or_ge c j with h | h
    · exact (rk_lt A J c j hj h).le
    · rw [show c = j by omega]
  have hcard : (Icc 1 (rk A J j)).card ≤ (Cj.image (rk A J)).card := by
    rw [card_image_of_injOn ((rk_injOn A J).mono (by intro x hx; exact (mem_filter.1 hx).1))]
    simp [Cj, rk]
  have heq := eq_of_subset_of_card_le hsub hcard
  have : m ∈ Cj.image (rk A J) := by rw [heq, mem_Icc]; exact ⟨hm1, hm⟩
  obtain ⟨t, ht, htm⟩ := mem_image.1 this
  rw [mem_filter] at ht
  exact ⟨t, ht.1, ht.2, htm⟩

lemma rk_gap (A : Set ℕ) (J t j : ℕ) (htj : t ≤ j) : rk A J j - rk A J t ≤ j - t := by
  unfold rk
  have hsub : (C A J).filter (· ≤ t) ⊆ (C A J).filter (· ≤ j) := by
    intro a ha; simp only [mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩
  have : (C A J).filter (· ≤ j) \ (C A J).filter (· ≤ t) ⊆ Ioc t j := by
    intro a ha; simp only [mem_sdiff, mem_filter, not_and, not_le] at ha; rw [mem_Ioc]
    exact ⟨ha.2 ha.1.1, ha.1.2⟩
  have h := card_le_card this
  rw [card_sdiff_of_subset hsub, Nat.card_Ioc] at h
  exact h

lemma second_class (A : Set ℕ) (hs : Erdos876.IsSubsetSumFree A) (J j : ℕ) (hj : j ∈ C A J)
    (hr : 100 ≤ rk A J j) : β A j ≤ 4 / ((rk A J j : ℝ) ^ 2) := by
  set r := rk A J j with hr_def
  set m := (r + 1) / 2 with hm_def
  obtain ⟨t, htC, htj, htm⟩ := rk_exists A J j m hj (by omega) (by omega)
  have hmt : m ≤ t := htm ▸ rk_le A J t
  have hgap := rk_gap A J t j htj
  rw [htm] at hgap
  set q := r - m with hq_def
  have hq50 : 50 ≤ q := by omega
  have hrq : r ≤ 2 * q + 1 := by omega
  have hr2t : r ≤ 2 * t := by omega
  -- the block at t is large
  have htC' : 2 ^ t < t ^ 2 * D A t := (mem_filter.1 htC).2
  have hn1 := num1 t (by omega)
  have hDt : r ^ 2 ≤ D A t := by
    by_contra hcon
    push Not at hcon
    have e1 : t ^ 2 * D A t ≤ t ^ 2 * r ^ 2 := Nat.mul_le_mul_left _ hcon.le
    have e2 : t ^ 2 * r ^ 2 ≤ t ^ 2 * (2 * t) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr2t 2)
    have e3 : t ^ 2 * (2 * t) ^ 2 ≤ 32 * (t + 2) ^ 4 := by
      have : t ^ 2 * (2 * t) ^ 2 = 4 * t ^ 4 := by ring
      rw [this]; have := Nat.pow_le_pow_left (show t ≤ t + 2 by omega) 4; omega
    omega
  have hK : r ^ 2 ≤ (F A (2 ^ (t + 1))).card := hDt.trans (D_le_F A t)
  have hpow : 2 * (r ^ 2 + 1) ^ 2 ≤ 2 ^ (j - t) := by
    have hq1 := num1 q (by omega)
    have a1 : r ^ 2 + 1 ≤ 4 * (q + 2) ^ 2 := by nlinarith
    have a2 : (r ^ 2 + 1) ^ 2 ≤ (4 * (q + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left a1 2
    have a3 : 2 ^ q ≤ 2 ^ (j - t) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a4 : (4 * (q + 2) ^ 2) ^ 2 = 16 * (q + 2) ^ 4 := by ring
    omega
  have hc := cor A hs (r ^ 2) t j hK htj hpow
  -- conclude
  refine (β_le A j).trans ?_
  have hDj : (D A j : ℝ) ≤ (F A (2 ^ (j + 1))).card := by exact_mod_cast D_le_F A j
  have hc' : ((r : ℝ) ^ 2 + 1) * ((F A (2 ^ (j + 1))).card : ℝ) ≤ (2 : ℝ) ^ (j + 2) := by
    exact_mod_cast hc
  have h4 : (2 : ℝ) ^ (j + 2) = 2 ^ j * 4 := by ring
  have hr100 : (100 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity) hr0]
  have hF0 : (0 : ℝ) ≤ ((F A (2 ^ (j + 1))).card : ℝ) := by positivity
  calc (D A j : ℝ) * (r : ℝ) ^ 2 ≤ ((F A (2 ^ (j + 1))).card : ℝ) * (r : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hDj hr0.le
    _ ≤ ((r : ℝ) ^ 2 + 1) * ((F A (2 ^ (j + 1))).card : ℝ) := by nlinarith
    _ ≤ 4 * 2 ^ j := by linarith

lemma second_sum (A : Set ℕ) (hs : Erdos876.IsSubsetSumFree A) (J : ℕ) :
    ∑ j ∈ C A J, β A j ≤ 99 + 8 / 100 := by
  rw [← sum_filter_add_sum_filter_not (C A J) (fun j => rk A J j < 100)]
  have hinj := rk_injOn A J
  have p1 : ∑ j ∈ (C A J).filter (fun j => rk A J j < 100), β A j ≤ 99 := by
    calc _ ≤ ∑ j ∈ (C A J).filter (fun j => rk A J j < 100), (1 : ℝ) := sum_le_sum (fun j _ => β_le_one A j)
      _ = ((C A J).filter (fun j => rk A J j < 100)).card := by simp
      _ ≤ 99 := by
        have : ((C A J).filter (fun j => rk A J j < 100)).card ≤ (Icc 1 99).card := by
          apply card_le_card_of_injOn (rk A J)
          · intro c hc; simp only [coe_filter, Set.mem_ofPred_eq] at hc
            simp only [coe_Icc, Set.mem_Icc]; exact ⟨rk_pos A J c hc.1, by omega⟩
          · exact hinj.mono (by intro x hx; simp only [coe_filter, Set.mem_ofPred_eq] at hx; exact hx.1)
        simp at this; exact_mod_cast this
  have p2 : ∑ j ∈ (C A J).filter (fun j => ¬ rk A J j < 100), β A j ≤ 8 / 100 := by
    set C' := (C A J).filter (fun j => ¬ rk A J j < 100)
    have hinj' : Set.InjOn (rk A J) C' := hinj.mono (by intro x hx; simp only [C', coe_filter, Set.mem_ofPred_eq] at hx; exact hx.1)
    calc _ ≤ ∑ j ∈ C', 4 * (((rk A J j : ℕ) : ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum; intro j hj
          simp only [C', mem_filter, not_lt] at hj
          rw [← div_eq_mul_inv]; exact second_class A hs J j hj.1 hj.2
      _ = ∑ i ∈ C'.image (rk A J), 4 * (((i : ℕ) : ℝ) ^ 2)⁻¹ := by rw [sum_image hinj']
      _ ≤ ∑ i ∈ Ioo 99 (J + 1), 4 * (((i : ℕ) : ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro i hi
            obtain ⟨c, hc, rfl⟩ := mem_image.1 hi
            have hc1 := (mem_filter.1 hc).1
            have hc2 := (mem_filter.1 hc).2
            have hc3 := mem_Icc.1 (mem_filter.1 hc1).1
            have := rk_le A J c
            rw [mem_Ioo]; omega
          · intro _ _ _; positivity
      _ = 4 * ∑ i ∈ Ioo 99 (J + 1), (((i : ℕ) : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ 4 * (2 / ((99 : ℕ) + 1)) := by
          apply mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le 99 (J + 1)) (by norm_num)
      _ = 8 / 100 := by norm_num
  linarith

lemma first_sum (A : Set ℕ) (J : ℕ) :
    ∑ j ∈ Icc 1 J \ C A J, β A j ≤ 2 := by
  calc _ ≤ ∑ j ∈ Icc 1 J \ C A J, (((j : ℕ) : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum; intro j hj; rw [mem_sdiff] at hj; exact first_class A J j hj.1 hj.2
    _ ≤ ∑ j ∈ Ioo 0 (J + 1), (((j : ℕ) : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj; rw [mem_sdiff, mem_Icc] at hj; rw [mem_Ioo]; omega
        · intro _ _ _; positivity
    _ ≤ 2 / ((0 : ℕ) + 1) := sum_Ioo_inv_sq_le 0 (J + 1)
    _ = 2 := by norm_num

lemma bound (A : Set ℕ) (hs : Erdos876.IsSubsetSumFree A) (J : ℕ) :
    ∑ a ∈ F A (2 ^ (J + 1)), (1 : ℝ) / a ≤ 3 / 2 + 2 + (99 + 8 / 100) := by
  rw [total]
  have hC : C A J ⊆ Icc 1 J := filter_subset _ _
  rw [← sum_sdiff hC]
  have := small A; have := first_sum A J; have := second_sum A hs J
  linarith

lemma finset_bound (A : Set ℕ) (hs : Erdos876.IsSubsetSumFree A) (u : Finset A) :
    ∑ a ∈ u, (1 : ℝ) / ((a : ℕ) : ℝ) ≤ 3 / 2 + 2 + (99 + 8 / 100) := by
  set J := ∑ a ∈ u, (a : ℕ)
  have hsub : u.map (Function.Embedding.subtype _) ⊆ F A (2 ^ (J + 1)) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    rw [mem_F]
    have hpos := (hs a a.2).1
    have h1 : (a : ℕ) ≤ J := single_le_sum (f := fun a : A => (a : ℕ)) (fun _ _ => Nat.zero_le _) ha
    have h2 : J < 2 ^ J := Nat.lt_two_pow_self
    have h3 : 2 ^ J ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ⟨hpos, by simp; omega, a.2⟩
  calc ∑ a ∈ u, (1 : ℝ) / ((a : ℕ) : ℝ) = ∑ x ∈ u.map (Function.Embedding.subtype _), (1 : ℝ) / x := by
        rw [sum_map]; rfl
    _ ≤ ∑ x ∈ F A (2 ^ (J + 1)), (1 : ℝ) / x :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := bound A hs J

end OMAE876

open Finset Filter

namespace ReciprocalSeries

variable {F U : Finset ℕ} {n a k r : ℕ}

abbrev Free (F : Finset ℕ) := Erdos876.IsSubsetSumFree (F : Set ℕ)

noncomputable def mass (F : Finset ℕ) := ∑ a ∈ F, (1 : ℝ) / a

lemma down {A B : Set ℕ} (h : A ⊆ B) (hb : Erdos876.IsSubsetSumFree B) :
    Erdos876.IsSubsetSumFree A := by
  intro x hx
  obtain ⟨hp,hn⟩ := hb x (h hx)
  exact ⟨hp,fun he => hn (subsetSums_mono (Set.inter_subset_inter_left _ h) he)⟩

lemma extend (hf : Free F) :
    ∃ A : Set ℕ, A.Infinite ∧ Erdos876.IsSubsetSumFree A ∧ (F : Set ℕ) ⊆ A := by
  let d := (∑ i ∈ F, i) + 1
  have hd : 0 < d := Nat.succ_pos _
  let f : ℕ → ℕ := fun i => d * 2^i
  have hi : StrictMono f :=
    fun _ _ h => Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) h) hd
  have hl (i : ℕ) : d ≤ f i := by simpa [f] using hi.monotone (Nat.zero_le i)
  have hF (x : ℕ) (hx : x ∈ F) : x < d := Nat.lt_succ_of_le
    (single_le_sum (f := fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hx)
  have hsum (i : ℕ) : (∑ j ∈ range i, f j) + d = f i := by
    induction i with
    | zero => simp [f]
    | succ i ih =>
      rw [sum_range_succ, add_right_comm, ih]
      simp [f, pow_succ, mul_two, mul_add]
  refine ⟨(F : Set ℕ) ∪ Set.range f, (Set.infinite_range_of_injective hi.injective).mono
    Set.subset_union_right, ?_, Set.subset_union_left⟩
  rintro x (hx|⟨i,rfl⟩)
  · refine ⟨(hf x hx).1, fun h => (hf x hx).2 (subsetSums_mono ?_ h)⟩
    rintro y ⟨hy,hyx⟩
    refine ⟨?_,hyx⟩
    rcases hy with hy|⟨i,rfl⟩
    · exact hy
    · exact ((hl i).not_gt (hyx.trans (hF x hx))).elim
  · refine ⟨hd.trans_le (hl i), ?_⟩
    rintro ⟨B,hB,h⟩
    have hb : B ⊆ F ∪ (range i).image f := by
      intro y hy
      obtain ⟨hy,he⟩ := hB hy
      rcases hy with h|⟨j,rfl⟩
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr (hi.lt_iff_lt.mp he),rfl⟩)
    have hdis : Disjoint F ((range i).image f) := by
      refine disjoint_left.mpr ?_
      intro x hx hm
      obtain ⟨j, -, rfl⟩ := mem_image.mp hm
      exact (hl j).not_gt (hF _ hx)
    have he := sum_le_sum_of_subset (f := fun j : ℕ => j) hb
    rw [sum_union hdis, sum_image hi.injective.injOn] at he
    change (∑ j ∈ B, j) ≤ (∑ j ∈ F, j) + ∑ j ∈ range i, f j at he
    have h' := hsum i
    unfold d at h'
    omega

/-- State update for the reachable integers at most n. -/
def step (n a : ℕ) (B : Finset ℕ) :=
  B ∪ (B.image (a + ·)).filter (· ≤ n)

open scoped Classical in
noncomputable def state (n : ℕ) (F : Finset ℕ) :=
  (range (n+1)).filter (· ∈ subsetSums (F : Set ℕ))

lemma mem_state : a ∈ state n F ↔ a ≤ n ∧ a ∈ subsetSums (F : Set ℕ) := by
  simp [state]

lemma state_empty (n : ℕ) : state n ∅ = {0} := by
  ext x
  rw [mem_state, mem_singleton]
  constructor
  · rintro ⟨-,B,hB,h⟩
    have he : B = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => by simpa using hB hy
    simpa [he] using h
  · rintro rfl
    exact ⟨Nat.zero_le _, ∅, by simp, by simp⟩

lemma state_insert (ha : a ∉ F) : state n (insert a F) = step n a (state n F) := by
  ext x
  rw [mem_state, step, mem_union, mem_filter, mem_image, mem_state]
  constructor
  · rintro ⟨hx,B,hB,rfl⟩
    by_cases hb : a ∈ B
    · right
      have eq := add_sum_erase B (fun i => i) hb
      have hs : ((B.erase a : Finset ℕ) : Set ℕ) ⊆ (F : Set ℕ) := by
        intro y hy
        exact (mem_insert.mp (hB (mem_of_mem_erase hy))).resolve_left (mem_erase.mp hy).1
      exact ⟨⟨∑ i ∈ B.erase a, i, mem_state.mpr ⟨by omega, B.erase a, hs, rfl⟩, eq⟩, hx⟩
    · left
      exact ⟨hx, B, fun y hy => (mem_insert.mp (hB hy)).resolve_left
        (fun h => hb (h ▸ hy)), rfl⟩
  · rintro (⟨hx,hs⟩ | ⟨⟨y,hy,rfl⟩,hx⟩)
    · exact ⟨hx, subsetSums_mono (show (F : Set ℕ) ⊆ ↑(insert a F) by simp) hs⟩
    · obtain ⟨-,B,hB,rfl⟩ := mem_state.mp hy
      exact ⟨hx,insert a B,insert_subset_insert a hB, by rw [sum_insert (fun h => ha (hB h))]⟩

def Earlier (F : Finset ℕ) (a : ℕ) := ∀ i ∈ F, i < a

lemma earlier_succ (h : Earlier F a) : Earlier F (a+1) :=
  fun i hi => Nat.lt_succ_of_lt (h i hi)

lemma earlier_insert (h : Earlier F a) : Earlier (insert a F) (a+1) := by
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · omega
  · exact earlier_succ h i hi

lemma may_add (hf : Free F) (he : Earlier F a) (ha : 1 ≤ a) (hn : a ≤ n) :
    Free (insert a F) ↔ a ∉ state n F := by
  rw [mem_state, and_iff_right hn]
  constructor
  · intro h hs
    apply (h a (mem_insert_self _ _)).2
    refine subsetSums_mono ?_ hs
    exact fun i hi => ⟨mem_insert_of_mem hi,he i hi⟩
  · intro h i hi
    rcases mem_insert.mp hi with rfl|hi
    · refine ⟨ha, fun hs => h (subsetSums_mono ?_ hs)⟩
      intro j hj
      exact (mem_insert.mp hj.1).resolve_left (ne_of_lt hj.2)
    · refine ⟨(hf i hi).1,fun hs => (hf i hi).2 (subsetSums_mono ?_ hs)⟩
      intro j hj
      exact ⟨(mem_insert.mp hj.1).resolve_left (ne_of_lt (lt_trans hj.2 (he i hi))), hj.2⟩

open Polynomial

/-- A polynomial transfer on subsets of the integers 0 through n.
The branch selecting a contributes a shift by n!/a. -/
noncomputable def run (n : ℕ) : ℕ → ℕ → Finset ℕ → ℕ[X]
  | 0, _, _ => 1
  | k+1, a, B =>
    run n k (a+1) B + if a ∈ B then 0
      else X^(n.factorial/a) * run n k (a+1) (step n a B)

def weight (n : ℕ) (U : Finset ℕ) := ∑ x ∈ U, n.factorial/x

lemma realize (he : Earlier F a) (hf : Free F) (ha : 1 ≤ a) (hn : a+k ≤ n+1)
    (hc : (run n k a (state n F)).coeff r ≠ 0) :
    ∃ U ⊆ Ico a (a+k), Free (F ∪ U) ∧ weight n U = r := by
  induction k generalizing a F r with
  | zero =>
    have hr : r = 0 := by by_contra h; simp [run, coeff_one, h] at hc
    exact ⟨∅, empty_subset _, by simpa, by simp [weight,hr]⟩
  | succ k ih =>
    rw [run,coeff_add] at hc
    by_cases h : (run n k (a+1) (state n F)).coeff r = 0
    · rw [h, zero_add] at hc
      have hb : a ∉ state n F := by intro ht; simp [ht] at hc
      have hfa : a ∉ F := fun h => (he a h).false
      rw [if_neg hb, coeff_X_pow_mul', ← state_insert hfa] at hc
      split at hc
      next hl =>
        obtain ⟨U,hu,hf',hw⟩ := ih (earlier_insert he)
          ((may_add hf he ha (by omega : a ≤ n)).mpr hb) (by omega) (by omega) hc
        have hU : a ∉ U := fun h => by have := (mem_Ico.mp (hu h)).1; omega
        refine ⟨insert a U, ?_, ?_, ?_⟩
        · intro x hx
          rcases mem_insert.mp hx with rfl|hx
          · apply mem_Ico.mpr; omega
          · have := mem_Ico.mp (hu hx)
            apply mem_Ico.mpr; omega
        · simpa [union_insert, insert_union] using hf'
        · unfold weight at hw ⊢
          rw [sum_insert hU, hw]
          omega
      next => contradiction
    · obtain ⟨U,hu,hs,hw⟩ := ih (earlier_succ he) hf (by omega) (by omega) h
      refine ⟨U,?_,hs,hw⟩
      intro x hx
      have := mem_Ico.mp (hu hx)
      apply mem_Ico.mpr; omega

lemma encode (he : Earlier F a) (hf : Free F) (ha : 1 ≤ a) (hn : a+k ≤ n+1)
    (hu : U ⊆ Ico a (a+k)) (hs : Free (F ∪ U)) :
    (run n k a (state n F)).coeff (weight n U) ≠ 0 := by
  induction k generalizing a F U with
  | zero =>
    have hem : U = ∅ := by simpa using hu
    simp [run,hem,weight]
  | succ k ih =>
    rw [run, coeff_add]
    by_cases h : a ∈ U
    · have hnF : a ∉ F := fun h => (he a h).false
      have ht : Free (insert a F) := down (show (↑(insert a F) : Set ℕ) ⊆ ↑(F ∪ U) by
        rw [coe_insert]; exact Set.insert_subset (mem_union_right _ h) (by simp)) hs
      have hm := (may_add hf he ha (by omega : a ≤ n)).mp ht
      have heq : weight n U = weight n (U.erase a) + n.factorial/a := by
        rw [add_comm, weight, weight, add_sum_erase _ _ h]
      rw [if_neg hm, ← state_insert hnF, heq, coeff_X_pow_mul]
      have hsub : U.erase a ⊆ Ico (a+1) (a+1+k) := by
        intro x hx
        obtain ⟨hx,hmem⟩ := mem_erase.mp hx
        have := mem_Ico.mp (hu hmem)
        apply mem_Ico.mpr; omega
      have he' : insert a F ∪ U.erase a = F ∪ U := by
        ext
        simp only [mem_union, mem_erase, mem_insert]
        grind
      have hz := ih (earlier_insert he) ht (by omega) (by omega) hsub (by rwa [he'])
      omega
    · have hsub : U ⊆ Ico (a+1) (a+1+k) := by
        intro x hx
        have := mem_Ico.mp (hu hx)
        have hx' : x ≠ a := fun e => h (e ▸ hx)
        apply mem_Ico.mpr; omega
      have hz := ih (earlier_succ he) hf (by omega) (by omega) hsub hs
      omega

noncomputable def poly (n : ℕ) := run n n 1 {0}

lemma support_iff (n r : ℕ) : (poly n).coeff r ≠ 0 ↔
    ∃ U ⊆ Icc 1 n, Free U ∧ weight n U = r := by
  have he : Earlier ∅ 1 := by simp [Earlier]
  have hf : Free ∅ := by simp [Free, Erdos876.IsSubsetSumFree]
  have hr : Ico 1 (1+n) = Icc 1 n := by
    ext x
    rw [mem_Icc, mem_Ico]
    omega
  rw [poly, ← state_empty]
  constructor
  · intro h
    simpa [hr] using realize he hf le_rfl (by omega : 1+n ≤ n+1) h
  · rintro ⟨U,hu,hs,rfl⟩
    exact encode he hf le_rfl (by omega : 1+n ≤ n+1) (by rwa [hr]) (by simpa)

noncomputable def approximation (n : ℕ) : ℝ :=
  ((poly n).natDegree : ℝ) / n.factorial

lemma scale (hu : U ⊆ Icc 1 n) :
    (weight n U : ℝ) / n.factorial = mass U := by
  rw [weight, Nat.cast_sum, Finset.sum_div, mass]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hp,hl⟩ := mem_Icc.mp (hu hx)
  rw [Nat.cast_div_charZero (Nat.dvd_factorial hp hl)]
  have h : (n.factorial : ℝ) ≠ 0 := by positivity
  have hx : (x : ℝ) ≠ 0 := by positivity
  field_simp

lemma optimal (hu : U ⊆ Icc 1 n) (hs : Free U) : mass U ≤ approximation n := by
  have hh := le_natDegree_of_ne_zero ((support_iff n _).mpr ⟨U,hu,hs,rfl⟩)
  rw [approximation, ← scale hu]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)

lemma attained (n : ℕ) : ∃ U ⊆ Icc 1 n, Free U ∧ mass U = approximation n := by
  have h : poly n ≠ 0 := by
    have h0 : (poly n).coeff 0 ≠ 0 :=
      (support_iff n _).mpr ⟨∅, empty_subset _, by simp [Free,Erdos876.IsSubsetSumFree],
        by simp [weight]⟩
    intro e
    simp [e] at h0
  obtain ⟨U,hu,hs,hw⟩ := (support_iff n _).mp (by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h)
  exact ⟨U,hu,hs, by rw [approximation, ← hw, scale hu]⟩

lemma increasing : Monotone approximation := by
  intro i j hij
  obtain ⟨U,hu,hs,he⟩ := attained i
  rw [← he]
  exact optimal (hu.trans (Icc_subset_Icc le_rfl hij)) hs

lemma at_zero : approximation 0 = 0 := by
  simp [approximation, poly, run]

def values := {s : ℝ | ∃ A : Set ℕ, A.Infinite ∧ Erdos876.IsSubsetSumFree A ∧
  HasSum (fun a : A => (1 : ℝ) / (a : ℕ)) s}

lemma bounded : BddAbove values := by
  refine ⟨3 / 2 + 2 + (99 + 8 / 100), ?_⟩
  rintro s ⟨A, -, hf, hs⟩
  rw [← hs.tsum_eq]
  exact tsum_le_of_sum_le' (by norm_num) (OMAE876.finset_bound A hf)

lemma finite_extends (hf : Free F) : ∃ s ∈ values, mass F ≤ s := by
  obtain ⟨A,hi,hs,ha⟩ := extend hf
  let f : A → ℝ := fun a => (1 : ℝ) / (a : ℕ)
  have hnn : (0 : A → ℝ) ≤ f := fun a => by unfold f; positivity
  have hsum : Summable f := summable_of_sum_le hnn (OMAE876.finset_bound A hs)
  let g : ↥F ↪ A := ⟨fun a => ⟨a.val,ha a.property⟩,
    fun _ _ e => Subtype.ext (congrArg (fun x : A => x.val) e)⟩
  refine ⟨_, ⟨A,hi,hs,hsum.hasSum⟩, ?_⟩
  have h := hsum.sum_le_tsum (F.attach.map g) (fun a _ => hnn a)
  rw [sum_map] at h
  unfold mass
  rw [← sum_attach]
  exact h

lemma mass_le (hf : Free F) : mass F ≤ Erdos876.maxRecipSum := by
  obtain ⟨s,hs,h⟩ := finite_extends hf
  exact h.trans (le_csSup bounded hs)

lemma limit_lub : IsLUB (Set.range approximation) Erdos876.maxRecipSum := by
  constructor
  · rintro _ ⟨n,rfl⟩
    obtain ⟨U,-,hs,eq⟩ := attained n
    rw [← eq]
    exact mass_le hs
  · intro y hy
    obtain ⟨s,hs,-⟩ := finite_extends (F:=∅) (by simp [Free,Erdos876.IsSubsetSumFree])
    apply csSup_le (show values.Nonempty from ⟨s,hs⟩)
    rintro r ⟨A,-,hf,hr⟩
    apply le_of_tendsto hr
    apply Eventually.of_forall
    intro u
    let U := u.map (Function.Embedding.subtype _)
    let n := ∑ a ∈ U, a
    have ha : (U : Set ℕ) ⊆ A := by
      intro a h
      obtain ⟨b, -, rfl⟩ := mem_map.mp h
      exact b.property
    have hu : U ⊆ Icc 1 n := fun a h => mem_Icc.mpr ⟨(hf a (ha h)).1,
      single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) h⟩
    have he : mass U ≤ y := (optimal hu (down ha hf)).trans (hy (Set.mem_range_self n))
    simpa [mass, U] using he

/-- The successive gains form a convergent series of nonnegative rationals. -/
theorem series_sum :
    HasSum (fun n => approximation (n+1) - approximation n) Erdos876.maxRecipSum := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.mpr (increasing n.le_succ))]
  simp only [sum_range_sub, at_zero, sub_zero]
  exact tendsto_atTop_isLUB increasing limit_lub

/- Repeated blocks. If F misses the nonzero differences of an arithmetic
block as subset sums, the block can be added above the total of F. Taking
the start larger than the diameter preserves the very same set of holes. -/

def misses (F : Finset ℕ) (d k : ℕ) :=
  ∀ i ∈ Icc 1 k, d*i ∉ subsetSums (F : Set ℕ)

def block (b d k : ℕ) := (range (k+1)).image (fun i => b + d*i)

lemma pack {b d k : ℕ} (hf : Free F) (hm : misses F d k)
    (ht : ∑ x ∈ F, x < b) (hb : d*k < b) :
    Free (F ∪ block b d k) ∧ misses (F ∪ block b d k) d k := by
  have small (x : ℕ) (hx : x ∈ F ∪ block b d k) (lt : x < b) : x ∈ F := by
    rcases mem_union.mp hx with h|h
    · exact h
    obtain ⟨i,-,rfl⟩ := mem_image.mp h
    omega
  have below (U : Finset ℕ) (hu : U ⊆ F ∪ block b d k) (h : ∑ i ∈ U, i < b) : U ⊆ F :=
    fun i hi => small i (hu hi) (lt_of_le_of_lt
      (single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hi) h)
  constructor
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · have lx : x < b := lt_of_le_of_lt
        (single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hx) ht
      refine ⟨(hf x hx).1, fun h => (hf x hx).2 (subsetSums_mono ?_ h)⟩
      intro y hy
      exact ⟨small _ hy.1 (lt_trans hy.2 lx),hy.2⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    have hdi : d*i < b := (Nat.mul_le_mul_left _ hik).trans_lt hb
    refine ⟨by omega, ?_⟩
    rintro ⟨U,hu,he⟩
    have hs : U ⊆ F ∪ block b d k := fun _ h => (hu h).1
    by_cases h : U ⊆ F
    · have hle := sum_le_sum_of_subset (f := fun i => i) h
      omega
    obtain ⟨y,hy,hn⟩ := not_subset.mp h
    obtain ⟨j,-,rfl⟩ := mem_image.mp ((mem_union.mp (hs hy)).resolve_left hn)
    have hji : j < i := by
      have hy' : b + d*j < b + d*i := (hu hy).2
      exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left hy')
    have ht' := add_sum_erase U (fun j => j) hy
    apply hm (i-j) (mem_Icc.mpr (by omega))
    refine ⟨U.erase (b+d*j), below _ (Subset.trans (erase_subset _ _) hs) (by omega), ?_⟩
    rw [Nat.mul_sub]
    omega
  · intro i hi h
    have hdi := (Nat.mul_le_mul_left d (mem_Icc.mp hi).2).trans_lt hb
    obtain ⟨U,hu,he⟩ := h
    exact hm i hi ⟨U,below _ hu (he ▸ hdi),he⟩

lemma pack_mass {b d k : ℕ} (hd : 0 < d) (ht : ∑ x ∈ F, x < b) :
    mass F + (k+1 : ℕ) / ((b + d*k : ℕ) : ℝ) ≤ mass (F ∪ block b d k) := by
  have hdis : Disjoint F (block b d k) := by
    refine disjoint_left.mpr ?_
    intro x hx h
    have hle : x < b := lt_of_le_of_lt
      (single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hx) ht
    obtain ⟨j,-,rfl⟩ := mem_image.mp h
    omega
  have hi : Function.Injective (fun i : ℕ => b + d*i) :=
    fun i j h => Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  unfold mass
  rw [sum_union hdis, block, sum_image hi.injOn]
  apply add_le_add_right
  calc
    _ = ∑ _i ∈ range (k+1), (1 : ℝ) / ((b+d*k : ℕ) : ℝ) := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      have h := Nat.mul_le_mul_left d (Nat.le_of_lt_succ (mem_range.mp hi))
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < b+d*i by omega))
        (by exact_mod_cast (show b+d*i ≤ b+d*k by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6c8579ee56d9bb398bcfc5e52273ca97e416faa/proofs/Erdos876.erdos_876.variants.recip_sum_bounds.lean
-- We reuse the initial Abbott-type block and its bit-mask certificate
-- through B_nodup. We replace the subsequent doubling tail by packed blocks.

/-- Abbott-type block: `{1, 2, 4, 8}`, then `25 + 24 i` for `i < 55`, then `36167 + 24 i` for
`i < 46`. -/
def Blist : List ℕ :=
  [1, 2, 4, 8] ++ (List.range 55).map (fun i => 25 + 24 * i) ++
    (List.range 46).map (fun i => 36167 + 24 * i)

/-- One more than the sum of the block. -/
def T : ℕ := 1725553

/-- Bit `s` of `mask L` is set whenever `s` is a sum of distinct members of `L`. -/
def mask : List ℕ → ℕ
  | [] => 1
  | a :: L => mask L ||| (mask L <<< a)

theorem mask_spec (L : List ℕ) :
    ∀ C : Finset ℕ, (∀ x ∈ C, x ∈ L) → (mask L).testBit (∑ i ∈ C, i) = true := by
  induction L with
  | nil =>
    intro C hC
    have hC' : C = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by simpa using hC x hx)
    subst hC'
    simp [mask]
  | cons a L ih =>
    intro C hC
    rw [mask, Nat.testBit_or]
    by_cases ha : a ∈ C
    · have hsum : ∑ i ∈ C, i = a + ∑ i ∈ C.erase a, i :=
        (Finset.add_sum_erase C (fun i => i) ha).symm
      have h1 := ih (C.erase a) (fun x hx => by
        rcases List.mem_cons.mp (hC x (Finset.mem_of_mem_erase hx)) with h | h
        · exact absurd h (Finset.ne_of_mem_erase hx)
        · exact h)
      rw [hsum, Nat.testBit_shiftLeft]
      simp [h1]
    · have h1 := ih C (fun x hx => by
        rcases List.mem_cons.mp (hC x hx) with h | h
        · exact absurd (h ▸ hx) ha
        · exact h)
      simp [h1]

theorem B_check : ∀ a ∈ Blist, (mask (Blist.filter (fun x => x < a))).testBit a = false := by
  decide +kernel

theorem B_lt : ∀ a ∈ Blist, 0 < a ∧ a < T := by decide +kernel

theorem B_sum : (Blist.map (fun b => b)).sum = 1725552 := by decide +kernel

theorem B_nodup : Blist.Nodup := by decide +kernel


lemma initial_free : Free Blist.toFinset := by
  intro a ha
  have hm := List.mem_toFinset.mp ha
  refine ⟨(B_lt a hm).1, ?_⟩
  rintro ⟨C,hC,he⟩
  have h := mask_spec (Blist.filter (fun x => x < a)) C
    (fun x hx => List.mem_filter.mpr ⟨List.mem_toFinset.mp (hC hx).1, by simpa using (hC hx).2⟩)
  rw [← he, B_check a hm] at h
  exact Bool.noConfusion h

lemma initial_misses : misses Blist.toFinset 24 45 := by
  have cert : ∀ i ∈ List.range 45,
      (mask (Blist.filter (fun x => x ≤ 1080))).testBit (24*(i+1)) = false := by
    decide +kernel
  intro i hi h
  obtain ⟨C,hC,he⟩ := h
  have hh (x : ℕ) (hx : x ∈ C) : x ≤ 1080 := by
    have hb := mem_Icc.mp hi
    have ht : x ≤ ∑ j ∈ C, j := single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hx
    omega
  have h := mask_spec (Blist.filter (fun x => x ≤ 1080)) C
    (fun x hx => List.mem_filter.mpr ⟨List.mem_toFinset.mp (hC hx), by simpa using hh x hx⟩)
  have hb := mem_Icc.mp hi
  have h' := cert (i-1) (List.mem_range.mpr (by omega))
  rw [show i-1+1 = i by omega, he, h] at h'
  exact Bool.noConfusion h'

lemma initial_total : ∑ i ∈ Blist.toFinset, i = 1725552 := by
  rw [List.sum_toFinset (fun i => i) B_nodup]
  exact B_sum

lemma initial_mass : (2.064913067 : ℝ) < mass Blist.toFinset := by
  let N : ℕ := 10^12
  have cert : 2064913067000 < (Blist.map (fun b => N / b)).sum := by
    unfold N
    decide +kernel
  rw [← List.sum_toFinset (fun b => N / b) B_nodup] at cert
  have hN : (0:ℝ) < N := by unfold N; norm_num
  calc
    _ < ((∑ b ∈ Blist.toFinset, N/b : ℕ) : ℝ) / N := by
      rw [lt_div_iff₀ hN]
      have h : (2064913067000 : ℝ) < ↑(∑ b ∈ Blist.toFinset, N/b : ℕ) := by exact_mod_cast cert
      rw [show (2.064913067 : ℝ) * N = 2064913067000 by unfold N; norm_num]
      exact h
    _ ≤ mass Blist.toFinset := by
      rw [Nat.cast_sum, sum_div, mass]
      apply sum_le_sum
      intro b hb
      have h := Nat.cast_div_le (α := ℝ) (m:=N) (n:=b)
      apply (div_le_iff₀ hN).mpr
      rwa [div_mul_eq_mul_div, one_mul]

lemma total_block_le (F : Finset ℕ) (b d k : ℕ) :
    ∑ i ∈ F ∪ block b d k, i ≤ (∑ i ∈ F, i) + (k+1)*(b+d*k) := by
  have hi : ∑ i ∈ block b d k, i ≤ (k+1)*(b+d*k) := by
    calc
      _ ≤ ∑ _i ∈ block b d k, (b+d*k) := by
        refine sum_le_sum fun i h => ?_
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hj))) _
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_image_le.trans (card_range _).le)
  have h : (∑ i ∈ F ∪ block b d k, i) + (∑ i ∈ F ∩ block b d k, i) =
      (∑ i ∈ F, i) + (∑ i ∈ block b d k, i) := sum_union_inter
  omega

/-- Two additional blocks beyond the initial certificate. -/
theorem numeric : (2.0649402 : ℝ) < Erdos876.maxRecipSum := by
  let U := Blist.toFinset ∪ block 1725553 24 45
  have h0 : (∑ i ∈ Blist.toFinset, i) < 1725553 := by rw [initial_total]; decide
  have hu : Free U ∧ misses U 24 45 := pack initial_free initial_misses h0 (by decide)
  have h1 : (∑ i ∈ U, i) < 82000000 := by
    apply lt_of_le_of_lt (total_block_le _ _ _ _)
    rw [initial_total]
    decide
  have hv := (pack hu.1 hu.2 h1 (by decide)).1
  refine lt_of_lt_of_le ?_ (mass_le hv)
  refine lt_of_lt_of_le ?_ (pack_mass (d:=24) (k:=45) (by decide) h1)
  have he : mass Blist.toFinset + (45+1 : ℕ) / ((1725553 + 24*45 : ℕ) : ℝ) ≤ mass U :=
    pack_mass (by decide) h0
  have hh := initial_mass
  norm_num at he ⊢
  linarith

end ReciprocalSeries

open ReciprocalSeries

/-- Telescoping series of the normalized transfer degrees. -/
noncomputable def OMA.answer : ℝ :=
  ∑' n : ℕ, (approximation (n+1) - approximation n)

theorem OMA.solution : Erdos876.erdos_876.parts.ii.answer = OMA.answer →
    type_of% @Erdos876.erdos_876.parts.ii := by
  intro e
  rw [e]
  exact series_sum.tsum_eq.symm
