import OMAStatements.S_arxiv_2607_23004

-- Reduction arxiv-2607.23004.R2 of Exact values and exact upper bounds for families of integers with arithmetic progression intersections (Erdős Problem #272)
-- Credit: @asieke

/-!
# Arithmetic-intersection families with a near kernel

Call a member short if its size is strictly less than 39N/40. We prove
the sharp bound whenever the short members have a common point, for
every N ≥ 1. We also prove that equality forces this point into every
member. This handles starred families and rules out a whole class of
nonstarred candidates. The attaining construction is included.

The missing upper bounds separate the case of a common point among the
short nonprogressions from the case of no common point among them.
The final step isolates a strict estimate for the infinite range.
The threshold comes from the scale N^(1/40) ≥ 10^20 in the quantitative
bounds and the error term in elementary inclusion and exclusion.
It is far too large for brute force below the threshold.

The near-kernel proof combines the private-pair and outsider-interval
methods of the Left to Solve proof of the strong Szabó variant of
Erdős 272 with the coprime injection of arxiv-2607.23004.R1.H3.
Source links mark the adapted proofs. New steps include the exact
budget after reserving pairs just outside every interior interval,
the charge of non-interval outsiders to missing small members, and
the exclusion of the lone full-complement outsider at equality.

For the original exact-value and kernel questions see Zhanfu Yang,
https://arxiv.org/abs/2607.23004, Theorem 1.4 and section 7.
-/

namespace OMA.R_arxiv_2607_23004_R2

open OMA.S_arxiv_2607_23004

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/arxiv-2607.23004.R1.H1.lean#L2-L452 (via LTS Wiki)
-- Step arxiv-2607.23004.R1.H1: hypothesis H1 of reduction arxiv-2607.23004.R1
-- Credit: Opus research team (Left to Solve), claude-opus-5-5. Szabó's family (European J. Combin. 20 (1999),
-- §5; arXiv:2607.23004 Thm 1.2): the star at m = ⌈N/2⌉ of sets of size at most 3, minus 2k blocked triples,
-- plus 3k progression sets.
theorem isAP_single (a : ℕ) : IsAP {a} := by
  refine ⟨a, 1, 1, by norm_num, by norm_num, ?_⟩
  simp

theorem isAP_pair_lt (a b : ℕ) (h : a < b) : IsAP {a, b} := by
  refine ⟨a, b - a, 2, by norm_num, by omega, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp; omega⟩
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · left; simp
    · right; simp; omega

theorem isAP_pair (a b : ℕ) : IsAP {a, b} := by
  rcases lt_trichotomy a b with h | h | h
  · exact isAP_pair_lt a b h
  · subst h; simpa using isAP_single a
  · rw [Finset.pair_comm]; exact isAP_pair_lt b a h

theorem isAP_of_card_le_two (s : Finset ℕ) (hne : s.Nonempty) (h : s.card ≤ 2) : IsAP s := by
  have h1 : 0 < s.card := Finset.card_pos.mpr hne
  by_cases h2 : s.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h2
    exact isAP_single a
  · have h3 : s.card = 2 := by omega
    obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp h3
    exact isAP_pair a b

theorem isAP_Icc (a b : ℕ) (h : a ≤ b) : IsAP (Finset.Icc a b) := by
  refine ⟨a, 1, b + 1 - a, by omega, by norm_num, ?_⟩
  ext x
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hx; exact ⟨x - a, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩; omega

theorem family_mono {N : ℕ} {A B : Finset (Finset ℕ)} (h : IsArithInterFamily N A) (hB : B ⊆ A) :
    IsArithInterFamily N B :=
  ⟨hB.trans h.1, fun S hS T hT hne => h.2 S (hB hS) T (hB hT) hne⟩

theorem exists_of_ge {N m : ℕ} (A : Finset (Finset ℕ)) (h : IsArithInterFamily N A)
    (hc : m ≤ A.card) : ∃ B : Finset (Finset ℕ), IsArithInterFamily N B ∧ B.card = m := by
  obtain ⟨B, hB, hcard⟩ := Finset.exists_subset_card_eq hc
  exact ⟨B, family_mono h hB, hcard⟩

theorem star_family_c (N c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ N) :
    ∃ F : Finset (Finset ℕ), F.card = N.choose 2 + 1 ∧
      ∀ s ∈ F, c ∈ s ∧ s ⊆ Finset.Icc 1 N ∧ s.card ≤ 3 := by
  classical
  let U := Finset.Icc 1 N
  let P := U.powersetCard 2
  let F := insert {c} (P.image (insert c))
  have hcU : c ∈ U := Finset.mem_Icc.mpr ⟨hc1, hcN⟩
  have pp {p : Finset ℕ} (hp : p ∈ P) : p ⊆ U ∧ p.card = 2 := Finset.mem_powersetCard.mp hp
  have erase {p q : Finset ℕ} (hp : p ∈ P) (hq : q ∈ P) (eq : insert c p = insert c q) :
      p = q := by
    by_cases a : c ∈ p <;> by_cases b : c ∈ q
    · simpa [a, b] using eq
    · have := congrArg Finset.card eq; simp [a, b, (pp hp).2, (pp hq).2] at this
    · have := congrArg Finset.card eq; simp [a, b, (pp hp).2, (pp hq).2] at this
    · simpa [a, b] using congrArg (fun z : Finset ℕ => z.erase c) eq
  have fresh : ({c} : Finset ℕ) ∉ P.image (insert c) := by
    rintro h
    obtain ⟨p, hp, eq⟩ := Finset.mem_image.mp h
    have card := Finset.card_le_card (Finset.subset_insert c p)
    rw [eq, (pp hp).2] at card; simp at card
  have size : F.card = N.choose 2 + 1 := by
    rw [Finset.card_insert_of_notMem fresh,
      Finset.card_image_of_injOn (fun _ hp _ hq => erase hp hq), Finset.card_powersetCard]
    simp [U]
  refine ⟨F, size, ?_⟩
  intro s hs
  rcases Finset.mem_insert.mp hs with rfl | mem
  · exact ⟨Finset.mem_singleton_self _, Finset.singleton_subset_iff.mpr hcU, by simp⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp mem
    refine ⟨Finset.mem_insert_self _ _, Finset.insert_subset hcU (pp hp).1, ?_⟩
    have := Finset.card_insert_le c p
    have sizep := (pp hp).2
    omega

theorem isAP3 (a b c : ℕ) (h1 : a < b) (h2 : b < c) (h3 : b - a = c - b) :
    IsAP {a, b, c} := by
  refine ⟨a, b - a, 3, by norm_num, by omega, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by norm_num, by omega⟩
    · exact ⟨1, by norm_num, by omega⟩
    · exact ⟨2, by norm_num, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · left; omega
    · right; left; omega
    · right; right; omega

theorem isAP4 (a b c e : ℕ) (h1 : a < b) (h2 : b < c) (h3 : c < e) (h4 : b - a = c - b)
    (h5 : c - b = e - c) : IsAP {a, b, c, e} := by
  refine ⟨a, b - a, 4, by norm_num, by omega, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by norm_num, by omega⟩
    · exact ⟨1, by norm_num, by omega⟩
    · exact ⟨2, by norm_num, by omega⟩
    · exact ⟨3, by norm_num, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; omega

theorem isAP5 (a b c e f : ℕ) (h1 : a < b) (h2 : b < c) (h3 : c < e) (h3' : e < f)
    (h4 : b - a = c - b) (h5 : c - b = e - c) (h6 : e - c = f - e) : IsAP {a, b, c, e, f} := by
  refine ⟨a, b - a, 5, by norm_num, by omega, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by norm_num, by omega⟩
    · exact ⟨1, by norm_num, by omega⟩
    · exact ⟨2, by norm_num, by omega⟩
    · exact ⟨3, by norm_num, by omega⟩
    · exact ⟨4, by norm_num, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; left; omega
    · right; right; right; right; omega

theorem card3_sorted (s : Finset ℕ) (h : s.card = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ s = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h
  obtain h | h | h | h | h | h : (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨
      (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x) := by omega
  · exact ⟨x, y, z, h.1, h.2, rfl⟩
  · exact ⟨x, z, y, h.1, h.2, by ext; simp; tauto⟩
  · exact ⟨y, x, z, h.1, h.2, by ext; simp; tauto⟩
  · exact ⟨y, z, x, h.1, h.2, by ext; simp; tauto⟩
  · exact ⟨z, x, y, h.1, h.2, by ext; simp; tauto⟩
  · exact ⟨z, y, x, h.1, h.2, by ext; simp; tauto⟩

theorem sub3 (m e : ℕ) (he : 0 < e) (hme : e ≤ m) (Y : Finset ℕ)
    (hY : ∀ x ∈ Y, x = m - e ∨ x = m ∨ x = m + e) (hm : m ∈ Y) : IsAP Y := by
  by_cases h1 : m - e ∈ Y <;> by_cases h2 : m + e ∈ Y
  · have : Y = {m - e, m, m + e} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact hY x
      · rintro (h | h | h) <;> subst h <;> assumption
    rw [this]; exact isAP3 _ _ _ (by omega) (by omega) (by omega)
  · have : Y = {m - e, m} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have := hY x hx
        have : x ≠ m + e := fun h => h2 (h ▸ hx)
        omega
      · rintro (h | h) <;> subst h <;> assumption
    rw [this]; exact isAP_pair _ _
  · have : Y = {m, m + e} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have := hY x hx
        have : x ≠ m - e := fun h => h1 (h ▸ hx)
        omega
      · rintro (h | h) <;> subst h <;> assumption
    rw [this]; exact isAP_pair _ _
  · have : Y = {m} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have := hY x hx
        have : x ≠ m - e := fun h => h1 (h ▸ hx)
        have : x ≠ m + e := fun h => h2 (h ▸ hx)
        omega
      · rintro rfl; exact hm
    rw [this]; exact isAP_single _

theorem sub5 (m d : ℕ) (hd : 0 < d) (hdm : 2 * d ≤ m) (Y : Finset ℕ)
    (hY : ∀ x ∈ Y, x = m - 2 * d ∨ x = m - d ∨ x = m ∨ x = m + d ∨ x = m + 2 * d)
    (h1 : m - d ∈ Y) (h2 : m ∈ Y) (h3 : m + d ∈ Y) : IsAP Y := by
  by_cases a : m - 2 * d ∈ Y <;> by_cases b : m + 2 * d ∈ Y
  · have : Y = {m - 2 * d, m - d, m, m + d, m + 2 * d} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact hY x
      · rintro (h | h | h | h | h) <;> subst h <;> assumption
    rw [this]; exact isAP5 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · have : Y = {m - 2 * d, m - d, m, m + d} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have := hY x hx
        have : x ≠ m + 2 * d := fun h => b (h ▸ hx)
        omega
      · rintro (h | h | h | h) <;> subst h <;> assumption
    rw [this]; exact isAP4 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · have : Y = {m - d, m, m + d, m + 2 * d} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have := hY x hx
        have : x ≠ m - 2 * d := fun h => a (h ▸ hx)
        omega
      · rintro (h | h | h | h) <;> subst h <;> assumption
    rw [this]; exact isAP4 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · have : Y = {m - d, m, m + d} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have := hY x hx
        have : x ≠ m - 2 * d := fun h => a (h ▸ hx)
        have : x ≠ m + 2 * d := fun h => b (h ▸ hx)
        omega
      · rintro (h | h | h) <;> subst h <;> assumption
    rw [this]; exact isAP3 _ _ _ (by omega) (by omega) (by omega)

set_option maxHeartbeats 1700000 in
theorem attainment : ∀ N : ℕ, 1 ≤ N → ∃ A : Finset (Finset ℕ), IsArithInterFamily N A ∧
    A.card = N.choose 2 + 1 + (N - 1) / 4 := by
  let gset (N m d j : ℕ) : Finset ℕ :=
    (Finset.Icc 1 N).filter (fun x =>
      x = m - d ∨ x = m ∨ x = m + d ∨ (j ≠ 2 ∧ x = m - 2 * d) ∨ (j ≠ 1 ∧ x = m + 2 * d))

  have mem_gset (N m d j x : ℕ) : x ∈ gset N m d j ↔ (1 ≤ x ∧ x ≤ N) ∧
      (x = m - d ∨ x = m ∨ x = m + d ∨ (j ≠ 2 ∧ x = m - 2 * d) ∨ (j ≠ 1 ∧ x = m + 2 * d)) := by
    simp only [gset, Finset.mem_filter, Finset.mem_Icc]

  have gset_sub (N m d j : ℕ) : gset N m d j ⊆ Finset.Icc 1 N :=
    Finset.filter_subset _ _

  have gset_card (N m k d j : ℕ) (hm1 : 2 * k + 1 ≤ m) (hmN : m + 2 * k ≤ N)
      (hd1 : 1 ≤ d) (hdk : d ≤ k) : 4 ≤ (gset N m d j).card := by
    by_cases hj : j = 1
    · have hsub : ({m - 2 * d, m - d, m, m + d} : Finset ℕ) ⊆ gset N m d j := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_gset]
        omega
      have hc : ({m - 2 * d, m - d, m, m + d} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
      exact hc ▸ Finset.card_le_card hsub
    · have hsub : ({m - d, m, m + d, m + 2 * d} : Finset ℕ) ⊆ gset N m d j := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_gset]
        omega
      have hc : ({m - d, m, m + d, m + 2 * d} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
      exact hc ▸ Finset.card_le_card hsub

  have gset_inj (N m k d j d' j' : ℕ) (hm1 : 2 * k + 1 ≤ m) (hmN : m + 2 * k ≤ N)
      (hd1 : 1 ≤ d) (hdk : d ≤ k) (hd1' : 1 ≤ d') (hdk' : d' ≤ k) (hj : j < 3) (hj' : j' < 3)
      (h : gset N m d j = gset N m d' j') : d = d' ∧ j = j' := by
    have key : ∀ x, x ∈ gset N m d j ↔ x ∈ gset N m d' j' := fun x => by rw [h]
    have a1 : m + d ∈ gset N m d' j' := (key _).mp (by rw [mem_gset]; omega)
    have a2 : m + d' ∈ gset N m d j := (key _).mpr (by rw [mem_gset]; omega)
    rw [mem_gset] at a1 a2
    have hdd : d = d' := by omega
    subst hdd
    refine ⟨rfl, ?_⟩
    have b1 : j ≠ 2 → j' ≠ 2 := fun hh => by
      have : m - 2 * d ∈ gset N m d j' := (key _).mp (by rw [mem_gset]; omega)
      rw [mem_gset] at this; omega
    have b2 : j' ≠ 2 → j ≠ 2 := fun hh => by
      have : m - 2 * d ∈ gset N m d j := (key _).mpr (by rw [mem_gset]; omega)
      rw [mem_gset] at this; omega
    have b3 : j ≠ 1 → j' ≠ 1 := fun hh => by
      have : m + 2 * d ∈ gset N m d j' := (key _).mp (by rw [mem_gset]; omega)
      rw [mem_gset] at this; omega
    have b4 : j' ≠ 1 → j ≠ 1 := fun hh => by
      have : m + 2 * d ∈ gset N m d j := (key _).mpr (by rw [mem_gset]; omega)
      rw [mem_gset] at this; omega
    omega

  have caseGG (m : ℕ) (s t : Finset ℕ) (hs : m ∈ s) (hsc : s.card ≤ 3) (ht : m ∈ t)
      (htc : t.card ≤ 3) (hne : s ≠ t) : IsAP (s ∩ t) := by
    apply isAP_of_card_le_two _ ⟨m, Finset.mem_inter.mpr ⟨hs, ht⟩⟩
    by_contra! big
    have a : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have b : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (a.symm.trans b)

  let Blocked (m k : ℕ) (s : Finset ℕ) : Prop :=
    ∃ d ∈ Finset.Icc 1 k, s = {m - 2 * d, m, m + d} ∨ s = {m - d, m, m + 2 * d}

  have caseGH (N m k d j : ℕ) (hm1 : 2 * k + 1 ≤ m) (hmN : m + 2 * k ≤ N)
      (hd1 : 1 ≤ d) (hdk : d ≤ k) (hj : j < 3) (s : Finset ℕ) (hs : m ∈ s) (hsc : s.card ≤ 3)
      (hblock : ¬ Blocked m k s) :
      IsAP (s ∩ gset N m d j) := by
    have hmt : m ∈ gset N m d j := by rw [mem_gset]; omega
    by_cases hc : (s ∩ gset N m d j).card ≤ 2
    · exact isAP_of_card_le_two _ ⟨m, Finset.mem_inter.mpr ⟨hs, hmt⟩⟩ hc
    · have e : s ∩ gset N m d j = s :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hcs : s.card = 3 := by rw [e] at hc; omega
      have hst : s ⊆ gset N m d j := by rw [← e]; exact Finset.inter_subset_right
      rw [e]
      obtain ⟨a, b, c, hab, hbc, rfl⟩ := card3_sorted s hcs
      have ha := hst (by simp : a ∈ ({a, b, c} : Finset ℕ))
      have hb := hst (by simp : b ∈ ({a, b, c} : Finset ℕ))
      have hc' := hst (by simp : c ∈ ({a, b, c} : Finset ℕ))
      simp only [mem_gset] at ha hb hc'
      have hmabc : m = a ∨ m = b ∨ m = c := by simpa using hs
      by_cases hap : b - a = c - b
      · exact isAP3 a b c hab hbc hap
      · exfalso
        have hdm : d ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hd1, hdk⟩
        have : (a = m - 2 * d ∧ b = m ∧ c = m + d) ∨ (a = m - d ∧ b = m ∧ c = m + 2 * d) := by
          omega
        rcases this with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact hblock ⟨d, hdm, Or.inl (by rw [h1, h2, h3])⟩
        · exact hblock ⟨d, hdm, Or.inr (by rw [h1, h2, h3])⟩

  have caseHH (N m k d j d' j' : ℕ) (hm1 : 2 * k + 1 ≤ m) (hmN : m + 2 * k ≤ N)
      (hd1 : 1 ≤ d) (hdk : d ≤ k) (hd1' : 1 ≤ d') (hdk' : d' ≤ k) :
      IsAP (gset N m d j ∩ gset N m d' j') := by
    have hmm : m ∈ gset N m d j ∩ gset N m d' j' := by
      rw [Finset.mem_inter, mem_gset, mem_gset]; omega
    by_cases hdd : d = d'
    · subst hdd
      apply sub5 m d (by omega) (by omega)
      · intro x hx
        rw [Finset.mem_inter, mem_gset, mem_gset] at hx
        omega
      · rw [Finset.mem_inter, mem_gset, mem_gset]; omega
      · exact hmm
      · rw [Finset.mem_inter, mem_gset, mem_gset]; omega
    · by_cases h1 : d' = 2 * d
      · apply sub3 m (2 * d) (by omega) (by omega)
        · intro x hx
          rw [Finset.mem_inter, mem_gset, mem_gset] at hx
          omega
        · exact hmm
      · by_cases h2 : d = 2 * d'
        · apply sub3 m (2 * d') (by omega) (by omega)
          · intro x hx
            rw [Finset.mem_inter, mem_gset, mem_gset] at hx
            omega
          · exact hmm
        · apply sub3 m d (by omega) (by omega)
          · intro x hx
            rw [Finset.mem_inter, mem_gset, mem_gset] at hx
            omega
          · exact hmm

  have big_family (N m k : ℕ) (hm1 : 2 * k + 1 ≤ m) (hmN : m + 2 * k ≤ N) :
      ∃ F : Finset (Finset ℕ), IsArithInterFamily N F ∧ N.choose 2 + 1 + k ≤ F.card := by
    classical
    obtain ⟨S, hScard, hSprop⟩ := star_family_c N m (by omega) (by omega)
    let G := S.filter (fun s => ¬ Blocked m k s)
    let H := (Finset.Icc 1 k ×ˢ Finset.range 3).image (fun p => gset N m p.1 p.2)
    have hGS : ∀ s ∈ G, s ∈ S := fun s hs => (Finset.mem_filter.mp hs).1
    have hHmem : ∀ t ∈ H, ∃ d j, 1 ≤ d ∧ d ≤ k ∧ j < 3 ∧ t = gset N m d j := by
      intro t ht
      obtain ⟨⟨d, j⟩, hp, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
      exact ⟨d, j, hp.1.1, hp.1.2, hp.2, rfl⟩
    have hHcard : H.card = 3 * k := by
      rw [Finset.card_image_of_injOn, Finset.card_product, Nat.card_Icc, Finset.card_range]
      · simp; ring
      · rintro ⟨d, j⟩ hp ⟨d', j'⟩ hp' h
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc,
          Finset.mem_range] at hp hp'
        have := gset_inj N m k d j d' j' hm1 hmN hp.1.1 hp.1.2 hp'.1.1 hp'.1.2 hp.2 hp'.2 h
        rw [this.1, this.2]
    have hdisj : Disjoint G H := by
      rw [Finset.disjoint_left]
      intro s hsG hsH
      obtain ⟨d, j, hd1, hdk, hj, rfl⟩ := hHmem s hsH
      have h1 := (hSprop _ (hGS _ hsG)).2.2
      have h2 := gset_card N m k d j hm1 hmN hd1 hdk
      omega
    have hGcard : S.card ≤ G.card + 2 * k := by
      have h1 : G.card + (S.filter (fun s => ¬ ¬ Blocked m k s)).card = S.card :=
        Finset.card_filter_add_card_filter_not _
      have hsub : S.filter (fun s => ¬ ¬ Blocked m k s) ⊆
          (Finset.Icc 1 k).image (fun d => ({m - 2 * d, m, m + d} : Finset ℕ)) ∪
          (Finset.Icc 1 k).image (fun d => ({m - d, m, m + 2 * d} : Finset ℕ)) := by
        intro s hs
        have hs' : Blocked m k s := not_not.mp (Finset.mem_filter.mp hs).2
        obtain ⟨d, hd, h | h⟩ := hs'
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d, hd, h.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, hd, h.symm⟩)
      have h2 := Finset.card_le_card hsub
      have h3 := Finset.card_union_le
        ((Finset.Icc 1 k).image (fun d => ({m - 2 * d, m, m + d} : Finset ℕ)))
        ((Finset.Icc 1 k).image (fun d => ({m - d, m, m + 2 * d} : Finset ℕ)))
      have h4 := Finset.card_image_le (s := Finset.Icc 1 k)
        (f := fun d => ({m - 2 * d, m, m + d} : Finset ℕ))
      have h5 := Finset.card_image_le (s := Finset.Icc 1 k)
        (f := fun d => ({m - d, m, m + 2 * d} : Finset ℕ))
      rw [Nat.card_Icc] at h4 h5
      omega
    refine ⟨G ∪ H, ⟨?_, ?_⟩, ?_⟩
    · intro s hs
      rw [Finset.mem_powerset]
      rcases Finset.mem_union.mp hs with h | h
      · exact (hSprop s (hGS s h)).2.1
      · obtain ⟨d, j, -, -, -, rfl⟩ := hHmem s h
        exact gset_sub N m d j
    · intro s hs t ht hne
      rcases Finset.mem_union.mp hs with hsG | hsH <;> rcases Finset.mem_union.mp ht with htG | htH
      · have p1 := hSprop s (hGS s hsG)
        have p2 := hSprop t (hGS t htG)
        exact caseGG m s t p1.1 p1.2.2 p2.1 p2.2.2 hne
      · obtain ⟨d, j, hd1, hdk, hj, rfl⟩ := hHmem t htH
        have p1 := hSprop s (hGS s hsG)
        exact caseGH N m k d j hm1 hmN hd1 hdk hj s p1.1 p1.2.2 (Finset.mem_filter.mp hsG).2
      · obtain ⟨d, j, hd1, hdk, hj, rfl⟩ := hHmem s hsH
        have p2 := hSprop t (hGS t htG)
        rw [Finset.inter_comm]
        exact caseGH N m k d j hm1 hmN hd1 hdk hj t p2.1 p2.2.2 (Finset.mem_filter.mp htG).2
      · obtain ⟨d, j, hd1, hdk, hj, rfl⟩ := hHmem s hsH
        obtain ⟨d', j', hd1', hdk', hj', rfl⟩ := hHmem t htH
        exact caseHH N m k d j d' j' hm1 hmN hd1 hdk hd1' hdk'
    · rw [Finset.card_union_of_disjoint hdisj, hHcard]
      omega

  intro N hN
  obtain ⟨F, hF, hc⟩ := big_family N ((N + 1) / 2) ((N - 1) / 4) (by omega) (by omega)
  exact exists_of_ge F hF hc

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/arxiv-2607.23004.R1.H3.lean#L213-L370 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
lemma cross_count {L R : ℕ} {T : Finset (ℕ × ℕ)}
    (hT : T ⊆ Icc 1 L ×ˢ Icc 1 R) :
    T.card + (L-1) + (R-1) ≤
      (T.filter fun p => Nat.Coprime p.1 p.2).card +
      ((Icc 1 L ×ˢ Icc 1 L).filter (fun p => p.1 < p.2 ∧ Nat.Coprime p.1 p.2)).card +
      ((Icc 1 R ×ˢ Icc 1 R).filter (fun p => p.1 < p.2 ∧ Nat.Coprime p.1 p.2)).card +
      (if 2 ≤ L ∧ 2 ≤ R then 1 else 0) := by
  /- Coprime pairs `(p, q)` with `2 ≤ p < q ≤ n`. -/
  let PR (n : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter (fun c => c.1 < c.2 ∧ Nat.Coprime c.1 c.2)

  /- Cells `(l, r)` with `1 ≤ l < r`, `l ≤ L`, `r ≤ R`, `gcd(l, r) > 1`. -/
  let NCu (L R : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 R)).filter (fun c => c.1 < c.2 ∧ ¬ Nat.Coprime c.1 c.2)

  /- Cells `(l, r)` with `1 ≤ l ≤ L`, `1 ≤ r ≤ R`, `gcd(l, r) > 1`. -/
  let NC (L R : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 R)).filter (fun c => ¬ Nat.Coprime c.1 c.2)

  let psi (c : ℕ × ℕ) : ℕ × ℕ := (c.2 / Nat.gcd c.1 c.2, c.2 - (c.2 - c.1) / Nat.gcd c.1 c.2)

  let chi (c : ℕ × ℕ) : ℕ × ℕ := ((c.2 / c.1 + 1) * (c.2 % c.1), (c.2 / c.1 + 1) * c.1)

  /- The pairs `(q - 1, q)` with `n / 2 + 2 ≤ q ≤ n`. -/
  let Missed (n : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc (n / 2 + 2) n).image (fun q => (q - 1, q))

  /- The diagonal cells `(g, g)` with `2 ≤ g ≤ m`. -/
  let Dg (m : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 2 m).image (fun g => (g, g))

  have psi_spec {l r : ℕ} (hl : 1 ≤ l) (hlr : l < r) (hnc : ¬ Nat.Coprime l r) :
      ∃ g a k : ℕ, 1 ≤ g ∧ 1 ≤ a ∧ a < k ∧ Nat.Coprime a k ∧ l = (g + 1) * a ∧ r = (g + 1) * k ∧
        psi (l, r) = (k, g * k + a) := by
    have hgpos : 0 < Nat.gcd l r := Nat.gcd_pos_of_pos_left r (by omega)
    have hg2 : 2 ≤ Nat.gcd l r := by
      by_contra h
      apply hnc
      have h1 : Nat.gcd l r = 1 := by omega
      exact h1
    obtain ⟨g, hg⟩ : ∃ g, Nat.gcd l r = g + 1 := ⟨Nat.gcd l r - 1, by omega⟩
    have hcop0 := Nat.coprime_div_gcd_div_gcd hgpos
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left l r
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right l r
    rw [hg] at ha hk hcop0
    have h1 : l / (g + 1) = a := by rw [ha]; exact Nat.mul_div_cancel_left a (by omega)
    have h2 : r / (g + 1) = k := by rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
    rw [h1, h2] at hcop0
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · rw [h0] at ha; omega
      · exact h0
    have hak : a < k := by
      rw [ha, hk] at hlr
      exact Nat.lt_of_mul_lt_mul_left hlr
    refine ⟨g, a, k, by omega, ha1, hak, hcop0, ha, hk, ?_⟩
    have h3 : (r - l) / (g + 1) = k - a := by
      rw [ha, hk, ← Nat.mul_sub]
      exact Nat.mul_div_cancel_left (k - a) (by omega)
    have h4 : r - (k - a) = g * k + a := by
      have h5 : (g + 1) * k = g * k + k := by ring
      omega
    simp only [psi]
    rw [hg, h2, h3, h4]

  have chi_psi {l r : ℕ} (hl : 1 ≤ l) (hlr : l < r) (hnc : ¬ Nat.Coprime l r) :
      chi (psi (l, r)) = (l, r) := by
    obtain ⟨g, a, k, hg, ha, hak, hcop, hl', hr', hpsi⟩ := psi_spec hl hlr hnc
    rw [hpsi]
    simp only [chi]
    have h1 : (g * k + a) / k = g := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < k), Nat.div_eq_of_lt hak]
      simp
    have h2 : (g * k + a) % k = a := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hak]
    rw [h1, h2, hl', hr']

  have psi_mem {L R : ℕ} {c : ℕ × ℕ} (hc : c ∈ NCu L R) : psi c ∈ PR R \ Missed R := by
    obtain ⟨l, r⟩ := c
    simp only [NCu, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
    obtain ⟨⟨⟨hl1, hlL⟩, hr1, hrR⟩, hlr, hnc⟩ := hc
    obtain ⟨g, a, k, hg, ha, hak, hcop, hl', hr', hpsi⟩ := psi_spec hl1 hlr hnc
    rw [hpsi]
    have hexp : (g + 1) * k = g * k + k := by ring
    have hkk : k ≤ g * k := Nat.le_mul_of_pos_left k (by omega)
    rw [Finset.mem_sdiff]
    constructor
    · simp only [PR, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, ?_⟩
      exact (Nat.coprime_mul_right_add_right k a g).mpr hcop.symm
    · simp only [Missed, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, not_exists, not_and]
      rintro q ⟨hq1, hq2⟩ hqk hqq
      have hg1 : g = 1 := by
        by_contra hne
        have h2 : 2 * k ≤ g * k := Nat.mul_le_mul_right k (by omega)
        omega
      subst hg1
      omega

  have missed_sub (n : ℕ) : Missed n ⊆ PR n := by
    intro c hc
    simp only [Missed, Finset.mem_image, Finset.mem_Icc] at hc
    obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hc
    simp only [PR, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
    simp

  have missed_card (n : ℕ) : (Missed n).card = n - (n / 2 + 1) := by
    dsimp only [Missed]
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Nat.card_Icc]
    omega

  have ncu_le (L R : ℕ) : (NCu L R).card + (R - (R / 2 + 1)) ≤ (PR R).card := by
    have hleft : ∀ c ∈ NCu L R, chi (psi c) = c := by
      rintro ⟨l, r⟩ hc
      simp only [NCu, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
      exact chi_psi hc.1.1.1 hc.2.1 hc.2.2
    have hinj : Set.InjOn psi (NCu L R : Set (ℕ × ℕ)) := by
      intro c hc c' hc' h
      calc c = chi (psi c) := (hleft c (Finset.mem_coe.mp hc)).symm
        _ = chi (psi c') := by rw [h]
        _ = c' := hleft c' (Finset.mem_coe.mp hc')
    have h1 : (NCu L R).card ≤ (PR R \ Missed R).card :=
      Finset.card_le_card_of_injOn psi (fun c hc => psi_mem hc) hinj
    have h2 := Finset.card_sdiff_add_card_eq_card (missed_sub R)
    rw [missed_card] at h2
    omega

  /- The counting inequality: non-coprime cells of an `L × R` rectangle against coprime pairs. -/
  have nc_le (L R : ℕ) :
      (NC L R).card ≤ (PR L).card + (PR R).card + (if 2 ≤ L ∧ 2 ≤ R then 1 else 0) := by
    have hsub : NC L R ⊆ NCu L R ∪ ((NCu R L).image Prod.swap ∪ Dg (min L R)) := by
      rintro ⟨l, r⟩ hc
      simp only [NC, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
      obtain ⟨⟨⟨hl1, hlL⟩, hr1, hrR⟩, hnc⟩ := hc
      rw [Finset.mem_union, Finset.mem_union]
      rcases Nat.lt_trichotomy l r with h | h | h
      · left
        simp only [NCu, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨hl1, hlL⟩, hr1, hrR⟩, h, hnc⟩
      · right; right
        subst h
        dsimp only [Dg]
        rw [Finset.mem_image]
        refine ⟨l, ?_, rfl⟩
        rw [Finset.mem_Icc]
        have h1 : l ≠ 1 := by
          rintro rfl
          exact hnc (Nat.coprime_one_left 1)
        omega
      · right; left
        rw [Finset.mem_image]
        refine ⟨(r, l), ?_, rfl⟩
        simp only [NCu, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨hr1, hrR⟩, hl1, hlL⟩, h, fun hcop => hnc hcop.symm⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (NCu L R) ((NCu R L).image Prod.swap ∪ Dg (min L R))
    have h3 := Finset.card_union_le ((NCu R L).image Prod.swap) (Dg (min L R))
    have h4 : ((NCu R L).image Prod.swap).card ≤ (NCu R L).card := Finset.card_image_le
    have h5 : (Dg (min L R)).card ≤ min L R + 1 - 2 := by
      have h := Finset.card_image_le (s := Finset.Icc 2 (min L R)) (f := fun g : ℕ => (g, g))
      rw [Nat.card_Icc] at h
      exact h
    have h6 := ncu_le L R
    have h7 := ncu_le R L
    split_ifs with h
    · omega
    · omega

  /- The distance-one row pays for the non-mixed runs of orders at least three. -/
  have axis_count (L : ℕ) :
      (PR L).card + (L - 1) ≤
      ((Icc 1 L ×ˢ Icc 1 L).filter (fun p => p.1 < p.2 ∧ Nat.Coprime p.1 p.2)).card := by
    let T := (Icc 2 L).image (fun i => ((1 : ℕ),i))
    have ht : T.card = L - 1 := by
      rw [show T = _ from rfl, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
        Nat.card_Icc]
      omega
    have disj : Disjoint (PR L) T := by
      rw [disjoint_left]
      rintro p hp h
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      have h1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1).1
      exact absurd (show 2 ≤ (1 : ℕ) from h1) (by decide)
    rw [← ht, ← card_union_of_disjoint disj]
    apply card_le_card
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨h, hg⟩ := mem_filter.mp h
      obtain ⟨h1,h2⟩ := mem_product.mp h
      rw [mem_Icc] at h1 h2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩,hg⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      rw [mem_Icc] at hi
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, mem_Icc.mpr ⟨by omega,hi.2⟩⟩,
        show 1 < i by omega, Nat.coprime_one_left _⟩

  have hbad : T.filter (fun p => ¬Nat.Coprime p.1 p.2) ⊆ NC L R := by
    intro p hp
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hT hp,hc⟩
  have := card_filter_add_card_filter_not (s := T) (fun p => Nat.Coprime p.1 p.2)
  have := nc_le L R
  have := axis_count L
  have := axis_count R
  have := card_le_card hbad
  omega

lemma axis_floor (L : ℕ) :
    L-1 ≤ ((Icc 1 L ×ˢ Icc 1 L).filter (fun p => p.1 < p.2 ∧ Nat.Coprime p.1 p.2)).card := by
  have h := cross_count (T := ∅) (L := L) (R := 0) (empty_subset _)
  simpa using h

open Finset ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos272.erdos_272.variants.szabo_strong.lean#L595-L624 (via LTS Wiki)
lemma sum_inv_sq_tail (K M : ℕ) (hK : 1 <= K) : ∑ d ∈ Icc (K + 1) M, (1 : ℝ) / (d : ℝ) ^ 2 <= 1 / (K : ℝ) := by
 have h1 : ∑ d ∈ Icc (K + 1) M, (1 : ℝ) / (d : ℝ) ^ 2
     <= ∑ d ∈ Icc (K + 1) M, ((1 : ℝ) / (d - 1 : ℕ) - 1 / (d : ℝ)) := by
   apply sum_le_sum;intro d hd;have hdK : K + 1 <= d := (mem_Icc.mp hd).1;have hd2 : 2 <= d := by omega
   have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
   have hdm : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
   rw [hdm]
   have hdmpos : (0 : ℝ) < (d : ℝ) - 1 := by
     have : (2 : ℝ) <= (d : ℝ) := by exact_mod_cast hd2
     linarith
   rw [div_sub_div _ _ (ne_of_gt hdmpos) (ne_of_gt hdpos)];have hnum : 1 * (d : ℝ) - ((d : ℝ) - 1) * 1 = 1 := by ring
   rw [hnum];apply one_div_le_one_div_of_le (by positivity);nlinarith
 refine le_trans h1 ?_
 by_cases hM : M < K + 1
 . have : Icc (K + 1) M = ∅ := by
     ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
   rw [this]; simp
 . have htel : ∀ j : ℕ, ∑ d ∈ Icc (K + 1) (j + K + 1), ((1 : ℝ) / (d - 1 : ℕ) - 1 / (d : ℝ)) = 1 / (K : ℝ) - 1 / (j + K + 1 : ℕ) := by
     intro j
     induction j with
     | zero =>
       simp only [zero_add, Finset.Icc_self, sum_singleton, add_tsub_cancel_right]
     | succ t iht =>
       have hI : Icc (K + 1) (t + 1 + K + 1) = insert (t + 1 + K + 1) (Icc (K + 1) (t + K + 1)) := by
         ext x; simp only [mem_Icc, mem_insert]; omega
       rw [hI, sum_insert (by simp), iht];have hsub : t + 1 + K + 1 - 1 = t + K + 1 := by omega
       rw [hsub]; ring
   have hMeq : M = (M - (K + 1)) + K + 1 := by omega
   rw [hMeq, htel (M - (K + 1))];have hpos : (0 : ℝ) <= 1 / ((M - (K + 1) + K + 1 : ℕ) : ℝ) := by positivity
   linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos272.erdos_272.variants.szabo_strong.lean#L1758-L1788 (via LTS Wiki)
lemma coprime_density_of_div_bound_aux {M : ℕ} {T : Finset (ℕ × ℕ)} (P : Finset ℕ) (hP_mem : ∀ q < 32, q.Prime -> q ∈ P) (hP_sub : ∀ m ∈ P, 1 <= m /\ m <= 31) (hP_sum : ∑ m ∈ P, (1 : ℝ) / (m : ℝ) ^ 2 <= 447 / 1000) (hbd1 : ∀ p ∈ T, 1 <= p.1 /\ p.1 <= M) (hdiv_bound : ∀ m : ℕ, 1 <= m -> m ^ 2 * (T.filter (fun p => m ∣ p.1 /\ m ∣ p.2)).card <= T.card) : (52 / 100 : ℝ) * (T.card : ℝ) <= ((T.filter (fun p => Nat.Coprime p.1 p.2)).card : ℝ) := by
 let B := P ∪ Icc 32 M
 have hcov : T.filter (fun p => ¬ Nat.Coprime p.1 p.2) ⊆ B.biUnion (fun m => T.filter (fun p => m ∣ p.1 /\ m ∣ p.2)) := by
   intro p hp;have hpT : p ∈ T := (mem_filter.mp hp).1;have hncop : ¬ Nat.Coprime p.1 p.2 := (mem_filter.mp hp).2;rw [Nat.coprime_iff_gcd_eq_one] at hncop;obtain ⟨q, hqpr, hqdvd⟩ := Nat.exists_prime_and_dvd hncop;have hq1 : q ∣ p.1 := dvd_trans hqdvd (Nat.gcd_dvd_left p.1 p.2);have hq2 : q ∣ p.2 := dvd_trans hqdvd (Nat.gcd_dvd_right p.1 p.2);have hp1I := hbd1 p hpT;have hqle : q <= M := le_trans (Nat.le_of_dvd (by omega) hq1) hp1I.2
   refine mem_biUnion.mpr ⟨q, ?_, mem_filter.mpr ⟨hpT, hq1, hq2⟩⟩
   by_cases hq32 : 32 <= q
   . exact mem_union_right _ (mem_Icc.mpr ⟨hq32, hqle⟩)
   . exact mem_union_left _ (hP_mem q (by omega) hqpr)
 have hbad : ((T.filter (fun p => ¬ Nat.Coprime p.1 p.2)).card : ℝ) <= (48 / 100 : ℝ) * (T.card : ℝ) := by
   have h1 : ((T.filter (fun p => ¬ Nat.Coprime p.1 p.2)).card : ℝ) <= ∑ m ∈ B, ((T.filter (fun p => m ∣ p.1 /\ m ∣ p.2)).card : ℝ) := by exact_mod_cast le_trans (card_le_card hcov) card_biUnion_le
   refine le_trans h1 ?_
   have h2 : ∑ m ∈ B, ((T.filter (fun p => m ∣ p.1 /\ m ∣ p.2)).card : ℝ) <= ∑ m ∈ B, (T.card : ℝ) / (m : ℝ) ^ 2 := by
     apply sum_le_sum;intro m hm
     have hm1 : 1 <= m := by
       rcases mem_union.mp hm with h | h
       . exact (hP_sub m h).1
       . have := (mem_Icc.mp h).1; omega
     have hleR : ((m : ℝ) ^ 2) * ((T.filter (fun p => m ∣ p.1 /\ m ∣ p.2)).card : ℝ) <= (T.card : ℝ) := by exact_mod_cast hdiv_bound m hm1
     have hmpos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
     rw [le_div_iff₀ hmpos]; linarith
   refine le_trans h2 ?_
   have hdisj : Disjoint P (Icc 32 M) := by
     rw [Finset.disjoint_left]; intro m h1 h2;have := (hP_sub m h1).2;have := (mem_Icc.mp h2).1;omega
   have hsum_eq : ∑ m ∈ B, (T.card : ℝ) / (m : ℝ) ^ 2 = (T.card : ℝ) * ((∑ m ∈ P, (1 : ℝ) / (m : ℝ) ^ 2) + (∑ m ∈ Icc 32 M, (1 : ℝ) / (m : ℝ) ^ 2)) := by
     rw [sum_union hdisj, mul_add, mul_sum, mul_sum]
     congr 1 <;> (apply sum_congr rfl; intro m _; ring)
   rw [hsum_eq];have hTsum := sum_inv_sq_tail 31 M (by norm_num);have htot : (∑ m ∈ P, (1 : ℝ) / (m : ℝ) ^ 2) + (∑ m ∈ Icc 32 M, (1 : ℝ) / (m : ℝ) ^ 2) <= 48 / 100 := by linarith [hP_sum, hTsum]
   have hmul := mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg (α := ℝ) T.card);linarith
 have hpart : (T.filter (fun p => Nat.Coprime p.1 p.2)).card + (T.filter (fun p => ¬ Nat.Coprime p.1 p.2)).card = T.card := by rw [<- card_union_of_disjoint (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq]
 have hpartR : ((T.filter (fun p => Nat.Coprime p.1 p.2)).card : ℝ) + ((T.filter (fun p => ¬ Nat.Coprime p.1 p.2)).card : ℝ) = (T.card : ℝ) := by exact_mod_cast hpart
 linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos272.erdos_272.variants.szabo_strong.lean#L1789-L1789 (via LTS Wiki)
lemma coprime_density_of_div_bound {M : ℕ} {T : Finset (ℕ × ℕ)} (hbd1 : ∀ p ∈ T, 1 <= p.1 /\ p.1 <= M) (hdiv_bound : ∀ m : ℕ, 1 <= m -> m ^ 2 * (T.filter (fun p => m ∣ p.1 /\ m ∣ p.2)).card <= T.card) : (52 / 100 : ℝ) * (T.card : ℝ) <= ((T.filter (fun p => Nat.Coprime p.1 p.2)).card : ℝ) := coprime_density_of_div_bound_aux {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} (by decide) (by decide) (by norm_num) hbd1 hdiv_bound

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos272.erdos_272.variants.szabo_strong.lean#L1790-L1812 (via LTS Wiki)
lemma downward_closed_coprime_rect {L R : ℕ} {T : Finset (ℕ × ℕ)} (hsub : T ⊆ Icc 1 L ×ˢ Icc 1 R) (hdown : ∀ i j i' j', (i, j) ∈ T -> 1 <= i' -> i' <= i -> 1 <= j' -> j' <= j -> (i', j') ∈ T) : (52 / 100 : ℝ) * (T.card : ℝ) <= ((T.filter (fun p => Nat.Coprime p.1 p.2)).card : ℝ) := by
 refine coprime_density_of_div_bound (M := L) (fun p hp => mem_Icc.mp (mem_product.mp (hsub hp)).1) ?_
 intro m hm
 let Tm := T.filter (fun p => m ∣ p.1 /\ m ∣ p.2)
 let U := Tm ×ˢ (range m ×ˢ range m)
 have hmaps : ∀ x ∈ U, (x.1.1 - x.2.1, x.1.2 - x.2.2) ∈ T := by
   intro x hx;obtain ⟨hx1, hx2⟩ := mem_product.mp hx;obtain ⟨hxT, hm1, hm2⟩ := mem_filter.mp hx1;obtain ⟨hu, hv⟩ := mem_product.mp hx2;have hult : x.2.1 < m := mem_range.mp hu;have hvlt : x.2.2 < m := mem_range.mp hv;have h1pos : 1 <= x.1.1 := (mem_Icc.mp (mem_product.mp (hsub hxT)).1).1;have h2pos : 1 <= x.1.2 := (mem_Icc.mp (mem_product.mp (hsub hxT)).2).1;have h1ge : m <= x.1.1 := Nat.le_of_dvd (by omega) hm1;have h2ge : m <= x.1.2 := Nat.le_of_dvd (by omega) hm2;exact hdown x.1.1 x.1.2 (x.1.1 - x.2.1) (x.1.2 - x.2.2) hxT (by omega) (Nat.sub_le _ _) (by omega) (Nat.sub_le _ _)
 have hinj : Set.InjOn (fun x : (ℕ × ℕ) × (ℕ × ℕ) => (x.1.1 - x.2.1, x.1.2 - x.2.2)) (U : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
   intro x hx y hy heq;obtain ⟨hx1, hx2⟩ := mem_product.mp (mem_coe.mp hx);obtain ⟨hy1, hy2⟩ := mem_product.mp (mem_coe.mp hy);obtain ⟨hxT, hxm1, hxm2⟩ := mem_filter.mp hx1;obtain ⟨hyT, hym1, hym2⟩ := mem_filter.mp hy1;obtain ⟨hxu, hxv⟩ := mem_product.mp hx2;obtain ⟨hyu, hyv⟩ := mem_product.mp hy2;have hxult := mem_range.mp hxu;have hxvlt := mem_range.mp hxv;have hyult := mem_range.mp hyu;have hyvlt := mem_range.mp hyv;have hfst : x.1.1 - x.2.1 = y.1.1 - y.2.1 := congrArg Prod.fst heq;have hsnd : x.1.2 - x.2.2 = y.1.2 - y.2.2 := congrArg Prod.snd heq
   have h1pos_x : m <= x.1.1 := Nat.le_of_dvd (by have := (mem_Icc.mp (mem_product.mp (hsub hxT)).1).1; omega) hxm1;have h1pos_y : m <= y.1.1 := Nat.le_of_dvd (by have := (mem_Icc.mp (mem_product.mp (hsub hyT)).1).1; omega) hym1;have h2pos_x : m <= x.1.2 := Nat.le_of_dvd (by have := (mem_Icc.mp (mem_product.mp (hsub hxT)).2).1; omega) hxm2;have h2pos_y : m <= y.1.2 := Nat.le_of_dvd (by have := (mem_Icc.mp (mem_product.mp (hsub hyT)).2).1; omega) hym2
   have huniq : ∀ a b u v : ℕ, m ∣ a -> m ∣ b -> u < m -> v < m -> m <= a -> m <= b -> a - u = b - v -> a = b /\ u = v := by
     intro a b u v hma hmb hu hv ha hb hsub';obtain ⟨ka, rfl⟩ := hma;obtain ⟨kb, rfl⟩ := hmb
     have hkeq : ka = kb := by
       by_contra hne
       rcases lt_or_gt_of_ne hne with h | h
       . have : m * (ka + 1) <= m * kb := Nat.mul_le_mul_left m h
         rw [mul_add, mul_one] at this; omega
       . have : m * (kb + 1) <= m * ka := Nat.mul_le_mul_left m h
         rw [mul_add, mul_one] at this; omega
     subst hkeq; exact ⟨rfl, by omega⟩
   have ⟨h1a, h1u⟩ := huniq x.1.1 y.1.1 x.2.1 y.2.1 hxm1 hym1 hxult hyult h1pos_x h1pos_y hfst;have ⟨h2a, h2v⟩ := huniq x.1.2 y.1.2 x.2.2 y.2.2 hxm2 hym2 hxvlt hyvlt h2pos_x h2pos_y hsnd;exact Prod.ext (Prod.ext h1a h2a) (Prod.ext h1u h2v)
 have hcard := card_le_card_of_injOn _ (fun x hx => mem_coe.mpr (hmaps x (mem_coe.mp hx))) hinj;rw [card_product, card_product, card_range] at hcard;have hmul : Tm.card * (m * m) = m ^ 2 * Tm.card := by ring
 dsimp only [Tm] at hcard hmul;omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos272.erdos_272.variants.szabo_strong.lean#L1813-L1880 (via LTS Wiki)
lemma coprime_pairs_triangle_ge (L : ℕ) : (52 / 100 : ℝ) * ((L * (L - 1) / 2 : ℕ) : ℝ) <= ((((Icc 1 L ×ˢ Icc 1 L).filter (fun p => p.1 < p.2 /\ Nat.Coprime p.1 p.2)).card) : ℝ) := by
 have htri_card : ∀ n : ℕ, ((Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.1 < p.2)).card = n * (n - 1) / 2 := by
   intro n
   have hbij : ((Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.1 < p.2)).card = ((Icc 1 n).powersetCard 2).card := by
     refine card_bij (fun p _ => ({p.1, p.2} : Finset ℕ)) ?_ ?_ ?_
     . intro p hp
       obtain ⟨hpP, hlt⟩ := mem_filter.mp hp;obtain ⟨h1, h2⟩ := mem_product.mp hpP
       refine mem_powersetCard.mpr ⟨?_, card_pair (by omega)⟩
       intro x hx; rcases mem_insert.mp hx with rfl | hx'
       . exact h1
       . rw [mem_singleton.mp hx']; exact h2
     . intro p1 hp1 p2 hp2 heq
       have hlt1 := (mem_filter.mp hp1).2;have hlt2 := (mem_filter.mp hp2).2;have h1mem : p1.1 ∈ ({p2.1, p2.2} : Finset ℕ) := by rw [<- heq]; simp
       have h2mem : p1.2 ∈ ({p2.1, p2.2} : Finset ℕ) := by rw [<- heq]; simp
       have h3mem : p2.1 ∈ ({p1.1, p1.2} : Finset ℕ) := by rw [heq]; simp
       have h4mem : p2.2 ∈ ({p1.1, p1.2} : Finset ℕ) := by rw [heq]; simp
       simp only [mem_insert, mem_singleton] at h1mem h2mem h3mem h4mem;exact Prod.ext (by omega) (by omega)
     . intro s hs
       obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs;obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
       rcases lt_or_gt_of_ne hab with hlt | hgt
       . exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨hsub (by simp), hsub (by simp)⟩, hlt⟩, rfl⟩
       . exact ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hsub (by simp), hsub (by simp)⟩, hgt⟩, by ext x; simp [or_comm]⟩
   rw [hbij, card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel, Nat.choose_two_right]
 let Tri := (Icc 1 L ×ˢ Icc 1 L).filter (fun p => p.1 < p.2)
 have hTri_card : Tri.card = L * (L - 1) / 2 := htri_card L
 have hfeq : Tri.filter (fun p => Nat.Coprime p.1 p.2) = (Icc 1 L ×ˢ Icc 1 L).filter (fun p => p.1 < p.2 /\ Nat.Coprime p.1 p.2) := by
   ext p; simp only [Tri, mem_filter]; tauto
 rw [<- hTri_card, <- hfeq]
 refine coprime_density_of_div_bound (M := L) (fun p hp => mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1) ?_
 intro m hm
 set q := L / m
 have hTm_le : (Tri.filter (fun p => m ∣ p.1 /\ m ∣ p.2)).card <= q * (q - 1) / 2 := by
   rw [<- htri_card q]
   refine card_le_card_of_injOn (fun p => (p.1 / m, p.2 / m)) ?_ ?_
   . intro p hp
     obtain ⟨hpTri, hm1, hm2⟩ := mem_filter.mp (mem_coe.mp hp);obtain ⟨hpP, hlt⟩ := mem_filter.mp hpTri;obtain ⟨h1, h2⟩ := mem_product.mp hpP;have h1I := mem_Icc.mp h1;have h2I := mem_Icc.mp h2;have hp1 := Nat.mul_div_cancel' hm1;have hp2 := Nat.mul_div_cancel' hm2
     refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩)
     . dsimp only
       exact mem_Icc.mpr ⟨(Nat.one_le_div_iff (by omega)).mpr (Nat.le_of_dvd (by omega) hm1), Nat.div_le_div_right h1I.2⟩
     . dsimp only
       exact mem_Icc.mpr ⟨(Nat.one_le_div_iff (by omega)).mpr (Nat.le_of_dvd (by omega) hm2), Nat.div_le_div_right h2I.2⟩
     . dsimp only
       by_contra hge;have : m * (p.2 / m) <= m * (p.1 / m) := Nat.mul_le_mul_left m (by omega);omega
   . intro p1 hp1 p2 hp2 heq
     obtain ⟨-, hm1a, hm1b⟩ := mem_filter.mp (mem_coe.mp hp1);obtain ⟨-, hm2a, hm2b⟩ := mem_filter.mp (mem_coe.mp hp2);have hfst : p1.1 / m = p2.1 / m := congrArg Prod.fst heq;have hsnd : p1.2 / m = p2.2 / m := congrArg Prod.snd heq;exact Prod.ext (by rw [<- Nat.mul_div_cancel' hm1a, <- Nat.mul_div_cancel' hm2a, hfst]) (by rw [<- Nat.mul_div_cancel' hm1b, <- Nat.mul_div_cancel' hm2b, hsnd])
 rw [hTri_card]
 refine le_trans (Nat.mul_le_mul_left (m ^ 2) hTm_le) ?_
 have hmq : m * q <= L := Nat.mul_div_le L m
 have heven_mul : ∀ n : ℕ, 2 ∣ n * (n - 1) := by
   intro n
   rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
   . rw [hk]; exact ⟨k * (k + k - 1), by ring⟩
   . rw [hk]
     have hsub : 2 * k + 1 - 1 = 2 * k := by omega
     rw [hsub]; exact ⟨(2 * k + 1) * k, by ring⟩
 rcases Nat.eq_zero_or_pos q with hq0 | hqpos
 . rw [hq0]; simp
 . have h2dvd := heven_mul q
   have h2L := heven_mul L
   have hineq : m ^ 2 * (q * (q - 1)) <= L * (L - 1) := by
     have h1 : m * (q - 1) <= m * q - 1 := by
       rw [Nat.mul_sub_left_distrib, mul_one];have : 1 <= m * q := Nat.mul_pos (by omega) hqpos;omega
     calc m ^ 2 * (q * (q - 1)) = (m * q) * (m * (q - 1)) := by ring
       _ <= L * (L - 1) := Nat.mul_le_mul hmq (le_trans h1 (Nat.sub_le_sub_right hmq 1))
   have hmul2 : 2 * (m ^ 2 * (q * (q - 1) / 2)) <= 2 * (L * (L - 1) / 2) := by
     rw [Nat.mul_div_cancel' h2L];have : 2 * (m ^ 2 * (q * (q - 1) / 2)) = m ^ 2 * (2 * (q * (q - 1) / 2)) := by ring
     rw [this, Nat.mul_div_cancel' h2dvd];exact hineq
   omega

lemma remote_budget (L R T E F X : ℝ)
    (_hL : 0 ≤ L) (hR : 38 ≤ R) (hLR : 38*L ≤ R)
    (ht : T ≤ L*R)
    (hf : (52/100) * (T + (L^2/2-L/2) + (R^2/2-R/2)) ≤ F)
    (he : E ≤ T + L + R) (hx : X ≤ R^2/1444 + R/38) :
    E + X ≤ F := by
  have hprod := mul_le_mul_of_nonneg_right hLR (show 0 ≤ R by linarith)
  have hr := mul_le_mul_of_nonneg_right hR (show 0 ≤ R by linarith)
  linarith [sq_nonneg L, show R*R = R^2 by ring, show 38*L*R = 38*(L*R) by ring]


lemma star_small {N c : ℕ} (hc : c ∈ Icc 1 N)
    {F0 : Finset (Finset ℕ)}
    (h : ∀ S ∈ F0, S ⊆ Icc 1 N ∧ c ∈ S ∧ S.card ≤ 2) : F0.card ≤ N := by
  have hsub : F0 ⊆ (Icc 1 N).image (fun x => ({c,x} : Finset ℕ)) := by
    intro S hS
    obtain ⟨hs,hcS,h2⟩ := h S hS
    rcases (S.erase c).eq_empty_or_nonempty with hem | ⟨x,hx⟩
    · apply mem_image.mpr
      refine ⟨c,hc,?_⟩
      have ht := insert_erase hcS
      rw [hem] at ht
      simpa using ht
    · have hcard : (S.erase c).card = 1 := by
        have := card_pos.mpr (show (S.erase c).Nonempty from ⟨x,hx⟩)
        rw [card_erase_of_mem hcS] at *
        omega
      obtain ⟨y,hy⟩ := card_eq_one.mp hcard
      have hyS := mem_of_mem_erase (show y ∈ S.erase c by rw [hy]; simp)
      exact mem_image.mpr ⟨y,hs hyS,by rw [← hy, insert_erase hcS]⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by rw [Nat.card_Icc,Nat.add_sub_cancel]))

open Finset

/- A near kernel gives the sharp upper bound. Equality makes it a kernel.
This includes every starred family. A non-interval outsider either blocks
a small member through c or is the entire complement of c. That exceptional
case prevents any mixed progressions spanning two steps on both sides.

For interval outsiders we reserve the pair immediately outside each
interior interval. The step calculation retains the coprime injection
when it misses that reserved region. A line meeting the region has a
right arm at least 38 times its left arm, so its coprime pairs alone
cover the cost even after removing the reserved region. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 3000 in
theorem near_kernel {n x : ℕ} (hn : 1 ≤ n) (hx : x ∈ Icc 1 n)
    {A : Finset (Finset ℕ)} (hA : IsArithInterFamily n A)
    (hker : ∀ B ∈ A, x ∉ B → 39*n ≤ 40*B.card) :
    A.card ≤ n.choose 2 + 1 + (n-1)/4 ∧
      (A.card = n.choose 2 + 1 + (n-1)/4 → ∀ S ∈ A, x ∈ S) := by
  classical
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos272.erdos_272.variants.szabo_strong.lean#L3-L296 (via LTS Wiki)
  let distNat (x y : ℕ) : ℕ := max x y - min x y

  have distNat_pos_of_ne {x y : ℕ} (h : x ≠ y) : 0 < distNat x y := by unfold distNat; omega

  have distNat_eq_sub {x y : ℕ} (h : x <= y) : distNat x y = y - x := by unfold distNat; omega

  have distNat_eq_sub' {x y : ℕ} (h : y <= x) : distNat x y = x - y := by unfold distNat; omega

  let APSet (X : Finset ℕ) : Prop := ∃ a d : ℕ, ∃ I : ℕ -> Prop, (∀ n m, I n -> m <= n -> I m) /\ I 0 /\ ∀ x, x ∈ X ↔ ∃ n, I n /\ x = a + n * d

  have apSet_of_small (S : Finset ℕ) (hne : S.Nonempty) (hc : S.card ≤ 2) : APSet S := by
    obtain ⟨a,d,k,hk,_,he⟩ := isAP_of_card_le_two S hne hc
    refine ⟨a,d,(· < k),fun n m hn hm => lt_of_le_of_lt hm hn,hk,?_⟩
    intro x
    rw [he]
    simp [eq_comm]

  have ap_fill (a d : ℕ) (hd : 0 < d) (I : ℕ -> Prop) (hI : ∀ n m, I n -> m <= n -> I m) (z v y : ℕ) (hz : ∃ n, I n /\ z = a + n * d) (hv : ∃ n, I n /\ v = a + n * d) (hy1 : min z v <= y) (hy2 : y <= max z v) (hmod : y % d = z % d) : ∃ n, I n /\ y = a + n * d := by
   obtain ⟨i, hIi, hzi⟩ := hz;obtain ⟨h, hIh, hvh⟩ := hv;have hza : a <= z := by rw [hzi]; exact Nat.le_add_right _ _
   have hva : a <= v := by rw [hvh]; exact Nat.le_add_right _ _
   have hay : a <= y := by omega
   have hmod' : a % d = y % d := by rw [hmod, hzi, Nat.add_mul_mod_self_right]
   obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hay).mp hmod';have hyn : y = a + n * d := by rw [Nat.mul_comm n d]; omega
   refine ⟨n, ?_, hyn⟩
   rcases le_total i h with hih | hih
   . have hzv : z <= v := by
       rw [hzi, hvh]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hih) a
     have hnd : n * d <= h * d := by omega
     exact hI h n hIh (Nat.le_of_mul_le_mul_right hnd hd)
   . have hvz : v <= z := by
       rw [hzi, hvh]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hih) a
     have hnd : n * d <= i * d := by omega
     exact hI i n hIi (Nat.le_of_mul_le_mul_right hnd hd)

  let runPart (S : Finset ℕ) (z d : ℕ) : Finset ℕ := S.filter (fun x => x % d = z % d /\ ∀ y ∈ Icc (min z x) (max z x), y % d = z % d -> y ∈ S)

  have mem_runPart (S : Finset ℕ) (z d x : ℕ) : x ∈ runPart S z d ↔ x ∈ S /\ x % d = z % d /\ ∀ y, min z x <= y -> y <= max z x -> y % d = z % d -> y ∈ S := by
   unfold runPart;rw [mem_filter]
   constructor
   . rintro ⟨h1, h2, h3⟩
     exact ⟨h1, h2, fun y hy1 hy2 hy3 => h3 y (mem_Icc.mpr ⟨hy1, hy2⟩) hy3⟩
   . rintro ⟨h1, h2, h3⟩
     exact ⟨h1, h2, fun y hy hy3 => h3 y (mem_Icc.mp hy).1 (mem_Icc.mp hy).2 hy3⟩

  have runPart_subset (S : Finset ℕ) (z d : ℕ) : runPart S z d ⊆ S := filter_subset _ _

  have self_mem_runPart {S : Finset ℕ} {z : ℕ} (hz : z ∈ S) (d : ℕ) : z ∈ runPart S z d := by
   rw [mem_runPart]
   refine ⟨hz, rfl, fun y hy1 hy2 _ => ?_⟩
   have hyz : y = z := by omega
   rwa [hyz]

  have runPart_isAP {S : Finset ℕ} {z d : ℕ} (hz : z ∈ S) (hd : 0 < d) : APSet (runPart S z d) := by
   have hne : (runPart S z d).Nonempty := ⟨z, self_mem_runPart hz d⟩
   set a := (runPart S z d).min' hne
   set b := (runPart S z d).max' hne
   have ha : a ∈ runPart S z d := min'_mem _ hne;have hb : b ∈ runPart S z d := max'_mem _ hne;have ham := (mem_runPart S z d a).mp ha;have hbm := (mem_runPart S z d b).mp hb;have haz : a <= z := min'_le _ _ (self_mem_runPart hz d);have hzb : z <= b := le_max' _ _ (self_mem_runPart hz d);obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (le_trans haz hzb)).mp (ham.2.1.trans hbm.2.1.symm)
   refine ⟨a, d, fun n => n <= k, fun _ _ hn hmn => le_trans hmn hn, Nat.zero_le k, ?_⟩
   intro x
   constructor
   . intro hx
     have hxm := (mem_runPart S z d x).mp hx;have hax : a <= x := min'_le _ _ hx;have hxb : x <= b := le_max' _ _ hx;obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hax).mp (ham.2.1.trans hxm.2.1.symm)
     refine ⟨n, ?_, by rw [Nat.mul_comm n d]; omega⟩
     have hnd : n * d <= k * d := by rw [Nat.mul_comm n d, Nat.mul_comm k d]; omega
     exact Nat.le_of_mul_le_mul_right hnd hd
   . rintro ⟨n, hn, rfl⟩
     have hax : a <= a + n * d := Nat.le_add_right _ _
     have hxb : a + n * d <= b := by
       have : n * d <= k * d := Nat.mul_le_mul_right d hn;rw [Nat.mul_comm k d] at this; omega
     have hmod : (a + n * d) % d = z % d := by rw [Nat.add_mul_mod_self_right, ham.2.1]
     rw [mem_runPart]
     refine ⟨?_, hmod, ?_⟩
     . rcases le_total (a + n * d) z with hle | hle
       . exact ham.2.2 (a + n * d) (by omega) (by omega) hmod
       . exact hbm.2.2 (a + n * d) (by omega) (by omega) hmod
     . intro y hy1 hy2 hy3
       rcases le_total y z with hle | hle
       . exact ham.2.2 y (by omega) (by omega) hy3
       . exact hbm.2.2 y (by omega) (by omega) hy3

  let IsWellInter (N : ℕ) (F : Finset (Finset ℕ)) : Prop := (∀ S ∈ F, S ⊆ Icc 1 N) /\ (∀ S ∈ F, ∀ T ∈ F, S ≠ T -> APSet (S ∩ T))

  have wellInter_meet {N : ℕ} {F : Finset (Finset ℕ)} (hF : IsWellInter N F) {S T : Finset ℕ} (hS : S ∈ F) (hT : T ∈ F) (hST : S ≠ T) : (S ∩ T).Nonempty := by
   obtain ⟨a, d, I, -, hI0, hX⟩ := hF.2 S hS T hT hST;exact ⟨a, (hX a).mpr ⟨0, hI0, by simp⟩⟩

  let IsDeltaTriplet (F : Finset (Finset ℕ)) (S : Finset ℕ) (a b c : ℕ) : Prop := a ∈ S /\ b ∈ S /\ c ∈ S /\ a ≠ b /\ a ≠ c /\ b ≠ c /\ ∀ T ∈ F, T ≠ S -> ¬ (a ∈ T /\ b ∈ T /\ c ∈ T)

  have nu_triplet_fill {N : ℕ} {F : Finset (Finset ℕ)} (hF : IsWellInter N F) {S : Finset ℕ} (hS : S ∈ F) {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hnu : ¬ IsDeltaTriplet F S x y z) :
     let g := Nat.gcd (distNat x y) (distNat x z)
     0 < g /\ y ∈ runPart S x g /\ z ∈ runPart S x g /\ ∀ w, min x (min y z) <= w -> w <= max x (max y z) -> w % g = x % g -> w ∈ S := by
   have hex : ∃ T ∈ F, T ≠ S /\ x ∈ T /\ y ∈ T /\ z ∈ T := by
     by_contra h;push Not at h;exact hnu ⟨hx, hy, hz, hxy, hxz, hyz, fun T hTF hTS ⟨h1, h2, h3⟩ => h T hTF hTS h1 h2 h3⟩
   obtain ⟨T, hTF, hTS, hxT, hyT, hzT⟩ := hex;obtain ⟨a, d, I, hI, -, hX⟩ := hF.2 S hS T hTF hTS.symm;have hx' := (hX x).mp (mem_inter.mpr ⟨hx, hxT⟩);have hy' := (hX y).mp (mem_inter.mpr ⟨hy, hyT⟩);have hz' := (hX z).mp (mem_inter.mpr ⟨hz, hzT⟩);obtain ⟨ix, hIx, hxe⟩ := hx';obtain ⟨iy, hIy, hye⟩ := hy';obtain ⟨iz, hIz, hze⟩ := hz'
   have hd : 0 < d := by
     rcases Nat.eq_zero_or_pos d with rfl | h0
     . exfalso; exact hxy (by simp [hxe, hye])
     . exact h0
   have hdxy : d ∣ distNat x y := by
     unfold distNat
     rcases le_total ix iy with hle | hle
     . have hle' : x <= y := by rw [hxe, hye]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hle) a
       have : max x y - min x y = (iy - ix) * d := by
         rw [max_eq_right hle', min_eq_left hle', hxe, hye];have : a + iy * d - (a + ix * d) = iy * d - ix * d := by omega
         rw [this, <- Nat.sub_mul]
       rw [this]; exact dvd_mul_left d _
     . have hle' : y <= x := by rw [hxe, hye]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hle) a
       have : max x y - min x y = (ix - iy) * d := by
         rw [max_eq_left hle', min_eq_right hle', hxe, hye];have : a + ix * d - (a + iy * d) = ix * d - iy * d := by omega
         rw [this, <- Nat.sub_mul]
       rw [this]; exact dvd_mul_left d _
   have hdxz : d ∣ distNat x z := by
     unfold distNat
     rcases le_total ix iz with hle | hle
     . have hle' : x <= z := by rw [hxe, hze]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hle) a
       have : max x z - min x z = (iz - ix) * d := by
         rw [max_eq_right hle', min_eq_left hle', hxe, hze];have : a + iz * d - (a + ix * d) = iz * d - ix * d := by omega
         rw [this, <- Nat.sub_mul]
       rw [this]; exact dvd_mul_left d _
     . have hle' : z <= x := by rw [hxe, hze]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hle) a
       have : max x z - min x z = (ix - iz) * d := by
         rw [max_eq_left hle', min_eq_right hle', hxe, hze];have : a + ix * d - (a + iz * d) = ix * d - iz * d := by omega
         rw [this, <- Nat.sub_mul]
       rw [this]; exact dvd_mul_left d _
   set g := Nat.gcd (distNat x y) (distNat x z)
   have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (distNat_pos_of_ne hxy);have hdg : d ∣ g := Nat.dvd_gcd hdxy hdxz
   have hfill_pair : ∀ u v, (∃ n, I n /\ u = a + n * d) -> (∃ n, I n /\ v = a + n * d) -> ∀ w, min u v <= w -> w <= max u v -> w % g = x % g -> w ∈ S := by
     intro u v hu hv w hw1 hw2 hwg
     have hwd : w % d = x % d := by
       have h1 : w ≡ x [MOD g] := hwg;exact h1.of_dvd hdg
     have hwu : w % d = u % d := by
       obtain ⟨iu, -, hue⟩ := hu;rw [hwd, hxe, hue, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
     exact mem_of_mem_inter_left ((hX w).mpr (ap_fill a d hd I hI u v w hu hv hw1 hw2 hwu))
   have hy_mod : y % g = x % g := by
     have hd1 : g ∣ distNat x y := Nat.gcd_dvd_left _ _;unfold distNat at hd1
     rcases le_total x y with hle | hle
     . rw [max_eq_right hle, min_eq_left hle] at hd1
       exact ((Nat.modEq_iff_dvd' hle).mpr hd1).symm
     . rw [max_eq_left hle, min_eq_right hle] at hd1
       exact (Nat.modEq_iff_dvd' hle).mpr hd1
   have hz_mod : z % g = x % g := by
     have hd2 : g ∣ distNat x z := Nat.gcd_dvd_right _ _;unfold distNat at hd2
     rcases le_total x z with hle | hle
     . rw [max_eq_right hle, min_eq_left hle] at hd2
       exact ((Nat.modEq_iff_dvd' hle).mpr hd2).symm
     . rw [max_eq_left hle, min_eq_right hle] at hd2
       exact (Nat.modEq_iff_dvd' hle).mpr hd2
   refine ⟨hgpos, ?_, ?_, ?_⟩
   . rw [mem_runPart]
     exact ⟨hy, hy_mod, fun w hw1 hw2 hwg => hfill_pair x y ⟨ix, hIx, hxe⟩ ⟨iy, hIy, hye⟩ w hw1 hw2 hwg⟩
   . rw [mem_runPart]
     exact ⟨hz, hz_mod, fun w hw1 hw2 hwg => hfill_pair x z ⟨ix, hIx, hxe⟩ ⟨iz, hIz, hze⟩ w hw1 hw2 hwg⟩
   . intro w hw1 hw2 hwg
     rcases le_total w x with hwx | hxw
     . rcases le_total y z with hyz' | hzy'
       . exact hfill_pair x y ⟨ix, hIx, hxe⟩ ⟨iy, hIy, hye⟩ w (by omega) (by omega) hwg
       . exact hfill_pair x z ⟨ix, hIx, hxe⟩ ⟨iz, hIz, hze⟩ w (by omega) (by omega) hwg
     . rcases le_total y z with hyz' | hzy'
       . exact hfill_pair x z ⟨ix, hIx, hxe⟩ ⟨iz, hIz, hze⟩ w (by omega) (by omega) hwg
       . exact hfill_pair x y ⟨ix, hIx, hxe⟩ ⟨iy, hIy, hye⟩ w (by omega) (by omega) hwg

  let reflectSet (N : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (fun x => N + 1 - x)

  have reflectSet_involutive {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N) : reflectSet N (reflectSet N S) = S := by
   ext x
   simp only [reflectSet, mem_image]
   constructor
   . rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
     have hzI := mem_Icc.mp (hS hz);have : N + 1 - (N + 1 - z) = z := by omega
     rwa [this]
   . intro hx
     have hxI := mem_Icc.mp (hS hx);exact ⟨N + 1 - x, ⟨x, hx, rfl⟩, by omega⟩

  have reflectSet_inter {N : ℕ} {S T : Finset ℕ} (hS : S ⊆ Icc 1 N) (hT : T ⊆ Icc 1 N) : reflectSet N (S ∩ T) = reflectSet N S ∩ reflectSet N T := by
   ext y
   simp only [reflectSet, mem_inter, mem_image]
   constructor
   . rintro ⟨x, ⟨hxS, hxT⟩, rfl⟩
     exact ⟨⟨x, hxS, rfl⟩, ⟨x, hxT, rfl⟩⟩
   . rintro ⟨⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩
     have h1I := mem_Icc.mp (hS hx1);have h2I := mem_Icc.mp (hT hx2);have hx : x1 = x2 := by omega
     subst hx;exact ⟨x1, ⟨hx1, hx2⟩, h1⟩

  have reflectSet_apSet {N : ℕ} {X : Finset ℕ} (hX : X ⊆ Icc 1 N) (hAP : APSet X) : APSet (reflectSet N X) := by
   obtain ⟨a, d, I, hI, hI0, hmem⟩ := hAP;have hne : X.Nonempty := ⟨a, (hmem a).mpr ⟨0, hI0, by simp⟩⟩
   set b := X.max' hne
   have hbX : b ∈ X := max'_mem X hne;obtain ⟨k, hIk, hbk⟩ := (hmem b).mp hbX;have hbI := mem_Icc.mp (hX hbX)
   have hmem_le : ∀ n, I n -> n * d <= k * d := by
     intro n hn;have hxn : a + n * d ∈ X := (hmem _).mpr ⟨n, hn, rfl⟩;have hle : a + n * d <= b := le_max' X _ hxn;omega
   refine ⟨N + 1 - b, d, fun n => n <= k, fun _ _ hn hmn => le_trans hmn hn, Nat.zero_le k, ?_⟩
   intro y;simp only [reflectSet, mem_image]
   constructor
   . rintro ⟨x, hx, rfl⟩
     obtain ⟨n, hIn, rfl⟩ := (hmem x).mp hx;have hnd := hmem_le n hIn
     rcases Nat.eq_zero_or_pos d with rfl | hd
     . refine ⟨0, Nat.zero_le k, ?_⟩
       simp only [Nat.mul_zero, add_zero] at hbk ⊢; rw [hbk]
     . have hnk : n <= k := Nat.le_of_mul_le_mul_right hnd hd
       refine ⟨k - n, Nat.sub_le k n, ?_⟩
       have hxI := mem_Icc.mp (hX ((hmem _).mpr ⟨n, hIn, rfl⟩));have hkn : (k - n) * d = k * d - n * d := Nat.sub_mul k n d;omega
   . rintro ⟨m, hmk, rfl⟩
     refine ⟨a + (k - m) * d, (hmem _).mpr ⟨k - m, hI k (k - m) hIk (Nat.sub_le k m), rfl⟩, ?_⟩
     have hkm : (k - m) * d = k * d - m * d := Nat.sub_mul k m d;have hmd : m * d <= k * d := Nat.mul_le_mul_right d hmk;omega

  have reflectFamily_wellInter {N : ℕ} {F : Finset (Finset ℕ)} (hF : IsWellInter N F) : IsWellInter N (F.image (reflectSet N)) /\ (F.image (reflectSet N)).card = F.card := by
   have hinj : Set.InjOn (reflectSet N) (F : Set (Finset ℕ)) := by
     intro S hS T hT hST;have h1 := reflectSet_involutive (hF.1 S (mem_coe.mp hS));have h2 := reflectSet_involutive (hF.1 T (mem_coe.mp hT));rw [<- h1, hST, h2]
   refine ⟨⟨?_, ?_⟩, card_image_of_injOn hinj⟩
   . intro R hR
     obtain ⟨S, hS, rfl⟩ := mem_image.mp hR;intro y hy;obtain ⟨x, hx, rfl⟩ := mem_image.mp hy;have hxI := mem_Icc.mp (hF.1 S hS hx);exact mem_Icc.mpr ⟨by omega, by omega⟩
   . intro R1 hR1 R2 hR2 hne
     obtain ⟨S1, hS1, rfl⟩ := mem_image.mp hR1;obtain ⟨S2, hS2, rfl⟩ := mem_image.mp hR2;have hS12 : S1 ≠ S2 := fun h => hne (by rw [h])
     rw [<- reflectSet_inter (hF.1 S1 hS1) (hF.1 S2 hS2)];exact reflectSet_apSet (Finset.inter_subset_left.trans (hF.1 S1 hS1)) (hF.2 S1 hS1 S2 hS2 hS12)

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos272.erdos_272.variants.szabo_strong.lean#L471-L522 (via LTS Wiki)
  have apSet_canonical {X : Finset ℕ} (hAP : APSet X) (hc : 2 <= X.card) : ∃ d : ℕ, 0 < d /\
       let a := X.min' (card_pos.mp (by omega))
       let b := X.max' (card_pos.mp (by omega))
       a < b /\ d ∣ (b - a) /\
       (∀ x, x ∈ X ↔ a <= x /\ x <= b /\ x % d = a % d) /\
       (X.card - 1) * d = b - a := by
   have hne : X.Nonempty := card_pos.mp (by omega);obtain ⟨a0, d, I, hI, hI0, hX⟩ := hAP
   set a := X.min' hne
   set b := X.max' hne
   have ha : a ∈ X := min'_mem X hne;have hb : b ∈ X := max'_mem X hne
   have hab : a < b := by
     by_contra hle;have heq : a = b := le_antisymm (min'_le X b hb) (by omega)
     have hsub : X ⊆ {a} := fun x hx => mem_singleton.mpr (by
       have h1 := min'_le X x hx;have h2 := le_max' X x hx
       omega)
     have := card_le_card hsub;simp at this; omega
   obtain ⟨ia, hIa, hae⟩ := (hX a).mp ha;obtain ⟨ib, hIb, hbe⟩ := (hX b).mp hb
   have hd : 0 < d := by
     rcases Nat.eq_zero_or_pos d with rfl | h0
     . simp at hae hbe; omega
     . exact h0
   have ha0_eq : a = a0 := by
     have ha0X : a0 ∈ X := (hX a0).mpr ⟨0, hI0, by simp⟩;have h1 : a <= a0 := min'_le X a0 ha0X;omega
   have hiab : ia = 0 := by
     have : ia * d = 0 := by omega
     rcases Nat.mul_eq_zero.mp this with h | h
     . exact h
     . omega
   have hmem_iff : ∀ x, x ∈ X ↔ a <= x /\ x <= b /\ x % d = a % d := by
     intro x
     constructor
     . intro hx
       obtain ⟨ix, -, hxe⟩ := (hX x).mp hx
       refine ⟨min'_le X x hx, le_max' X x hx, ?_⟩
       rw [hxe, ha0_eq, Nat.add_mul_mod_self_right]
     . rintro ⟨h1, h2, h3⟩
       exact (hX x).mpr (ap_fill a0 d hd I hI a b x ⟨ia, hIa, hae⟩ ⟨ib, hIb, hbe⟩ (by omega) (by omega) h3)
   have hba : b - a = ib * d := by omega
   have hcard : X.card = ib + 1 := by
     have hbij : X = (range (ib + 1)).image (fun n => a + n * d) := by
       ext x
       rw [hmem_iff, mem_image]
       constructor
       . rintro ⟨h1, h2, h3⟩
         obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' h1).mp h3.symm;have hnd : n * d <= ib * d := by rw [Nat.mul_comm n d]; omega
         have hnle : n <= ib := Nat.le_of_mul_le_mul_right hnd hd;exact ⟨n, mem_range.mpr (by omega), by rw [Nat.mul_comm n d]; omega⟩
       . rintro ⟨n, hn, rfl⟩
         have hnle : n <= ib := Nat.lt_succ_iff.mp (mem_range.mp hn);have hnd : n * d <= ib * d := Nat.mul_le_mul_right d hnle;exact ⟨Nat.le_add_right _ _, by omega, Nat.add_mul_mod_self_right _ _ _⟩
     rw [hbij, card_image_of_injective _ (fun n1 n2 h =>
       Nat.eq_of_mul_eq_mul_right hd (by omega)), card_range]
   refine ⟨d, hd, hab, ⟨ib, by rw [Nat.mul_comm]; exact hba⟩, hmem_iff, ?_⟩
   rw [hcard]; simp [hba]

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos272.erdos_272.variants.szabo_strong.lean#L3172-L3231 (via LTS Wiki)
  have apSet_of_all_fill {W : Finset ℕ} {c : ℕ} (hcW : c ∈ W) (hfill : ∀ x ∈ W, ∀ y ∈ W, x ≠ c -> y ≠ c -> x ≠ y -> ∀ w, min c (min x y) <= w -> w <= max c (max x y) -> w % Nat.gcd (distNat c x) (distNat c y) = c % Nat.gcd (distNat c x) (distNat c y) -> w ∈ W) : APSet W /\ (2 <= W.card -> ∃ d ≥ 1, W = runPart W c d /\ ∀ x ∈ W, d ∣ distNat c x) := by
   by_cases h2 : 2 <= W.card
   . have hne_er : (W.erase c).Nonempty := by
       have : 1 <= (W.erase c).card := by rw [card_erase_of_mem hcW]; omega
       exact card_pos.mp this
     obtain ⟨u, hu_mem, hu_min⟩ := exists_min_image (W.erase c) (fun x => distNat c x) hne_er;obtain ⟨huc, huW⟩ := Finset.mem_erase.mp hu_mem
     set d := distNat c u
     have hd_pos : 1 <= d := distNat_pos_of_ne huc.symm
     have hd_dvd : ∀ x ∈ W, d ∣ distNat c x := by
       intro x hx
       by_cases hxc : x = c
       . subst hxc; simp [distNat]
       by_cases hxu : x = u
       . subst hxu; exact dvd_refl _
       set g := Nat.gcd d (distNat c x)
       have hg_pos : 1 <= g := Nat.gcd_pos_of_pos_left _ hd_pos;have hg_le : g <= d := Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left _ _)
       have hd_le_g : d <= g := by
         rcases lt_or_gt_of_ne huc.symm with hlt | hgt
         . have hu_eq : u = c + d := by dsimp only [d]; unfold distNat; omega
           have hcgW : c + g ∈ W := hfill u huW x hx huc hxc (Ne.symm hxu) (c + g) (by omega) (by omega) (by rw [Nat.add_mod_right])
           have hmin : d <= distNat c (c + g) := hu_min (c + g) (Finset.mem_erase.mpr ⟨by omega, hcgW⟩);unfold distNat at hmin; omega
         . have hle_g : g <= c := by dsimp only [d] at hg_le; unfold distNat at hg_le; omega
           have hu_eq : u + d = c := by dsimp only [d]; unfold distNat; omega
           have hcgW : c - g ∈ W := hfill u huW x hx huc hxc (Ne.symm hxu) (c - g) (by omega) (by omega) (by
               change (c - g) % g = c % g;have h1 : c - g + g = c := Nat.sub_add_cancel hle_g
               conv_rhs => rw [<- h1]
               rw [Nat.add_mod_right])
           have hmin : d <= distNat c (c - g) := hu_min (c - g) (Finset.mem_erase.mpr ⟨by omega, hcgW⟩);unfold distNat at hmin; omega
       have hgeq : g = d := by omega
       exact hgeq ▸ Nat.gcd_dvd_right d (distNat c x)
     have hW_eq : W = runPart W c d := by
       refine Finset.Subset.antisymm (fun x hx => ?_) (runPart_subset W c d)
       rw [mem_runPart];have hdvd := hd_dvd x hx
       have hmod : x % d = c % d := by
         unfold distNat at hdvd
         rcases le_total c x with hle | hle
         . rw [max_eq_right hle, min_eq_left hle] at hdvd; exact ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm
         . rw [max_eq_left hle, min_eq_right hle] at hdvd; exact (Nat.modEq_iff_dvd' hle).mpr hdvd
       refine ⟨hx, hmod, fun w hw1 hw2 hwm => ?_⟩
       by_cases hxc : x = c
       . rw [hxc] at hw1 hw2
         have : w = c := by omega
         rwa [this]
       by_cases hxu : x = u
       . rw [hxu] at hw1 hw2
         rcases le_total c u with hle | hle
         . by_cases hwc : w = c
           . rwa [hwc]
           . have hdw : d ∣ w - c := (Nat.modEq_iff_dvd' (by omega)).mp hwm.symm
             have hle_w := Nat.le_of_dvd (by omega) hdw;have : w = u := by dsimp only [d] at hle_w; unfold distNat at hle_w; omega
             rwa [this]
         . by_cases hwc : w = c
           . rwa [hwc]
           . have hdw : d ∣ c - w := (Nat.modEq_iff_dvd' (by omega)).mp hwm
             have hle_w := Nat.le_of_dvd (by omega) hdw;have : w = u := by dsimp only [d] at hle_w; unfold distNat at hle_w; omega
             rwa [this]
       . have hg_eq : Nat.gcd d (distNat c x) = d := Nat.gcd_eq_left hdvd
         exact hfill u huW x hx huc hxc (Ne.symm hxu) w (by omega) (by omega) (by rwa [hg_eq])
     exact ⟨hW_eq ▸ runPart_isAP hcW hd_pos, fun _ => ⟨d, hd_pos, hW_eq, hd_dvd⟩⟩
   . exact ⟨apSet_of_small W ⟨c,hcW⟩ (by omega),fun h => absurd h h2⟩

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos272.erdos_272.variants.szabo_strong.lean#L3232-L3477 (via LTS Wiki)
  have exact_forb_step {N c d : ℕ} (_hN : 1 <= N) (_hc : c ∈ Icc 1 N) (hd1 : 1 <= d) {Ed : Finset (Finset ℕ)} (hEd : ∀ S ∈ Ed, S ⊆ Icc 1 N /\ 3 <= S.card /\ c ∈ S /\ (∀ x ∈ S, x % d = c % d) /\ (∀ x ∈ S, ∀ y ∈ S, ∀ z, min x y <= z -> z <= max x y -> z % d = c % d -> z ∈ S)) : ∃ Fd : Finset (Finset ℕ), Fd ⊆ ((Icc 1 N).erase c).powersetCard 2 /\ (∀ e ∈ Fd, ∀ x ∈ e, ∀ y ∈ e, x ≠ y -> Nat.gcd (distNat c x) (distNat c y) = d) /\ (∀ e ∈ Fd, ∃ E0 ∈ Ed, e ⊆ E0) /\
      ∀ K : ℕ, (2*d < c → 4*d < N → (∃ S ∈ Ed, c - 2*d ∈ S ∧ c + 2*d ∈ S) → d ≤ K) →
        ∀ X0 : Finset (Finset ℕ),
          (∀ e ∈ X0, ∃ x y, e = {x, y} /\ c < x /\ 40 * x <= N /\ 39 * N <= 40 * y /\ y <= N) →
          Ed.card ≤ (Fd \ X0).card + (if d ≤ K then 1 else 0) := by
   classical
   rcases Ed.eq_empty_or_nonempty with rfl | hEd_ne
   . refine ⟨∅, Finset.empty_subset _, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _), fun _ _ _ _ => ?_⟩; simp
   let leftOff : Finset ℕ -> ℕ := fun S => if h : S.Nonempty then (c - S.min' h) / d else 0
   let rightOff : Finset ℕ -> ℕ := fun S => if h : S.Nonempty then (S.max' h - c) / d else 0
   have hoff_eq : ∀ S ∈ Ed, (∃ hne : S.Nonempty, S.min' hne = c - leftOff S * d /\ S.max' hne = c + rightOff S * d) /\
       leftOff S * d <= c /\ c + rightOff S * d <= N /\
       (∀ x, x ∈ S ↔ c - leftOff S * d <= x /\ x <= c + rightOff S * d /\ x % d = c % d) := by
     intro S hS;obtain ⟨hSsub, hS3, hcS, hmod, hfill⟩ := hEd S hS;have hne : S.Nonempty := ⟨c, hcS⟩;have hl_def : leftOff S = (c - S.min' hne) / d := dif_pos hne;have hr_def : rightOff S = (S.max' hne - c) / d := dif_pos hne;have hmin_mem := min'_mem S hne;have hmax_mem := max'_mem S hne;have hmin_le : S.min' hne <= c := min'_le S c hcS;have hc_le_max : c <= S.max' hne := le_max' S c hcS;have hdl : d ∣ c - S.min' hne := (Nat.modEq_iff_dvd' hmin_le).mp (hmod _ hmin_mem);have hdr : d ∣ S.max' hne - c := (Nat.modEq_iff_dvd' hc_le_max).mp (hmod _ hmax_mem).symm
     have hl_mul : leftOff S * d = c - S.min' hne := hl_def ▸ Nat.div_mul_cancel hdl;have hr_mul : rightOff S * d = S.max' hne - c := hr_def ▸ Nat.div_mul_cancel hdr;have hmax_leN : S.max' hne <= N := (mem_Icc.mp (hSsub hmax_mem)).2
     refine ⟨⟨hne, by omega, by omega⟩, by omega, by omega, fun x => ?_⟩
     constructor
     . intro hx; exact ⟨by have := min'_le S x hx; omega, by have := le_max' S x hx; omega, hmod x hx⟩
     . rintro ⟨hx1, hx2, hxm⟩; exact hfill _ hmin_mem _ hmax_mem x (by omega) (by omega) hxm
   obtain ⟨SL, hSL_mem, hSL_max⟩ := exists_max_image Ed leftOff hEd_ne;obtain ⟨SR, hSR_mem, hSR_max⟩ := exists_max_image Ed rightOff hEd_ne
   let Ld := leftOff SL
   let Rd := rightOff SR
   have hLd_lt : ∀ i, 1 <= i -> i <= Ld -> i * d < c := by
     intro i hi1 hiL;obtain ⟨⟨hneL, hminL, -⟩, -, -, -⟩ := hoff_eq SL hSL_mem;have hmin1 : 1 <= SL.min' hneL := (mem_Icc.mp ((hEd SL hSL_mem).1 (min'_mem SL hneL))).1;have hmul : i * d <= Ld * d := Nat.mul_le_mul_right d hiL;change i * d <= leftOff SL * d at hmul;omega
   have hRd_le : c + Rd * d <= N := (hoff_eq SR hSR_mem).2.2.1
   let Td := (Icc 1 Ld ×ˢ Icc 1 Rd).filter (fun p =>
     ∃ S ∈ Ed, c - p.1 * d ∈ S /\ c + p.2 * d ∈ S)
   have hTd_down : ∀ i j i' j', (i, j) ∈ Td -> 1 <= i' -> i' <= i -> 1 <= j' -> j' <= j -> (i', j') ∈ Td := by
     intro i j i' j' hij hi1 hi2 hj1 hj2;obtain ⟨hijP, S, hSE, hiS, hjS⟩ := mem_filter.mp hij;obtain ⟨hiI, hjI⟩ := mem_product.mp hijP;have hspec := (hoff_eq S hSE).2.2.2;have hid : i * d < c := hLd_lt i (mem_Icc.mp hiI).1 (mem_Icc.mp hiI).2;have hi'd : i' * d <= i * d := Nat.mul_le_mul_right d hi2;have hj'd : j' * d <= j * d := Nat.mul_le_mul_right d hj2;have hi_mem := (hspec (c - i * d)).mp hiS;have hj_mem := (hspec (c + j * d)).mp hjS
     refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hi1, le_trans hi2 (mem_Icc.mp hiI).2⟩, mem_Icc.mpr ⟨hj1, le_trans hj2 (mem_Icc.mp hjI).2⟩⟩, S, hSE, ?_, ?_⟩
     . refine (hspec (c - i' * d)).mpr ⟨by omega, by omega, ?_⟩
       have h1 : c - i' * d + i' * d = c := Nat.sub_add_cancel (by omega)
       conv_rhs => rw [<- h1]
       rw [Nat.add_mul_mod_self_right]
     . exact (hspec (c + j' * d)).mpr ⟨by omega, by omega, by rw [Nat.add_mul_mod_self_right]⟩
   have hEd_le : Ed.card <= Td.card + (Ld - 1) + (Rd - 1) := by
     let Eboth := Ed.filter (fun S => 1 <= leftOff S /\ 1 <= rightOff S)
     let Eleft := Ed.filter (fun S => rightOff S = 0)
     let Eright := Ed.filter (fun S => leftOff S = 0)
     have hcov : Ed ⊆ Eboth ∪ (Eleft ∪ Eright) := by
       intro S hS
       by_cases hl0 : leftOff S = 0
       . exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hS, hl0⟩))
       by_cases hr0 : rightOff S = 0
       . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, hr0⟩))
       . exact mem_union_left _ (mem_filter.mpr ⟨hS, by omega, by omega⟩)
     have huniq : ∀ S ∈ Ed, ∀ T ∈ Ed, leftOff S = leftOff T -> rightOff S = rightOff T -> S = T := by
       intro S hS T hT hl hr; ext x;rw [(hoff_eq S hS).2.2.2 x, (hoff_eq T hT).2.2.2 x, hl, hr]
     have hboth : Eboth.card <= Td.card := by
       refine card_le_card_of_injOn (fun S => (leftOff S, rightOff S)) ?_ ?_
       . intro S hS
         obtain ⟨hSE, hl1, hr1⟩ := mem_filter.mp (mem_coe.mp hS);obtain ⟨⟨hne, hmin, hmax⟩, -, -, -⟩ := hoff_eq S hSE
         refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hl1, hSL_max S hSE⟩, mem_Icc.mpr ⟨hr1, hSR_max S hSE⟩⟩, S, hSE, hmin ▸ min'_mem S hne, hmax ▸ max'_mem S hne⟩)
       . intro S hS T hT heq
         exact huniq S (mem_filter.mp (mem_coe.mp hS)).1
           T (mem_filter.mp (mem_coe.mp hT)).1 (congrArg Prod.fst heq) (congrArg Prod.snd heq)
     have hleft : Eleft.card <= Ld - 1 := by
       have h1 : Eleft.card <= (Icc 2 Ld).card := by
         refine card_le_card_of_injOn leftOff ?_ ?_
         . intro S hS
           obtain ⟨hSE, hr0⟩ := mem_filter.mp (mem_coe.mp hS)
           have hl1 : 2 ≤ leftOff S := by
             by_contra hlow
             have hs : S ⊆ {c-d,c} := by
               intro x hx
               obtain ⟨hmin,hmax,hmod⟩ := ((hoff_eq S hSE).2.2.2 x).mp hx
               rw [hr0, zero_mul,add_zero] at hmax
               have gap := (Nat.modEq_iff_dvd' hmax).mp hmod
               have hb := Nat.mul_le_mul_right d (show leftOff S ≤ 1 by omega)
               rw [one_mul] at hb
               by_cases he : x = c
               · simp [he]
               · have := Nat.le_of_dvd (show 0 < c-x by omega) gap
                 exact mem_insert.mpr (.inl (by omega))
             have htop := card_le_card hs
             have hsmall := card_insert_le (c-d) ({c} : Finset ℕ)
             rw [card_singleton] at hsmall
             have := (hEd S hSE).2.1
             omega
           exact mem_coe.mpr (mem_Icc.mpr ⟨hl1, hSL_max S hSE⟩)
         . intro S hS T hT heq
           exact huniq S (mem_filter.mp (mem_coe.mp hS)).1
             T (mem_filter.mp (mem_coe.mp hT)).1 heq
             ((mem_filter.mp (mem_coe.mp hS)).2.trans (mem_filter.mp (mem_coe.mp hT)).2.symm)
       rw [Nat.card_Icc] at h1; omega
     have hright : Eright.card <= Rd - 1 := by
       have h1 : Eright.card <= (Icc 2 Rd).card := by
         refine card_le_card_of_injOn rightOff ?_ ?_
         . intro S hS
           obtain ⟨hSE, hl0⟩ := mem_filter.mp (mem_coe.mp hS)
           have hr1 : 2 ≤ rightOff S := by
             by_contra hlow
             have hs : S ⊆ {c+d,c} := by
               intro x hx
               obtain ⟨hmin,hmax,hmod⟩ := ((hoff_eq S hSE).2.2.2 x).mp hx
               rw [hl0,zero_mul,Nat.sub_zero] at hmin
               have gap := (Nat.modEq_iff_dvd' hmin).mp hmod.symm
               have hb := Nat.mul_le_mul_right d (show rightOff S ≤ 1 by omega)
               rw [one_mul] at hb
               by_cases he : x = c
               · simp [he]
               · have := Nat.le_of_dvd (show 0 < x-c by omega) gap
                 exact mem_insert.mpr (.inl (by omega))
             have htop := card_le_card hs
             have hsmall := card_insert_le (c+d) ({c} : Finset ℕ)
             rw [card_singleton] at hsmall
             have := (hEd S hSE).2.1
             omega
           exact mem_coe.mpr (mem_Icc.mpr ⟨hr1, hSR_max S hSE⟩)
         . intro S hS T hT heq
           exact huniq S (mem_filter.mp (mem_coe.mp hS)).1
             T (mem_filter.mp (mem_coe.mp hT)).1
             ((mem_filter.mp (mem_coe.mp hS)).2.trans (mem_filter.mp (mem_coe.mp hT)).2.symm) heq
       rw [Nat.card_Icc] at h1; omega
     have hc1 := le_trans (card_le_card hcov) (le_trans (card_union_le _ _) (Nat.add_le_add_left (card_union_le _ _) _));omega
   let FLR := (Td.filter (fun p => Nat.Coprime p.1 p.2)).image (fun p => ({c - p.1 * d, c + p.2 * d} : Finset ℕ))
   let FLL := ((Icc 1 Ld ×ˢ Icc 1 Ld).filter (fun p => p.1 < p.2 /\ Nat.Coprime p.1 p.2)).image (fun p => ({c - p.1 * d, c - p.2 * d} : Finset ℕ))
   let FRR := ((Icc 1 Rd ×ˢ Icc 1 Rd).filter (fun p => p.1 < p.2 /\ Nat.Coprime p.1 p.2)).image (fun p => ({c + p.1 * d, c + p.2 * d} : Finset ℕ))
   let Fd := FLR ∪ (FLL ∪ FRR)
   have hFLR_exact : FLR.card = (Td.filter (fun p => Nat.Coprime p.1 p.2)).card := by
     have hinj : Set.InjOn (fun p : ℕ × ℕ => ({c - p.1 * d, c + p.2 * d} : Finset ℕ)) ((Td.filter (fun p => Nat.Coprime p.1 p.2) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
       intro p hp q hq heq; dsimp only at heq;have hpI := mem_product.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hp)).1).1;have hqI := mem_product.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hq)).1).1;have hp1d : p.1 * d < c := hLd_lt p.1 (mem_Icc.mp hpI.1).1 (mem_Icc.mp hpI.1).2;have hq1d : q.1 * d < c := hLd_lt q.1 (mem_Icc.mp hqI.1).1 (mem_Icc.mp hqI.1).2;have hp1pos : 1 <= p.1 * d := Nat.mul_pos (mem_Icc.mp hpI.1).1 hd1;have hp2pos : 1 <= p.2 * d := Nat.mul_pos (mem_Icc.mp hpI.2).1 hd1;have hq1pos : 1 <= q.1 * d := Nat.mul_pos (mem_Icc.mp hqI.1).1 hd1
       have hq2pos : 1 <= q.2 * d := Nat.mul_pos (mem_Icc.mp hqI.2).1 hd1;have h1m : c - p.1 * d ∈ ({c - q.1 * d, c + q.2 * d} : Finset ℕ) := by rw [<- heq]; simp
       have h2m : c + p.2 * d ∈ ({c - q.1 * d, c + q.2 * d} : Finset ℕ) := by rw [<- heq]; simp
       simp only [mem_insert, mem_singleton] at h1m h2m;exact Prod.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega)) (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega))
     exact card_image_of_injOn hinj
   have hFLR_card : (52 / 100 : ℝ) * (Td.card : ℝ) <= (FLR.card : ℝ) := by
     rw [hFLR_exact];exact downward_closed_coprime_rect (filter_subset _ _) hTd_down
   have hFLL_exact : FLL.card = ((Icc 1 Ld ×ˢ Icc 1 Ld).filter (fun p => p.1 < p.2 /\ Nat.Coprime p.1 p.2)).card := by
     have hinj : Set.InjOn (fun p : ℕ × ℕ => ({c - p.1 * d, c - p.2 * d} : Finset ℕ)) (((Icc 1 Ld ×ˢ Icc 1 Ld).filter (fun p => p.1 < p.2 /\ Nat.Coprime p.1 p.2) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
       intro p hp q hq heq; dsimp only at heq;obtain ⟨hpP, hplt, -⟩ := mem_filter.mp (mem_coe.mp hp);obtain ⟨hqP, hqlt, -⟩ := mem_filter.mp (mem_coe.mp hq);have hp2d : p.2 * d < c := hLd_lt p.2 (mem_Icc.mp (mem_product.mp hpP).2).1 (mem_Icc.mp (mem_product.mp hpP).2).2;have hq2d : q.2 * d < c := hLd_lt q.2 (mem_Icc.mp (mem_product.mp hqP).2).1 (mem_Icc.mp (mem_product.mp hqP).2).2;have hp12 : p.1 * d < p.2 * d := Nat.mul_lt_mul_of_pos_right hplt (by omega);have hq12 : q.1 * d < q.2 * d := Nat.mul_lt_mul_of_pos_right hqlt (by omega)
       have h1m : c - p.1 * d ∈ ({c - q.1 * d, c - q.2 * d} : Finset ℕ) := by rw [<- heq]; simp
       have h2m : c - p.2 * d ∈ ({c - q.1 * d, c - q.2 * d} : Finset ℕ) := by rw [<- heq]; simp
       have h3m : c - q.1 * d ∈ ({c - p.1 * d, c - p.2 * d} : Finset ℕ) := by rw [heq]; simp
       simp only [mem_insert, mem_singleton] at h1m h2m h3m;exact Prod.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega)) (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega))
     exact card_image_of_injOn hinj
   have hFLL_card : (52 / 100 : ℝ) * ((Ld * (Ld - 1) / 2 : ℕ) : ℝ) <= (FLL.card : ℝ) := by
     rw [hFLL_exact];exact coprime_pairs_triangle_ge Ld
   have hFRR_exact : FRR.card = ((Icc 1 Rd ×ˢ Icc 1 Rd).filter (fun p => p.1 < p.2 /\ Nat.Coprime p.1 p.2)).card := by
     have hinj : Set.InjOn (fun p : ℕ × ℕ => ({c + p.1 * d, c + p.2 * d} : Finset ℕ)) (((Icc 1 Rd ×ˢ Icc 1 Rd).filter (fun p => p.1 < p.2 /\ Nat.Coprime p.1 p.2) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
       intro p hp q hq heq; dsimp only at heq;obtain ⟨-, hplt, -⟩ := mem_filter.mp (mem_coe.mp hp);obtain ⟨-, hqlt, -⟩ := mem_filter.mp (mem_coe.mp hq);have hp12 : p.1 * d < p.2 * d := Nat.mul_lt_mul_of_pos_right hplt (by omega);have hq12 : q.1 * d < q.2 * d := Nat.mul_lt_mul_of_pos_right hqlt (by omega);have h1m : c + p.1 * d ∈ ({c + q.1 * d, c + q.2 * d} : Finset ℕ) := by rw [<- heq]; simp
       have h2m : c + p.2 * d ∈ ({c + q.1 * d, c + q.2 * d} : Finset ℕ) := by rw [<- heq]; simp
       have h3m : c + q.1 * d ∈ ({c + p.1 * d, c + p.2 * d} : Finset ℕ) := by rw [heq]; simp
       simp only [mem_insert, mem_singleton] at h1m h2m h3m;exact Prod.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega)) (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega))
     exact card_image_of_injOn hinj
   have hFRR_card : (52 / 100 : ℝ) * ((Rd * (Rd - 1) / 2 : ℕ) : ℝ) <= (FRR.card : ℝ) := by
     rw [hFRR_exact];exact coprime_pairs_triangle_ge Rd
   have hdisj_LR_LL : Disjoint FLR FLL := by
     rw [Finset.disjoint_left]; intro e h1 h2;obtain ⟨p, hp, rfl⟩ := mem_image.mp h1;obtain ⟨q, hq, heq⟩ := mem_image.mp h2;have hp2pos : 1 <= p.2 * d := Nat.mul_pos (mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2).1 hd1;have hmem : c + p.2 * d ∈ ({c - q.1 * d, c - q.2 * d} : Finset ℕ) := by rw [heq]; simp
     simp only [mem_insert, mem_singleton] at hmem
     rcases hmem with h | h <;> omega
   have hdisj_LR_RR : Disjoint FLR FRR := by
     rw [Finset.disjoint_left]; intro e h1 h2;obtain ⟨p, hp, rfl⟩ := mem_image.mp h1;obtain ⟨q, hq, heq⟩ := mem_image.mp h2;have hp1I := mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1;have hp1pos : 1 <= p.1 * d := Nat.mul_pos hp1I.1 hd1;have hp1d : p.1 * d < c := hLd_lt p.1 hp1I.1 hp1I.2;have hmem : c - p.1 * d ∈ ({c + q.1 * d, c + q.2 * d} : Finset ℕ) := by rw [heq]; simp
     simp only [mem_insert, mem_singleton] at hmem
     rcases hmem with h | h <;> omega
   have hdisj_LL_RR : Disjoint FLL FRR := by
     rw [Finset.disjoint_left]; intro e h1 h2;obtain ⟨p, hp, rfl⟩ := mem_image.mp h1;obtain ⟨q, hq, heq⟩ := mem_image.mp h2;have hp1I := mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1;have hp1pos : 1 <= p.1 * d := Nat.mul_pos hp1I.1 hd1;have hp1d : p.1 * d < c := hLd_lt p.1 hp1I.1 hp1I.2;have hmem : c - p.1 * d ∈ ({c + q.1 * d, c + q.2 * d} : Finset ℕ) := by rw [heq]; simp
     simp only [mem_insert, mem_singleton] at hmem
     rcases hmem with h | h <;> omega
   have hFd_card : Fd.card = FLR.card + FLL.card + FRR.card := by
     dsimp only [Fd];rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_LR_LL, hdisj_LR_RR⟩), card_union_of_disjoint hdisj_LL_RR]; omega
   have hgcd_pair : ∀ (a b : ℕ), a ≠ b -> Nat.gcd (distNat c a) (distNat c b) = d -> ∀ x ∈ ({a, b} : Finset ℕ), ∀ y ∈ ({a, b} : Finset ℕ), x ≠ y -> Nat.gcd (distNat c x) (distNat c y) = d := by
     intro a b hab hg x hx y hy hxy;simp only [mem_insert, mem_singleton] at hx hy
     rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
     . exact absurd rfl hxy
     . exact hg
     . rw [Nat.gcd_comm]; exact hg
     . exact absurd rfl hxy
   have hsub_each : ∀ e ∈ Fd, e ∈ ((Icc 1 N).erase c).powersetCard 2 /\ (∀ x ∈ e, ∀ y ∈ e, x ≠ y -> Nat.gcd (distNat c x) (distNat c y) = d) /\ (∃ E0 ∈ Ed, e ⊆ E0) := by
     intro e he
     rcases mem_union.mp he with h1 | h23
     . obtain ⟨p, hp, rfl⟩ := mem_image.mp h1
       obtain ⟨hpT, hcop⟩ := mem_filter.mp hp;obtain ⟨hpP, S, hSE, hiS, hjS⟩ := mem_filter.mp hpT;have hp1I := mem_Icc.mp (mem_product.mp hpP).1;have hp2I := mem_Icc.mp (mem_product.mp hpP).2;have hp1d : p.1 * d < c := hLd_lt p.1 hp1I.1 hp1I.2;have hp1pos : 1 <= p.1 * d := Nat.mul_pos hp1I.1 hd1;have hp2pos : 1 <= p.2 * d := Nat.mul_pos hp2I.1 hd1;have hne : c - p.1 * d ≠ c + p.2 * d := by omega
       have hgd : Nat.gcd (distNat c (c - p.1 * d)) (distNat c (c + p.2 * d)) = d := by
         rw [distNat_eq_sub' (by omega), distNat_eq_sub (by omega)];have h1 : c - (c - p.1 * d) = p.1 * d := by omega
         rw [h1, Nat.add_sub_cancel_left, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
       refine ⟨mem_powersetCard.mpr ⟨fun z hz => ?_, card_pair hne⟩, hgcd_pair _ _ hne hgd, ⟨S, hSE, fun z hz => by
           simp only [mem_insert, mem_singleton] at hz
           rcases hz with rfl | rfl <;> assumption⟩⟩
       simp only [mem_insert, mem_singleton] at hz
       rcases hz with rfl | rfl
       . exact Finset.mem_erase.mpr ⟨by omega, (hEd S hSE).1 hiS⟩
       . exact Finset.mem_erase.mpr ⟨by omega, (hEd S hSE).1 hjS⟩
     . rcases mem_union.mp h23 with h2 | h3
       . obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
         obtain ⟨hpP, hplt, hcop⟩ := mem_filter.mp hp;have hp1I := mem_Icc.mp (mem_product.mp hpP).1;have hp2I := mem_Icc.mp (mem_product.mp hpP).2;have hp2d : p.2 * d < c := hLd_lt p.2 hp2I.1 hp2I.2;have hp1pos : 1 <= p.1 * d := Nat.mul_pos hp1I.1 hd1;have hp2pos : 1 <= p.2 * d := Nat.mul_pos hp2I.1 hd1;have hp12 : p.1 * d < p.2 * d := Nat.mul_lt_mul_of_pos_right hplt (by omega);have hne : c - p.1 * d ≠ c - p.2 * d := by omega
         have hSL_spec := (hoff_eq SL hSL_mem).2.2.2
         have hiSL : c - p.1 * d ∈ SL := (hSL_spec _).mpr ⟨by
           have : p.1 * d <= leftOff SL * d := Nat.mul_le_mul_right d hp1I.2; omega, by omega, by
           have h1 : c - p.1 * d + p.1 * d = c := Nat.sub_add_cancel (by omega)
           conv_rhs => rw [<- h1]; rw [Nat.add_mul_mod_self_right]⟩
         have hjSL : c - p.2 * d ∈ SL := (hSL_spec _).mpr ⟨by
           have : p.2 * d <= leftOff SL * d := Nat.mul_le_mul_right d hp2I.2; omega, by omega, by
           have h1 : c - p.2 * d + p.2 * d = c := Nat.sub_add_cancel (by omega)
           conv_rhs => rw [<- h1]; rw [Nat.add_mul_mod_self_right]⟩
         have hgd : Nat.gcd (distNat c (c - p.1 * d)) (distNat c (c - p.2 * d)) = d := by
           rw [distNat_eq_sub' (by omega), distNat_eq_sub' (by omega)];have h1 : c - (c - p.1 * d) = p.1 * d := by omega
           have h2 : c - (c - p.2 * d) = p.2 * d := by omega
           rw [h1, h2, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
         refine ⟨mem_powersetCard.mpr ⟨fun z hz => ?_, card_pair hne⟩, hgcd_pair _ _ hne hgd, ⟨SL, hSL_mem, fun z hz => by
             simp only [mem_insert, mem_singleton] at hz
             rcases hz with rfl | rfl <;> assumption⟩⟩
         simp only [mem_insert, mem_singleton] at hz
         rcases hz with rfl | rfl
         . exact Finset.mem_erase.mpr ⟨by omega, (hEd SL hSL_mem).1 hiSL⟩
         . exact Finset.mem_erase.mpr ⟨by omega, (hEd SL hSL_mem).1 hjSL⟩
       . obtain ⟨p, hp, rfl⟩ := mem_image.mp h3
         obtain ⟨hpP, hplt, hcop⟩ := mem_filter.mp hp;have hp1I := mem_Icc.mp (mem_product.mp hpP).1;have hp2I := mem_Icc.mp (mem_product.mp hpP).2;have hp1pos : 1 <= p.1 * d := Nat.mul_pos hp1I.1 hd1;have hp2pos : 1 <= p.2 * d := Nat.mul_pos hp2I.1 hd1;have hp12 : p.1 * d < p.2 * d := Nat.mul_lt_mul_of_pos_right hplt (by omega);have hne : c + p.1 * d ≠ c + p.2 * d := by omega
         have hSR_spec := (hoff_eq SR hSR_mem).2.2.2
         have hiSR : c + p.1 * d ∈ SR := (hSR_spec _).mpr ⟨by omega, by
           have : p.1 * d <= rightOff SR * d := Nat.mul_le_mul_right d hp1I.2; omega,
           by rw [Nat.add_mul_mod_self_right]⟩
         have hjSR : c + p.2 * d ∈ SR := (hSR_spec _).mpr ⟨by omega, by
           have : p.2 * d <= rightOff SR * d := Nat.mul_le_mul_right d hp2I.2; omega,
           by rw [Nat.add_mul_mod_self_right]⟩
         have hgd : Nat.gcd (distNat c (c + p.1 * d)) (distNat c (c + p.2 * d)) = d := by rw [distNat_eq_sub (by omega), distNat_eq_sub (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
         refine ⟨mem_powersetCard.mpr ⟨fun z hz => ?_, card_pair hne⟩, hgcd_pair _ _ hne hgd, ⟨SR, hSR_mem, fun z hz => by
             simp only [mem_insert, mem_singleton] at hz
             rcases hz with rfl | rfl <;> assumption⟩⟩
         simp only [mem_insert, mem_singleton] at hz
         rcases hz with rfl | rfl
         . exact Finset.mem_erase.mpr ⟨by omega, (hEd SR hSR_mem).1 hiSR⟩
         . exact Finset.mem_erase.mpr ⟨by omega, (hEd SR hSR_mem).1 hjSR⟩
   have htri_cast : ∀ n : ℕ, ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
     intro n; rcases n with _ | k
     . simp
     . have hdiv : 2 ∣ (k + 1) * k := by
         rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
         . exact ⟨(k + 1) * m, by rw [hm]; ring⟩
         . exact ⟨(m + 1) * k, by rw [hm]; ring⟩
       have h1 : (((k + 1) * k / 2 : ℕ) : ℝ) * 2 = (((k + 1) * k : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdiv
       simp only [Nat.add_sub_cancel] at h1 ⊢; push_cast at h1 ⊢; linarith
   have hTd_le_LR : (Td.card : ℝ) <= (Ld : ℝ) * (Rd : ℝ) := by
     have h1 : Td.card <= (Icc 1 Ld ×ˢ Icc 1 Rd).card := card_le_card (filter_subset _ _);rw [card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel] at h1;exact_mod_cast h1
   have hFd_lb : (52 / 100 : ℝ) * ((Td.card : ℝ) + ((Ld : ℝ) ^ 2 / 2 - (Ld : ℝ) / 2) + ((Rd : ℝ) ^ 2 / 2 - (Rd : ℝ) / 2)) <= (Fd.card : ℝ) := by
     have hFdR : (Fd.card : ℝ) = (FLR.card : ℝ) + (FLL.card : ℝ) + (FRR.card : ℝ) := by exact_mod_cast hFd_card
     have hexp : ∀ x : ℝ, x * (x - 1) / 2 = x ^ 2 / 2 - x / 2 := fun x => by ring
     rw [htri_cast Ld, hexp] at hFLL_card; rw [htri_cast Rd, hexp] at hFRR_card; linarith
   have hEd_R : (Ed.card : ℝ) <= (Td.card : ℝ) + (Ld : ℝ) + (Rd : ℝ) := by exact_mod_cast (show Ed.card ≤ Td.card + Ld + Rd by omega)
   refine ⟨Fd, fun e he => (hsub_each e he).1, fun e he => (hsub_each e he).2.1,
     fun e he => (hsub_each e he).2.2, ?_⟩
   intro K hK X0 hX0
   rcases (Fd ∩ X0).eq_empty_or_nonempty with dempty | dne
   · have eq : (Fd \ X0).card = Fd.card := by
       have := card_sdiff_add_card_inter Fd X0
       rw [dempty,card_empty] at this
       omega
     rw [eq,hFd_card,hFLR_exact,hFLL_exact,hFRR_exact]
     have hc0 := cross_count (L := Ld) (R := Rd) (T := Td) (filter_subset _ _)
     by_cases hh : ∃ S ∈ Ed, c - 2*d ∈ S ∧ c + 2*d ∈ S
     swap
     · have ht : Td.filter (fun p => Nat.Coprime p.1 p.2) = Td := by
         apply filter_true_of_mem
         rintro ⟨i,j⟩ hij
         obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hij).1
         have hi0 := (mem_Icc.mp hi).1
         have hj0 := (mem_Icc.mp hj).1
         by_cases h1 : i = 1
         · simp [h1]
         by_cases h2 : j = 1
         · simp [h2]
         have h' := hTd_down i j 2 2 hij (by decide) (by omega) (by decide) (by omega)
         exact (hh (mem_filter.mp h').2).elim
       rw [ht]
       have := axis_floor Ld
       have := axis_floor Rd
       omega
     have hb : (if 2 ≤ Ld ∧ 2 ≤ Rd then 1 else 0) ≤ (if d ≤ K then 1 else 0) := by
       split_ifs with h hl
       · exact le_rfl
       · have hl2 := hLd_lt 2 (by decide) h.1
         have hr2 := Nat.mul_le_mul_right d h.2
         exact (hl (hK hl2 (by omega) hh)).elim
       · omega
       · omega
     omega
   · have hsmall : 40*c ≤ N := by
       obtain ⟨e,he⟩ := dne
       obtain ⟨x,y,-,hx,hxl,-⟩ := hX0 e (mem_inter.mp he).2
       omega
     have hX0_sub : Fd ∩ X0 ⊆ ((Icc 1 (Rd / 38)) ×ˢ (Icc (Rd - Rd / 38) Rd)).image (fun p => ({c + p.1 * d, c + p.2 * d} : Finset ℕ)) := by
       intro e he;obtain ⟨heF, heX⟩ := mem_inter.mp he;obtain ⟨x, y, he_eq, hcx, hx40, hy39, hyN⟩ := hX0 e heX;have hxy : x < y := by omega
       have heRR : e ∈ FRR := by
         rcases mem_union.mp heF with h1 | h23
         . exfalso; obtain ⟨p, hp, hpeq⟩ := mem_image.mp h1
           have hmem : c - p.1 * d ∈ ({x, y} : Finset ℕ) := by rw [<- he_eq, <- hpeq]; simp
           simp only [mem_insert, mem_singleton] at hmem; rcases hmem with h | h <;> omega
         . rcases mem_union.mp h23 with h2 | h3
           . exfalso; obtain ⟨p, hp, hpeq⟩ := mem_image.mp h2
             have hmem : c - p.1 * d ∈ ({x, y} : Finset ℕ) := by rw [<- he_eq, <- hpeq]; simp
             simp only [mem_insert, mem_singleton] at hmem; rcases hmem with h | h <;> omega
           . exact h3
       obtain ⟨p, hp, hpeq⟩ := mem_image.mp heRR;obtain ⟨hpP, hplt, -⟩ := mem_filter.mp hp;have hp1 := mem_Icc.mp (mem_product.mp hpP).1;have hp2 := mem_Icc.mp (mem_product.mp hpP).2;have hp12 : p.1 * d < p.2 * d := Nat.mul_lt_mul_of_pos_right hplt (by omega);have h1m : c + p.1 * d ∈ ({x, y} : Finset ℕ) := by rw [<- he_eq, <- hpeq]; simp
       have h2m : c + p.2 * d ∈ ({x, y} : Finset ℕ) := by rw [<- he_eq, <- hpeq]; simp
       have h3m : x ∈ ({c + p.1 * d, c + p.2 * d} : Finset ℕ) := by rw [hpeq, he_eq]; simp
       simp only [mem_insert, mem_singleton] at h1m h2m h3m;have hx_eq : x = c + p.1 * d := by omega
       have hy_eq : y = c + p.2 * d := by omega
       have hRd_lb : 38 * N <= 40 * (Rd * d) := by have : p.2 * d <= Rd * d := Nat.mul_le_mul_right d hp2.2; omega
       have hi_le : p.1 <= Rd / 38 := by
         have h1 : 38 * (p.1 * d) <= Rd * d := by omega
         have h2 : (38 * p.1) * d <= Rd * d := by rw [mul_assoc]; exact h1
         have h3 : 38 * p.1 <= Rd := Nat.le_of_mul_le_mul_right h2 (by omega);exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
       have hj_ge : Rd - Rd / 38 <= p.2 := by
         have hsub : (Rd - p.2) * d = Rd * d - p.2 * d := Nat.sub_mul Rd p.2 d;have h1 : 40 * ((Rd - p.2) * d) <= N := by have : p.2 * d <= Rd * d := Nat.mul_le_mul_right d hp2.2; omega
         have h2 : (38 * (Rd - p.2)) * d <= Rd * d := by rw [mul_assoc]; omega
         have h3 : 38 * (Rd - p.2) <= Rd := Nat.le_of_mul_le_mul_right h2 (by omega);have h4 : Rd - p.2 <= Rd / 38 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega);omega
       exact mem_image.mpr ⟨p, mem_product.mpr ⟨mem_Icc.mpr ⟨hp1.1, hi_le⟩, mem_Icc.mpr ⟨hj_ge, hp2.2⟩⟩, hpeq⟩
     have hX0_card : ((Fd ∩ X0).card : ℝ) <= (Rd : ℝ) ^ 2 / 1444 + (Rd : ℝ) / 38 := by
       have h1 := le_trans (card_le_card hX0_sub) card_image_le;rw [card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel] at h1;have h2 : Rd + 1 - (Rd - Rd / 38) <= Rd / 38 + 1 := by omega
       have h3 : (Fd ∩ X0).card <= (Rd / 38) * (Rd / 38 + 1) := le_trans h1 (Nat.mul_le_mul_left _ h2);have h3R : ((Fd ∩ X0).card : ℝ) <= ((Rd / 38 : ℕ) : ℝ) * (((Rd / 38 : ℕ) : ℝ) + 1) := by exact_mod_cast h3
       have hdiv : ((Rd / 38 : ℕ) : ℝ) <= (Rd : ℝ) / 38 := by rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self Rd 38
       have hnn : (0 : ℝ) <= ((Rd / 38 : ℕ) : ℝ) := Nat.cast_nonneg _;have hmul : ((Rd / 38 : ℕ) : ℝ) * (((Rd / 38 : ℕ) : ℝ) + 1) <= ((Rd : ℝ) / 38) * ((Rd : ℝ) / 38 + 1) := mul_le_mul hdiv (by linarith) (by positivity) (by positivity);linarith [h3R, hmul, show ((Rd : ℝ) / 38) * ((Rd : ℝ) / 38 + 1) = (Rd : ℝ) ^ 2 / 1444 + (Rd : ℝ) / 38 by ring]
     have hsdiffR : ((Fd \ X0).card : ℝ) + ((Fd ∩ X0).card : ℝ) = (Fd.card : ℝ) := by exact_mod_cast card_sdiff_add_card_inter Fd X0
     obtain ⟨e,he⟩ := dne
     obtain ⟨p,hp,heq⟩ := mem_image.mp (hX0_sub he)
     obtain ⟨i,j⟩ := mem_product.mp hp
     have hv := mem_Icc.mp i
     have hw := mem_Icc.mp j
     have hlarge : 38 ≤ Rd := by omega
     have hrbound : 38*N ≤ 40*(Rd*d) := by
       obtain ⟨x,y,hxy,hcx,hx,hy,-⟩ := hX0 e (mem_inter.mp he).2
       have hy' : y ∈ ({c+p.1*d,c+p.2*d} : Finset ℕ) := by rw [heq,hxy]; simp
       simp only [mem_insert,mem_singleton] at hy'
       have h1 := Nat.mul_le_mul_right d (show p.1 ≤ Rd by omega)
       have h2 := Nat.mul_le_mul_right d hw.2
       omega
     have hleft : Ld*d < c := by
       by_cases h : Ld = 0
       · rw [h,zero_mul]; exact (mem_Icc.mp _hc).1
       · exact hLd_lt _ (by omega) le_rfl
     have hlr : 38*Ld ≤ Rd := by
       apply Nat.le_of_mul_le_mul_right _ (show 0<d by omega)
       rw [mul_assoc]
       omega
     have hgood := remote_budget _ _ _ _ _ _ (Nat.cast_nonneg Ld)
        (by exact_mod_cast hlarge) (by exact_mod_cast hlr) hTd_le_LR hFd_lb hEd_R hX0_card
     have hcost : (Ed.card : ℝ) ≤ ((Fd \ X0).card : ℝ) := by linarith
     have : Ed.card ≤ (Fd \ X0).card := by exact_mod_cast hcost
     omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos272.erdos_272.variants.szabo_strong.lean#L3478-L3555 (via LTS Wiki)
  have exact_forb_surplus {N c : ℕ} (hN : 1 <= N) (hc : c ∈ Icc 1 N) {F E : Finset (Finset ℕ)} (hF : IsWellInter N F) (hE_sub : E ⊆ F) (hE : ∀ S ∈ E, 3 <= S.card /\ c ∈ S /\ APSet S) : ∃ Forb : Finset (Finset ℕ), Forb ⊆ ((Icc 1 N).erase c).powersetCard 2 /\ (∀ e ∈ Forb, ∃ E0 ∈ E, e ⊆ E0) /\
     ∀ K : ℕ, (∀ d : ℕ, 2*d < c → 4*d < N → (∃ S ∈ E, c - 2*d ∈ S ∧ c + d ∈ S ∧ c + 2*d ∈ S) → d ≤ K) →
       ∀ X0 : Finset (Finset ℕ),
         (∀ e ∈ X0, ∃ x y, e = {x, y} /\ c < x /\ 40 * x <= N /\ 39 * N <= 40 * y /\ y <= N) →
         E.card ≤ (Forb \ X0).card + K := by
   classical
   have hstep_ex : ∀ S : {S // S ∈ E}, ∃ d, 1 <= d /\ d <= N /\ (∀ x ∈ S.1, x % d = c % d) /\ (∀ x ∈ S.1, ∀ y ∈ S.1, ∀ z, min x y <= z -> z <= max x y -> z % d = c % d -> z ∈ S.1) := by
     rintro ⟨S, hS⟩;obtain ⟨hS3, hcS, hAP⟩ := hE S hS;obtain ⟨d, hd1, -, -, hmem, -⟩ := apSet_canonical hAP (by omega);have hcm := (hmem c).mp hcS;have hne_er : (S.erase c).Nonempty := card_pos.mp (by rw [card_erase_of_mem hcS]; omega);obtain ⟨w, hw⟩ := hne_er;obtain ⟨hwc, hwS⟩ := Finset.mem_erase.mp hw;have hwm := (hmem w).mp hwS
     have hdvd : d ∣ distNat c w := by
       unfold distNat
       rcases le_total c w with hle | hle
       . rw [max_eq_right hle, min_eq_left hle]; exact (Nat.modEq_iff_dvd' hle).mp (hwm.2.2.trans hcm.2.2.symm).symm
       . rw [max_eq_left hle, min_eq_right hle]; exact (Nat.modEq_iff_dvd' hle).mp (hwm.2.2.trans hcm.2.2.symm)
     have hdN : d <= N := by
       have hle := Nat.le_of_dvd (distNat_pos_of_ne hwc.symm) hdvd;have hcI := mem_Icc.mp hc;have hwI := mem_Icc.mp (hF.1 S (hE_sub hS) hwS);unfold distNat at hle; omega
     refine ⟨d, hd1, hdN, fun x hx => ((hmem x).mp hx).2.2.trans hcm.2.2.symm, fun x hx y hy z hz1 hz2 hzm => ?_⟩
     have hxm := (hmem x).mp hx; have hym := (hmem y).mp hy;exact (hmem z).mpr ⟨by omega, by omega, hzm.trans hcm.2.2⟩
   choose step hstep using hstep_ex
   let Ed : ℕ -> Finset (Finset ℕ) := fun d => (E.attach.filter (fun S => step S = d)).image Subtype.val
   have hEd_card_att : ∀ d, (Ed d).card = (E.attach.filter (fun S => step S = d)).card := fun d =>
     card_image_of_injective _ Subtype.val_injective
   have hper_d : ∀ d ∈ Icc 1 N, ∃ Fd : Finset (Finset ℕ), Fd ⊆ ((Icc 1 N).erase c).powersetCard 2 /\ (∀ e ∈ Fd, ∀ x ∈ e, ∀ y ∈ e, x ≠ y -> Nat.gcd (distNat c x) (distNat c y) = d) /\ (∀ e ∈ Fd, ∃ E0 ∈ Ed d, e ⊆ E0) /\
      ∀ K : ℕ, (2*d < c → 4*d < N → (∃ S ∈ Ed d, c - 2*d ∈ S ∧ c + 2*d ∈ S) → d ≤ K) →
        ∀ X0 : Finset (Finset ℕ),
          (∀ e ∈ X0, ∃ x y, e = {x, y} /\ c < x /\ 40 * x <= N /\ 39 * N <= 40 * y /\ y <= N) →
          (Ed d).card ≤ (Fd \ X0).card + (if d ≤ K then 1 else 0) := by
     intro d hdI
     refine exact_forb_step hN hc (mem_Icc.mp hdI).1 (fun S hS => ?_)
     obtain ⟨S', hS'f, rfl⟩ := mem_image.mp hS;have hsd := (mem_filter.mp hS'f).2;have hsp := hstep S'; rw [hsd] at hsp;exact ⟨hF.1 S'.1 (hE_sub S'.2), (hE S'.1 S'.2).1, (hE S'.1 S'.2).2.1, hsp.2.2.1, hsp.2.2.2⟩
   choose Forbd hForbd using hper_d
   let Forb := (Icc 1 N).attach.biUnion (fun d => Forbd d.1 d.2)
   have hForb_disj : Set.PairwiseDisjoint ((Icc 1 N).attach : Set {d // d ∈ Icc 1 N}) (fun d => Forbd d.1 d.2) := by
     intro d1 _ d2 _ hne;change Disjoint (Forbd d1.1 d1.2) (Forbd d2.1 d2.2);rw [Finset.disjoint_left]; intro e h1 h2;have hcard2 := (mem_powersetCard.mp ((hForbd d1.1 d1.2).1 h1)).2;obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard2;have hg1 := (hForbd d1.1 d1.2).2.1 {x, y} h1 x (by simp) y (by simp) hxy;have hg2 := (hForbd d2.1 d2.2).2.1 {x, y} h2 x (by simp) y (by simp) hxy;exact hne (Subtype.ext (hg1.symm.trans hg2))
   have hE_part : E.card = ∑ d ∈ (Icc 1 N).attach, (Ed d.1).card := by
     have hcov : E.attach = (Icc 1 N).attach.biUnion (fun d => E.attach.filter (fun S => step S = d.1)) := by
       ext S; simp only [mem_attach, true_iff, mem_biUnion, mem_filter, true_and]
       exact ⟨⟨step S, mem_Icc.mpr ⟨(hstep S).1, (hstep S).2.1⟩⟩, rfl⟩
     have hdisjE : Set.PairwiseDisjoint ((Icc 1 N).attach : Set {d // d ∈ Icc 1 N}) (fun d => E.attach.filter (fun S => step S = d.1)) := by
       intro d1 _ d2 _ hne;change Disjoint _ _;rw [Finset.disjoint_left]; intro S h1 h2;exact hne (Subtype.ext ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
     rw [<- card_attach, hcov, card_biUnion hdisjE];exact sum_congr rfl fun d _ => (hEd_card_att d.1).symm
   refine ⟨Forb, ?_, ?_, ?_⟩
   . intro e he; obtain ⟨d, -, hed⟩ := mem_biUnion.mp he; exact (hForbd d.1 d.2).1 hed
   . intro e he
     obtain ⟨d, -, hed⟩ := mem_biUnion.mp he;obtain ⟨E0, hE0d, heE0⟩ := (hForbd d.1 d.2).2.2.1 e hed;obtain ⟨E0', hE0'f, rfl⟩ := mem_image.mp hE0d
     exact ⟨E0'.1, E0'.2, heE0⟩
   . intro K hK X0 hX0
     have hsdiff_eq : Forb \ X0 = (Icc 1 N).attach.biUnion (fun d => Forbd d.1 d.2 \ X0) := by
       ext e; simp [Forb, Finset.mem_sdiff, mem_biUnion]
     have hdisj_sd : Set.PairwiseDisjoint ((Icc 1 N).attach : Set {d // d ∈ Icc 1 N}) (fun d => Forbd d.1 d.2 \ X0) := fun d1 h1 d2 h2 hne =>
       (hForb_disj h1 h2 hne).mono Finset.sdiff_subset Finset.sdiff_subset
     have hcard_sd : (Forb \ X0).card = ∑ d ∈ (Icc 1 N).attach, (Forbd d.1 d.2 \ X0).card := by rw [hsdiff_eq, card_biUnion hdisj_sd]
     have hsum : E.card ≤ ∑ d ∈ (Icc 1 N).attach,
        ((Forbd d.1 d.2 \ X0).card + (if d.1 ≤ K then 1 else 0)) := by
       rw [hE_part]
       refine sum_le_sum fun d _ => (hForbd d.1 d.2).2.2.2 K ?_ X0 hX0
       rintro h1 h2 ⟨S,hS,hS1,hS2⟩
       obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
       have hstepT := hstep T
       rw [(mem_filter.mp hT).2] at hstepT
       refine hK d.1 h1 h2 ⟨T.1,T.2,hS1,?_,hS2⟩
       apply hstepT.2.2.2 _ hS1 _ hS2 _ (by omega) (by omega)
       rw [Nat.add_mod_right]
     rw [sum_add_distrib, ← hcard_sd, ← sum_filter, sum_const, smul_eq_mul,
         mul_one] at hsum
     have hbound : ((Icc 1 N).attach.filter (fun d => d.1 ≤ K)).card ≤ (Icc 1 K).card := by
       apply card_le_card_of_injOn Subtype.val
       · intro d hd
         exact mem_coe.mpr (mem_Icc.mpr ⟨(mem_Icc.mp d.2).1,(mem_filter.mp (mem_coe.mp hd)).2⟩)
       · exact Subtype.val_injective.injOn
     rw [Nat.card_Icc,Nat.add_sub_cancel] at hbound
     omega

  have small_with_outsiders {N c : ℕ} {F F0 B : Finset (Finset ℕ)}
      (hF : IsWellInter N F) (hb : B.Nonempty) (hB : ∀ S ∈ B, S ∈ F ∧ c ∉ S)
      (h0 : ∀ S ∈ F0, S ∈ F ∧ c ∈ S ∧ S.card ≤ 2)
      {T : Finset ℕ} (hT : ∀ x ∈ Icc 1 N, x ≠ c → (∀ Z ∈ B, x ∈ Z) → x ∈ T) :
      F0.card ≤ T.card := by
    have hsub : F0 ⊆ T.image (fun x => ({c,x} : Finset ℕ)) := by
      intro S hS
      obtain ⟨hs,hcS,h2⟩ := h0 S hS
      obtain ⟨Z,hZ⟩ := hb
      obtain ⟨hZF,hcZ⟩ := hB Z hZ
      obtain ⟨x,hx⟩ := wellInter_meet hF hs hZF (fun h => hcZ (h ▸ hcS))
      obtain ⟨hxS,hxZ⟩ := mem_inter.mp hx
      have hxc : x ≠ c := by rintro rfl; contradiction
      have hpair : ({c,x} : Finset ℕ) = S := eq_of_subset_of_card_le
        (by
          intro z hz
          simp only [mem_insert,mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hcS
          · exact hxS)
        (by rw [card_pair hxc.symm]; exact h2)
      refine mem_image.mpr ⟨x,hT x (hF.1 S hs hxS) hxc ?_,hpair⟩
      intro W hW
      obtain ⟨hWF,hcW⟩ := hB W hW
      obtain ⟨y,hy⟩ := wellInter_meet hF hs hWF (fun h => hcW (h ▸ hcS))
      rw [← hpair] at hy
      simp only [mem_inter,mem_insert,mem_singleton] at hy
      rcases hy with ⟨rfl | rfl,h⟩
      · contradiction
      · exact h
    exact (card_le_card hsub).trans card_image_le

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos272.erdos_272.variants.szabo_strong.lean#L3814-L3864 (via LTS Wiki)
  have outlier_account {N c : ℕ} (hN : 40 ≤ N) (hc : c ∈ Icc 1 N)
      {F F0 B : Finset (Finset ℕ)} (hF : IsWellInter N F)
      (h0 : ∀ S ∈ F0, S ∈ F ∧ c ∈ S ∧ S.card ≤ 2)
      (hB : ∀ S ∈ B, S ∈ F ∧ c ∉ S)
      (hnear : ∀ Z ∈ F, c ∉ Z → 39*N ≤ 40*Z.card)
      (hni : ∀ Z ∈ B, ¬ ∃ l r, Z = Icc l r) :
      F0.card + B.card ≤ N ∧
        (F0.card + B.card = N → ∀ Z ∈ B, Z = (Icc 1 N).erase c) := by
    rcases B.eq_empty_or_nonempty with rfl | hb
    · have h := star_small hc (F0 := F0) (fun S hS => by
        obtain ⟨hS',hSc,hcard⟩ := h0 S hS
        exact ⟨hF.1 S hS',hSc,hcard⟩)
      simp [h]
    have hpos := card_pos.mpr hb
    have hcap : ∀ Z ∈ B, F0.card ≤ Z.card := fun Z hZ =>
      small_with_outsiders hF hb hB h0 (fun x _ _ hx => hx Z hZ)
    have hsub : ∀ Z ∈ B, Z ⊆ (Icc 1 N).erase c := by
      intro Z hZ x hx
      obtain ⟨hZF,hZc⟩ := hB Z hZ
      exact mem_erase.mpr ⟨fun h => hZc (h ▸ hx),hF.1 Z hZF hx⟩
    have ht : ((Icc 1 N).erase c).card = N-1 := by
      rw [card_erase_of_mem hc,Nat.card_Icc,Nat.add_sub_cancel]
    by_cases hone : B.card ≤ 1
    · constructor
      · obtain ⟨Z,hZ⟩ := hb
        have := hcap Z hZ
        have := card_le_card (hsub Z hZ)
        omega
      · intro h Z hZ
        have := hcap Z hZ
        exact eq_of_subset_of_card_le (hsub Z hZ) (by omega)
    set mid := N / 2
    have hinter_int : ∀ B1 ∈ B, ∀ B2 ∈ B, B1 ≠ B2 -> mid ∈ B1 ∩ B2 /\ ∃ l r, B1 ∩ B2 = Icc l r := by
      intro B1 hB1 B2 hB2 hne;have hB1F := (hB B1 hB1).1;have hB2F := (hB B2 hB2).1;have hc1 := hnear B1 hB1F (hB B1 hB1).2;have hc2 := hnear B2 hB2F (hB B2 hB2).2
      have hu_le : (B1 ∪ B2).card <= N := by
        have := card_le_card (Finset.union_subset (hF.1 B1 hB1F) (hF.1 B2 hB2F));rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
      have hiu := card_union_add_card_inter B1 B2;have hinter_sz : 38 * N <= 40 * (B1 ∩ B2).card := by omega
      have hAP := hF.2 B1 hB1F B2 hB2F hne;obtain ⟨d, hd1, hab, -, hmem, hcard_eq⟩ := apSet_canonical hAP (by omega)
      set a := (B1 ∩ B2).min' (card_pos.mp (by omega))
      set b := (B1 ∩ B2).max' (card_pos.mp (by omega))
      have ha1 : 1 <= a := (mem_Icc.mp (hF.1 B1 hB1F (mem_of_mem_inter_left (min'_mem _ _)))).1;have hbN : b <= N := (mem_Icc.mp (hF.1 B1 hB1F (mem_of_mem_inter_left (max'_mem _ _)))).2
      have hd_eq1 : d = 1 := by
        by_contra hne1;have hd2 : 2 <= d := by omega
        have hmul : ((B1 ∩ B2).card - 1) * 2 <= ((B1 ∩ B2).card - 1) * d := Nat.mul_le_mul_left _ hd2;omega
      rw [hd_eq1] at hmem hcard_eq
      have hIcc : B1 ∩ B2 = Icc a b := by
        ext x; rw [hmem x, mem_Icc]; simp only [Nat.mod_one, and_true]
      have hmid_mem : mid ∈ B1 ∩ B2 := by rw [hIcc, mem_Icc]; omega
      exact ⟨hmid_mem, a, b, hIcc⟩
    let outside := B
    have hmid_in : ∀ B ∈ outside, mid ∈ B := by
      intro B hB;obtain ⟨A1, hA1, A2, hA2, hA12⟩ := one_lt_card.mp (Nat.lt_of_not_ge hone : 1 < outside.card)
      by_cases hBA1 : B = A1
      . exact mem_of_mem_inter_left (hinter_int B hB
          A2 hA2 (hBA1 ▸ hA12)).1
      . exact mem_of_mem_inter_left (hinter_int B hB
          A1 hA1 hBA1).1
    have hdiff_ne : ∀ B : {B // B ∈ outside}, (B.1 \ runPart B.1 mid 1).Nonempty := by
      rintro ⟨B, hB⟩;by_contra hE;rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hE;have hBeq : B = runPart B mid 1 := Finset.Subset.antisymm hE (runPart_subset B mid 1);have hmidB := hmid_in B hB;have hneB : B.Nonempty := ⟨mid, hmidB⟩;apply hni B hB
      refine ⟨B.min' hneB, B.max' hneB, ?_⟩
      ext x; rw [mem_Icc]
      constructor
      . intro hx; exact ⟨min'_le B x hx, le_max' B x hx⟩
      . rintro ⟨hx1, hx2⟩
        have hmin_rp := (mem_runPart B mid 1 (B.min' hneB)).mp (hBeq ▸ min'_mem B hneB);have hmax_rp := (mem_runPart B mid 1 (B.max' hneB)).mp (hBeq ▸ max'_mem B hneB);have hmin_le : B.min' hneB <= mid := min'_le B mid hmidB;have hmid_le : mid <= B.max' hneB := le_max' B mid hmidB
        rcases le_total x mid with hle | hle
        . exact hmin_rp.2.2 x (by omega) (by omega) (by simp [Nat.mod_one])
        . exact hmax_rp.2.2 x (by omega) (by omega) (by simp [Nat.mod_one])
    choose wB hwB using hdiff_ne
    have hprivate : ∀ Z : {Z // Z ∈ B}, ∀ W ∈ B, Z.1 ≠ W → wB Z ∉ W := by
      intro Z W hW hne hwW
      obtain ⟨hm,l,r,hI⟩ := hinter_int Z.1 Z.2 W hW hne
      obtain ⟨hw,hout⟩ := mem_sdiff.mp (hwB Z)
      have hw' := mem_inter.mpr ⟨hw,hwW⟩
      apply hout
      rw [mem_runPart]
      refine ⟨hw,by simp [Nat.mod_one],fun y hl hr _ => ?_⟩
      rw [hI,mem_Icc] at hm hw'
      exact mem_of_mem_inter_left (show y ∈ Z.1 ∩ W by rw [hI,mem_Icc]; omega)
    let W := B.attach.image wB
    have hwcard : W.card = B.card := by
      have hinj : Function.Injective wB := by
        intro Z T he
        by_contra hne
        exact hprivate Z T.1 T.2 (fun h => hne (Subtype.ext h)) (he ▸ (mem_sdiff.mp (hwB T)).1)
      rw [show W = _ from rfl, card_image_of_injective _ hinj,card_attach]
    have hW : W ⊆ (Icc 1 N).erase c := by
      intro x hx
      obtain ⟨Z,_,rfl⟩ := mem_image.mp hx
      exact hsub Z.1 Z.2 (mem_sdiff.mp (hwB Z)).1
    have hsm : F0.card ≤ ((Icc 1 N).erase c \ W).card := by
      apply small_with_outsiders hF hb hB h0
      intro x hx hxc hall
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxc,hx⟩,?_⟩
      intro hw
      obtain ⟨Z,_,rfl⟩ := mem_image.mp hw
      obtain ⟨U,hU,V,hV,hne⟩ := one_lt_card.mp (show 1 < B.card by omega)
      by_cases h : Z.1 = U
      · exact hprivate Z V hV (h ▸ hne) (hall V hV)
      · exact hprivate Z U hU h (hall U hU)
    have := card_sdiff_add_card_eq_card hW
    refine ⟨by omega, ?_⟩
    intro h
    omega

  have complement_blocks_cross {N c d : ℕ} {F : Finset (Finset ℕ)}
      (hF : IsWellInter N F) (hB : (Icc 1 N).erase c ∈ F)
      (hleft : 2*d < c) {S : Finset ℕ} (hS : S ∈ F) (hcS : c ∈ S)
      (hx : c-2*d ∈ S) (hy : c+d ∈ S) (hz : c+2*d ∈ S) : d ≤ 0 := by
    by_contra h
    let U := S ∩ (Icc 1 N).erase c
    have hs : S ≠ (Icc 1 N).erase c := fun h' => notMem_erase _ _ (h' ▸ hcS)
    have hU : APSet U := hF.2 _ hS _ hB hs
    have tr : ∀ x ∈ S, x ≠ c → x ∈ U := fun x hx hn =>
      mem_inter.mpr ⟨hx,mem_erase.mpr ⟨hn,hF.1 S hS hx⟩⟩
    have ha := tr _ hx (by omega)
    have hb := tr _ hy (by omega)
    have he := tr _ hz (by omega)
    have hcard : 2 ≤ U.card := one_lt_card.mpr ⟨_,ha,_,hb,by omega⟩
    obtain ⟨g,_,_,_,hm,_⟩ := apSet_canonical hU hcard
    have ha' := (hm _).mp ha
    have hb' := (hm _).mp hb
    have he' := (hm _).mp he
    have hmod : (c+d) % g = (c+2*d) % g := hb'.2.2.trans he'.2.2.symm
    have hg := (Nat.modEq_iff_dvd' (show c+d ≤ c+2*d by omega)).mp hmod
    rw [show c+2*d-(c+d)=d by omega] at hg
    have hg' := (Nat.modEq_iff_dvd' (show c ≤ c+d by omega)).mpr
        (show g ∣ c+d-c by simpa using hg)
    have hc : c ∈ U := (hm _).mpr ⟨by omega,by omega,hg'.trans hb'.2.2⟩
    exact notMem_erase _ _ (mem_inter.mp hc).2

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos272.erdos_272.variants.szabo_strong.lean#L3556-L3784 (via LTS Wiki)
  have exact_pair_avoidance {N c : ℕ} (hN : 40 <= N) (hc1 : 1 <= c) (hc40 : 40 * c <= N) {S : Finset ℕ} (hSsub : S ⊆ Icc 1 N) (hcS : c ∈ S) (hnotAP : ¬ APSet S) {X0 : Finset (Finset ℕ)} (hX0 : ∀ e ∈ X0, ∃ x y, e = {x, y} /\ c < x /\ 40 * x <= N /\ 39 * N <= 40 * y /\ y <= N /\ (S ∩ Icc (x + 1) (y - 1)).Nonempty) : ∃ x ∈ S, ∃ y ∈ S, x ≠ c /\ y ≠ c /\ x ≠ y /\ ({x, y} : Finset ℕ) ∉ X0 /\ ¬ (∀ w, min c (min x y) <= w -> w <= max c (max x y) -> w % Nat.gcd (distNat c x) (distNat c y) = c % Nat.gcd (distNat c x) (distNat c y) -> w ∈ S) := by
   by_contra hno;push Not at hno
   have hnot_in_X0 : ∀ x y, ¬ (c < min x y /\ 40 * min x y <= N /\ 39 * N <= 40 * max x y) -> ({x, y} : Finset ℕ) ∉ X0 := by
     intro x y hcond hmem;obtain ⟨a, b, heq, hca, ha40, hb39, -, -⟩ := hX0 _ hmem;have hab : a < b := by omega
     have h1 : a ∈ ({x, y} : Finset ℕ) := by rw [heq]; simp
     have h2 : b ∈ ({x, y} : Finset ℕ) := by rw [heq]; simp
     have h3 : x ∈ ({a, b} : Finset ℕ) := by rw [<- heq]; simp
     simp only [mem_insert, mem_singleton] at h1 h2 h3;apply hcond
     rcases le_total x y with hle | hle
     . rw [min_eq_left hle, max_eq_right hle]; omega
     . rw [min_eq_right hle, max_eq_left hle]; omega
   set Ahi := N / 40
   set Clo := (39 * N + 39) / 40
   have hAhi_spec : ∀ x, x <= Ahi ↔ 40 * x <= N := fun x =>
     ⟨fun h => le_trans (Nat.mul_le_mul_left 40 h) (Nat.mul_div_le N 40), fun h => (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)⟩
   have hClo_spec : ∀ y, Clo <= y ↔ 39 * N <= 40 * y := fun y =>
     ⟨fun h => by have := Nat.lt_div_mul_add (a := 39 * N + 39) (b := 40) (by norm_num); omega, fun h => (Nat.div_le_iff_le_mul_add_pred (by norm_num)).mpr (by omega)⟩
   let SL := S.filter (fun w => w ≠ c /\ w <= Ahi)
   let SM := S.filter (fun w => Ahi < w /\ w < Clo)
   let SR := S.filter (fun w => Clo <= w)
   have hmid_hit : ∀ g, 1 <= g -> 40 * g <= N -> ∀ z, Clo <= z -> (∀ w, c <= w -> w <= z -> w % g = c % g -> w ∈ S) -> SM.Nonempty := by
     intro g hg1 hg40 z hz hfill
     set q := (Ahi - c) / g + 1
     set w := c + q * g
     have hw_gt : Ahi < w := by
       have h1 := Nat.lt_div_mul_add (a := Ahi - c) (b := g) (by omega);have h2 : q * g = ((Ahi - c) / g) * g + g := by dsimp only [q]; ring
       omega
     have hw_lt : w < Clo := by
       have h1 : ((Ahi - c) / g) * g <= Ahi - c := Nat.div_mul_le_self (Ahi - c) g;have h2 : q * g = ((Ahi - c) / g) * g + g := by dsimp only [q]; ring
       have hcA : c <= Ahi := (hAhi_spec c).mpr hc40;have hClo_ge : 39 * N <= 40 * Clo := (hClo_spec Clo).mp le_rfl;have hAhi_le : 40 * Ahi <= N := (hAhi_spec Ahi).mp le_rfl;omega
     have hwS : w ∈ S := hfill w (by omega) (by omega) (by dsimp only [w]; rw [Nat.add_mul_mod_self_right]);exact ⟨w, mem_filter.mpr ⟨hwS, hw_gt, hw_lt⟩⟩
   rcases SM.eq_empty_or_nonempty with hSM_empty | hSM_ne
   ·
     have hSR_card : SR.card <= 1 := by
       by_contra hgt;obtain ⟨z1, hz1, z2, hz2, hne⟩ := one_lt_card.mp (by omega : 1 < SR.card);obtain ⟨hz1S, hz1C⟩ := mem_filter.mp hz1;obtain ⟨hz2S, hz2C⟩ := mem_filter.mp hz2;have hz1N := (mem_Icc.mp (hSsub hz1S)).2;have hz2N := (mem_Icc.mp (hSsub hz2S)).2
       have hnotX : ({z1, z2} : Finset ℕ) ∉ X0 := hnot_in_X0 z1 z2 (by
         have h1 : 39 * N <= 40 * z1 := (hClo_spec z1).mp hz1C;have h2 : 39 * N <= 40 * z2 := (hClo_spec z2).mp hz2C
         omega)
       have hfill := hno z1 hz1S z2 hz2S (by have := (hClo_spec z1).mp hz1C; omega) (by have := (hClo_spec z2).mp hz2C; omega) hne hnotX
       set g := Nat.gcd (distNat c z1) (distNat c z2)
       have hg1 : 1 <= g := Nat.gcd_pos_of_pos_left _ (distNat_pos_of_ne (by have := (hClo_spec z1).mp hz1C; omega))
       have hgdvd : g ∣ distNat z1 z2 := by
         have h1 : g ∣ z1 - c := by
           rw [<- distNat_eq_sub (by have := (hClo_spec z1).mp hz1C; omega)];exact Nat.gcd_dvd_left _ _
         have h2 : g ∣ z2 - c := by
           rw [<- distNat_eq_sub (by have := (hClo_spec z2).mp hz2C; omega)];exact Nat.gcd_dvd_right _ _
         rcases le_total z1 z2 with hle | hle
         . rw [distNat_eq_sub hle]
           have : z2 - z1 = (z2 - c) - (z1 - c) := by have := (hClo_spec z1).mp hz1C; omega
           rw [this]; exact Nat.dvd_sub h2 h1
         . rw [distNat_eq_sub' hle]
           have : z1 - z2 = (z1 - c) - (z2 - c) := by have := (hClo_spec z2).mp hz2C; omega
           rw [this]; exact Nat.dvd_sub h1 h2
       have hg40 : 40 * g <= N := by
         have hle := Nat.le_of_dvd (distNat_pos_of_ne hne) hgdvd;have h1 := (hClo_spec z1).mp hz1C; have h2 := (hClo_spec z2).mp hz2C;unfold distNat at hle; omega
       have hne_SM := hmid_hit g hg1 hg40 (max z1 z2) (le_trans hz1C (le_max_left _ _)) (fun w hw1 hw2 hwm =>
         hfill w (by have := (hClo_spec z1).mp hz1C; have := (hClo_spec z2).mp hz2C; omega) (by omega) hwm)
       rw [hSM_empty] at hne_SM; exact Finset.not_nonempty_empty hne_SM
     rcases SR.eq_empty_or_nonempty with hSR_empty | hSR_ne
     ·
       apply hnotAP
       refine (apSet_of_all_fill hcS (fun x hx y hy hxc hyc hxy => ?_)).1
       have hnotX : ({x, y} : Finset ℕ) ∉ X0 := hnot_in_X0 x y (by
         have hxlt : x < Clo := by
           by_contra hge; push Not at hge;have : x ∈ SR := mem_filter.mpr ⟨hx, hge⟩;rw [hSR_empty] at this; exact notMem_empty _ this
         have hylt : y < Clo := by
           by_contra hge; push Not at hge;have : y ∈ SR := mem_filter.mpr ⟨hy, hge⟩;rw [hSR_empty] at this; exact notMem_empty _ this
         have h1 : ¬ 39 * N <= 40 * x := by rw [<- hClo_spec]; omega
         have h2 : ¬ 39 * N <= 40 * y := by rw [<- hClo_spec]; omega
         omega)
       exact hno x hx y hy hxc hyc hxy hnotX
     . obtain ⟨z, hz_eq⟩ := card_eq_one.mp (le_antisymm hSR_card (card_pos.mpr hSR_ne))
       have hzR : z ∈ SR := by rw [hz_eq]; simp
       obtain ⟨hzS, hzC⟩ := mem_filter.mp hzR
       rcases SL.eq_empty_or_nonempty with hSL_empty | hSL_ne
       . apply hnotAP
         have hS2 : S.card <= 2 := by
           have hsub : S ⊆ {c, z} := by
             intro w hw
             by_cases hwc : w = c
             . simp [hwc]
             by_cases hwA : w <= Ahi
             . exfalso; have : w ∈ SL := mem_filter.mpr ⟨hw, hwc, hwA⟩
               rw [hSL_empty] at this; exact notMem_empty _ this
             by_cases hwC : Clo <= w
             . have : w ∈ SR := mem_filter.mpr ⟨hw, hwC⟩
               rw [hz_eq, mem_singleton] at this; simp [this]
             . exfalso; have : w ∈ SM := mem_filter.mpr ⟨hw, by omega, by omega⟩
               rw [hSM_empty] at this; exact notMem_empty _ this
           exact le_trans (card_le_card hsub) (card_le_two)
         exact apSet_of_small S ⟨c,hcS⟩ hS2
       . set x := SL.max' hSL_ne
         have hxL : x ∈ SL := max'_mem SL hSL_ne;obtain ⟨hxS, hxc, hxA⟩ := mem_filter.mp hxL;have hcz : c < z := by have := (hClo_spec z).mp hzC; omega
         have hxz : x ≠ z := by have := (hAhi_spec x).mp hxA; have := (hClo_spec z).mp hzC; omega
         by_cases hcx : c < x
         ·
           by_cases hxzX : ({x, z} : Finset ℕ) ∈ X0
           . obtain ⟨a, b, heq, hca, ha40, hb39, -, ⟨w, hw⟩⟩ := hX0 _ hxzX
             have hab : a < b := by omega
             have h1 : a ∈ ({x, z} : Finset ℕ) := by rw [heq]; simp
             have h2 : b ∈ ({x, z} : Finset ℕ) := by rw [heq]; simp
             have h3 : x ∈ ({a, b} : Finset ℕ) := by rw [<- heq]; simp
             simp only [mem_insert, mem_singleton] at h1 h2 h3;have hax : a = x := by omega
             have hbz : b = z := by omega
             rw [hax, hbz] at hw;obtain ⟨hwS, hwI⟩ := mem_inter.mp hw;obtain ⟨hw1, hw2⟩ := mem_Icc.mp hwI
             have hwSM : w ∈ SM := by
               refine mem_filter.mpr ⟨hwS, ?_, ?_⟩
               . by_contra hle; push Not at hle
                 have hwL : w ∈ SL := mem_filter.mpr ⟨hwS, by omega, hle⟩;have := le_max' SL w hwL; omega
               . by_contra hge; push Not at hge
                 have hwR : w ∈ SR := mem_filter.mpr ⟨hwS, hge⟩;rw [hz_eq, mem_singleton] at hwR; omega
             rw [hSM_empty] at hwSM; exact notMem_empty _ hwSM
           . have hfill := hno x hxS z hzS hxc (by omega) hxz hxzX
             set g := Nat.gcd (distNat c x) (distNat c z)
             have hg1 : 1 <= g := Nat.gcd_pos_of_pos_left _ (distNat_pos_of_ne hxc.symm)
             have hg40 : 40 * g <= N := by
               have hle : g <= distNat c x := Nat.le_of_dvd (distNat_pos_of_ne hxc.symm) (Nat.gcd_dvd_left _ _);have := (hAhi_spec x).mp hxA; unfold distNat at hle; omega
             have hne_SM := hmid_hit g hg1 hg40 z hzC (fun w hw1 hw2 hwm =>
               hfill w (by omega) (by omega) hwm)
             rw [hSM_empty] at hne_SM; exact Finset.not_nonempty_empty hne_SM
         ·
           have hnotX : ({x, z} : Finset ℕ) ∉ X0 := hnot_in_X0 x z (by omega);have hfill := hno x hxS z hzS hxc (by omega) hxz hnotX
           set g := Nat.gcd (distNat c x) (distNat c z)
           have hg1 : 1 <= g := Nat.gcd_pos_of_pos_left _ (distNat_pos_of_ne hxc.symm)
           have hg40 : 40 * g <= N := by
             have hle : g <= distNat c x := Nat.le_of_dvd (distNat_pos_of_ne hxc.symm) (Nat.gcd_dvd_left _ _);unfold distNat at hle; omega
           have hne_SM := hmid_hit g hg1 hg40 z hzC (fun w hw1 hw2 hwm =>
             hfill w (by omega) (by omega) hwm)
           rw [hSM_empty] at hne_SM; exact Finset.not_nonempty_empty hne_SM
   ·
     let W := S.filter (fun w => w < Clo)
     have hcW : c ∈ W := mem_filter.mpr ⟨hcS, by
       by_contra hge; push Not at hge; have := (hClo_spec c).mp hge; omega⟩
     have hW_fill : ∀ x ∈ W, ∀ y ∈ W, x ≠ c -> y ≠ c -> x ≠ y -> ∀ w, min c (min x y) <= w -> w <= max c (max x y) -> w % Nat.gcd (distNat c x) (distNat c y) = c % Nat.gcd (distNat c x) (distNat c y) -> w ∈ W := by
       intro x hx y hy hxc hyc hxy w hw1 hw2 hwm;obtain ⟨hxS, hxC⟩ := mem_filter.mp hx;obtain ⟨hyS, hyC⟩ := mem_filter.mp hy
       have hnotX : ({x, y} : Finset ℕ) ∉ X0 := hnot_in_X0 x y (by
         have h1 : ¬ 39 * N <= 40 * x := by rw [<- hClo_spec]; omega
         have h2 : ¬ 39 * N <= 40 * y := by rw [<- hClo_spec]; omega
         omega)
       have hwS := hno x hxS y hyS hxc hyc hxy hnotX w hw1 hw2 hwm;have hcC : c < Clo := (mem_filter.mp hcW).2;exact mem_filter.mpr ⟨hwS, by omega⟩
     obtain ⟨m0, hm0⟩ := hSM_ne;have hm0W : m0 ∈ W := mem_filter.mpr ⟨(mem_filter.mp hm0).1, (mem_filter.mp hm0).2.2⟩;have hm0c : m0 ≠ c := by have := (mem_filter.mp hm0).2.1; have := (hAhi_spec c).mpr hc40; omega
     have hW2 : 2 <= W.card := one_lt_card.mpr ⟨c, hcW, m0, hm0W, hm0c.symm⟩;obtain ⟨-, hW_ap⟩ := apSet_of_all_fill hcW hW_fill;obtain ⟨d, hd1, hW_eq, hd_dvdW⟩ := hW_ap hW2
     set wmax := W.max' ⟨c, hcW⟩
     have hwmaxW : wmax ∈ W := max'_mem W ⟨c, hcW⟩;obtain ⟨hwmaxS, hwmaxC⟩ := mem_filter.mp hwmaxW;have hwmax_gtA : Ahi < wmax := lt_of_lt_of_le (mem_filter.mp hm0).2.1 (le_max' W m0 hm0W);have hc_lt_wmax : c < wmax := by have := (hAhi_spec c).mpr hc40; omega
     have hd_wmax : d ∣ wmax - c := by have := hd_dvdW wmax hwmaxW; rwa [distNat_eq_sub (le_of_lt hc_lt_wmax)] at this
     set M := (wmax - c) / d
     have hMd : M * d = wmax - c := Nat.div_mul_cancel hd_wmax;have hM1 : 1 <= M := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hMd; omega)
     have hrunW : ∀ k ≤ M, c + k * d ∈ W := by
       intro k hk;have hrp := (mem_runPart W c d wmax).mp (hW_eq ▸ hwmaxW);have hkd : k * d <= M * d := Nat.mul_le_mul_right d hk;exact hrp.2.2 (c + k * d) (by omega) (by omega) (by rw [Nat.add_mul_mod_self_right])
     have hSR_props : ∀ z ∈ SR, d ∣ z - c /\ 19 * N <= 40 * (M * d) := by
       intro z hz;obtain ⟨hzS, hzC⟩ := mem_filter.mp hz;have hwmax_lt_z : wmax < z := by omega
       have hnotX : ({wmax, z} : Finset ℕ) ∉ X0 := hnot_in_X0 wmax z (by
         have h1 : ¬ 40 * wmax <= N := by rw [<- hAhi_spec]; omega
         omega)
       have hfill := hno wmax hwmaxS z hzS (by omega) (by omega) (by omega) hnotX
       set g := Nat.gcd (wmax - c) (z - c)
       have hg_eq : Nat.gcd (distNat c wmax) (distNat c z) = g := by rw [distNat_eq_sub (by omega), distNat_eq_sub (by omega)]
       have hg1 : 1 <= g := Nat.gcd_pos_of_pos_left _ (by omega)
       have hgd : d ∣ g := by
         by_contra hndvd;have hg_lt : g < wmax - c := lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) (fun h => hndvd (h ▸ hd_wmax));have hcgS : c + g ∈ S := hfill (c + g) (by omega) (by omega) (by rw [hg_eq, Nat.add_mod_right]);have hcgW : c + g ∈ W := mem_filter.mpr ⟨hcgS, by omega⟩;have hdg' := hd_dvdW (c + g) hcgW;rw [distNat_eq_sub (by omega), Nat.add_sub_cancel_left] at hdg';exact hndvd hdg'
       have hdz : d ∣ z - c := dvd_trans hgd (Nat.gcd_dvd_right _ _)
       have hwg_ge : Clo <= wmax + g := by
         by_contra hlt; push Not at hlt
         have hg_dvd_diff : g ∣ z - wmax := by
           have : z - wmax = (z - c) - (wmax - c) := by omega
           rw [this]; exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
         have hwg_le_z : wmax + g <= z := by have := Nat.le_of_dvd (by omega) hg_dvd_diff; omega
         have hwg_mod : (wmax + g) % g = c % g := by
           have h1 : wmax + g = c + ((wmax - c) + g) := by omega
           have h2 : g ∣ (wmax - c) + g := dvd_add (Nat.gcd_dvd_left _ _) (dvd_refl g);obtain ⟨t, ht⟩ := h2;rw [h1, ht, Nat.add_mul_mod_self_left]
         have hwgS : wmax + g ∈ S := hfill (wmax + g) (by omega) (by omega) (by rw [hg_eq]; exact hwg_mod);have hwgW : wmax + g ∈ W := mem_filter.mpr ⟨hwgS, hlt⟩;have := le_max' W (wmax + g) hwgW; omega
       have hg_le : g <= M * d := hMd ▸ Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _);have hClo39 := (hClo_spec Clo).mp le_rfl;exact ⟨hdz, by omega⟩
     have hex_z : ∃ z ∈ SR, z ∉ runPart S c d := by
       by_contra hall; push Not at hall;apply hnotAP
       have hS_eq : S = runPart S c d := by
         refine Finset.Subset.antisymm (fun w hw => ?_) (runPart_subset S c d)
         by_cases hwC : w < Clo
         . have hwW : w ∈ W := mem_filter.mpr ⟨hw, hwC⟩
           have hrp := (mem_runPart W c d w).mp (hW_eq ▸ hwW)
           exact (mem_runPart S c d w).mpr ⟨hw, hrp.2.1, fun y hy1 hy2 hym =>
             (mem_filter.mp (hrp.2.2 y hy1 hy2 hym)).1⟩
         . exact hall w (mem_filter.mpr ⟨hw, by omega⟩)
       exact hS_eq ▸ runPart_isAP hcS hd1
     obtain ⟨z, hzR, hz_notR⟩ := hex_z;obtain ⟨hzS, hzC⟩ := mem_filter.mp hzR;obtain ⟨hdz, hMd19⟩ := hSR_props z hzR
     set K := (z - c) / d
     have hKd : K * d = z - c := Nat.div_mul_cancel hdz;have hzN : z <= N := (mem_Icc.mp (hSsub hzS)).2;have hK_pos : 1 <= K := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hKd; omega)
     have hK_ub : 19 * K <= 40 * M := by
       have h1 : 19 * (K * d) <= 40 * (M * d) := by omega
       have h2 : (19 * K) * d <= (40 * M) * d := by nlinarith
       exact Nat.le_of_mul_le_mul_right h2 (by omega)
     set K0 := (Ahi - c) / d
     have hK0_le : 19 * K0 <= M := by
       have h1 : K0 * d <= Ahi := le_trans (Nat.div_mul_le_self (Ahi - c) d) (Nat.sub_le _ _);have hAhi40 := (hAhi_spec Ahi).mp le_rfl
       have h2 : (19 * K0) * d <= M * d := by
         have h3 : 40 * ((19 * K0) * d) = 19 * (40 * (K0 * d)) := by ring
         have h4 : 40 * (K0 * d) <= N := by omega
         have h5 : 19 * (40 * (K0 * d)) <= 19 * N := Nat.mul_le_mul_left 19 h4;omega
       exact Nat.le_of_mul_le_mul_right h2 (by omega)
     have hno_cop : ∀ k, K0 < k -> k <= M -> ¬ Nat.Coprime k K := by
       intro k hk1 hk2 hcop;have hckW : c + k * d ∈ W := hrunW k hk2;have hckS : c + k * d ∈ S := (mem_filter.mp hckW).1
       have hck_gtA : Ahi < c + k * d := by
         have h1 : Ahi - c < K0 * d + d := Nat.lt_div_mul_add (a := Ahi - c) (b := d) (by omega);have h2 : (K0 + 1) * d <= k * d := Nat.mul_le_mul_right d hk1;have h3 : (K0 + 1) * d = K0 * d + d := by ring
         have hcA : c <= Ahi := (hAhi_spec c).mpr hc40;omega
       have hck_ltC : c + k * d < Clo := (mem_filter.mp hckW).2
       have hnotX : ({c + k * d, z} : Finset ℕ) ∉ X0 := hnot_in_X0 (c + k * d) z (by
         have h1 : ¬ 40 * (c + k * d) <= N := by rw [<- hAhi_spec]; omega
         omega)
       have hfill := hno (c + k * d) hckS z hzS (by nlinarith) (by omega) (by omega) hnotX;have hgcd_d : Nat.gcd (distNat c (c + k * d)) (distNat c z) = d := by rw [distNat_eq_sub (by omega), distNat_eq_sub (by omega), Nat.add_sub_cancel_left, <- hKd, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
       apply hz_notR;rw [mem_runPart]
       refine ⟨hzS, ?_, fun w hw1 hw2 hwm => hfill w (by omega) (by omega) (by rwa [hgcd_d])⟩
       have : z = c + K * d := by omega
       rw [this, Nat.add_mul_mod_self_right]
     rcases Nat.eq_zero_or_pos K0 with hK0_0 | hK0_pos
     . exact hno_cop 1 (by omega) hM1 (Nat.coprime_one_left K)
     . have hM19 : 19 <= M := by omega
       by_cases hM24 : M < 24
       . have hK0_1 : K0 = 1 := by omega
         have h11 : 11 ∣ K := by
           have hnc := hno_cop 11 (by omega) (by omega);exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).not_left.mp hnc
         have h13 : 13 ∣ K := by
           have hnc := hno_cop 13 (by omega) (by omega);exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).not_left.mp hnc
         have h143 : 11 * 13 ∣ K := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h11 h13;have := Nat.le_of_dvd hK_pos h143;omega
       . push Not at hM24
         obtain ⟨p1, hp1_pr, hp1_lo, hp1_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (M / 2) (by omega);obtain ⟨p2, hp2_pr, hp2_lo, hp2_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (M / 4) (by omega);have hp1_leM : p1 <= M := by omega
         have hp2_lt_p1 : p2 < p1 := by omega
         have hK0_lt_p2 : K0 < p2 := by omega
         have hp1_dvd : p1 ∣ K := (hp1_pr.coprime_iff_not_dvd).not_left.mp (hno_cop p1 (by omega) hp1_leM);have hp2_dvd : p2 ∣ K := (hp2_pr.coprime_iff_not_dvd).not_left.mp (hno_cop p2 hK0_lt_p2 (by omega));have hcop_p : Nat.Coprime p1 p2 := (Nat.coprime_primes hp1_pr hp2_pr).mpr (ne_of_gt hp2_lt_p1);have hmul_dvd : p1 * p2 ∣ K := hcop_p.mul_dvd_of_dvd_of_dvd hp1_dvd hp2_dvd;have hmul_le : p1 * p2 <= K := Nat.le_of_dvd hK_pos hmul_dvd;have h2p1 : M + 1 <= 2 * p1 := by omega
         have h4p2 : M + 1 <= 4 * p2 := by omega
         nlinarith

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos272.erdos_272.variants.szabo_strong.lean#L3785-L4026 (via LTS Wiki)
  have near_sharp_left {N c : ℕ} (hN : 1 <= N) (hc : c ∈ Icc 1 N) {F : Finset (Finset ℕ)} (hF : IsWellInter N F) (hnear : ∀ B ∈ F, c ∉ B -> 39 * N <= 40 * B.card) (hc40 : (∃ B ∈ F, c ∉ B /\ ∃ l r, B = Icc l r) -> 40 * c <= N) : F.card ≤ N.choose 2 + 1 + (N-1)/4 ∧
      (F.card = N.choose 2 + 1 + (N-1)/4 → ∀ S ∈ F, c ∈ S) := by
   classical
   have h40 : ∀ B ∈ F, c ∉ B → 40 ≤ N := by
     intro B hB hmiss
     have hsub : B ⊆ (Icc 1 N).erase c := fun x hx =>
       mem_erase.mpr ⟨fun h => hmiss (h ▸ hx),hF.1 B hB hx⟩
     have hcard := card_le_card hsub
     rw [card_erase_of_mem hc,Nat.card_Icc,Nat.add_sub_cancel] at hcard
     have := hnear B hB hmiss
     omega
   let F0 := F.filter (fun S => S.card <= 2)
   let Fcbar := F.filter (fun S => 3 <= S.card /\ c ∉ S)
   let E := F.filter (fun S => 3 <= S.card /\ c ∈ S /\ APSet S)
   let H := F.filter (fun S => 3 <= S.card /\ c ∈ S /\ ¬ APSet S)
   have hF_cov : F ⊆ F0 ∪ (Fcbar ∪ (E ∪ H)) := by
     intro S hS
     by_cases h2 : S.card <= 2
     . exact mem_union_left _ (mem_filter.mpr ⟨hS, h2⟩)
     by_cases hcS : c ∈ S
     . by_cases hap : APSet S
       . exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, by omega, hcS, hap⟩)))
       . exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hS, by omega, hcS, hap⟩)))
     . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, by omega, hcS⟩))
   have hF_card : F.card <= F0.card + Fcbar.card + E.card + H.card := by
     have h1 := le_trans (card_le_card hF_cov) (card_union_le _ _);have h2 := card_union_le Fcbar (E ∪ H);have h3 := card_union_le E H;omega
   have hsmall : ∀ S ∈ F0, S ∈ F ∧ c ∈ S ∧ S.card ≤ 2 := by
     intro S hS
     obtain ⟨hs,hsize⟩ := mem_filter.mp hS
     refine ⟨hs,?_,hsize⟩
     by_contra h
     have := hnear S hs h
     have := h40 S hs h
     omega
   let Ifam := Fcbar.filter (fun B => ∃ l r, B = Icc l r)
   let Fcbar_nonI := Fcbar.filter (fun B => ¬ ∃ l r, B = Icc l r)
   have hFcbar_split : Fcbar.card <= Ifam.card + Fcbar_nonI.card := by
     refine le_trans (card_le_card ?_) (card_union_le _ _)
     intro B hB
     by_cases hI : ∃ l r, B = Icc l r
     . exact mem_union_left _ (mem_filter.mpr ⟨hB, hI⟩)
     . exact mem_union_right _ (mem_filter.mpr ⟨hB, hI⟩)
   have hpay : F0.card + Fcbar_nonI.card ≤ N ∧
       (F0.card + Fcbar_nonI.card = N → ∀ B ∈ Fcbar_nonI, B = (Icc 1 N).erase c) := by
     rcases Fcbar_nonI.eq_empty_or_nonempty with he | ⟨B,hB⟩
     · have h := star_small hc (F0 := F0) (fun S hS => by
         obtain ⟨hS',hSc,hcard⟩ := hsmall S hS
         exact ⟨hF.1 S hS',hSc,hcard⟩)
       simp [he,h]
     · obtain ⟨hb,_,hmiss⟩ := mem_filter.mp (mem_filter.mp hB).1
       exact outlier_account (h40 B hb hmiss) hc hF hsmall
         (B := Fcbar_nonI) (fun S hS => by
           obtain ⟨hs,_,hn⟩ := mem_filter.mp (mem_filter.mp hS).1
           exact ⟨hs,hn⟩)
         hnear (fun Z hZ => (mem_filter.mp hZ).2)
   obtain ⟨hbudget,hsat⟩ := hpay
   let U := ((Icc 1 N).erase c).powersetCard 2
   have hU_card : U.card + N = N.choose 2 + 1 := by
     dsimp only [U]
     rw [card_powersetCard, card_erase_of_mem hc, Nat.card_Icc, Nat.add_sub_cancel]
     have h := Nat.choose_succ_succ' (N-1) 1
     rw [Nat.choose_one_right, Nat.sub_add_cancel (by omega : 1 ≤ N), show (1:ℕ)+1=2 by rfl] at h
     omega
   obtain ⟨Forb, hForb_sub, hForb_inE, hE_forb⟩ := exact_forb_surplus (by omega) hc hF (fun S hS => (mem_filter.mp hS).1) (fun S hS => (mem_filter.mp hS).2)
   have hpair_to_U : ∀ S ∈ H, ∀ x y, x ∈ S -> y ∈ S -> x ≠ c -> y ≠ c -> x ≠ y -> ¬ (∀ w, min c (min x y) <= w -> w <= max c (max x y) -> w % Nat.gcd (distNat c x) (distNat c y) = c % Nat.gcd (distNat c x) (distNat c y) -> w ∈ S) -> ({x, y} : Finset ℕ) ∈ U \ Forb /\ IsDeltaTriplet F S c x y := by
     intro S hS x y hxS hyS hxc hyc hxy hnofill;have hSF := (mem_filter.mp hS).1;have hcS := (mem_filter.mp hS).2.2.1;have hnotAP := (mem_filter.mp hS).2.2.2
     have hdt : IsDeltaTriplet F S c x y := by
       by_contra hnot;have hnu := nu_triplet_fill hF hSF hcS hxS hyS hxc.symm hyc.symm hxy hnot;exact hnofill hnu.2.2.2
     have hmemU : ({x, y} : Finset ℕ) ∈ U := mem_powersetCard.mpr ⟨fun z hz => by
       simp only [mem_insert, mem_singleton] at hz
       rcases hz with rfl | rfl
       . exact Finset.mem_erase.mpr ⟨hxc, hF.1 S hSF hxS⟩
       . exact Finset.mem_erase.mpr ⟨hyc, hF.1 S hSF hyS⟩, card_pair hxy⟩
     have hnotForb : ({x, y} : Finset ℕ) ∉ Forb := by
       intro hmemF;obtain ⟨E0, hE0, heE0⟩ := hForb_inE _ hmemF;have hE0F := (mem_filter.mp hE0).1;have hE0AP := (mem_filter.mp hE0).2.2.2;have hE0c := (mem_filter.mp hE0).2.2.1;have hSE0 : E0 ≠ S := fun h => hnotAP (h ▸ hE0AP)
       exact hdt.2.2.2.2.2.2 E0 hE0F hSE0 ⟨hE0c, heE0 (by simp), heE0 (by simp)⟩
     exact ⟨Finset.mem_sdiff.mpr ⟨hmemU, hnotForb⟩, hdt⟩
   rcases Ifam.eq_empty_or_nonempty with hIfam_empty | hIfam_ne
   ·
     have hH_pair : ∀ S : {S // S ∈ H}, ∃ e : Finset ℕ, e ∈ U \ Forb /\ ∃ x y, e = {x, y} /\ IsDeltaTriplet F S.1 c x y := by
       rintro ⟨S, hS⟩;have hcS := (mem_filter.mp hS).2.2.1;have hnotAP := (mem_filter.mp hS).2.2.2
       have hex : ∃ x ∈ S, ∃ y ∈ S, x ≠ c /\ y ≠ c /\ x ≠ y /\ ¬ (∀ w, min c (min x y) <= w -> w <= max c (max x y) -> w % Nat.gcd (distNat c x) (distNat c y) = c % Nat.gcd (distNat c x) (distNat c y) -> w ∈ S) := by
         by_contra hall; push Not at hall;exact hnotAP (apSet_of_all_fill hcS hall).1
       obtain ⟨x, hxS, y, hyS, hxc, hyc, hxy, hnofill⟩ := hex;obtain ⟨he, hdt⟩ := hpair_to_U S hS x y hxS hyS hxc hyc hxy hnofill;exact ⟨{x, y}, he, x, y, rfl, hdt⟩
     choose eH heH using hH_pair
     have hH_le : H.card <= (U \ Forb).card := by
       rw [<- card_attach]
       refine card_le_card_of_injOn eH (fun S _ => mem_coe.mpr (heH S).1) ?_
       intro S _ T _ heq;by_contra hne;have hST : S.1 ≠ T.1 := fun h => hne (Subtype.ext h)
       obtain ⟨x, y, hSe, hdtS⟩ := (heH S).2;obtain ⟨a, b, hTe, hdtT⟩ := (heH T).2
       have hxy_sub : ({x, y} : Finset ℕ) ⊆ T.1 := by
         rw [<- hSe, heq, hTe];intro z hz; simp only [mem_insert, mem_singleton] at hz
         rcases hz with rfl | rfl; exact hdtT.2.1; exact hdtT.2.2.1
       exact hdtS.2.2.2.2.2.2 T.1 (mem_filter.mp T.2).1 hST.symm ⟨hdtT.1, hxy_sub (by simp), hxy_sub (by simp)⟩
     have hUF : (U \ Forb).card + Forb.card = U.card := card_sdiff_add_card_eq_card hForb_sub
     rw [hIfam_empty,card_empty] at hFcbar_split
     have he : E.card ≤ Forb.card + (N-1)/4 := by
       simpa using hE_forb ((N-1)/4) (fun d _ hd _ => by omega) ∅ (by simp)
     refine ⟨by omega,?_⟩
     intro heq Z hZ
     by_contra hcZ
     have hsize := hnear Z hZ hcZ
     have hN40 := h40 Z hZ hcZ
     have hzbar : Z ∈ Fcbar := mem_filter.mpr ⟨hZ,by omega,hcZ⟩
     have hzni : Z ∈ Fcbar_nonI := by
       refine mem_filter.mpr ⟨hzbar,?_⟩
       intro hint
       have : Z ∈ Ifam := mem_filter.mpr ⟨hzbar,hint⟩
       rw [hIfam_empty] at this
       exact notMem_empty _ this
     have hcomp := hsat (by omega) Z hzni
     have hb : (Icc 1 N).erase c ∈ F := hcomp ▸ hZ
     have hzero : E.card ≤ Forb.card := by
       have hz := hE_forb 0 (fun d hd _ hS => by
         obtain ⟨S,hSE,hx,hy,hz⟩ := hS
         obtain ⟨hSF,_,hcS,_⟩ := mem_filter.mp hSE
         exact complement_blocks_cross hF hb hd hSF hcS hx hy hz) ∅ (by simp)
       simpa using hz
     omega
   ·
     have hc40_val : 40 * c <= N := by
       obtain ⟨B0, hB0⟩ := hIfam_ne;obtain ⟨hB0c, l, r, hB0eq⟩ := mem_filter.mp hB0;exact hc40 ⟨B0, (mem_filter.mp hB0c).1, (mem_filter.mp hB0c).2.2, l, r, hB0eq⟩
     have hN40 : 40 ≤ N := by have := (mem_Icc.mp hc).1; omega
     have hIfam_lr : ∀ B ∈ Ifam, ∃ l r, B = Icc l r /\ c < l /\ l <= r /\ r <= N /\ 40 * (l - 1) <= N /\ 39 * N <= 40 * r := by
       intro B hB;obtain ⟨hBc, l, r, hBeq⟩ := mem_filter.mp hB;have hBF := (mem_filter.mp hBc).1;have hcnotB := (mem_filter.mp hBc).2.2;have hBsz := hnear B hBF hcnotB;have hBne : B.Nonempty := card_pos.mp (by omega)
       have hlr : l <= r := by
         rw [hBeq] at hBne; obtain ⟨w, hw⟩ := hBne;have := mem_Icc.mp hw; omega
       have hl1 : 1 <= l := (mem_Icc.mp (hF.1 B hBF (hBeq.symm ▸ mem_Icc.mpr ⟨le_rfl, hlr⟩))).1;have hrN : r <= N := (mem_Icc.mp (hF.1 B hBF (hBeq.symm ▸ mem_Icc.mpr ⟨hlr, le_rfl⟩))).2;have hBcard : B.card = r + 1 - l := by rw [hBeq, Nat.card_Icc]
       have hcl : c < l := by
         by_contra hle; push Not at hle
         have hrc : r < c := by
           by_contra hge; push Not at hge;exact hcnotB (hBeq.symm ▸ mem_Icc.mpr ⟨hle, hge⟩)
         omega
       exact ⟨l, r, hBeq, hcl, hlr, hrN, by omega, by omega⟩
     let Ifam_l := Ifam.filter (fun B => c + 1 ∈ B)
     let Ifam_r := Ifam.filter (fun B => N ∈ B)
     let Ifam_int := Ifam.filter (fun B => c + 1 ∉ B /\ N ∉ B)
     have hIfam_cov : Ifam ⊆ Ifam_l ∪ (Ifam_r ∪ Ifam_int) := by
       intro B hB
       by_cases h1 : c + 1 ∈ B
       . exact mem_union_left _ (mem_filter.mpr ⟨hB, h1⟩)
       by_cases h2 : N ∈ B
       . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hB, h2⟩))
       . exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hB, h1, h2⟩))
     have hIl_le : Ifam_l.card <= N/40+1 := by
       have h1 : Ifam_l.card <= (Icc (N - N/40) N).card := by
         refine card_le_card_of_injOn (fun B => B.card) ?_ ?_
         . intro B hB
           have hBF := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hB)).1).1).1;have hB3 := hnear B hBF (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hB)).1).1).2.2;have hleN := card_le_card (hF.1 B hBF); rw [Nat.card_Icc, Nat.add_sub_cancel] at hleN;exact mem_coe.mpr (mem_Icc.mpr ⟨by dsimp only; omega, hleN⟩)
         . intro B1 hB1 B2 hB2 heq
           dsimp only at heq;obtain ⟨hB1I, hc1_1⟩ := mem_filter.mp (mem_coe.mp hB1);obtain ⟨hB2I, hc1_2⟩ := mem_filter.mp (mem_coe.mp hB2);obtain ⟨l1, r1, h1eq, hcl1, hlr1, -, -, -⟩ := hIfam_lr B1 hB1I;obtain ⟨l2, r2, h2eq, hcl2, hlr2, -, -, -⟩ := hIfam_lr B2 hB2I;rw [h1eq, mem_Icc] at hc1_1;rw [h2eq, mem_Icc] at hc1_2;have hl1 : l1 = c + 1 := by omega
           have hl2 : l2 = c + 1 := by omega
           rw [h1eq, h2eq, Nat.card_Icc, Nat.card_Icc] at heq;have hr : r1 = r2 := by omega
           rw [h1eq, h2eq, hl1, hl2, hr]
       rw [Nat.card_Icc] at h1; omega
     have hIr_le : Ifam_r.card <= N/40+1 := by
       have h1 : Ifam_r.card <= (Icc (N - N/40) N).card := by
         refine card_le_card_of_injOn (fun B => B.card) ?_ ?_
         . intro B hB
           have hBF := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hB)).1).1).1;have hB3 := hnear B hBF (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hB)).1).1).2.2;have hleN := card_le_card (hF.1 B hBF); rw [Nat.card_Icc, Nat.add_sub_cancel] at hleN;exact mem_coe.mpr (mem_Icc.mpr ⟨by dsimp only; omega, hleN⟩)
         . intro B1 hB1 B2 hB2 heq
           dsimp only at heq;obtain ⟨hB1I, hN1⟩ := mem_filter.mp (mem_coe.mp hB1);obtain ⟨hB2I, hN2⟩ := mem_filter.mp (mem_coe.mp hB2);obtain ⟨l1, r1, h1eq, -, hlr1, hrN1, -, -⟩ := hIfam_lr B1 hB1I;obtain ⟨l2, r2, h2eq, -, hlr2, hrN2, -, -⟩ := hIfam_lr B2 hB2I;rw [h1eq, mem_Icc] at hN1;rw [h2eq, mem_Icc] at hN2;have hr1 : r1 = N := by omega
           have hr2 : r2 = N := by omega
           rw [h1eq, h2eq, Nat.card_Icc, Nat.card_Icc] at heq;have hl : l1 = l2 := by omega
           rw [h1eq, h2eq, hl, hr1, hr2]
       rw [Nat.card_Icc] at h1; omega
     let pairOf : Finset ℕ -> Finset ℕ := fun B =>
       if hne : B.Nonempty then ({B.min' hne - 1, B.max' hne + 1} : Finset ℕ) else ∅
     let X0 := Ifam_int.image pairOf
     have hX0_props : X0.card = Ifam_int.card /\ X0 ⊆ U /\ ∀ e ∈ X0, ∃ x y, e = {x, y} /\ c < x /\ 40 * x <= N /\ 39 * N <= 40 * y /\ y <= N /\ Icc (x + 1) (y - 1) ∈ F /\ c ∉ Icc (x + 1) (y - 1) := by
       have hpair_eq : ∀ B ∈ Ifam_int, ∃ l r, B = Icc l r /\ pairOf B = {l - 1, r + 1} /\ c < l - 1 /\ 40 * (l - 1) <= N /\ 39 * N <= 40 * (r + 1) /\ r + 1 <= N := by
         intro B hB;obtain ⟨hBI, hc1not, hNnot⟩ := mem_filter.mp hB;obtain ⟨l, r, hBeq, hcl, hlr, hrN, hl40, hr39⟩ := hIfam_lr B hBI;have hBne : B.Nonempty := ⟨l, hBeq.symm ▸ mem_Icc.mpr ⟨le_rfl, hlr⟩⟩
         have hmin_eq : B.min' hBne = l := by
           apply le_antisymm
           . exact min'_le B l (hBeq.symm ▸ mem_Icc.mpr ⟨le_rfl, hlr⟩)
           . have hm : B.min' hBne ∈ Icc l r := hBeq ▸ min'_mem B hBne
             exact (mem_Icc.mp hm).1
         have hmax_eq : B.max' hBne = r := by
           apply le_antisymm
           . have hm : B.max' hBne ∈ Icc l r := hBeq ▸ max'_mem B hBne
             exact (mem_Icc.mp hm).2
           . exact le_max' B r (hBeq.symm ▸ mem_Icc.mpr ⟨hlr, le_rfl⟩)
         have hpeq : pairOf B = {l - 1, r + 1} := by dsimp only [pairOf]; rw [dif_pos hBne, hmin_eq, hmax_eq]
         have hl_gt : c + 1 < l := by
           by_contra hle; push Not at hle;exact hc1not (hBeq.symm ▸ mem_Icc.mpr ⟨by omega, by omega⟩)
         have hr_lt : r < N := by
           by_contra hge; push Not at hge;exact hNnot (hBeq.symm ▸ mem_Icc.mpr ⟨by omega, by omega⟩)
         exact ⟨l, r, hBeq, hpeq, by omega, hl40, by omega, by omega⟩
       have hinj : Set.InjOn pairOf (Ifam_int : Set (Finset ℕ)) := by
         intro B1 hB1 B2 hB2 heq;obtain ⟨l1, r1, h1eq, hp1, hc1, hl1, hr1, hrN1⟩ := hpair_eq B1 (mem_coe.mp hB1);obtain ⟨l2, r2, h2eq, hp2, hc2, hl2, hr2, hrN2⟩ := hpair_eq B2 (mem_coe.mp hB2);rw [hp1, hp2] at heq;have h1m : l1 - 1 ∈ ({l2 - 1, r2 + 1} : Finset ℕ) := by rw [<- heq]; simp
         have h2m : r1 + 1 ∈ ({l2 - 1, r2 + 1} : Finset ℕ) := by rw [<- heq]; simp
         simp only [mem_insert, mem_singleton] at h1m h2m;have hl_eq : l1 = l2 := by omega
         have hr_eq : r1 = r2 := by omega
         rw [h1eq, h2eq, hl_eq, hr_eq]
       refine ⟨card_image_of_injOn hinj, ?_, ?_⟩
       . intro e he
         obtain ⟨B, hB, rfl⟩ := mem_image.mp he;obtain ⟨l, r, -, hpeq, hcl, hl40, hr39, hrN⟩ := hpair_eq B hB;rw [hpeq]
         refine mem_powersetCard.mpr ⟨fun z hz => ?_, card_pair (by omega)⟩
         simp only [mem_insert, mem_singleton] at hz;have hcI := mem_Icc.mp hc
         rcases hz with rfl | rfl
         . exact Finset.mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩
         . exact Finset.mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩
       . intro e he
         obtain ⟨B, hB, rfl⟩ := mem_image.mp he;obtain ⟨l, r, hBeq, hpeq, hcl, hl40, hr39, hrN⟩ := hpair_eq B hB;have hBF := (mem_filter.mp (mem_filter.mp (mem_filter.mp hB).1).1).1;have hcnotB := (mem_filter.mp (mem_filter.mp (mem_filter.mp hB).1).1).2.2;have hIcc_eq : Icc (l - 1 + 1) (r + 1 - 1) = B := by rw [hBeq]; congr 1; omega
         exact ⟨l - 1, r + 1, hpeq, hcl, hl40, hr39, hrN, hIcc_eq ▸ hBF, hIcc_eq ▸ hcnotB⟩
     have hH_pair : ∀ S : {S // S ∈ H}, ∃ e : Finset ℕ, e ∈ U \ (Forb ∪ X0) /\ ∃ x y, e = {x, y} /\ IsDeltaTriplet F S.1 c x y := by
       rintro ⟨S, hS⟩;have hSF := (mem_filter.mp hS).1;have hcS := (mem_filter.mp hS).2.2.1;have hnotAP := (mem_filter.mp hS).2.2.2
       obtain ⟨x, hxS, y, hyS, hxc, hyc, hxy, hnotX0, hnofill⟩ := exact_pair_avoidance hN40 (mem_Icc.mp hc).1 hc40_val (hF.1 S hSF) hcS hnotAP (fun e he => by
             obtain ⟨a, b, heq, hca, ha40, hb39, hbN, hBF, hcnotB⟩ := hX0_props.2.2 e he
             exact ⟨a, b, heq, hca, ha40, hb39, hbN, wellInter_meet hF hSF hBF (fun h => hcnotB (h ▸ hcS))⟩)
       obtain ⟨heUF, hdt⟩ := hpair_to_U S hS x y hxS hyS hxc hyc hxy hnofill;obtain ⟨heU, heNotF⟩ := Finset.mem_sdiff.mp heUF
       exact ⟨{x, y}, Finset.mem_sdiff.mpr ⟨heU, fun h => by
         rcases mem_union.mp h with h1 | h2
         . exact heNotF h1
         . exact hnotX0 h2⟩, x, y, rfl, hdt⟩
     choose eH heH using hH_pair
     have hH_le : H.card <= (U \ (Forb ∪ X0)).card := by
       rw [<- card_attach]
       refine card_le_card_of_injOn eH (fun S _ => mem_coe.mpr (heH S).1) ?_
       intro S _ T _ heq;by_contra hne;have hST : S.1 ≠ T.1 := fun h => hne (Subtype.ext h)
       obtain ⟨x, y, hSe, hdtS⟩ := (heH S).2;obtain ⟨a, b, hTe, hdtT⟩ := (heH T).2
       have hxy_sub : ({x, y} : Finset ℕ) ⊆ T.1 := by
         rw [<- hSe, heq, hTe];intro z hz; simp only [mem_insert, mem_singleton] at hz
         rcases hz with rfl | rfl; exact hdtT.2.1; exact hdtT.2.2.1
       exact hdtS.2.2.2.2.2.2 T.1 (mem_filter.mp T.2).1 hST.symm ⟨hdtT.1, hxy_sub (by simp), hxy_sub (by simp)⟩
     have hFX_sub : Forb ∪ X0 ⊆ U := Finset.union_subset hForb_sub hX0_props.2.1;have hUFX : (U \ (Forb ∪ X0)).card + (Forb ∪ X0).card = U.card := card_sdiff_add_card_eq_card hFX_sub;have hFX_eq : (Forb ∪ X0).card = (Forb \ X0).card + X0.card := by rw [<- card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
     have hE_bd : E.card ≤ (Forb \ X0).card + (c-1)/2 :=
        hE_forb ((c-1)/2) (fun d hd _ _ => by omega) X0 (fun e he => by
         obtain ⟨a, b, h1, h2, h3, h4, h5, -, -⟩ := hX0_props.2.2 e he
         exact ⟨a, b, h1, h2, h3, h4, h5⟩)
     have hIfam_le : Ifam.card <= X0.card + 2 * (N/40+1) := by
       have h1 := le_trans (card_le_card hIfam_cov) (card_union_le _ _);have h2 := card_union_le Ifam_r Ifam_int;omega
     have hstrict : F.card < N.choose 2 + 1 + (N-1)/4 := by omega
     exact ⟨hstrict.le,fun h => (hstrict.ne h).elim⟩

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos272.erdos_272.variants.szabo_strong.lean#L4027-L4047 (via LTS Wiki)
  have near_sharp {N c : ℕ} (hN : 1 <= N) (hc : c ∈ Icc 1 N) {F : Finset (Finset ℕ)} (hF : IsWellInter N F) (hnear : ∀ B ∈ F, c ∉ B -> 39 * N <= 40 * B.card) : F.card ≤ N.choose 2 + 1 + (N-1)/4 ∧
      (F.card = N.choose 2 + 1 + (N-1)/4 → ∀ S ∈ F, c ∈ S) := by
   by_cases hI : ∃ B ∈ F, c ∉ B /\ ∃ l r, B = Icc l r
   . obtain ⟨B0, hB0F, hcnotB0, l0, r0, hB0eq⟩ := hI
     have hB0sz := hnear B0 hB0F hcnotB0;have hB0ne : B0.Nonempty := card_pos.mp (by omega);have hl0r0 : l0 <= r0 := by rw [hB0eq] at hB0ne; obtain ⟨w, hw⟩ := hB0ne; exact le_trans (mem_Icc.mp hw).1 (mem_Icc.mp hw).2
     have hl0_1 : 1 <= l0 := (mem_Icc.mp (hF.1 B0 hB0F (hB0eq.symm ▸ mem_Icc.mpr ⟨le_rfl, hl0r0⟩))).1;have hr0_N : r0 <= N := (mem_Icc.mp (hF.1 B0 hB0F (hB0eq.symm ▸ mem_Icc.mpr ⟨hl0r0, le_rfl⟩))).2;have hB0card : B0.card = r0 + 1 - l0 := by rw [hB0eq, Nat.card_Icc]
     have hside : c < l0 \/ r0 < c := by
       by_contra h; push Not at h;exact hcnotB0 (hB0eq.symm ▸ mem_Icc.mpr ⟨h.1, h.2⟩)
     rcases hside with hcl | hrc
     . exact near_sharp_left hN hc hF hnear (fun _ => by omega)
     ·
       obtain ⟨hFr, hcard_eq⟩ := reflectFamily_wellInter hF
       let c' := N + 1 - c
       have hcI := mem_Icc.mp hc;have hc'I : c' ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
       have hnear' : ∀ B' ∈ F.image (reflectSet N), c' ∉ B' -> 39 * N <= 40 * B'.card := by
         intro B' hB' hc'not;obtain ⟨B, hBF, rfl⟩ := mem_image.mp hB';have hcnotB : c ∉ B := fun hcB => hc'not (mem_image.mpr ⟨c, hcB, rfl⟩)
         have hcardB : (reflectSet N B).card = B.card := card_image_of_injOn (fun x hx y hy hxy => by
             have hxI := mem_Icc.mp (hF.1 B hBF (mem_coe.mp hx));have hyI := mem_Icc.mp (hF.1 B hBF (mem_coe.mp hy))
             omega)
         rw [hcardB]; exact hnear B hBF hcnotB
       have hbd := near_sharp_left hN hc'I hFr hnear' (fun _ => by omega)
       rw [hcard_eq] at hbd
       refine ⟨hbd.1,?_⟩
       intro h S hS
       have hcs : c' ∈ reflectSet N S := hbd.2 h _ (mem_image.mpr ⟨S,hS,rfl⟩)
       obtain ⟨x,hx,hxe⟩ := mem_image.mp hcs
       have hxI := mem_Icc.mp (hF.1 S hS hx)
       dsimp [c'] at hxe
       rwa [show c=x by omega]
   . exact near_sharp_left hN hc hF hnear (fun h => absurd h hI)

  have hfamily : IsWellInter n A := by
    refine ⟨fun S hS => mem_powerset.mp (hA.1 hS),?_⟩
    intro S hS T hT h
    obtain ⟨a,d,k,hk,_,he⟩ := hA.2 S hS T hT h
    refine ⟨a,d,(· < k),fun i m hi hm => lt_of_le_of_lt hm hi,hk,?_⟩
    intro y
    rw [he]
    simp [eq_comm]
  exact near_sharp hn hx hfamily hker

/-- When all short nonprogressions have a common point c, the difficult
case has a short progression that avoids c. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 10^800 →
    ∀ F : Finset (Finset ℕ), IsArithInterFamily n F →
      (∀ y ∈ Icc 1 n, ∃ S ∈ F, y ∉ S ∧ 40*S.card < 39*n) →
      ∀ c ∈ Icc 1 n,
        (∀ S ∈ F, 40*S.card < 39*n → ¬IsAP S → c ∈ S) →
        (∃ T ∈ F, c ∉ T ∧ 40*T.card < 39*n ∧ IsAP T) →
        F.card ≤ n.choose 2 + 1 + (n-1)/4

/-- No point belongs to every short nonprogression. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 10^800 →
    ∀ F : Finset (Finset ℕ), IsArithInterFamily n F →
      (∀ y ∈ Icc 1 n, ∃ S ∈ F, y ∉ S ∧ 40*S.card < 39*n ∧ ¬IsAP S) →
      F.card ≤ n.choose 2 + 1 + (n-1)/4

/-- A uniform, strict upper bound in the absence of a near kernel. The
cutoff is chosen so N^(1/40) is at least 10^20 and an elementary sieve
can use 2^r errors per prefix, with r the number of distinct prime factors.
The strict inequality also gives the kernel property beyond the cutoff. -/
def H3 : Prop :=
  ∀ n : ℕ, 10^800 ≤ n →
    ∀ F : Finset (Finset ℕ), IsArithInterFamily n F →
      (∀ y ∈ Icc 1 n, ∃ S ∈ F, y ∉ S ∧ 40*S.card < 39*n) →
      F.card < n.choose 2 + 1 + (n-1)/4

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2607_23004.main := by
  intro hcommon hempty hlarge n hn
  refine ⟨attainment n hn,?_⟩
  intro F hF
  by_cases short : ∀ y ∈ Icc 1 n, ∃ S ∈ F, y ∉ S ∧ 40*S.card < 39*n
  · by_cases hl : 10^800 ≤ n
    · exact (hlarge n hl F hF short).le
    by_cases shared : ∃ c ∈ Icc 1 n, ∀ S ∈ F, 40*S.card < 39*n → ¬IsAP S → c ∈ S
    · obtain ⟨c,hc,hcs⟩ := shared
      obtain ⟨T,hT,hmiss,hsize⟩ := short c hc
      refine hcommon n hn (lt_of_not_ge hl) F hF short c hc hcs ⟨T,hT,hmiss,hsize,?_⟩
      exact of_not_not (fun h => hmiss (hcs T hT hsize h))
    · refine hempty n hn (lt_of_not_ge hl) F hF ?_
      intro y hy
      by_contra! hm
      exact shared ⟨y,hy,fun S hS hs h => by
        by_contra hh
        exact h (hm S hS hh hs)⟩
  · push Not at short
    obtain ⟨x,hx,hh⟩ := short
    exact (near_kernel hn hx hF hh).1

end OMA.R_arxiv_2607_23004_R2
