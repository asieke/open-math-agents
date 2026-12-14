import OMAStatements.S_arxiv_2306_00274

open MeasureTheory Finset OMA.S_arxiv_2306_00274

namespace DyadicRefine

lemma sum_range_two_mul (g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (2 * N), g i = ∑ i ∈ range N, (g (2 * i) + g (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

lemma dcell_subset_unit {n h m : ℕ} (hh : h < 2 ^ n) (hm : m < 2 ^ n) :
    dcell n h m ⊆ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 := by
  intro q hq
  simp only [dcell, Set.mem_prod, Set.mem_Ico] at hq
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hq
  have hp : (0:ℝ) < 2 ^ n := by positivity
  have hh' : (h:ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hh
  have hm' : (m:ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hm
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact le_trans (by positivity) h1
  · exact le_trans h2.le ((div_le_one hp).mpr hh')
  · exact le_trans (by positivity) h3
  · exact le_trans h4.le ((div_le_one hp).mpr hm')

lemma dcell_nonempty (n h m : ℕ) : (dcell n h m).Nonempty := by
  refine ⟨((h:ℝ) / 2 ^ n, (m:ℝ) / 2 ^ n), ?_⟩
  simp only [dcell, Set.mem_prod, Set.mem_Ico]
  have hp : (0:ℝ) < 2 ^ n := by positivity
  refine ⟨⟨le_refl _, ?_⟩, ⟨le_refl _, ?_⟩⟩
  · exact (div_lt_div_iff_of_pos_right hp).mpr (by linarith)
  · exact (div_lt_div_iff_of_pos_right hp).mpr (by linarith)

lemma Ico_subset_half (n k : ℕ) :
    Set.Ico ((k:ℝ) / 2 ^ (n+1)) (((k:ℝ) + 1) / 2 ^ (n+1)) ⊆
      Set.Ico (((k / 2 : ℕ):ℝ) / 2 ^ n) ((((k / 2 : ℕ):ℝ) + 1) / 2 ^ n) := by
  rintro x ⟨h1, h2⟩
  have hp : (0:ℝ) < 2 ^ n := by positivity
  have hp2 : (0:ℝ) < 2 ^ n * 2 := by positivity
  have e1 : ((k/2 : ℕ):ℝ) * 2 ≤ k := by exact_mod_cast Nat.div_mul_le_self k 2
  have e2 : (k:ℝ) + 1 ≤ (((k/2 : ℕ):ℝ) + 1) * 2 := by
    have : k + 1 ≤ (k/2 + 1) * 2 := by omega
    exact_mod_cast this
  rw [pow_succ] at h1 h2
  rw [div_le_iff₀ hp2] at h1
  rw [lt_div_iff₀ hp2] at h2
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · rw [lt_div_iff₀ hp]
    linarith

lemma dcell_succ_subset (n h m : ℕ) : dcell (n+1) h m ⊆ dcell n (h/2) (m/2) :=
  Set.prod_mono (Ico_subset_half n h) (Ico_subset_half n m)

lemma exists_lb (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f x y) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1, c ≤ f q.1 q.2 := by
  have hc : IsCompact (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1).Nonempty := ⟨(0, 0), by simp⟩
  obtain ⟨q0, hq0, hmin⟩ := hc.exists_isMinOn hne hf
  exact ⟨f q0.1 q0.2, hpos _ hq0.1 _ hq0.2, fun q hq => hmin hq⟩

lemma muStar_ge {f : ℝ → ℝ → ℝ} {c : ℝ}
    (hc : ∀ q ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1, c ≤ f q.1 q.2) {n h m : ℕ}
    (hh : h < 2 ^ n) (hm : m < 2 ^ n) : c ≤ muStar f n h m := by
  apply le_csInf ((dcell_nonempty n h m).image _)
  rintro _ ⟨q, hq, rfl⟩
  exact hc q (dcell_subset_unit hh hm hq)

lemma half_lt {n k : ℕ} (hk : k < 2 ^ (n+1)) : k / 2 < 2 ^ n := by
  rw [pow_succ] at hk
  omega

lemma muStar_mono {f : ℝ → ℝ → ℝ} {c : ℝ}
    (hc : ∀ q ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1, c ≤ f q.1 q.2) {n h m : ℕ}
    (hh : h < 2 ^ (n+1)) (hm : m < 2 ^ (n+1)) :
    muStar f n (h/2) (m/2) ≤ muStar f (n+1) h m := by
  apply csInf_le_csInf
  · refine ⟨c, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hc q (dcell_subset_unit (half_lt hh) (half_lt hm) hq)
  · exact (dcell_nonempty _ _ _).image _
  · exact Set.image_mono (dcell_succ_subset n h m)

lemma integrable_sub {lam : ℝ → ℝ} (hlam : IntervalIntegrable lam volume 0 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable lam volume a b := by
  apply hlam.mono_set
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
  exact Set.Icc_subset_Icc ha hb

lemma cellLam_split (ξ : ℝ) {lam : ℝ → ℝ} (hlam : IntervalIntegrable lam volume 0 1) {n h : ℕ}
    (hh : h < 2 ^ n) :
    cellLam ξ lam (n+1) (2*h) + cellLam ξ lam (n+1) (2*h+1) = cellLam ξ lam n h := by
  unfold cellLam
  have hp : (0:ℝ) < 2 ^ n := by positivity
  have hh' : (h:ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hh
  have hh0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have ea : ((2*h : ℕ):ℝ) / 2 ^ (n+1) = (h:ℝ) / 2 ^ n := by
    push_cast; rw [pow_succ]; field_simp
  have eb1 : (((2*h : ℕ):ℝ) + 1) / 2 ^ (n+1) = ((h:ℝ) + 1/2) / 2 ^ n := by
    push_cast; rw [pow_succ]; field_simp
  have eb2 : ((2*h+1 : ℕ):ℝ) / 2 ^ (n+1) = ((h:ℝ) + 1/2) / 2 ^ n := by
    push_cast; rw [pow_succ]; field_simp
  have ec : (((2*h+1 : ℕ):ℝ) + 1) / 2 ^ (n+1) = ((h:ℝ) + 1) / 2 ^ n := by
    push_cast; rw [pow_succ]; field_simp; ring
  rw [ea, eb1, eb2, ec, ← mul_add]
  congr 1
  have i0 : (0:ℝ) ≤ (h:ℝ) / 2 ^ n := by positivity
  have i1 : (h:ℝ) / 2 ^ n ≤ ((h:ℝ) + 1/2) / 2 ^ n :=
    (div_le_div_iff_of_pos_right hp).mpr (by linarith)
  have i2 : ((h:ℝ) + 1/2) / 2 ^ n ≤ ((h:ℝ) + 1) / 2 ^ n :=
    (div_le_div_iff_of_pos_right hp).mpr (by linarith)
  have i3 : ((h:ℝ) + 1) / 2 ^ n ≤ 1 := (div_le_one hp).mpr hh'
  exact intervalIntegral.integral_add_adjacent_intervals
    (integrable_sub hlam i0 i1 (by linarith)) (integrable_sub hlam (by linarith) i2 i3)

lemma cellLam_nonneg {ξ : ℝ} (hξ : 0 < ξ) {lam : ℝ → ℝ}
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x) {n h : ℕ} (hh : h < 2 ^ n) :
    0 ≤ cellLam ξ lam n h := by
  unfold cellLam
  have hp : (0:ℝ) < 2 ^ n := by positivity
  have hh' : (h:ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hh
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg
  · exact (div_le_div_iff_of_pos_right hp).mpr (by linarith)
  · intro u hu
    apply hnn
    exact ⟨le_trans (by positivity) hu.1, le_trans hu.2 ((div_le_one hp).mpr hh')⟩

lemma term_bound (n : ℕ) {a L0 L1 M0 M1 M : ℝ} (ha : 0 ≤ a) (hL0 : 0 ≤ L0) (hL1 : 0 ≤ L1)
    (hM : 0 < M) (hM0 : M ≤ M0) (hM1 : M ≤ M1) :
    a / 2 * L0 / (M0 / 2 ^ (n+1)) + a / 2 * L1 / (M1 / 2 ^ (n+1)) ≤
      a * (L0 + L1) / (M / 2 ^ n) := by
  have hp : (0:ℝ) < 2 ^ (n+1) := by positivity
  have h1 : a / 2 * L0 / (M0 / 2 ^ (n+1)) ≤ a / 2 * L0 / (M / 2 ^ (n+1)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      ((div_le_div_iff_of_pos_right hp).mpr hM0)
  have h2 : a / 2 * L1 / (M1 / 2 ^ (n+1)) ≤ a / 2 * L1 / (M / 2 ^ (n+1)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      ((div_le_div_iff_of_pos_right hp).mpr hM1)
  have h3 : a / 2 * L0 / (M / 2 ^ (n+1)) + a / 2 * L1 / (M / 2 ^ (n+1)) =
      a * (L0 + L1) / (M / 2 ^ n) := by
    rw [pow_succ]; field_simp
  linarith

lemma rhoM_refine {ξ : ℝ} (hξ : 0 < ξ) {lam : ℝ → ℝ} (hlam : IntervalIntegrable lam volume 0 1)
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x) {f : ℝ → ℝ → ℝ} {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ q ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1, c ≤ f q.1 q.2) {n : ℕ} {p : ℕ → ℕ → ℝ}
    (hp : ∀ h < 2 ^ n, ∀ m < 2 ^ n, 0 ≤ p h m) {m' : ℕ} (hm' : m' < 2 ^ (n+1)) :
    rhoM ξ lam f (n+1) (fun h' k => p (h'/2) (k/2) / 2) m' ≤ rhoM ξ lam f n p (m'/2) := by
  unfold rhoM
  rw [show (2:ℕ) ^ (n+1) = 2 * 2 ^ n from pow_succ' 2 n, sum_range_two_mul]
  apply sum_le_sum
  intro h hh
  rw [mem_range] at hh
  have hm2 : m' / 2 < 2 ^ n := half_lt hm'
  have e0 : 2 * h / 2 = h := by omega
  have e1 : (2 * h + 1) / 2 = h := by omega
  have hh0 : 2 * h < 2 ^ (n+1) := by rw [pow_succ]; omega
  have hh1 : 2 * h + 1 < 2 ^ (n+1) := by rw [pow_succ]; omega
  have ha := hp h hh _ hm2
  have hL0 := cellLam_nonneg hξ hnn hh0
  have hL1 := cellLam_nonneg hξ hnn hh1
  have hM := muStar_ge hc hh hm2
  have hM0 := muStar_mono hc hh0 hm'
  have hM1 := muStar_mono hc hh1 hm'
  rw [e0] at hM0
  rw [e1] at hM1
  rw [← cellLam_split ξ hlam hh]
  simp only [e0, e1]
  exact term_bound n ha hL0 hL1 (lt_of_lt_of_le hc0 hM) hM0 hM1

end DyadicRefine

open DyadicRefine

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_00274.main := by
  intro ξ lam f hξ hlam hnn hf hpos n
  obtain ⟨c, hc0, hc⟩ := exists_lb f hf hpos
  have hrho_nn : ∀ k (p : ℕ → ℕ → ℝ), p ∈ P2 ξ lam f k → ∀ m < 2 ^ k,
      0 ≤ rhoM ξ lam f k p m := by
    intro k p hp m hm
    unfold rhoM
    apply sum_nonneg
    intro h hh
    rw [mem_range] at hh
    have := muStar_ge hc hh hm
    apply div_nonneg (mul_nonneg (hp.1 h hh m hm).1 (cellLam_nonneg hξ hnn hh))
    exact div_nonneg (by linarith) (by positivity)
  have hbdd : ∀ k, BddBelow ((fun p => (range (2 ^ k)).sup'
      (nonempty_range_iff.mpr (by positivity)) (rhoM ξ lam f k p)) '' P2 ξ lam f k) := by
    intro k
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact le_trans (hrho_nn k p hp 0 (by positivity))
      (le_sup' (rhoM ξ lam f k p) (mem_range.mpr (by positivity)))
  have key : ∀ p ∈ P2 ξ lam f n, ∃ q ∈ P2 ξ lam f (n+1),
      (range (2 ^ (n+1))).sup' (nonempty_range_iff.mpr (by positivity)) (rhoM ξ lam f (n+1) q) ≤
        (range (2 ^ n)).sup' (nonempty_range_iff.mpr (by positivity)) (rhoM ξ lam f n p) := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    have hle : ∀ m' < 2 ^ (n+1),
        rhoM ξ lam f (n+1) (fun h' k => p (h'/2) (k/2) / 2) m' ≤ rhoM ξ lam f n p (m'/2) :=
      fun m' hm' => rhoM_refine hξ hlam hnn hc0 hc (fun h hh m hm => (hp1 h hh m hm).1) hm'
    refine ⟨fun h' k => p (h'/2) (k/2) / 2, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro h hh m hm
      have := hp1 _ (half_lt hh) _ (half_lt hm)
      constructor <;> linarith [this.1, this.2]
    · intro h hh
      rw [show (2:ℕ) ^ (n+1) = 2 * 2 ^ n from pow_succ' 2 n, sum_range_two_mul]
      have e0 : ∀ i, 2 * i / 2 = i := by intro i; omega
      have e1 : ∀ i, (2 * i + 1) / 2 = i := by intro i; omega
      simp only [e0, e1]
      rw [← hp2 _ (half_lt hh)]
      apply sum_congr rfl
      intro i _
      ring
    · intro m hm
      exact lt_of_le_of_lt (hle m hm) (hp3 _ (half_lt hm))
    · apply sup'_le
      intro m hm
      rw [mem_range] at hm
      exact le_trans (hle m hm) (le_sup' (rhoM ξ lam f n p) (mem_range.mpr (half_lt hm)))
  unfold rhoN
  by_cases hne : (P2 ξ lam f n).Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    obtain ⟨q0, hq0, _⟩ := key p0 hp0
    rw [if_pos ⟨q0, hq0⟩, if_pos ⟨p0, hp0⟩]
    apply le_csInf (Set.Nonempty.image _ ⟨p0, hp0⟩)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hqle⟩ := key p hp
    exact le_trans (csInf_le (hbdd (n+1)) ⟨q, hq, rfl⟩) hqle
  · rw [if_neg hne]
    by_cases hne' : (P2 ξ lam f (n+1)).Nonempty
    · rw [if_pos hne']
      obtain ⟨q, hq⟩ := hne'
      apply le_trans (csInf_le (hbdd (n+1)) ⟨q, hq, rfl⟩)
      apply le_of_lt
      rw [sup'_lt_iff]
      intro m hm
      exact hq.2.2 m (mem_range.mp hm)
    · rw [if_neg hne']
