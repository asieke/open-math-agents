import OMAStatements.S_mo_260431
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum

open OMA.S_mo_260431

lemma OMA_aux_four (P : Set ℝ) (a b c d : ℝ) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hd : d ∈ P) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hI : P ⊆ Set.Icc 0 1) : ¬ Shatters D P := by
  intro h
  obtain ⟨s, ⟨hs, hor⟩, hsP⟩ := h {a, c} (by
    intro x hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hc)
  have hmem : ∀ x, x ∈ P → (x ∈ s ↔ x = a ∨ x = c) := by
    intro x hx
    have := Set.ext_iff.mp hsP x
    simpa [hx] using this
  rcases hor with h1 | h1
  · have has : a ∈ s := (hmem a ha).2 (Or.inl rfl)
    have hcs : c ∈ s := (hmem c hc).2 (Or.inr rfl)
    have hbs : b ∈ s := h1.out has hcs ⟨hab.le, hbc.le⟩
    have := (hmem b hb).1 hbs
    rcases this with rfl | rfl
    · exact lt_irrefl _ hab
    · exact lt_irrefl _ hbc
  · have hbn : b ∉ s := fun hh => by
      rcases (hmem b hb).1 hh with rfl | rfl
      · exact lt_irrefl _ hab
      · exact lt_irrefl _ hbc
    have hdn : d ∉ s := fun hh => by
      rcases (hmem d hd).1 hh with rfl | rfl
      · exact lt_asymm hab (hbc.trans hcd)
      · exact lt_irrefl _ hcd
    have hbc' : b ∈ Set.Icc (0:ℝ) 1 \ s := ⟨hI hb, hbn⟩
    have hdc' : d ∈ Set.Icc (0:ℝ) 1 \ s := ⟨hI hd, hdn⟩
    have hcc : c ∈ Set.Icc (0:ℝ) 1 \ s := h1.out hbc' hdc' ⟨hbc.le, hcd.le⟩
    exact hcc.2 ((hmem c hc).2 (Or.inr rfl))

lemma OMA_aux_Icc (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) : Set.Icc a b ∈ D :=
  ⟨Set.Icc_subset_Icc ha hb, Or.inl Set.ordConnected_Icc⟩

lemma OMA_aux_key (Q : Set ℝ) (hQ : Q ⊆ ({0, 1/2, 1} : Set ℝ)) :
    ∃ s ∈ D, s ∩ ({0, 1/2, 1} : Set ℝ) = Q := by
  by_cases h0 : (0:ℝ) ∈ Q <;> by_cases hh : (1/2:ℝ) ∈ Q <;> by_cases h1 : (1:ℝ) ∈ Q
  · refine ⟨Set.Icc 0 1, OMA_aux_Icc _ _ le_rfl le_rfl, ?_⟩
    ext x
    constructor
    · rintro ⟨_, hx | hx | hx⟩ <;> subst hx <;> assumption
    · intro hx
      refine ⟨?_, hQ hx⟩
      rcases hQ hx with hx | hx | hx <;> subst hx <;> norm_num
  · refine ⟨Set.Icc 0 (1/2), OMA_aux_Icc _ _ le_rfl (by norm_num), ?_⟩
    ext x
    constructor
    · rintro ⟨hxs, hx | hx | hx⟩ <;> subst hx
      · exact h0
      · exact hh
      · exfalso; have := hxs.2; norm_num at this
    · intro hx
      refine ⟨?_, hQ hx⟩
      rcases hQ hx with hx | hx | hx <;> subst hx
      · norm_num
      · norm_num
      · exact absurd hx h1
  · refine ⟨Set.Icc 0 1 \ Set.Ioo 0 1, ⟨Set.diff_subset, Or.inr ?_⟩, ?_⟩
    · have : Set.Icc (0:ℝ) 1 \ (Set.Icc 0 1 \ Set.Ioo 0 1) = Set.Ioo 0 1 := by
        ext x
        simp only [Set.mem_diff, Set.mem_Icc, Set.mem_Ioo]
        constructor
        · rintro ⟨h, h'⟩
          by_contra hn
          exact h' ⟨h, hn⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1.le, h2.le⟩, fun h => h.2 ⟨h1, h2⟩⟩
      rw [this]; exact Set.ordConnected_Ioo
    · ext x
      constructor
      · rintro ⟨hxs, hx | hx | hx⟩ <;> subst hx
        · exact h0
        · exfalso; exact hxs.2 ⟨by norm_num, by norm_num⟩
        · exact h1
      · intro hx
        refine ⟨?_, hQ hx⟩
        rcases hQ hx with hx | hx | hx <;> subst hx
        · exact ⟨⟨le_rfl, by norm_num⟩, fun h => by have := h.1; norm_num at this⟩
        · exact absurd hx hh
        · exact ⟨⟨by norm_num, le_rfl⟩, fun h => by have := h.2; norm_num at this⟩
  · refine ⟨{0}, ⟨?_, Or.inl Set.ordConnected_singleton⟩, ?_⟩
    · intro x hx; subst hx; norm_num
    · ext x
      constructor
      · rintro ⟨hxs, hx | hx | hx⟩ <;> subst hx
        · exact h0
        · norm_num at hxs
        · norm_num at hxs
      · intro hx
        refine ⟨?_, hQ hx⟩
        rcases hQ hx with hx | hx | hx <;> subst hx
        · rfl
        · exact absurd hx hh
        · exact absurd hx h1
  · refine ⟨Set.Icc (1/2) 1, OMA_aux_Icc _ _ (by norm_num) le_rfl, ?_⟩
    ext x
    constructor
    · rintro ⟨hxs, hx | hx | hx⟩ <;> subst hx
      · exfalso; have := hxs.1; norm_num at this
      · exact hh
      · exact h1
    · intro hx
      refine ⟨?_, hQ hx⟩
      rcases hQ hx with hx | hx | hx <;> subst hx
      · exact absurd hx h0
      · norm_num
      · norm_num
  · refine ⟨{1/2}, ⟨?_, Or.inl Set.ordConnected_singleton⟩, ?_⟩
    · intro x hx; subst hx; norm_num
    · ext x
      constructor
      · rintro ⟨hxs, hx | hx | hx⟩ <;> subst hx
        · norm_num at hxs
        · exact hh
        · norm_num at hxs
      · intro hx
        refine ⟨?_, hQ hx⟩
        rcases hQ hx with hx | hx | hx <;> subst hx
        · exact absurd hx h0
        · rfl
        · exact absurd hx h1
  · refine ⟨{1}, ⟨?_, Or.inl Set.ordConnected_singleton⟩, ?_⟩
    · intro x hx; subst hx; norm_num
    · ext x
      constructor
      · rintro ⟨hxs, hx | hx | hx⟩ <;> subst hx
        · norm_num at hxs
        · norm_num at hxs
        · exact h1
      · intro hx
        refine ⟨?_, hQ hx⟩
        rcases hQ hx with hx | hx | hx <;> subst hx
        · exact absurd hx h0
        · exact absurd hx hh
        · rfl
  · refine ⟨∅, ⟨Set.empty_subset _, Or.inl Set.ordConnected_empty⟩, ?_⟩
    ext x
    constructor
    · rintro ⟨hxs, _⟩; exact absurd hxs (Set.notMem_empty x)
    · intro hx
      rcases hQ hx with hx' | hx' | hx' <;> subst hx'
      · exact absurd hx h0
      · exact absurd hx hh
      · exact absurd hx h1

theorem OMA.solution : type_of% @OMA.S_mo_260431.main := by
  refine ⟨?_, ?_⟩
  · refine ⟨{0, 1/2, 1}, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num)]
      rfl
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num
    · intro Q hQ
      have := OMA_aux_key Q (by simpa using hQ)
      simpa using this
  · intro P hP hI
    have hc : 3 < P.card := hP
    let f := P.orderEmbOfFin rfl
    have hm : ∀ i, f i ∈ P := fun i => Finset.orderEmbOfFin_mem P rfl i
    have hlt : ∀ i j : Fin P.card, i < j → f i < f j := fun i j hij => f.strictMono hij
    exact OMA_aux_four (P : Set ℝ) (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩)
      (f ⟨3, by omega⟩) (hm _) (hm _) (hm _) (hm _)
      (hlt _ _ (by simp [Fin.lt_def])) (hlt _ _ (by simp [Fin.lt_def]))
      (hlt _ _ (by simp [Fin.lt_def])) hI
