import OMAStatements.S_mo_434721

open OMA.S_mo_434721

lemma oma434721_le_pow (n r : ℕ) (a : ℕ → ℕ) (h : IsAddChain n r a) :
    ∀ i, i ≤ r → a i ≤ 2 ^ i := by
  obtain ⟨h0, hr, hinc, hsum⟩ := h
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp [h0]
    · obtain ⟨j, k, hkj, hji, hik⟩ := hsum i hpos hi
      have h1 := ih j hji (by omega)
      have h2 := ih k (by omega) (by omega)
      have h3 : 2 ^ j ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 2 ^ k ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h5 : 2 ^ i = 2 ^ (i - 1) + 2 ^ (i - 1) := by
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        simp [pow_succ]; omega
      omega

lemma oma434721_n_le (n r : ℕ) (a : ℕ → ℕ) (h : IsAddChain n r a) : n ≤ 2 ^ r := by
  have := oma434721_le_pow n r a h r le_rfl
  rw [h.2.1] at this
  exact this

lemma oma434721_pow_chain (e : ℕ) : IsAddChain (2 ^ e) e (fun i => 2 ^ i) := by
  refine ⟨by simp, rfl, ?_, ?_⟩
  · intro i _
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · intro i hi _
    refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    simp [pow_succ]; omega

lemma oma434721_two_chain (e f : ℕ) (hf : f < e) :
    IsAddChain (2 ^ e + 2 ^ f) (e + 1) (fun i => if i ≤ e then 2 ^ i else 2 ^ e + 2 ^ f) := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro i hi
    by_cases h : i + 1 ≤ e
    · have : i ≤ e := by omega
      simp only [h, this, if_true]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    · have hie : i = e := by omega
      subst hie
      simp
  · intro i hi hile
    by_cases h : i ≤ e
    · simp only [h, if_true]
      refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
      have h' : i - 1 ≤ e := by omega
      simp only [h', if_true]
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      simp [pow_succ]; omega
    · have hie : i = e + 1 := by omega
      subst hie
      refine ⟨e, f, by omega, by omega, ?_⟩
      simp [show f ≤ e by omega]

lemma oma434721_log_le (n r : ℕ) (a : ℕ → ℕ) (h : IsAddChain n r a) : Nat.log 2 n ≤ r := by
  have h1 := oma434721_n_le n r a h
  have := Nat.log_mono_right (b := 2) h1
  rwa [Nat.log_pow (by norm_num)] at this

theorem OMA.solution : type_of% @OMA.S_mo_434721.main := by
  refine ⟨oma434721_log_le, ?_, ?_⟩
  · intro n hn
    constructor
    · intro hc
      by_cases hne : {r | ∃ a, IsAddChain n r a}.Nonempty
      · have hmem := Nat.sInf_mem hne
        obtain ⟨a, ha⟩ := hmem
        have h1 := oma434721_n_le n _ a ha
        have hc' : sInf {r | ∃ a, IsAddChain n r a} = Nat.log 2 n := hc
        rw [hc'] at h1
        have h2 := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
        exact ⟨Nat.log 2 n, le_antisymm h1 h2⟩
      · have h0 : chainLength n = 0 := by
          unfold chainLength
          rw [Set.not_nonempty_iff_eq_empty.mp hne]
          simp
        rw [h0] at hc
        have : n = 1 := by
          have := Nat.log_eq_zero_iff.mp hc.symm
          omega
        exact ⟨0, by simp [this]⟩
    · rintro ⟨e, rfl⟩
      rw [Nat.log_pow (by norm_num)]
      apply le_antisymm
      · exact Nat.sInf_le ⟨_, oma434721_pow_chain e⟩
      · have hne : {r | ∃ a, IsAddChain (2 ^ e) r a}.Nonempty := ⟨e, _, oma434721_pow_chain e⟩
        obtain ⟨a, ha⟩ := Nat.sInf_mem hne
        have := oma434721_log_le _ _ a ha
        rw [Nat.log_pow (by norm_num)] at this
        exact this
  · intro e f hf
    have hlog : Nat.log 2 (2 ^ e + 2 ^ f) = e := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · have := Nat.two_pow_pos f
        omega
      · have : 2 ^ f < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) hf
        have : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by simp [pow_succ]; omega
        omega
    rw [hlog]
    have hne : {r | ∃ a, IsAddChain (2 ^ e + 2 ^ f) r a}.Nonempty :=
      ⟨e + 1, _, oma434721_two_chain e f hf⟩
    apply le_antisymm
    · exact Nat.sInf_le ⟨_, oma434721_two_chain e f hf⟩
    · obtain ⟨a, ha⟩ := Nat.sInf_mem hne
      have h1 := oma434721_n_le _ _ a ha
      have h2 : 2 ^ f < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) hf
      have hp := Nat.two_pow_pos f
      by_contra hlt
      have hle : sInf {r | ∃ a, IsAddChain (2 ^ e + 2 ^ f) r a} ≤ e := by
        have : chainLength (2 ^ e + 2 ^ f) = sInf {r | ∃ a, IsAddChain (2 ^ e + 2 ^ f) r a} := rfl
        omega
      have h3 : 2 ^ (sInf {r | ∃ a, IsAddChain (2 ^ e + 2 ^ f) r a}) ≤ 2 ^ e :=
        Nat.pow_le_pow_right (by norm_num) hle
      omega
