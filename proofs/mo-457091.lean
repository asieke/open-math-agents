import OMAStatements.S_mo_457091

namespace OMA.S_mo_457091

/-- State: (S u (k+1), u (k+1)). -/
def P : ℕ → ℚ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
    let s' : ℚ := (P k).1 + (-1) ^ k * ((P k).2 : ℚ) / ((k + 1 : ℕ) : ℚ)
    (s', max 1 (⌈-((-1) ^ (k + 1) * s' * ((k + 2 : ℕ) : ℚ))⌉).toNat)

lemma u_eq (u : ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n)
    (h : IsLeast {m : ℕ | 0 < m ∧ Cond u n m} (u n)) :
    u n = max 1 (⌈-((-1) ^ (n - 1) * S u n * (n : ℚ))⌉).toNat := by
  obtain ⟨⟨hpos, hc⟩, hmin⟩ := h
  have hn' : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have key : ∀ m : ℕ, Cond u n m ↔ ⌈-((-1) ^ (n - 1) * S u n * (n : ℚ))⌉ ≤ (m : ℤ) := by
    intro m
    rw [Int.ceil_le, Cond]
    push_cast
    have e : ((-1) ^ (n - 1) * S u n + (m : ℚ) / n) * n
        = (-1) ^ (n - 1) * S u n * n + m := by field_simp
    constructor
    · intro h1
      have : 0 ≤ ((-1) ^ (n - 1) * S u n + (m : ℚ) / n) * n := by positivity
      linarith
    · intro h1
      have : 0 ≤ ((-1) ^ (n - 1) * S u n + (m : ℚ) / n) * n := by linarith
      exact nonneg_of_mul_nonneg_left this hn'
  apply le_antisymm
  · apply hmin
    refine ⟨by omega, ?_⟩
    rw [key]
    omega
  · have := (key _).1 hc
    omega

lemma P_eq (u : ℕ → ℕ) (h1 : u 1 = 1)
    (h : ∀ n ≥ 2, IsLeast {m : ℕ | 0 < m ∧ Cond u n m} (u n)) :
    ∀ k, S u (k + 1) = (P k).1 ∧ u (k + 1) = (P k).2 := by
  intro k
  induction k with
  | zero => simp [S, P, h1]
  | succ k ih =>
    have hS : S u (k + 2) = S u (k + 1) + (-1) ^ k * (u (k + 1) : ℚ) / ((k + 1 : ℕ) : ℚ) := by
      unfold S
      rw [show k + 2 = (k + 1) + 1 from rfl, Finset.sum_Ico_succ_top (by omega)]
      simp
    have hs : S u (k + 1 + 1) = (P (k + 1)).1 := by
      rw [hS, ih.1, ih.2]; simp [P]
    refine ⟨hs, ?_⟩
    rw [u_eq u (k + 1 + 1) (by omega) (h _ (by omega)), hs]
    simp [P]
    ring_nf

lemma data : (List.range' 51 150).map (fun n => (P (n - 1)).2) =
    ((([0, 2, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1] : List (Fin 3)).map word).flatten).take 150 := by
  decide +kernel

end OMA.S_mo_457091

theorem OMA.solution : type_of% @OMA.S_mo_457091.main := by
  intro u h1 h
  refine ⟨[0, 2, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1], ?_, ?_⟩
  · decide +kernel
  · rw [← OMA.S_mo_457091.data]
    apply List.map_congr_left
    intro n hn
    have hn' := List.mem_range'.1 hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simpa using (OMA.S_mo_457091.P_eq u h1 h k).2
