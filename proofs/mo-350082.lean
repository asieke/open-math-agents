import OMAStatements.S_mo_350082

namespace OMA.S_mo_350082

theorem mem_candidates_iff (n : ℕ) : ∀ (k : ℕ) (l : List (Fin n)), l ∈ candidates n k ↔ l.length = k
  | 0, l => by simp [candidates, List.length_eq_zero_iff]
  | k + 1, l => by
    cases l with
    | nil => simp [candidates]
    | cons a t =>
      simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
        List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨l', hl', b, hb⟩
        simp only [List.cons.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact (mem_candidates_iff n k l').1 hl'
      · intro h
        exact ⟨t, (mem_candidates_iff n k t).2 h, a, rfl⟩

end OMA.S_mo_350082

theorem OMA.solution : type_of% @OMA.S_mo_350082.main := by
  intro W _ _ n G _ w s target tours l
  simp only [tours, List.mem_filter, List.mem_flatMap, List.mem_range,
    OMA.S_mo_350082.mem_candidates_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    refine ⟨⟨l.length, ?_, rfl⟩, h⟩
    have h1 := h.2.1.length_le_card
    simp only [List.length_cons, Fintype.card_fin] at h1
    omega
