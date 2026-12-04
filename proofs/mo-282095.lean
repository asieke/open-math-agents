import OMAStatements.S_mo_282095

namespace OMA.S_mo_282095

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma available_insert_eq_afterMove [Fintype V] (chosen : Finset V) (v : V) :
    available G (insert v chosen) = afterMove G (available G chosen) v := by
  apply Finset.ext
  intro w
  simp only [available, afterMove, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_erase, not_or]
  constructor
  · rintro ⟨⟨hne, hchosen⟩, hAdj⟩
    exact ⟨⟨hne, hchosen, fun u hu => hAdj u (Or.inr hu)⟩, hAdj v (Or.inl rfl)⟩
  · rintro ⟨⟨hne, hchosen, hAdj⟩, hv⟩
    refine ⟨⟨hne, hchosen⟩, ?_⟩
    intro u hu
    rcases hu with rfl | hu
    · exact hv
    · exact hAdj u hu

lemma mex_ne_zero_iff_mem (values : Finset ℕ) : mex values ≠ 0 ↔ 0 ∈ values := by
  unfold mex
  constructor
  · intro h
    exact not_not.mp
      (Nat.find_min (Infinite.exists_notMem_finset values) (Nat.pos_of_ne_zero h))
  · intro h hzero
    have hmissing := Nat.find_spec (Infinite.exists_notMem_finset values)
    rw [hzero] at hmissing
    exact hmissing h

lemma winning_iff_nimber_ne_zero (remaining : Finset V) :
    Winning G remaining ↔ nimber G remaining ≠ 0 := by
  rw [Winning, nimber, mex_ne_zero_iff_mem, Finset.mem_image]
  simp only [Finset.mem_attach, true_and]
  apply exists_congr
  intro v
  rw [winning_iff_nimber_ne_zero (afterMove G remaining v.val), not_not]
termination_by remaining.card
decreasing_by
  exact lt_of_le_of_lt (Finset.card_filter_le ..) (Finset.card_erase_lt_of_mem v.property)

end OMA.S_mo_282095

theorem OMA.solution : type_of% @OMA.S_mo_282095.main := by
  intro V _ _ G _
  constructor
  · intro chosen v _
    exact OMA.S_mo_282095.available_insert_eq_afterMove G chosen v
  · intro chosen
    exact OMA.S_mo_282095.winning_iff_nimber_ne_zero G _
