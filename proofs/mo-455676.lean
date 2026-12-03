import OMAStatements.S_mo_455676

theorem OMA.solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child
  dsimp only
  have total :
      (Finset.univ.filter (fun i => child i = true)).card +
        (Finset.univ.filter (fun i => child i = false)).card = m := by
    simpa only [Bool.eq_false_eq_not_eq_true, Finset.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => child i = true))
  refine ⟨total, ?_⟩
  intro hn
  rw [total]
  exact Nat.lt_add_of_pos_right hn
