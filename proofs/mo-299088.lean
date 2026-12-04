import OMAStatements.S_mo_299088

theorem OMA.solution : type_of% @OMA.S_mo_299088.main := by
  intro G _
  constructor
  · intro h a b c d
    classical
    let s : Finset G := {a, b, c, d}
    have hs : s.card ≤ 4 := by
      have ha := Finset.card_insert_le a ({b, c, d} : Finset G)
      have hb := Finset.card_insert_le b ({c, d} : Finset G)
      have hc : ({c, d} : Finset G).card ≤ 2 := by
        simpa using Finset.card_insert_le c ({d} : Finset G)
      dsimp only [s]
      omega
    let H := Subgroup.closure (s : Set G)
    have memClosure (x : G) (hx : x ∈ s) : x ∈ H :=
      Subgroup.subset_closure (show x ∈ (s : Set G) from hx)
    exact congrArg (fun x : H => (x : G))
      (h H ⟨s, hs, rfl⟩
        ⟨a, memClosure a (by simp [s])⟩ ⟨b, memClosure b (by simp [s])⟩
        ⟨c, memClosure c (by simp [s])⟩ ⟨d, memClosure d (by simp [s])⟩)
  · intro h H _ a b c d
    apply Subtype.ext
    exact h (a : G) (b : G) (c : G) (d : G)
