import OMAStatements.S_mo_264814

theorem OMA.solution : type_of% @OMA.S_mo_264814.main := by
  intro a d n hd
  let f : ℕ → ℤ := fun s => 2 * a + d * (s : ℤ)
  have hsum (i j : ℕ) : (a + d * i) + (a + d * j) = f (i + j) := by
    dsimp [f]
    ring
  have himage :
      ((Finset.range (n + 1)).product (Finset.range (n + 1))).image
          (fun ij => (a + d * ij.1) + (a + d * ij.2)) =
        (Finset.range (2 * n + 1)).image f := by
    ext x
    simp only [Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩
      exact ⟨i + j, by omega, (hsum i j).symm⟩
    · rintro ⟨s, hs, rfl⟩
      let i := min s n
      let j := s - i
      have hi : i < n + 1 := by
        have := min_le_right s n
        omega
      have hj : j < n + 1 := by
        dsimp [i, j]
        rw [min_def]
        split <;> omega
      have hij : i + j = s := by
        have := min_le_left s n
        dsimp [j]
        omega
      exact ⟨(i, j), ⟨hi, hj⟩, (hsum i j).trans (congrArg f hij)⟩
  have hf : Function.Injective f := by
    intro s t h
    have hmul : d * (s : ℤ) = d * (t : ℤ) := add_left_cancel h
    have hcast : (s : ℤ) = (t : ℤ) := mul_left_cancel₀ (ne_of_gt hd) hmul
    exact_mod_cast hcast
  rw [himage, Finset.card_image_of_injective _ hf, Finset.card_range]
