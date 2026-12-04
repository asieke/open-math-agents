import OMAStatements.S_mo_205953

theorem OMA.solution : type_of% @OMA.S_mo_205953.main := by
  have hf : StrictMono (fun n : ℕ => 2 * n ^ 3 + 1) := by
    intro a b hab
    have hpow : a ^ 3 < b ^ 3 := Nat.pow_lt_pow_left hab (by norm_num)
    change 2 * a ^ 3 + 1 < 2 * b ^ 3 + 1
    omega
  intro t
  constructor
  · rw [OMA.S_mo_205953.values, Finset.card_image_of_injective _ hf.injective,
      Finset.card_range]
  · intro n
    exact hf.le_iff_le
