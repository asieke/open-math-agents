import OMAStatements.S_mo_310901

theorem OMA.solution : type_of% @OMA.S_mo_310901.main := by
  intro k
  constructor
  · have hinj : Function.Injective (fun z : ℤ => 2 * z) := by
      intro x y h
      change 2 * x = 2 * y at h
      omega
    rw [Finset.card_image_of_injective _ hinj, Int.card_Icc]
    omega
  · intro z
    rw [abs_le, Finset.mem_Icc]
    omega
