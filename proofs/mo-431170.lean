import OMAStatements.S_mo_431170

theorem OMA.solution : type_of% @OMA.S_mo_431170.main := by
  intro a b c
  change _ ↔ Int.gcd (a : ℤ) (b : ℤ) ∣ c
  rw [Int.gcd_dvd_iff]
  exact exists_congr fun _ => exists_congr fun _ => eq_comm
