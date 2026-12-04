import OMAStatements.S_mo_234100

theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by
  intro p hp
  let : Fact (1 < p) := ⟨hp⟩
  refine ⟨?_, ZMod.natCast_self p, one_ne_zero⟩
  intro B hB
  rintro ⟨a, ha, haB, hzero⟩
  have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp hzero
  exact (not_le_of_gt hB) ((Nat.le_of_dvd ha hdvd).trans haB)
