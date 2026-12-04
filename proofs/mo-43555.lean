import OMAStatements.S_mo_43555

open OMA.S_mo_43555

theorem OMA.solution : type_of% @OMA.S_mo_43555.main := by
  classical
  intro n p history actual maxSize pastCost T B _ _ _ _ hExists
  let candidates := Finset.univ.filter (fun b : Fin n => feasible actual b maxSize pastCost T B)
  have memCandidates (b : Fin n) : b ∈ candidates ↔ feasible actual b maxSize pastCost T B := by
    simp [candidates]
  obtain ⟨witness, hwitness⟩ := hExists
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image candidates (relativeEntropyAfter p history)
    ⟨witness, (memCandidates witness).2 hwitness⟩
  exact ⟨b, (memCandidates b).1 hb, fun b' hb' => hmax b' ((memCandidates b').2 hb')⟩
