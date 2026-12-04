import OMAStatements.S_mo_337620

theorem OMA.solution : type_of% @OMA.S_mo_337620.main := by
  intro V _ b d
  constructor
  · intro hd hb
    have hdd : OMA.S_mo_337620.transform b d d = 0 := by
      simp [OMA.S_mo_337620.transform, hb]
    have hzero : OMA.S_mo_337620.transform b d 0 = 0 := by
      simp [OMA.S_mo_337620.transform]
    exact ⟨hdd, fun hinj => hd (hinj (hdd.trans hzero.symm))⟩
  · intro hb
    rw [OMA.S_mo_337620.transform, hb, neg_smul, two_zsmul]
    abel
