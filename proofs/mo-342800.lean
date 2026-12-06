import OMAStatements.S_mo_342800

theorem OMA.solution : type_of% @OMA.S_mo_342800.main := by
  rintro ⟨M, t, hsc, ι, h⟩
  classical
  let _ := t
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense M
  choose f hf hfι using h
  have hinj : Function.Injective (fun b : ℝ → Bool => fun x : D => f b x) := by
    intro b b' hbb
    have h1 : f b = f b' := by
      apply Continuous.ext_on hDd (hf b) (hf b')
      intro x hx
      exact congrFun hbb ⟨x, hx⟩
    rw [← hfι b, ← hfι b', h1]
  have h2 := Cardinal.mk_le_of_injective hinj
  simp only [Cardinal.mk_pi, Cardinal.mk_fintype, Cardinal.prod_const, Cardinal.lift_id] at h2
  have h3 : Cardinal.mk D ≤ Cardinal.aleph0 := (Cardinal.mk_le_aleph0_iff.mpr hDc.to_subtype)
  have h4 : (2 : Cardinal) ^ Cardinal.mk D ≤ 2 ^ Cardinal.aleph0 := Cardinal.power_le_power_left (by norm_num) h3
  have h5 := Cardinal.cantor Cardinal.continuum.{0}
  simp at h2
  rw [Cardinal.mk_real] at h2
  have h6 := h2.trans h4
  rw [Cardinal.two_power_aleph0] at h6
  exact absurd h6 (not_le.mpr h5)
