import OMAStatements.S_mo_228478

open OMA.S_mo_228478 in
lemma mo228478_aux (v : ℝ × ℝ) (hv : dot v v = 34 / 49) :
    1 / 2 * Real.sqrt 2 * max (nrm ((1:ℝ), (0:ℝ))) (nrm ((1/2 : ℝ), (9/10 : ℝ))) < nrm v := by
  have h1 : nrm ((1:ℝ), (0:ℝ)) ≤ Real.sqrt (106/100) := by
    unfold nrm dot
    apply Real.sqrt_le_sqrt
    norm_num
  have h2 : nrm ((1/2 : ℝ), (9/10 : ℝ)) ≤ Real.sqrt (106/100) := by
    unfold nrm dot
    apply Real.sqrt_le_sqrt
    norm_num
  have hm : max (nrm ((1:ℝ), (0:ℝ))) (nrm ((1/2 : ℝ), (9/10 : ℝ))) ≤ Real.sqrt (106/100) :=
    max_le h1 h2
  have h3 : 1 / 2 * Real.sqrt 2 * max (nrm ((1:ℝ), (0:ℝ))) (nrm ((1/2 : ℝ), (9/10 : ℝ)))
      ≤ 1 / 2 * Real.sqrt 2 * Real.sqrt (106/100) := by
    apply mul_le_mul_of_nonneg_left hm
    positivity
  have h4 : 1 / 2 * Real.sqrt 2 * Real.sqrt (106/100) < nrm v := by
    unfold nrm
    rw [hv]
    apply Real.lt_sqrt_of_sq_lt
    have e1 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have e2 : Real.sqrt (106/100) ^ 2 = 106/100 := Real.sq_sqrt (by norm_num)
    calc (1 / 2 * Real.sqrt 2 * Real.sqrt (106/100)) ^ 2
        = 1/4 * Real.sqrt 2 ^ 2 * Real.sqrt (106/100) ^ 2 := by ring
      _ < 34/49 := by rw [e1, e2]; norm_num
  exact lt_of_le_of_lt h3 h4

theorem OMA.solution : type_of% @OMA.S_mo_228478.main := by
  refine ⟨((1:ℝ), (0:ℝ)), ((1/2 : ℝ), (9/10 : ℝ)), ((5/7 : ℝ), (3/7 : ℝ)), 10/21, 10/21, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_228478.LLLReduced OMA.S_mo_228478.dot
    refine ⟨?_, ?_, ?_⟩
    · norm_num
    · norm_num [abs_of_pos]
    · norm_num [Prod.smul_mk, Prod.mk_sub_mk]
  · ext <;> norm_num
  · have hf : ⌊(10/21 : ℝ)⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [hf]
    apply mo228478_aux
    unfold OMA.S_mo_228478.dot
    norm_num
  · have hr : round (10/21 : ℝ) = 0 := by
      rw [round_eq, Int.floor_eq_iff]; norm_num
    rw [hr]
    apply mo228478_aux
    unfold OMA.S_mo_228478.dot
    norm_num
