import OMAStatements.S_mo_383427

theorem OMA.solution : type_of% @OMA.S_mo_383427.main := by
  intro f f' hf t x
  dsimp only
  let E := Real.exp (-t)
  let z := (1 + x) * E - 1
  have hExp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-E) t := by
    simpa only [mul_neg, mul_one] using (hasDerivAt_neg' (x := t)).exp
  have hTimeArg : HasDerivAt (fun s : ℝ => (1 + x) * Real.exp (-s) - 1)
      ((1 + x) * -E) t :=
    (hExp.const_mul (1 + x)).sub_const 1
  have hTimeComp : HasDerivAt (fun s : ℝ => f ((1 + x) * Real.exp (-s) - 1))
      (f' z * ((1 + x) * -E)) t :=
    (hf z).comp t hTimeArg
  have hSpeed : HasDerivAt (fun y : ℝ => (1 + y) * E) E x := by
    simpa only [one_mul] using ((hasDerivAt_id' x).const_add 1).mul_const E
  have hSpaceComp : HasDerivAt (fun y : ℝ => f ((1 + y) * E - 1)) (f' z * E) x :=
    (hf z).comp x (hSpeed.sub_const 1)
  refine ⟨-E * f z + E * (f' z * ((1 + x) * -E)),
    E * f z + ((1 + x) * E) * (f' z * E), ?_, ?_, ?_⟩
  · exact hExp.fun_mul hTimeComp
  · simpa only [mul_assoc] using hSpeed.fun_mul hSpaceComp
  · ring
