import OMAStatements.S_mo_194392

open OMA.S_mo_194392

lemma OMA.inertia_eq (X Y : ℝ → ℝ) (a b : ℝ) (hX : Continuous X) (hY : Continuous Y)
    (hab : a ≠ b) :
    inertia X Y a b = (∫ s in a..b, X s ^ 2) + (∫ s in a..b, Y s ^ 2)
      - ((∫ s in a..b, X s) ^ 2 + (∫ s in a..b, Y s) ^ 2) / (b - a) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  unfold inertia center
  set cx := (∫ s in a..b, X s) / (b - a) with hcx
  set cy := (∫ s in a..b, Y s) / (b - a) with hcy
  have e : ∀ s, (X s - cx) ^ 2 + (Y s - cy) ^ 2
      = (X s ^ 2 + Y s ^ 2) + ((-2 * cx) * X s + (-2 * cy) * Y s) + (cx ^ 2 + cy ^ 2) := by
    intro s; ring
  simp_rw [e]
  have hX2 : Continuous fun s => X s ^ 2 := by fun_prop
  have hY2 : Continuous fun s => Y s ^ 2 := by fun_prop
  have i1 : IntervalIntegrable (fun s => X s ^ 2 + Y s ^ 2) MeasureTheory.volume a b :=
    (hX2.add hY2).intervalIntegrable a b
  have i2 : IntervalIntegrable (fun s => (-2 * cx) * X s + (-2 * cy) * Y s)
      MeasureTheory.volume a b :=
    (((continuous_const.mul hX)).add (continuous_const.mul hY)).intervalIntegrable a b
  rw [intervalIntegral.integral_add (i1.add i2) intervalIntegrable_const,
    intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_add (hX2.intervalIntegrable a b)
      (hY2.intervalIntegrable a b),
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun s => (-2 * cx) * X s).intervalIntegrable a b)
      ((by fun_prop : Continuous fun s => (-2 * cy) * Y s).intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  rw [hcx, hcy]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_194392.main := by
  intro X Y L P hX hY hP hPL
  have hX2 : Continuous fun s => X s ^ 2 := by fun_prop
  have hY2 : Continuous fun s => Y s ^ 2 := by fun_prop
  rw [OMA.inertia_eq X Y 0 L hX hY (by linarith), OMA.inertia_eq X Y 0 P hX hY (by linarith),
    OMA.inertia_eq X Y P L hX hY (by linarith)]
  unfold center
  rw [← intervalIntegral.integral_add_adjacent_intervals (hX2.intervalIntegrable 0 P)
      (hX2.intervalIntegrable P L),
    ← intervalIntegral.integral_add_adjacent_intervals (hY2.intervalIntegrable 0 P)
      (hY2.intervalIntegrable P L),
    ← intervalIntegral.integral_add_adjacent_intervals (hX.intervalIntegrable 0 P)
      (hX.intervalIntegrable P L),
    ← intervalIntegral.integral_add_adjacent_intervals (hY.intervalIntegrable 0 P)
      (hY.intervalIntegrable P L)]
  have h1 : L - P ≠ 0 := by linarith
  have h2 : L ≠ 0 := by linarith
  have h3 : P ≠ 0 := by linarith
  simp only [sub_zero]
  field_simp
  ring
