import OMAStatements.S_mo_179991

open OMA.S_mo_179991

lemma oma_key (q x y : ℝ) (hx : x < 1) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    (1 - x) ^ q * powerSum q (y / (1 - x)) = y ^ q + (1 - x - y) ^ q := by
  have h0 : 0 < 1 - x := by linarith
  have h1 : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by field_simp
  have hpos : 0 < (1 - x) ^ q := Real.rpow_pos_of_pos h0 q
  unfold powerSum
  rw [h1, Real.div_rpow hy h0.le, Real.div_rpow (by linarith) h0.le]
  field_simp

lemma oma_ps_pos (q z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : 0 < powerSum q z := by
  unfold powerSum
  rcases eq_or_lt_of_le h0 with h | h
  · subst h
    have : (0:ℝ) ≤ 0 ^ q := Real.rpow_nonneg le_rfl q
    simp only [sub_zero, Real.one_rpow]
    linarith
  · have := Real.rpow_pos_of_pos h q
    have : (0:ℝ) ≤ (1 - z) ^ q := Real.rpow_nonneg (by linarith) q
    linarith

lemma oma_exp (q z : ℝ) (hq : q ≠ 1) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    Real.exp ((1 - q) * renyi q z) = powerSum q z := by
  have hq' : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  unfold renyi
  rw [mul_div_cancel₀ _ hq', Real.exp_log (oma_ps_pos q z h0 h1)]

lemma oma_ts (q x y : ℝ) (hq : q ≠ 1) (hx : x < 1) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    tsallis q x + (1 - x) ^ q * tsallis q (y / (1 - x)) =
      (x ^ q + y ^ q + (1 - x - y) ^ q - 1) / (1 - q) := by
  have hq' : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have k := oma_key q x y hx hy hxy
  unfold tsallis
  have : (1 - x) ^ q * ((powerSum q (y / (1 - x)) - 1) / (1 - q)) =
      ((1 - x) ^ q * powerSum q (y / (1 - x)) - (1 - x) ^ q) / (1 - q) := by ring
  rw [this, k]
  unfold powerSum
  field_simp
  ring

lemma oma_re (q x y : ℝ) (hq : q ≠ 1) (hx0 : 0 ≤ x) (hx : x < 1) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    Real.exp ((1 - q) * renyi q x) +
        (1 - x) ^ q * (Real.exp ((1 - q) * renyi q (y / (1 - x))) - 1) =
      x ^ q + y ^ q + (1 - x - y) ^ q := by
  have h0 : 0 < 1 - x := by linarith
  rw [oma_exp q x hq hx0 hx.le, oma_exp q _ hq (div_nonneg hy h0.le)
    ((div_le_one h0).mpr (by linarith))]
  have k := oma_key q x y hx hy hxy
  unfold powerSum at k ⊢
  linear_combination k

theorem OMA.solution : type_of% @OMA.S_mo_179991.main := by
  intro q hq
  have hq' : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  refine ⟨?_, ?_, ?_⟩
  · intro p r hp hr
    unfold qInformation
    rw [Real.mul_rpow hp.le hr.le]
    field_simp
    ring
  · intro x hx0 hx1
    unfold tsallis qInformation powerSum
    have h0 : 0 < 1 - x := by linarith
    rw [Real.rpow_sub_one hx0.ne', Real.rpow_sub_one h0.ne']
    field_simp
    ring
  · intro x y hx0 hx1 hy0 hy1 hxy _
    refine ⟨?_, ?_⟩
    · rw [oma_ts q x y hq hx1 hy0 hxy, oma_ts q y x hq hy1 hx0 (by linarith)]
      ring_nf
    · rw [oma_re q x y hq hx0 hx1 hy0 hxy, oma_re q y x hq hy0 hy1 hx0 (by linarith)]
      ring_nf
