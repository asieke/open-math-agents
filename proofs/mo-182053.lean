import OMAStatements.S_mo_182053

theorem OMA.solution : type_of% @OMA.S_mo_182053.main := by
  rintro ⟨A, h⟩
  let p : OMA.S_mo_182053.Event := ![0, 0, 0, 0]
  let q : OMA.S_mo_182053.Event := ![1, 1/2, 0, 0]
  let r : OMA.S_mo_182053.Event := ![2, 0, 0, 0]
  have ipq : OMA.S_mo_182053.interval p q = 3/4 := by
    simp [OMA.S_mo_182053.interval, p, q]; norm_num
  have iqr : OMA.S_mo_182053.interval q r = 3/4 := by
    simp [OMA.S_mo_182053.interval, q, r]; norm_num
  have ipr : OMA.S_mo_182053.interval p r = 4 := by
    simp [OMA.S_mo_182053.interval, p, r]; norm_num
  have h1 := h p q (by simp [p, q]) (by rw [ipq]; norm_num)
  have h2 := h q r (by simp [q, r]) (by rw [iqr]; norm_num)
  have h3 := h p r (by simp [p, r]) (by rw [ipr]; norm_num)
  rw [ipq] at h1
  rw [iqr] at h2
  rw [ipr] at h3
  have hs : Real.sqrt (3/4) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h4 : Real.sqrt 4 ≤ Real.sqrt (3/4) + Real.sqrt (3/4) := by
    apply h3.2
    rintro _ ⟨f, hf, rfl⟩
    have a := h1.1 ⟨f, hf, rfl⟩
    have b := h2.1 ⟨f, hf, rfl⟩
    have := abs_sub_le (f r) (f q) (f p)
    linarith
  have : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  linarith
