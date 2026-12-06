import OMAStatements.S_arxiv_2310_20600

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20600.main := by
  intro ι S q e hq he
  have h1 : (∏ i ∈ S, q i ^ e i) * (∏ i ∈ S, (1 + 1 / q i)) / 2 ^ S.card
      = ∏ i ∈ S, (q i ^ e i * (1 + 1 / q i) / 2) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const]
  rw [h1, ge_iff_le, ← Finset.prod_const]
  apply Finset.prod_le_prod
  · intro i _; norm_num
  · intro i hi
    have hq2 := hq i hi
    have he1 := he i hi
    have hqpos : 0 < q i := by linarith
    have h3 : q i ≤ q i ^ e i := by
      calc q i = q i ^ 1 := (pow_one _).symm
        _ ≤ q i ^ e i := pow_le_pow_right₀ (by linarith) he1
    have h4 : q i * (1 + 1 / q i) = q i + 1 := by field_simp
    have h5 : q i ^ e i * (1 + 1 / q i) ≥ q i * (1 + 1 / q i) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    rw [h4] at h5
    linarith
