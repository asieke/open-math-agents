import OMAStatements.S_mo_128108

theorem OMA.solution : type_of% @OMA.S_mo_128108.main := by
  intro K A _ _ _ a b c d x y
  have smul_product (r s : K) (u v : A) :
      (r • u) * (s • v) = (r * s) • (u * v) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  simp only [add_mul, mul_add, smul_product, smul_sub, sub_smul]
  rw [mul_comm c a, mul_comm c b, mul_comm d a, mul_comm d b]
  abel
