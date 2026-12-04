import OMAStatements.S_arxiv_1811_06188

open OMA.S_arxiv_1811_06188

lemma OMA.strandWinding_rightHom {n : ℕ} (τ : MulAut (AffineBraid n))
    (i : Fin (n + 2)) :
    SemidirectProduct.rightHom (strandWinding τ i) = Multiplicative.ofAdd (1 : ℤ) := by
  simp only [strandWinding, map_mul, map_list_prod, List.map_map, Function.comp_def,
    map_inv, crossing, SemidirectProduct.rightHom_inl, inv_one, List.prod_map_one,
    seam, SemidirectProduct.rightHom_inr, one_mul, mul_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_06188.main := by
  intro n τ weight
  rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  change (SemidirectProduct.rightHom (translation τ weight)).toAdd = 0 ↔ _
  rw [translation, map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod]
  simp only [Function.comp_apply, map_zpow, OMA.strandWinding_rightHom,
    toAdd_zpow, toAdd_ofAdd, Int.zsmul_eq_mul, mul_one]
