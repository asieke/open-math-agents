import OMAStatements.S_mo_212518

theorem OMA.solution : type_of% @OMA.S_mo_212518.main := by
  intro P _ _ _ ⟨f, hf⟩
  have h := hf.eventually (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0:ℝ) < 1/2))
  rw [Filter.eventually_prod_iff] at h
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hpa
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hpb
  have key := hab (hN (max N M) (le_max_left _ _))
    (hM ((P (max N M)).natDegree + 1 + M) (by omega))
  have hz : (P (max N M)).coeff ((P (max N M)).natDegree + 1 + M) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [hz, zero_div, Real.dist_eq] at key
  norm_num [abs_of_neg] at key
