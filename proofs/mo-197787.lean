import OMAStatements.S_mo_197787

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_197787.main) := by
  -- Counterexample: k = 3, t = 4, so the transition exponent is -2 and
  -- the monomial z^(-1) is not a coboundary (H^1 of O(-2) on the projective
  -- line is one-dimensional).
  intro h
  have h1 := h 3 4 (by norm_num) (by norm_num)
  -- Every coboundary has vanishing coefficient at exponent -1.
  have hle : OMA.S_mo_197787.boundaries (((4 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ)) ≤
      LinearMap.ker (Finsupp.lapply (-1 : ℤ) : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ) := by
    unfold OMA.S_mo_197787.boundaries
    rw [Submodule.span_le]
    rintro x (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · have hn : (n : ℤ) ≠ -1 := by omega
      simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lapply_apply]
      exact Finsupp.single_eq_of_ne' hn
    · have hn : ((4 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ) - (n : ℤ) ≠ -1 := by push_cast; omega
      simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lapply_apply]
      exact Finsupp.single_eq_of_ne' hn
  -- A subsingleton quotient would force z^(-1) to be a coboundary.
  have hmem : Finsupp.single (-1 : ℤ) (1 : ℂ) ∈
      OMA.S_mo_197787.boundaries (((4 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ)) := by
    have h2 := Subsingleton.elim
      (Submodule.Quotient.mk
        (p := OMA.S_mo_197787.boundaries (((4 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ)))
        (Finsupp.single (-1 : ℤ) (1 : ℂ))) 0
    exact (Submodule.Quotient.mk_eq_zero _).mp h2
  have h3 := hle hmem
  simp at h3
