import OMAStatements.S_mo_326146

theorem OMA.solution : type_of% @OMA.S_mo_326146.main := by
  classical
  intro n p hn
  let evaluation : (Fin 10 → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun c i => ∑ j, c j * OMA.S_mo_326146.monomials (p i) j
      map_add' := by
        intro c d
        funext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        funext i
        simp [mul_assoc, Finset.mul_sum] }
  have hdim : Module.finrank ℂ (Fin n → ℂ) < Module.finrank ℂ (Fin 10 → ℂ) := by
    simpa [Module.finrank_pi] using hn
  have hker : LinearMap.ker evaluation ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨c, hc, hc0⟩ := (LinearMap.ker evaluation).ne_bot_iff.mp hker
  refine ⟨c, hc0, fun i => ?_⟩
  have hzero : evaluation c = 0 := LinearMap.mem_ker.mp hc
  exact congrFun hzero i
