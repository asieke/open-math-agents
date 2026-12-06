import OMAStatements.S_mo_123348

open Polynomial TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123348.main) := by
  intro h
  have hX : (Ideal.span {(X : ℂ[X])}).IsPrime := by
    rw [Ideal.span_singleton_prime (Polynomial.X_ne_zero)]
    exact Polynomial.prime_X
  let I : Ideal ℂ[X] := Ideal.span {(X : ℂ[X])}
  let f : ℂ[X] →ₗ[ℂ[X]] ℂ[X] := LinearMap.toSpanSingleton ℂ[X] ℂ[X] X
  let g : ℂ[X] →ₗ[ℂ[X]] (ℂ[X] ⧸ I) := Submodule.mkQ I
  have hf : Function.Injective f := by
    intro a b hab
    have : a * X = b * X := by simpa [f] using hab
    exact mul_right_cancel₀ Polynomial.X_ne_zero this
  have hex : Function.Exact f g := by
    rw [LinearMap.exact_iff]
    simp [f, g, I, LinearMap.range_toSpanSingleton, Submodule.ker_mkQ]
  have hg : Function.Surjective g := Submodule.mkQ_surjective I
  have key := h ℂ ℂ[X] I ℂ[X] ℂ[X] (ℂ[X] ⧸ I) f g hf hex hg
  have h0 : f.rTensor (ℂ[X] ⧸ I) (1 ⊗ₜ[ℂ[X]] 1) = 0 := by
    have h1 : f.rTensor (ℂ[X] ⧸ I) (1 ⊗ₜ[ℂ[X]] 1) = (X : ℂ[X]) ⊗ₜ[ℂ[X]] (1 : ℂ[X] ⧸ I) := by
      simp [f]
    rw [h1]
    have : (X : ℂ[X]) ⊗ₜ[ℂ[X]] (1 : ℂ[X] ⧸ I) = (1 : ℂ[X]) ⊗ₜ[ℂ[X]] ((X : ℂ[X]) • (1 : ℂ[X] ⧸ I)) := by
      rw [← TensorProduct.smul_tmul]
      simp
    rw [this]
    have : (X : ℂ[X]) • (1 : ℂ[X] ⧸ I) = 0 := by
      have : (X : ℂ[X]) • (1 : ℂ[X] ⧸ I) = Ideal.Quotient.mk I X := by
        first
          | rfl
          | exact (by simpa using (Algebra.smul_def (A := ℂ[X] ⧸ I) (X : ℂ[X]) (1 : ℂ[X] ⧸ I)))
      rw [this]
      exact (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span rfl)
    rw [this]; simp
  have h2 := key (a₁ := (1 : ℂ[X]) ⊗ₜ[ℂ[X]] (1 : ℂ[X] ⧸ I)) (a₂ := 0) (by rw [h0]; simp)
  have h3 := congrArg (TensorProduct.lid ℂ[X] (ℂ[X] ⧸ I)) h2
  have hne : (1 : ℂ[X] ⧸ I) ≠ 0 := one_ne_zero
  simp at h3
