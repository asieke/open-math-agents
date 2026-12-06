import OMAStatements.S_mo_436091

open Polynomial

lemma OMA_poly_iter (k : ℕ) : ∀ p : ℝ[X],
    deriv^[k] (fun x : ℝ => p.eval x) = fun x => (derivative^[k] p).eval x := by
  induction k with
  | zero => intro p; rfl
  | succ k ih =>
    intro p
    have h : deriv (fun x : ℝ => p.eval x) = fun x => p.derivative.eval x := by
      funext x; exact Polynomial.deriv p
    rw [Function.iterate_succ_apply, h, ih, Function.iterate_succ_apply]

theorem OMA.solution : type_of% @OMA.S_mo_436091.main := by
  intro n k hn hk x K hKc hKb hint hx hex
  obtain ⟨Cc, hC⟩ := hex
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  -- a nonzero vector orthogonal to x 1 - x 0
  obtain ⟨v, hvker, hv0⟩ : ∃ v : EuclideanSpace ℝ (Fin n),
      v ∈ LinearMap.ker (innerSL ℝ (x 1 - x 0)).toLinearMap ∧ v ≠ 0 := by
    have hne : LinearMap.ker (innerSL ℝ (x 1 - x 0)).toLinearMap ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      simp only [finrank_euclideanSpace_fin, Module.finrank_self]
      omega
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hne
    exact ⟨v, hv, hv0⟩
  have hvw' : inner ℝ v (x 1) = inner ℝ v (x 0) := by
    have h := hvker
    rw [LinearMap.mem_ker] at h
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] at h
    rw [inner_sub_left, sub_eq_zero] at h
    rw [real_inner_comm (x 1) v, real_inner_comm (x 0) v]
    exact h
  set φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ v with hφ
  have hφa : ∀ y, φ y = inner ℝ v y := fun y => by simp [hφ]
  set p : ℝ[X] := ∏ i ∈ (Finset.univ : Finset (Fin (m+2))).erase 0,
    (X - Polynomial.C (φ (x i))) with hp
  have hpm : p.Monic := by
    apply Polynomial.monic_prod_of_monic
    intro i _; exact monic_X_sub_C _
  have hp0 : p ≠ 0 := hpm.ne_zero
  have hdeg : p.natDegree = m + 1 := by
    rw [hp, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
    simp
  have hroot : ∀ i, p.eval (φ (x i)) = 0 := by
    intro i
    rw [hp, Polynomial.eval_prod]
    by_cases hi : i = 0
    · subst hi
      apply Finset.prod_eq_zero (i := 1)
      · simp
      · simp [hφa, hvw']
    · apply Finset.prod_eq_zero (i := i)
      · simp [hi]
      · simp
  set g : ℝ → ℝ := fun t => p.eval t with hg
  have hgd : ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞) g := by
    simpa [hg] using Polynomial.contDiff_aeval (𝕜 := ℝ) p ((m + 2 : ℕ) : WithTop ℕ∞)
  have hgd' : ∀ N : WithTop ℕ∞, ContDiff ℝ N g := fun N => by
    simpa [hg] using Polynomial.contDiff_aeval (𝕜 := ℝ) p N
  set f : EuclideanSpace ℝ (Fin n) → ℝ := g ∘ φ with hf
  have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := (hgd' _).comp φ.contDiff
  have hfx : ∀ i, f (x i) = 0 := fun i => hroot i
  have hder : ∀ z, iteratedFDeriv ℝ (m + 2) f z = 0 := by
    intro z
    rw [hf, ContinuousLinearMap.iteratedFDeriv_comp_right φ hgd z le_rfl]
    have : iteratedFDeriv ℝ (m + 2) g (φ z) = 0 := by
      rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_eq_iterate, hg, OMA_poly_iter]
      simp only
      rw [Polynomial.iterate_derivative_eq_zero (by omega)]
      simp
    rw [this]; rfl
  have hM := hC f hfd hfx 0 (fun z _ => by rw [hder z]; simp)
  -- a point of K where f ≠ 0
  obtain ⟨c, hc⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hlt : φ c < φ c + ε * ‖v‖ := by have := mul_pos hε hvn; linarith
  obtain ⟨s, hs, hsn⟩ := (Set.Ioo_infinite hlt).exists_notMem_finset p.roots.toFinset
  have hps : p.eval s ≠ 0 := by
    intro h
    exact hsn (by simpa [hp0] using h)
  set t : ℝ := (s - φ c) / ‖v‖ ^ 2 with ht
  have hy : c + t • v ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h1 : 0 < s - φ c := by linarith [hs.1]
    have h2 : s - φ c < ε * ‖v‖ := by linarith [hs.2]
    rw [ht, abs_of_pos (by positivity)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hfy : f (c + t • v) = p.eval s := by
    simp only [hf, Function.comp, hg, map_add, map_smul, smul_eq_mul]
    congr 1
    rw [hφa v, real_inner_self_eq_norm_sq, ht]
    field_simp
    ring
  have := hM _ hy
  rw [hfy] at this
  simp at this
  exact hps this
