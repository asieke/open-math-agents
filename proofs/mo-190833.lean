import OMAStatements.S_mo_190833

namespace OMA.S_mo_190833

lemma diag_mul' {G : Type*} {M : Type*} {N : Type*} [Group G] [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (a : Representation ℚ G M) (b : Representation ℚ G N)
    (g k : G) (t : T M N) : diag a b (g * k) t = diag a b g (diag a b k t) := by
  unfold diag
  rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, TensorProduct.map_comp]
  rfl

lemma diag_one' {G : Type*} {M : Type*} {N : Type*} [Group G] [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (a : Representation ℚ G M) (b : Representation ℚ G N)
    (t : T M N) : diag a b (1 : G) t = t := by
  unfold diag
  rw [map_one, map_one, Module.End.one_eq_id, Module.End.one_eq_id, TensorProduct.map_id]
  rfl

end OMA.S_mo_190833

open OMA.S_mo_190833

theorem OMA.solution : type_of% @OMA.S_mo_190833.main := by
  intro G M N _ _ _ _ _ H a b
  let φ0 : (G →₀ T M N) →ₗ[ℚ] T M N ⧸ RS H a b :=
    Finsupp.lsum ℚ (fun g => (RS H a b).mkQ ∘ₗ diag a b g)
  have hφ0 : ∀ g t, φ0 (Finsupp.single g t) = (RS H a b).mkQ (diag a b g t) := by
    intro g t; simp [φ0]
  have hLS : LS H a b ≤ LinearMap.ker φ0 := by
    unfold LS
    apply Submodule.span_le.2
    intro x hx
    cases hx with
    | inner h g t =>
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hφ0, hφ0, ← map_sub,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, diag_mul']
      exact Submodule.subset_span ⟨h, _, rfl⟩
    | outer g k t =>
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hφ0, hφ0, diag_mul', sub_self]
  let ψ0 : T M N →ₗ[ℚ] (G →₀ T M N) ⧸ LS H a b :=
    (LS H a b).mkQ ∘ₗ Finsupp.lsingle 1
  have hRS : RS H a b ≤ LinearMap.ker ψ0 := by
    unfold RS
    rw [Submodule.span_le]
    rintro x ⟨h, t, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    simp only [ψ0, LinearMap.comp_apply, Finsupp.lsingle_apply, Submodule.mkQ_apply]
    rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    have h1 : Finsupp.single (1 * h.val) t - Finsupp.single 1 (diag a b h.val t) ∈ LS H a b :=
      Submodule.subset_span (LRel.outer 1 h.val t)
    have h2 : Finsupp.single (h.val * 1) t - Finsupp.single 1 t ∈ LS H a b :=
      Submodule.subset_span (LRel.inner h 1 t)
    rw [one_mul] at h1
    rw [mul_one] at h2
    have := Submodule.sub_mem _ h2 h1
    rwa [sub_sub_sub_cancel_left] at this
  refine ⟨LinearEquiv.ofLinearMap ((LS H a b).liftQ φ0 hLS) ((RS H a b).liftQ ψ0 hRS) ?_ ?_, ?_⟩
  · apply Submodule.linearMap_qext
    refine LinearMap.ext fun t => ?_
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply, ψ0,
      Finsupp.lsingle_apply, LinearMap.id_comp]
    rw [hφ0, diag_one']
    rfl
  · apply Submodule.linearMap_qext
    refine Finsupp.lhom_ext' fun g => LinearMap.ext fun t => ?_
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.lsingle_apply,
      LinearMap.id_comp, Submodule.liftQ_apply]
    rw [hφ0]
    simp only [Submodule.mkQ_apply, Submodule.liftQ_apply, ψ0, LinearMap.comp_apply,
      Finsupp.lsingle_apply]
    rw [Submodule.Quotient.eq]
    have h1 : Finsupp.single (1 * g) t - Finsupp.single 1 (diag a b g t) ∈ LS H a b :=
      Submodule.subset_span (LRel.outer 1 g t)
    rw [one_mul] at h1
    rw [← neg_mem_iff, neg_sub]
    exact h1
  · intro g t
    exact hφ0 g t
