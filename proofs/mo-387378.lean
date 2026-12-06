import OMAStatements.S_mo_387378

namespace OMA.P_mo_387378

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

lemma sub_proj_mem (K : Submodule ℂ E) (x : E) :
    x - (Kᗮ.orthogonalProjectionOnto x : E) ∈ K := by
  rw [Submodule.orthogonalProjectionOnto_orthogonal]
  simp

lemma proj_eq_zero_of_mem (K : Submodule ℂ E) {v : E} (hv : v ∈ K) :
    Kᗮ.orthogonalProjectionOnto v = 0 :=
  Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (K.le_orthogonal_orthogonal hv)

lemma proj_eq_of_sub_mem (K : Submodule ℂ E) {u v : E} (h : u - v ∈ K) :
    Kᗮ.orthogonalProjectionOnto u = Kᗮ.orthogonalProjectionOnto v := by
  rw [← sub_eq_zero, ← map_sub]
  exact proj_eq_zero_of_mem K h

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

lemma lap_zero_iff (d : E →ₗ[ℂ] G) (p : F →ₗ[ℂ] E) (y : E) :
    ((d.adjoint ∘ₗ d) + (p ∘ₗ p.adjoint)) y = 0 ↔ d y = 0 ∧ p.adjoint y = 0 := by
  constructor
  · intro h
    have h1 : inner ℂ (((d.adjoint ∘ₗ d) + (p ∘ₗ p.adjoint)) y) y = 0 := by rw [h]; simp
    have e1 : inner ℂ (d.adjoint (d y)) y = inner ℂ (d y) (d y) :=
      LinearMap.adjoint_inner_left _ _ _
    have e2 : inner ℂ (p (p.adjoint y)) y = inner ℂ (p.adjoint y) (p.adjoint y) :=
      (LinearMap.adjoint_inner_right _ _ _).symm
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left, e1, e2] at h1
    have h2 := congrArg RCLike.re h1
    rw [map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h2
    simp only [map_zero] at h2
    have a := sq_nonneg ‖d y‖
    have b := sq_nonneg ‖p.adjoint y‖
    constructor
    · have : ‖d y‖ ^ 2 = 0 := by linarith
      simpa using this
    · have : ‖p.adjoint y‖ ^ 2 = 0 := by linarith
      simpa using this
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

lemma hodge (d : E →ₗ[ℂ] G) (p : F →ₗ[ℂ] E) (hdp : d ∘ₗ p = 0) (x : E) (hx : d x = 0) :
    ∃! y : E, ((d.adjoint ∘ₗ d) + (p ∘ₗ p.adjoint)) y = 0 ∧ x - y ∈ p.range := by
  have hdp' : ∀ w, d (p w) = 0 := fun w => by
    rw [← LinearMap.comp_apply, hdp]; rfl
  have key : ∀ y : E, y ∈ (p.range)ᗮ → p.adjoint y = 0 := by
    intro y hy
    rw [← inner_self_eq_zero (𝕜 := ℂ), LinearMap.adjoint_inner_right]
    exact (Submodule.mem_orthogonal _ _).1 hy _ (LinearMap.mem_range_self _ _)
  refine ⟨x - (p.range.orthogonalProjectionOnto x : E), ⟨?_, ?_⟩, ?_⟩
  · rw [lap_zero_iff]
    obtain ⟨w, hw⟩ := (p.range.orthogonalProjectionOnto x).2
    refine ⟨?_, key _ (Submodule.sub_starProjection_mem_orthogonal x)⟩
    rw [map_sub, hx, ← hw, hdp']; simp
  · simp
  · rintro y ⟨hy, hxy⟩
    rw [lap_zero_iff] at hy
    have hmem : (x - (p.range.orthogonalProjectionOnto x : E)) - y ∈ p.range := by
      have := Submodule.sub_mem _ hxy (p.range.orthogonalProjectionOnto x).2
      convert this using 1; abel
    obtain ⟨w, hw⟩ := hmem
    have hz : p.adjoint (x - (p.range.orthogonalProjectionOnto x : E)) = 0 :=
      key _ (Submodule.sub_starProjection_mem_orthogonal x)
    have hpw : p.adjoint (p w) = 0 := by rw [hw, map_sub, hz, hy.2, sub_zero]
    have : p w = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← LinearMap.adjoint_inner_right, hpw, inner_zero_right]
    rw [this] at hw
    exact (sub_eq_zero.1 hw.symm).symm

open OMA.S_mo_387378 in
lemma dcomp_zero {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (Q : ∀ i, V i →ₗ[ℂ] V (i + 1)) (W : ∀ i, Submodule ℂ (V i))
    (hQ : ∀ i, Q (i + 1) ∘ₗ Q i = 0) (hW : ∀ i, W i ≤ (W (i + 1)).comap (Q i)) (i : ℕ) :
    compressedDiff Q W i ∘ₗ incomingDiff Q W i = 0 := by
  cases i with
  | zero => simp [incomingDiff]
  | succ i =>
    have key : ∀ z : V i, ((W (i + 1 + 1))ᗮ.orthogonalProjectionOnto
        (Q (i + 1) ((W (i + 1))ᗮ.orthogonalProjectionOnto (Q i z) : V (i + 1))) : V (i + 1 + 1))
        = 0 := by
      intro z
      rw [proj_eq_zero_of_mem]
      · rfl
      have hz : Q (i + 1) (Q i z) = 0 := by
        rw [← LinearMap.comp_apply, hQ]; rfl
      have := hW (i + 1) (sub_proj_mem (W (i + 1)) (Q i z))
      rw [Submodule.mem_comap, map_sub, hz, zero_sub, neg_mem_iff] at this
      exact this
    ext x
    simp only [incomingDiff, compressedDiff, LinearMap.comp_apply, Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe, LinearMap.zero_apply, ZeroMemClass.coe_zero]
    exact key _

open OMA.S_mo_387378 in
theorem sol_aux : type_of% @OMA.S_mo_387378.main := by
  intro V _ _ _ Q W hQ hW
  have hP : ∀ i (x : V i), x - ((W i)ᗮ.orthogonalProjectionOnto x : V i) ∈ W i :=
    fun i x => sub_proj_mem (W i) x
  have hc : ∀ i, IsCompl (W i) (W i)ᗮ := fun i => (W i).isCompl_orthogonal
  have h1 : ∀ i x, (W i).quotientEquivOfIsCompl (W i)ᗮ (hc i) ((W i).mkQ x) =
      (W i)ᗮ.orthogonalProjectionOnto x := by
    intro i x
    apply ((W i).quotientEquivOfIsCompl (W i)ᗮ (hc i)).symm.injective
    rw [LinearEquiv.symm_apply_apply, Submodule.quotientEquivOfIsCompl_symm_apply]
    simp only [Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    exact hP i x
  refine ⟨fun i => (W i).quotientEquivOfIsCompl (W i)ᗮ (hc i), h1, ?_, ?_,
    dcomp_zero Q W hQ hW, ?_⟩
  · intro i x
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      have := h1 i v
      simp only [Submodule.mkQ_apply] at this
      rw [Submodule.mapQ_apply, ← Submodule.mkQ_apply, h1, this]
      simp only [compressedDiff, LinearMap.comp_apply, Submodule.subtype_apply,
        ContinuousLinearMap.coe_coe]
      apply proj_eq_of_sub_mem
      rw [← map_sub]
      exact hW i (hP i v)
  · intro i y
    have hm : (Q i).adjoint (y : V (i + 1)) ∈ (W i)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [LinearMap.adjoint_inner_right]
      exact inner_eq_zero_symm.1 ((Submodule.mem_orthogonal' _ _).1 y.2 _ (hW i hu))
    have : (compressedDiff Q W i).adjoint y = ⟨_, hm⟩ := by
      apply ext_inner_right ℂ
      intro v
      rw [LinearMap.adjoint_inner_left]
      simp only [compressedDiff, LinearMap.comp_apply, Submodule.subtype_apply,
        ContinuousLinearMap.coe_coe]
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Submodule.coe_inner,
        LinearMap.adjoint_inner_left]
    rw [this]
  · intro i x hx
    exact hodge _ _ (dcomp_zero Q W hQ hW i) x hx

end OMA.P_mo_387378

theorem OMA.solution : type_of% @OMA.S_mo_387378.main := by
  exact OMA.P_mo_387378.sol_aux
