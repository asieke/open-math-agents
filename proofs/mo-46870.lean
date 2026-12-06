import OMAStatements.S_mo_46870

namespace OMA.S_mo_46870

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def shiftL (T : H →ₗ.[ℂ] H) : T.domain →ₗ[ℂ] H :=
  T.toFun + Complex.I • T.domain.subtype

theorem shiftL_apply (T : H →ₗ.[ℂ] H) (u : T.domain) : shiftL T u = shift T u := rfl

theorem shift_norm_sq (T : H →ₗ.[ℂ] H)
    (hs : ∀ u v : T.domain, ⟪T u, (v : H)⟫_ℂ = ⟪(u : H), T v⟫_ℂ) (u : T.domain) :
    ‖shift T u‖ ^ 2 = ‖(u : H)‖ ^ 2 + ‖T u‖ ^ 2 := by
  have h1 : ⟪T u, (u : H)⟫_ℂ = ⟪(u : H), T u⟫_ℂ := hs u u
  have h2 : (starRingEnd ℂ) ⟪T u, (u : H)⟫_ℂ = ⟪(u : H), T u⟫_ℂ := inner_conj_symm _ _
  have h3 : (starRingEnd ℂ) ⟪T u, (u : H)⟫_ℂ = ⟪T u, (u : H)⟫_ℂ := by rw [h2, h1]
  have him : (⟪T u, (u : H)⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp h3
  unfold shift
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul]
  have : RCLike.re (Complex.I * ⟪T u, (u : H)⟫_ℂ) = 0 := by simp [him]
  rw [this]
  simp
  ring

theorem solution_aux : type_of% @OMA.S_mo_46870.main := by
  intro E _ _ _ T hcl hs hd
  have hn := shift_norm_sq T hs
  have hd' : DenseRange (shiftL T) := hd
  have hbound : ∀ u : T.domain, ‖T.domain.subtype u‖ ≤ 1 * ‖shiftL T u‖ := by
    intro u
    rw [one_mul, shiftL_apply]
    show ‖(u : E)‖ ≤ _
    have h := hn u
    have : ‖(u : E)‖ ^ 2 ≤ ‖shift T u‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ‖T u‖]
    by_contra hlt
    push Not at hlt
    nlinarith [norm_nonneg (shift T u), norm_nonneg (u : E)]
  have hdense : DenseRange (shiftL T) := hd'
  set R : E →L[ℂ] E := (T.domain.subtype).extendOfNorm (shiftL T) with hR
  have hRu : ∀ u : T.domain, R (shift T u) = (u : E) := by
    intro u
    have := LinearMap.extendOfNorm_eq (f := T.domain.subtype) (e := shiftL T) hdense ⟨1, hbound⟩ u
    simpa [hR, shiftL_apply] using this
  refine ⟨⟨R, hRu, ?_⟩, ?_⟩
  · set S : Set E := {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1} with hS
    have hsub1 : S ⊆ R '' Metric.ball 0 1 := by
      rintro x ⟨u, rfl, hu⟩
      refine ⟨shift T u, ?_, hRu u⟩
      rw [mem_ball_zero_iff]
      by_contra hlt
      push Not at hlt
      have := hn u
      nlinarith [norm_nonneg (shift T u)]
    have hsub2 : R '' (Metric.ball 0 1 ∩ Set.range (shiftL T)) ⊆ S := by
      rintro _ ⟨y, ⟨hy, ⟨u, rfl⟩⟩, rfl⟩
      refine ⟨u, ?_, ?_⟩
      · exact (hRu u).symm
      · rw [mem_ball_zero_iff] at hy
        rw [← hn u]
        have h0 : 0 ≤ ‖shift T u‖ := norm_nonneg _
        have : ‖shiftL T u‖ = ‖shift T u‖ := rfl
        nlinarith
    have hcl : closure S = closure (R '' Metric.ball 0 1) := by
      apply Set.Subset.antisymm
      · exact closure_mono hsub1
      · apply closure_minimal _ isClosed_closure
        rintro _ ⟨y, hy, rfl⟩
        have h1 : y ∈ closure (Metric.ball (0 : E) 1 ∩ Set.range (shiftL T)) :=
          Dense.open_subset_closure_inter hdense Metric.isOpen_ball hy
        have h2 : R y ∈ closure (R '' (Metric.ball (0 : E) 1 ∩ Set.range (shiftL T))) :=
          image_closure_subset_closure_image R.continuous ⟨y, h1, rfl⟩
        exact closure_mono hsub2 h2
    refine Iff.trans (isCompactOperator_iff_isCompact_closure_image_ball (R : E →ₗ[ℂ] E) one_pos) ?_
    show IsCompact (closure (R '' Metric.ball (0 : E) 1)) ↔ _
    rw [← hcl, isCompact_iff_totallyBounded_isComplete, totallyBounded_closure]
    exact ⟨fun h => h.1, fun h => ⟨h, isClosed_closure.isComplete⟩⟩
  · intro A C hAC u
    have hmaps : Set.MapsTo (fun p : E × E => (A p.1, A p.2 + C p.1)) (T.graph : Set (E × E))
        (T.graph : Set (E × E)) := by
      rintro ⟨x, y⟩ hxy
      obtain ⟨w, hw⟩ := (LinearPMap.mem_graph_iff T).1 hxy
      obtain ⟨v, hv1, hv2⟩ := hAC w
      show (A x, A y + C x) ∈ T.graph
      rw [LinearPMap.mem_graph_iff]
      refine ⟨v, ?_⟩
      simp only [Prod.mk.injEq] at hw ⊢
      refine ⟨by rw [hv1, hw.1], ?_⟩
      rw [hv2, hw.2, hw.1]
    have hcont : Continuous (fun p : E × E => (A p.1, A p.2 + C p.1)) := by fun_prop
    have hm := hmaps.closure hcont
    have hg : (T.closure.graph : Set (E × E)) = closure (T.graph : Set (E × E)) := by
      rw [← hcl.graph_closure_eq_closure_graph]; rfl
    have hu : ((u : E), T.closure u) ∈ (T.closure.graph : Set (E × E)) := T.closure.mem_graph u
    rw [hg] at hu
    have hu2 := hm hu
    rw [← hg] at hu2
    obtain ⟨v, hv⟩ := (LinearPMap.mem_graph_iff _).1 hu2
    simp only [Prod.mk.injEq] at hv
    exact ⟨v, hv.1, hv.2⟩

end OMA.S_mo_46870

theorem OMA.solution : type_of% @OMA.S_mo_46870.main := by
  exact OMA.S_mo_46870.solution_aux
