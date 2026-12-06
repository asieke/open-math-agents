import OMAStatements.S_mo_392069

theorem OMA.solution : type_of% @OMA.S_mo_392069.main := by
  intro E
  let e0 : E := EuclideanSpace.single 0 1
  let e1 : E := EuclideanSpace.single 1 1
  have h0 : ‖e0‖ = 1 := by
    show ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ = 1
    rw [PiLp.norm_single]; simp
  have h1 : ‖e1‖ = 1 := by
    show ‖EuclideanSpace.single (1 : Fin 4) (1 : ℝ)‖ = 1
    rw [PiLp.norm_single]; simp
  have hne : e1 ≠ 0 := by intro h; rw [h] at h1; simp at h1
  have hmem : e0 ∈ (Submodule.span ℝ {e1})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    show inner ℝ (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 0
    rw [EuclideanSpace.inner_single_left]; simp
  refine ⟨Submodule.reflection (Submodule.span ℝ {e1})ᗮ, ⟨e0, by simpa using h0⟩, ⟨e1, by simpa using h1⟩, ?_, ?_, ?_, ?_⟩
  · exact (Submodule.reflection_eq_self_iff _).2 hmem
  · show Submodule.reflection (Submodule.span ℝ {e1})ᗮ (-e0) = -e0
    have hf := (Submodule.reflection_eq_self_iff (K := (Submodule.span ℝ {e1})ᗮ) e0).2 hmem
    have hm := (Submodule.reflection (Submodule.span ℝ {e1})ᗮ).toLinearEquiv.map_neg e0
    exact hm.trans (congrArg Neg.neg hf)
  · exact Submodule.reflection_orthogonalComplement_singleton_eq_neg e1
  · intro h
    change -e1 = e1 at h
    have h2 : (2 : ℝ) • e1 = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel e1
    rcases smul_eq_zero.1 h2 with h3 | h3
    · norm_num at h3
    · exact hne h3
