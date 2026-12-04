import OMAStatements.S_arxiv_2109_07887
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07887.main := by
  intro V _ _ J R complex skew₁ _ bianchi kahler₁ kahler₂
  have curvature_eq (x y : V) :
      R x (J x) y (J y) = R x y x y + R x (J y) x (J y) := by
    have h₁ := kahler₁ x (J y) x (J y)
    simp only [complex, map_neg, LinearMap.neg_apply] at h₁
    have h₂ := bianchi x (J x) y (J y)
    rw [skew₁ y x (J x) (J y), kahler₂ x y x y] at h₂
    linarith
  have vanishes (x y : V) (h : ∃ a : ℝ, y = a • x) : R x y x y = 0 := by
    obtain ⟨a, rfl⟩ := h
    have hdiag : R x x x (a • x) = 0 := by
      linarith [skew₁ x x x (a • x)]
    rw [(R x).map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hdiag, smul_zero]
  have nonpos (h : ∀ x y, x ≠ 0 → (¬ ∃ a : ℝ, y = a • x) → R x y x y ≤ 0)
      {x y : V} (hx : x ≠ 0) : R x y x y ≤ 0 := by
    by_cases hm : ∃ a : ℝ, y = a • x
    · rw [vanishes x y hm]
    · exact h x y hx hm
  have J_not_multiple (x y : V) (hy : y ≠ 0) (hm : ∃ a : ℝ, y = a • x) :
      ¬ ∃ b : ℝ, J y = b • x := by
    rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := hm
    have ha₀ : a ≠ 0 := by
      intro h
      apply hy
      simp [ha, h]
    have hxy : x = a⁻¹ • y := by
      rw [ha, smul_smul, inv_mul_cancel₀ ha₀, one_smul]
    let c := b * a⁻¹
    have he : J y = c • y := by
      calc
        J y = b • x := hb
        _ = b • (a⁻¹ • y) := congrArg (fun z : V => b • z) hxy
        _ = c • y := smul_smul _ _ _
    have he₂ : (c * c) • y = -y := by
      calc
        (c * c) • y = J (c • y) := by rw [J.map_smul, he, smul_smul]
        _ = J (J y) := congrArg J he.symm
        _ = -y := complex y
    have hz : (c * c + 1) • y = 0 := by
      rw [add_smul, one_smul, he₂, neg_add_cancel]
    have hn : c * c + 1 = 0 := (smul_eq_zero.mp hz).resolve_right hy
    linarith [mul_self_nonneg c]
  constructor
  · intro h x y hx _
    rw [curvature_eq]
    exact add_nonpos (nonpos h hx) (nonpos h hx)
  · intro h x y hx hy
    rw [curvature_eq]
    by_cases hm : ∃ a : ℝ, y = a • x
    · rw [vanishes x y hm, zero_add]
      exact h x (J y) hx (J_not_multiple x y hy hm)
    · have h₀ : ∀ u v, u ≠ 0 → (¬ ∃ a : ℝ, v = a • u) → R u v u v ≤ 0 :=
        fun u v hu hv => (h u v hu hv).le
      exact add_neg_of_neg_of_nonpos (h x y hx hm) (nonpos h₀ hx)
