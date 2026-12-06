import OMAStatements.S_mo_363689

open OMA.S_mo_363689 WeierstrassCurve WeierstrassCurve.Affine

lemma OMA.S_mo_363689.ns (x y : ℚ)
    (h : y ^ 2 + 1 * x * y + 0 * y = x ^ 3 + (-1) * x ^ 2 + 8 * x + (-6))
    (h2 : y ≠ -y - 1 * x - 0) : W.toAffine.Nonsingular x y :=
  (nonsingular_iff x y).2 ⟨(equation_iff x y).2 h, Or.inr h2⟩

lemma OMA.S_mo_363689.ns' (x y : ℚ)
    (h : y ^ 2 + 1 * x * y + 0 * y = x ^ 3 + (-1) * x ^ 2 + 8 * x + (-6))
    (h2 : 1 * y ≠ 3 * x ^ 2 + 2 * (-1) * x + 8) : W.toAffine.Nonsingular x y :=
  (nonsingular_iff x y).2 ⟨(equation_iff x y).2 h, Or.inl h2⟩

theorem OMA.solution : type_of% @OMA.S_mo_363689.main := by
  refine ⟨?_, ns' _ _ (by norm_num) (by norm_num), ns _ _ (by norm_num) (by norm_num),
    ns _ _ (by norm_num) (by norm_num), ns _ _ (by norm_num) (by norm_num),
    ns _ _ (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  · exact Point.add_of_Y_eq rfl (by simp [W, negY]; norm_num)
  all_goals
    rw [Point.add_of_X_ne (by norm_num)]
    simp only [Point.some.injEq]
    constructor <;>
    · simp only [addX, addY, negAddY, negY, Affine.slope, W]
      norm_num
