import OMAStatements.S_mo_197878

theorem OMA.solution : type_of% @OMA.S_mo_197878.main := by
  intro L r hr hL
  constructor
  · intro x hx
    let y := max r (min x (L - r))
    have hry : r ≤ y := le_max_left _ _
    have hyL : y ≤ L - r := max_le (by linarith) (min_le_right _ _)
    refine ⟨y, ⟨hr.trans hry, hyL.trans (by linarith)⟩, ?_, ?_⟩
    · intro z hz
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · have hx0 : 0 ≤ x := hx.1
      have hxL : x ≤ L := hx.2
      have hxy : x - r ≤ y := calc
        x - r ≤ min x (L - r) := le_min (by linarith) (by linarith)
        _ ≤ y := le_max_right _ _
      have hyx : y ≤ x + r :=
        max_le (by linarith) ((min_le_left x (L - r)).trans (by linarith))
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
  · intro y hy hball
    have hz : y - r ∈ Metric.closedBall y r := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith
    have hleft : 0 ≤ y - r := (hball hz).1
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hy.1]
    linarith
