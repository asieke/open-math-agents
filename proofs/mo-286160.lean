import OMAStatements.S_mo_286160

open OMA.S_mo_286160

theorem OMA.solution : type_of% @OMA.S_mo_286160.main := by
  intro h hh
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hh
  have neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num
  have clip_one : clip 1 = 1 := by
    rw [clip, min_self, max_eq_right neg_one_le_one]
  have clip_neg_one : clip (-1) = -1 := by
    rw [clip, min_eq_right neg_one_le_one, max_self]
  have upper_floor : -1 ≤ 1 + h := by linarith
  have lower_ceiling : -1 + h < 1 := by linarith
  rw [clip_one, clip_neg_one]
  by_cases hneg : h < 0
  · have upper_lt : 1 + h < 1 := by linarith
    have lower_lt : -1 + h < -1 := by linarith
    simp only [clip, clipSlope, min_eq_right upper_lt.le, max_eq_right upper_floor,
      min_eq_right lower_ceiling.le, max_eq_left lower_lt.le,
      if_neg (not_lt_of_ge upper_floor), if_pos upper_lt, if_pos lower_lt]
    constructor <;> ring
  · have hnonneg : 0 ≤ h := le_of_not_gt hneg
    have upper_ge : 1 ≤ 1 + h := by linarith
    have lower_ge : -1 ≤ -1 + h := by linarith
    simp only [clip, clipSlope, min_eq_left upper_ge, max_eq_right neg_one_le_one,
      min_eq_right lower_ceiling.le, max_eq_right lower_ge,
      if_neg (not_lt_of_ge upper_floor), if_neg (not_lt_of_ge upper_ge),
      if_neg (not_lt_of_ge lower_ge), if_pos lower_ceiling]
    constructor <;> ring
