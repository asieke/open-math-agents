import OMAStatements.S_mo_203065

open OMA.S_mo_203065

def Rmat : G → M := fun g =>
  match g with
  | (false, false) => 1
  | (true, false) => !![0, 1; 1, 0]
  | (false, true) => !![1, 0; 0, -1]
  | (true, true) => !![0, -1; 1, 0]

theorem OMA.solution : type_of% @OMA.S_mo_203065.main := by
  refine ⟨Rmat, rfl, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    cases a <;> cases b <;>
    · rw [Matrix.isUnit_iff_isUnit_det]
      simp [Rmat, Matrix.det_fin_two]
  · rintro ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
    first
    | (refine ⟨1, by norm_num, ?_⟩
       ext i j
       fin_cases i <;> fin_cases j <;> simp [Rmat, mul, Matrix.mul_apply, Fin.sum_univ_two]
       done)
    | (refine ⟨-1, by norm_num, ?_⟩
       ext i j
       fin_cases i <;> fin_cases j <;> simp [Rmat, mul, Matrix.mul_apply, Fin.sum_univ_two]
       done)
  · rintro ⟨s, hs, h⟩
    have h1 := h (true, false) (false, true)
    have h2 := h (false, true) (true, false)
    have e1 := congrFun (congrFun h1 1) 0
    have e2 := congrFun (congrFun h2 1) 0
    simp [Rmat, mul, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2
    have h3 := hs (true, true)
    apply h3
    have h5 : s (true, true) = s (true, false) * s (false, true) := by linear_combination -e1
    have h4 : s (true, true) = - (s (true, false) * s (false, true)) := by linear_combination -e2
    rw [h5] at h4 ⊢
    have h6 : s (true, false) * s (false, true) = 0 := by linear_combination h4 / 2
    rw [h6]
