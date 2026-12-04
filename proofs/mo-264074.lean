import OMAStatements.S_mo_264074

open scoped BigOperators
open Matrix

namespace OMA.Mo264074

def rotation (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, 0, b, 0;
     0, a, 0, b;
     -b, 0, a, 0;
     0, -b, 0, a]

def dataMatrix (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, 0, -b, 0;
     0, a, 0, -b;
     0, 0, 0, 0;
     0, 0, 0, 0]

def singularValues : Fin 4 → ℝ := ![1, 1, 0, 0]

lemma rotation_orthogonal (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (rotation a b)ᵀ * rotation a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Fin.ext_iff,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;>
    nlinarith only [hab]

lemma dataMatrix_eq (a b : ℝ) :
    dataMatrix a b =
      1 * (Matrix.of fun (r j : Fin 4) => if r.val = j.val then singularValues j else 0) *
        (rotation a b)ᵀ := by
  rw [one_mul]
  have hdiag :
      (Matrix.of fun (r j : Fin 4) => if r.val = j.val then singularValues j else 0) =
        Matrix.diagonal singularValues := by
    ext r j
    by_cases h : r = j
    · subst j
      simp
    · have hv : r.val ≠ j.val := fun he => h (Fin.ext he)
      simp [h, hv]
  rw [hdiag]
  ext i j
  rw [Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [dataMatrix, singularValues, rotation]

lemma leading_independent (a b : ℝ) (ha : a ≠ 0) (h : 2 ≤ 4) :
    LinearIndependent ℝ (fun j : Fin 2 => (dataMatrix a b).col (Fin.castLE h j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hzero := congrFun hg (0 : Fin 4)
  have hone := congrFun hg (1 : Fin 4)
  change g 0 * a + g 1 * 0 = 0 at hzero
  change g 0 * 0 + g 1 * a = 0 at hone
  simp only [mul_zero, add_zero, zero_add] at hzero hone
  fin_cases i
  · exact (mul_eq_zero.mp hzero).resolve_right ha
  · exact (mul_eq_zero.mp hone).resolve_right ha

lemma columns_in_span (a b : ℝ) (ha : a ≠ 0) (h : 2 ≤ 4) (j : Fin 4) :
    (dataMatrix a b).col j ∈ Submodule.span ℝ
      (Set.range fun l : Fin 2 => (dataMatrix a b).col (Fin.castLE h l)) := by
  have hzero : (dataMatrix a b).col 0 ∈ Submodule.span ℝ
      (Set.range fun l : Fin 2 => (dataMatrix a b).col (Fin.castLE h l)) :=
    Submodule.subset_span ⟨0, rfl⟩
  have hone : (dataMatrix a b).col 1 ∈ Submodule.span ℝ
      (Set.range fun l : Fin 2 => (dataMatrix a b).col (Fin.castLE h l)) :=
    Submodule.subset_span ⟨1, rfl⟩
  have hscale : -b / a * a = -b := div_mul_cancel₀ _ ha
  have htwo : (dataMatrix a b).col 2 = (-b / a) • (dataMatrix a b).col 0 := by
    funext r
    fin_cases r <;> simp [Matrix.col, dataMatrix, Pi.smul_apply, smul_eq_mul, hscale]
  have hthree : (dataMatrix a b).col 3 = (-b / a) • (dataMatrix a b).col 1 := by
    funext r
    fin_cases r <;> simp [Matrix.col, dataMatrix, Pi.smul_apply, smul_eq_mul, hscale]
  fin_cases j
  · exact hzero
  · exact hone
  · exact htwo ▸ Submodule.smul_mem _ _ hzero
  · exact hthree ▸ Submodule.smul_mem _ _ hone

lemma trailing_energy (a b : ℝ) (i : Fin 2) (h : 2 ≤ 4) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin 4 => 1 ≤ r.val),
      (rotation a b (Equiv.swap (Fin.castLE h i) 1 r) (if i = 0 then 3 else 2)) ^ 2) = a ^ 2 := by
  rw [Finset.sum_filter, Fin.sum_univ_four]
  fin_cases i
  · change 0 + 0 ^ 2 + 0 ^ 2 + a ^ 2 = a ^ 2
    simp
  · change 0 + 0 ^ 2 + a ^ 2 + 0 ^ 2 = a ^ 2
    simp

end OMA.Mo264074

open OMA.Mo264074

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264074.main) := by
  intro H
  obtain ⟨c, hc, hc_bound⟩ := H 4 4 2 (by norm_num) (by norm_num) (by norm_num)
  let a : ℝ := min c 1 / 2
  have ha : 0 < a := div_pos (lt_min hc zero_lt_one) (by norm_num)
  have hac : a < c := by
    have := min_le_left c 1
    dsimp [a]
    linarith
  have ha1 : a ≤ 1 := by
    have := min_le_right c 1
    dsimp [a]
    linarith
  have hb_sq : 0 ≤ 1 - a ^ 2 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  let b := Real.sqrt (1 - a ^ 2)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [b]
    rw [Real.sq_sqrt hb_sq]
    linarith
  have hanti : Antitone singularValues := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.le_iff_val_le_val] at hij <;> norm_num [singularValues]
  have hnneg : ∀ j, 0 ≤ singularValues j := by
    intro j
    fin_cases j <;> norm_num [singularValues]
  have hpos : ∀ j, 0 < singularValues j ↔ j.val < 2 := by
    intro j
    fin_cases j <;> norm_num [singularValues]
  obtain ⟨i, hi⟩ := hc_bound (dataMatrix a b) 1 (rotation a b) singularValues
    (by simp) (rotation_orthogonal a b hab) hanti hnneg hpos
    (dataMatrix_eq a b) (leading_independent a b ha.ne' _) (columns_in_span a b ha.ne' _)
  have hsquare : a ^ 2 < c ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hac) (add_pos hc ha)]
  -- Test the coordinate paired with the leading row omitted from the trailing block.
  let t : Fin 4 := if i = 0 then 3 else 2
  let x : Fin 4 → ℝ := fun j => if j = t then 1 else 0
  have ht : t ≠ 0 := by
    dsimp [t]
    split <;> decide +kernel
  have hx : ∀ j : Fin 4, j.val < 2 - 1 → x j = 0 := by
    intro j hj
    have hj0 : j = 0 := Fin.ext (by omega)
    subst j
    exact if_neg (Ne.symm ht)
  have hx_sq (j : Fin 4) : x j ^ 2 = if j = t then 1 else 0 := by
    by_cases h : j = t <;> simp [x, h]
  have hcol (r : Fin 4) : ∑ j, rotation a b r j * x j = rotation a b r t := by
    simp [x, mul_ite]
  have hb := hi x hx
  simp only [hx_sq, hcol, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one] at hb
  exact (not_le_of_gt hsquare) (hb.trans_eq (trailing_energy a b i (by decide +kernel)))
