import OMAStatements.S_mo_365760
import Mathlib.GroupTheory.CoprodI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_365760

/-- Nonzero integer vectors. -/
abbrev NZV : Type := {p : ℤ × ℤ // p ≠ (0, 0)}

def actFun (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : NZV) : NZV :=
  ⟨((g 0 0) * v.1.1 + (g 0 1) * v.1.2, (g 1 0) * v.1.1 + (g 1 1) * v.1.2), by
    have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := Matrix.SpecialLinearGroup.det_coe g
      rw [Matrix.det_fin_two] at this
      exact this
    intro h
    have h1 : g 0 0 * v.1.1 + g 0 1 * v.1.2 = 0 := congrArg Prod.fst h
    have h2 : g 1 0 * v.1.1 + g 1 1 * v.1.2 = 0 := congrArg Prod.snd h
    have hx : v.1.1 = 0 := by
      have : (g 0 0 * g 1 1 - g 0 1 * g 1 0) * v.1.1 = 0 := by linear_combination g 1 1 * h1 - g 0 1 * h2
      rw [hd] at this; simpa using this
    have hy : v.1.2 = 0 := by
      have : (g 0 0 * g 1 1 - g 0 1 * g 1 0) * v.1.2 = 0 := by linear_combination g 0 0 * h2 - g 1 0 * h1
      rw [hd] at this; simpa using this
    exact v.2 (Prod.ext hx hy)⟩

instance : MulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) NZV where
  smul := actFun
  one_smul v := by
    apply Subtype.ext
    simp [HSMul.hSMul, SMul.smul, actFun]
  mul_smul g h v := by
    apply Subtype.ext
    simp [HSMul.hSMul, SMul.smul, actFun, Matrix.mul_apply, Fin.sum_univ_two]
    constructor <;> ring

theorem smul_def (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : NZV) :
    (g • v).1 = ((g 0 0) * v.1.1 + (g 0 1) * v.1.2, (g 1 0) * v.1.1 + (g 1 1) * v.1.2) := rfl

def X0 : Set NZV := {v | v.1.2 = 0 ∨ (v.1.1 - v.1.2) * v.1.2 > 0}
def Y0 : Set NZV := {v | v.1.2 ≠ 0 ∧ (v.1.1 + v.1.2) * v.1.2 ≤ 0}
def X1 : Set NZV := {v | (v.1.2 - v.1.1) * v.1.1 ≥ 0}
def Y1 : Set NZV := {v | (v.1.1 + v.1.2) * v.1.1 < 0}

theorem A_smul (v : NZV) : (A • v).1 = (v.1.1 + 2 * v.1.2, v.1.2) := by
  rw [smul_def]; simp [A]

theorem B_smul (v : NZV) : (B • v).1 = (v.1.1, 2 * v.1.1 + v.1.2) := by
  rw [smul_def]; simp [B]

theorem Ainv_smul (v : NZV) : (A⁻¹ • v).1 = (v.1.1 - 2 * v.1.2, v.1.2) := by
  have h : ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -2; 0, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_inv]
    rw [Matrix.adjugate_fin_two]
    simp [A]
  rw [smul_def, h]; simp [sub_eq_add_neg, mul_comm]

theorem Binv_smul (v : NZV) : (B⁻¹ • v).1 = (v.1.1, v.1.2 - 2 * v.1.1) := by
  have h : ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -2, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_inv]
    rw [Matrix.adjugate_fin_two]
    simp [B]
  rw [smul_def, h]; simp [sub_eq_add_neg]; ring

theorem nz (x y : ℤ) (hv : (x, y) ≠ (0, 0)) : 0 < x * x + y * y := by
  by_contra h
  apply hv
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  simp [hx, hy]

theorem mX0 (x y : ℤ) (hv : (x, y) ≠ (0, 0)) :
    (⟨(x, y), hv⟩ : NZV) ∈ X0 ↔ (y = 0 ∨ (x - y) * y > 0) := Iff.rfl
theorem mY0 (x y : ℤ) (hv : (x, y) ≠ (0, 0)) :
    (⟨(x, y), hv⟩ : NZV) ∈ Y0 ↔ (y ≠ 0 ∧ (x + y) * y ≤ 0) := Iff.rfl
theorem mX1 (x y : ℤ) (hv : (x, y) ≠ (0, 0)) :
    (⟨(x, y), hv⟩ : NZV) ∈ X1 ↔ ((y - x) * x ≥ 0) := Iff.rfl
theorem mY1 (x y : ℤ) (hv : (x, y) ≠ (0, 0)) :
    (⟨(x, y), hv⟩ : NZV) ∈ Y1 ↔ ((x + y) * x < 0) := Iff.rfl

theorem d01 : Disjoint X0 X1 := by
  rw [Set.disjoint_left]
  rintro ⟨⟨x, y⟩, hv⟩ h1 h2
  have := nz x y hv
  rw [mX0] at h1
  rw [mX1] at h2
  rcases h1 with h1 | h1
  · subst h1; nlinarith
  · nlinarith

theorem e01 : Disjoint Y0 Y1 := by
  rw [Set.disjoint_left]
  rintro ⟨⟨x, y⟩, hv⟩ h1 h2
  rw [mY0] at h1
  rw [mY1] at h2
  nlinarith [h1.2, sq_nonneg (x + y)]

theorem f00 : Disjoint X0 Y0 := by
  rw [Set.disjoint_left]
  rintro ⟨⟨x, y⟩, hv⟩ h1 h2
  rw [mX0] at h1
  rw [mY0] at h2
  rcases h1 with h1 | h1
  · exact h2.1 h1
  · nlinarith [h2.2, sq_nonneg y]

theorem f01 : Disjoint X0 Y1 := by
  rw [Set.disjoint_left]
  rintro ⟨⟨x, y⟩, hv⟩ h1 h2
  rw [mX0] at h1
  rw [mY1] at h2
  rcases h1 with h1 | h1
  · subst h1; nlinarith [mul_self_nonneg x]
  · nlinarith [sq_nonneg x, sq_nonneg y]

theorem f10 : Disjoint X1 Y0 := by
  rw [Set.disjoint_left]
  rintro ⟨⟨x, y⟩, hv⟩ h1 h2
  rw [mX1] at h1
  rw [mY0] at h2
  nlinarith [h2.2, sq_nonneg y, sq_nonneg x, h2.1, sq_pos_of_ne_zero h2.1]

theorem f11 : Disjoint X1 Y1 := by
  rw [Set.disjoint_left]
  rintro ⟨⟨x, y⟩, hv⟩ h1 h2
  rw [mX1] at h1
  rw [mY1] at h2
  nlinarith [sq_nonneg x, sq_nonneg y]

theorem pp : Function.Injective (FreeGroup.lift ![A, B]) := by
  refine FreeGroup.injective_lift_of_ping_pong (α := NZV) ![A, B] ![X0, X1] ![Y0, Y1] ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact ⟨⟨(1, 0), by simp⟩, Or.inl rfl⟩
    · exact ⟨⟨(0, 1), by simp⟩, (show (⟨(0, 1), _⟩ : NZV) ∈ X1 from (mX1 0 1 _).2 (by norm_num))⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact d01
    · exact d01.symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact e01
    · exact e01.symm
  · intro i j
    fin_cases i <;> fin_cases j
    · exact f00
    · exact f01
    · exact f10
    · exact f11
  · intro i
    fin_cases i
    · rintro w ⟨v, hv, rfl⟩
      have hv' : ¬ (v.1.2 ≠ 0 ∧ (v.1.1 + v.1.2) * v.1.2 ≤ 0) := hv
      show (A • v).1.2 = 0 ∨ ((A • v).1.1 - (A • v).1.2) * (A • v).1.2 > 0
      rw [A_smul]
      simp only
      by_cases h : v.1.2 = 0
      · exact Or.inl h
      · right
        have : (v.1.1 + v.1.2) * v.1.2 > 0 := by
          by_contra hc; exact hv' ⟨h, not_lt.mp hc⟩
        nlinarith
    · rintro w ⟨v, hv, rfl⟩
      have hv' : ¬ ((v.1.1 + v.1.2) * v.1.1 < 0) := hv
      show ((B • v).1.2 - (B • v).1.1) * (B • v).1.1 ≥ 0
      rw [B_smul]
      simp only
      nlinarith [not_lt.mp hv']
  · intro i
    fin_cases i
    · rintro w ⟨v, hv, rfl⟩
      have hv' : ¬ (v.1.2 = 0 ∨ (v.1.1 - v.1.2) * v.1.2 > 0) := hv
      show (A⁻¹ • v).1.2 ≠ 0 ∧ ((A⁻¹ • v).1.1 + (A⁻¹ • v).1.2) * (A⁻¹ • v).1.2 ≤ 0
      rw [Ainv_smul]
      simp only
      push Not at hv'
      refine ⟨hv'.1, ?_⟩
      nlinarith [hv'.2]
    · rintro w ⟨v, hv, rfl⟩
      have hv' : ¬ (((v.1.2 - v.1.1) * v.1.1 ≥ 0)) := hv
      show ((B⁻¹ • v).1.1 + (B⁻¹ • v).1.2) * (B⁻¹ • v).1.1 < 0
      rw [Binv_smul]
      simp only
      nlinarith [not_le.mp hv']

end OMA.S_mo_365760

theorem OMA.solution : type_of% @OMA.S_mo_365760.main := by
  exact OMA.S_mo_365760.pp
