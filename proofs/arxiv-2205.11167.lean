import OMAStatements.S_arxiv_2205_11167
import Mathlib.Algebra.Order.Ring.Abs

open OMA.S_arxiv_2205_11167

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_11167.main := by
  intro x hx
  let k : ℤ := ⌊x / 2⌋
  let u : ℝ := x - 2 * (k : ℝ)
  have hkLower : (k : ℝ) ≤ x / 2 := Int.floor_le _
  have hkUpper : x / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have huLower : 0 ≤ u := by
    change 0 ≤ x - 2 * (k : ℝ)
    linarith only [hkLower]
  have huUpper : u < 2 := by
    change x - 2 * (k : ℝ) < 2
    linarith only [hkUpper]
  have horizontalSquare : (u - 1) ^ 2 ≤ (1 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith only [huLower]) (by linarith only [huUpper])
  have horizontalBound : ((u - 1) ^ 2 + 1) ^ 2 ≤ (2 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith only [sq_nonneg (u - 1)]) (by linarith only [horizontalSquare])
  have inside (v : ℝ) (hvLower : -2 ≤ v) (hvUpper : v ≤ 2) :
      ((u - 1) ^ 2 + 1) ^ 2 + v ^ 2 < 16 := by
    linarith only [horizontalBound, sq_le_sq' hvLower hvUpper]
  have exterior (s : SpinalSphere) (hs : s ∈ spinalSpheres) : s.Exterior u 0 0 := by
    simpa only [mul_zero, add_zero, u] using hx k s hs
  by_cases hu : u ≤ 1
  · have hB := exterior sphereB (by simp [spinalSpheres])
    have hInside := inside (2 * -u) (by linarith only [hu]) (by linarith only [huLower])
    norm_num [SpinalSphere.Exterior, sphereB] at hB
    linarith only [hB, hInside]
  · have huMiddle : 1 < u := lt_of_not_ge hu
    have hBInv := exterior sphereBInv (by simp [spinalSpheres])
    have hInside := inside (-4 + 2 * u) (by linarith only [huMiddle]) (by linarith only [huUpper])
    norm_num [SpinalSphere.Exterior, sphereBInv] at hBInv
    linarith only [hBInv, hInside]
