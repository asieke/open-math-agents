import OMAStatements.S_arxiv_2607_08473

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08473.main := by
  intro x y z hx0 hy0 hz0 hx1 hy1 hz1
  have hx' : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hy' : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hz' : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  let edge₂ : ℂ :=
    (1 / (1 - x) ^ 2) * ((x - 1) / x) * (1 / (1 - y)) *
      ((y - 1) ^ 2 / y ^ 2) * (1 / (1 - z) ^ 2) * ((z - 1) / z)
  let edge₃ : ℂ := x * ((x - 1) / x) * (1 / (1 - y)) * z * ((z - 1) / z)
  have hthird : edge₃ = (x - 1) * (z - 1) / (1 - y) := by
    dsimp [edge₃]
    field_simp [hx0, hz0, hy']
  have hthird_iff : edge₃ = 1 ↔ x * z - x + y - z = 0 := by
    rw [hthird, div_eq_iff hy', one_mul]
    constructor <;> intro h <;> linear_combination h
  have hproduct : edge₂ * edge₃ * (x * y ^ 2 * z) = 1 := by
    rw [hthird]
    dsimp [edge₂]
    field_simp [hx0, hy0, hz0, hx', hy', hz']
    ring
  change ((x * y ^ 2 * z = 1 ∧ edge₂ = 1 ∧ edge₃ = 1) ↔ _) ∧ _
  constructor
  · constructor
    · rintro ⟨hfirst, _, hthird_eq⟩
      exact ⟨hfirst, hthird_iff.mp hthird_eq⟩
    · rintro ⟨hfirst, hlinear⟩
      have hthird_eq : edge₃ = 1 := hthird_iff.mpr hlinear
      exact ⟨hfirst, by simpa [hfirst, hthird_eq] using hproduct, hthird_eq⟩
  · intro hfirst hlinear a b hleft hmiddle hright
    by_cases ha : a = 0
    · exact ⟨ha, by simpa [ha] using hmiddle⟩
    · exfalso
      have hleft' : (a * z) * (y - 2 * x * (z - 1)) = 0 := by
        linear_combination hleft - (z - 1) * hmiddle
      have hright' : (a * x) * (y - 2 * z * (x - 1)) = 0 := by
        linear_combination hright - (x - 1) * hmiddle
      have hyx : y = 2 * x * (z - 1) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hleft').resolve_left (mul_ne_zero ha hz0))
      have hyz : y = 2 * z * (x - 1) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hright').resolve_left (mul_ne_zero ha hx0))
      have hxz : x = z := by
        linear_combination (1 / 2 : ℂ) * (hyx - hyz)
      rw [← hxz] at hfirst hlinear hyx
      have hfactor : x * (3 * x - 4) = 0 := by
        linear_combination hlinear - hyx
      have hxlin : 3 * x - 4 = 0 := (mul_eq_zero.mp hfactor).resolve_left hx0
      have hxval : x = (4 : ℂ) / 3 := by
        linear_combination (1 / 3 : ℂ) * hxlin
      have hyval : y = (8 : ℂ) / 9 := by
        rw [hxval] at hyx
        norm_num at hyx
        exact hyx
      rw [hxval, hyval] at hfirst
      norm_num at hfirst
