import OMAStatements.S_mo_432995

theorem OMA.solution : type_of% @OMA.S_mo_432995.main := by
  have even_bound (z : ℤ) (hz : z ≠ 0) (hd : (2 : ℤ) ∣ z) : 2 ≤ |z| := by
    obtain ⟨k, rfl⟩ := hd
    have hk : k ≠ 0 := by
      intro h
      exact hz (by simp [h])
    have hk_pos : 0 < |k| := abs_pos.mpr hk
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    omega
  constructor
  · intro x y hd hn
    by_cases hx : x = 0
    · have hy : y ≠ 0 := hn.resolve_left (fun h => h hx)
      subst x
      simpa using even_bound y hy (by simpa using hd)
    · by_cases hy : y = 0
      · subst y
        simpa using even_bound x hx (by simpa using hd)
      · have hx_pos : 0 < |x| := abs_pos.mpr hx
        have hy_pos : 0 < |y| := abs_pos.mpr hy
        omega
  · norm_num
