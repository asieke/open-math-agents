import OMAStatements.S_mo_275590

theorem OMA.solution : type_of% @OMA.S_mo_275590.main := by
  refine ⟨(contDiff_fst.pow 2).add (contDiff_snd.pow 2), ?_, ?_⟩
  · intro x y
    constructor
    · simpa using ((hasDerivAt_id' x).fun_pow 2).add_const (y ^ 2)
    · simpa using ((hasDerivAt_id' y).fun_pow 2).const_add (x ^ 2)
  · intro x y r hr hcircle
    by_cases hx : 2 * x = 0
    · right
      intro hy
      have hx0 : x = 0 := (mul_eq_zero.mp hx).resolve_left (by norm_num)
      have hy0 : y = 0 := (mul_eq_zero.mp hy).resolve_left (by norm_num)
      exact (pow_pos hr 2).ne (by simpa [hx0, hy0] using hcircle)
    · exact Or.inl hx
