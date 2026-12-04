import OMAStatements.S_mo_417156

theorem OMA.solution : type_of% @OMA.S_mo_417156.main := by
  intro x y t dx dy hx hy hpos
  dsimp only
  have hsum : HasDerivAt (fun s => (x s)^2 + (y s)^2)
      (2 * x t * dx + 2 * y t * dy) t := by
    simpa using (hx.fun_pow 2).fun_add (hy.fun_pow 2)
  have hr := hsum.sqrt hpos.ne'
  have hr_ne : Real.sqrt ((x t)^2 + (y t)^2) ≠ 0 :=
    (Real.sqrt_pos_of_pos hpos).ne'
  refine ⟨hx.fun_div hr hr_ne, hy.fun_div hr hr_ne, ?_⟩
  rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']
