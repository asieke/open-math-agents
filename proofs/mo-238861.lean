import OMAStatements.S_mo_238861

theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  constructor
  · intro x y
    calc
      (f x * g y - f y * g x) / (x - y) =
          -(f x * g y - f y * g x) / -(x - y) := (neg_div_neg_eq _ _).symm
      _ = (f y * g x - f x * g y) / (y - x) := by simp only [neg_sub]
  · have h : HasDerivAt (fun x => f x * g a - f a * g x)
        (deriv f a * g a - f a * deriv g a) a :=
      (hf.hasDerivAt.mul_const (g a)).sub (hg.hasDerivAt.const_mul (f a))
    simpa only [slope_fun_def_field, sub_self, sub_zero] using h.tendsto_slope
