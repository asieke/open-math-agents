import OMAStatements.S_mo_385743

open DihedralGroup

theorem OMA.solution : type_of% @OMA.S_mo_385743.main := by
  intro m hm
  let scale : DihedralGroup 0 → DihedralGroup 0
    | r z => r (m * z)
    | sr z => sr (m * z)
  let φ : DihedralGroup 0 →* DihedralGroup 0 :=
    { toFun := scale
      map_one' := by
        change r (m * 0) = r 0
        rw [mul_zero]
      map_mul' := by
        rintro (a | a) (b | b) <;>
          simp only [scale, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, mul_add, mul_sub] }
  refine ⟨φ, ?_, fun _ => rfl, fun _ => rfl⟩
  change Function.Injective scale
  rintro (a | a) (b | b) h
  · exact congrArg r (mul_left_cancel₀ hm (r.inj h))
  · cases h
  · cases h
  · exact congrArg sr (mul_left_cancel₀ hm (sr.inj h))
