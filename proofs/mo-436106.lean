import OMAStatements.S_mo_436106

open scoped nonZeroDivisors
open NumberField OMA.S_mo_436106

/-- For any number field: the narrow class number equals the class number iff every
nonzero element can be made totally positive by a unit of the ring of integers.
With `P` the principal ideals and `P⁺` those with a totally positive generator,
`[I : P⁺] = [P : P⁺] * [I : P]`, and `[I : P]` is the (positive) class number. -/
theorem OMA.narrow_eq_class_iff (K : Type*) [Field K] [NumberField K] :
    narrowClassNumber K = NumberField.classNumber K ↔ unitsRealizeElementSigns K := by
  have hle : (positiveElements K).map (toPrincipalIdeal (𝓞 K) K) ≤
      (toPrincipalIdeal (𝓞 K) K).range := by
    rw [MonoidHom.range_eq_map]
    exact Subgroup.map_mono le_top
  have hcn : (toPrincipalIdeal (𝓞 K) K).range.index = NumberField.classNumber K := by
    rw [Subgroup.index_eq_card, NumberField.classNumber, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (ClassGroup.equiv K).symm.toEquiv
  have hmul := Subgroup.relIndex_mul_index hle
  have hpos := NumberField.classNumber_pos K
  unfold narrowClassNumber
  rw [← hmul, hcn]
  constructor
  · intro h
    have h1 : ((positiveElements K).map (toPrincipalIdeal (𝓞 K) K)).relIndex
        (toPrincipalIdeal (𝓞 K) K).range = 1 := by
      have h2 : ((positiveElements K).map (toPrincipalIdeal (𝓞 K) K)).relIndex
          (toPrincipalIdeal (𝓞 K) K).range * NumberField.classNumber K
            = 1 * NumberField.classNumber K := by
        rw [one_mul]; exact h
      exact Nat.eq_of_mul_eq_mul_right hpos h2
    rw [Subgroup.relIndex_eq_one] at h1
    intro x
    obtain ⟨y, hy, hxy⟩ := h1 ⟨x, rfl⟩
    rw [toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal,
      FractionalIdeal.spanSingleton_eq_spanSingleton] at hxy
    obtain ⟨z, hz⟩ := hxy
    refine ⟨z⁻¹, fun v => ?_⟩
    have hx : z⁻¹ • (x : K) = (y : K) := by
      rw [← hz, smul_smul, inv_mul_cancel, one_smul]
    rw [hx]
    exact hy v
  · intro h
    have h1 : ((positiveElements K).map (toPrincipalIdeal (𝓞 K) K)).relIndex
        (toPrincipalIdeal (𝓞 K) K).range = 1 := by
      rw [Subgroup.relIndex_eq_one]
      rintro _ ⟨x, rfl⟩
      obtain ⟨u, hu⟩ := h x
      have hne : u • (x : K) ≠ 0 := by
        rw [Units.smul_def, Algebra.smul_def]
        exact mul_ne_zero ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr
          u.ne_zero) x.ne_zero
      refine ⟨Units.mk0 (u • (x : K)) hne, hu, ?_⟩
      rw [toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal,
        FractionalIdeal.spanSingleton_eq_spanSingleton]
      exact ⟨u⁻¹, by simp [smul_smul]⟩
    rw [h1, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_436106.main := by
  intro p hp ζ hζ
  exact @OMA.narrow_eq_class_iff (realCyclo ζ) _ (realNumberField hp hζ)
