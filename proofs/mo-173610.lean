import OMAStatements.S_mo_173610

theorem OMA.solution : type_of% @OMA.S_mo_173610.main := by
  intro K V W _ _ _ _ _ _ _ _ G _ S hS ρ _
  constructor
  · intro hirr A hcomm hA
    have hall : ∀ g : G, Commute A (ρ g.val) := by
      intro g
      have hg : g ∈ Subgroup.closure (↑S : Set G) := by rw [hS]; trivial
      induction hg using Subgroup.closure_induction with
      | mem x hx => exact hcomm x hx
      | one => simp
      | mul x y _ _ hx hy =>
        rw [Subgroup.coe_mul, map_mul]; exact hx.mul_right hy
      | inv x _ hx =>
        have h1 : ρ (x⁻¹).val * ρ x.val = 1 := by
          rw [← map_mul, Subgroup.coe_inv, inv_mul_cancel, map_one]
        have h2 : ρ x.val * ρ (x⁻¹).val = 1 := by
          rw [← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one]
        show A * ρ (x⁻¹).val = ρ (x⁻¹).val * A
        calc A * ρ (x⁻¹).val = ρ (x⁻¹).val * ρ x.val * A * ρ (x⁻¹).val := by rw [h1, one_mul]
          _ = ρ (x⁻¹).val * (A * ρ x.val) * ρ (x⁻¹).val := by rw [hx.eq]; noncomm_ring
          _ = ρ (x⁻¹).val * A := by rw [mul_assoc, mul_assoc, h2, mul_one]
    have hker := hirr (LinearMap.ker A) (by
      intro g x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have := congrArg (fun f => f x) (hall g).eq
      simp only [Module.End.mul_apply, hx, map_zero] at this
      exact this)
    rcases hker with h | h
    · have hu : IsUnit A := (LinearMap.isUnit_iff_ker_eq_bot A).mpr h
      exact ((LinearMap.isUnit_iff_isUnit_det A).mp hu).ne_zero
    · exact absurd (LinearMap.ker_eq_top.mp h) hA
  · intro hdet U hU
    by_contra hne
    obtain ⟨hbot, htop⟩ := not_or.mp hne
    obtain ⟨f, hf⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
    let P : W →ₗ[K] W := ∑ g : G, ρ g.val * (U.subtype ∘ₗ f) * ρ (g⁻¹).val
    have hPU : ∀ x, P x ∈ U := by
      intro x
      simp only [P]
      rw [LinearMap.sum_apply]
      refine U.sum_mem fun g _ => ?_
      simp only [Module.End.mul_apply, LinearMap.comp_apply]
      exact hU g _ (f _).2
    have hPid : ∀ x ∈ U, P x = (Fintype.card G : K) • x := by
      intro x hx
      simp only [P]
      rw [LinearMap.sum_apply]
      have : ∀ g : G, (ρ g.val * (U.subtype ∘ₗ f) * ρ (g⁻¹).val) x = x := by
        intro g
        simp only [Module.End.mul_apply, LinearMap.comp_apply]
        have hy : ρ (g⁻¹).val x ∈ U := hU _ _ hx
        have : f (ρ (g⁻¹).val x) = ⟨_, hy⟩ := by
          have := congrArg (fun h => h ⟨_, hy⟩) hf
          simpa using this
        rw [this]
        simp only [Submodule.subtype_apply]
        rw [← Module.End.mul_apply, ← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one]
        rfl
      rw [Finset.sum_congr rfl (fun g _ => this g), Finset.sum_const, Finset.card_univ,
        Nat.cast_smul_eq_nsmul]
    have hcomm : ∀ s ∈ S, Commute P (ρ s.val) := by
      intro s _
      show P * ρ s.val = ρ s.val * P
      simp only [P, Finset.sum_mul, Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft s⁻¹) _ _ ?_)
      intro g
      simp only [Equiv.coe_mulLeft, mul_assoc, ← map_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      rw [← mul_assoc (ρ s.val), ← map_mul, mul_inv_cancel_left, mul_inv_rev, inv_inv]
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hP0 : P ≠ 0 := by
      intro h
      have := hPid x hx
      rw [h, LinearMap.zero_apply] at this
      have hc : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact hx0 (smul_eq_zero.mp this.symm |>.resolve_left hc)
    have hd := hdet P hcomm hP0
    have hu : IsUnit P := (LinearMap.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hd)
    have hr := (LinearMap.isUnit_iff_range_eq_top P).mp hu
    apply htop
    rw [eq_top_iff, ← hr]
    rintro _ ⟨y, rfl⟩
    exact hPU y
