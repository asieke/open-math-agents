import OMAStatements.S_mo_359235
import Mathlib

open OMA.S_mo_359235

namespace OMA.P_mo_359235

lemma pnorm_pos (p : Punctured) : 0 < ‖p.val‖ :=
  norm_pos_iff.mpr p.2

noncomputable def fwd (p : Punctured) : Sphere3 × ℝ :=
  (⟨‖p.val‖⁻¹ • p.val, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (pnorm_pos p).ne']⟩,
    Real.log ‖p.val‖)

noncomputable def bwd (x : Sphere3 × ℝ) : Punctured :=
  ⟨Real.exp x.2 • x.1.val, by
    intro h
    have h' : Real.exp x.2 • x.1.val = 0 := h
    rcases smul_eq_zero.mp h' with h1 | h1
    · exact (Real.exp_pos _).ne' h1
    · have := x.1.2
      rw [mem_sphere_zero_iff_norm, h1, norm_zero] at this
      exact zero_ne_one this⟩

lemma sphere_norm (s : Sphere3) : ‖s.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.2

noncomputable def homeo : Punctured ≃ₜ Sphere3 × ℝ where
  toFun := fwd
  invFun := bwd
  left_inv p := by
    apply Subtype.ext
    simp only [fwd, bwd]
    rw [Real.exp_log (pnorm_pos p), smul_smul, mul_inv_cancel₀ (pnorm_pos p).ne', one_smul]
  right_inv x := by
    obtain ⟨s, t⟩ := x
    have hn : ‖(bwd (s, t)).val‖ = Real.exp t := by
      simp only [bwd]
      rw [norm_smul, sphere_norm, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ‖(bwd (s, t)).val‖⁻¹ • (bwd (s, t)).val = s.val
      rw [hn]
      simp only [bwd]
      rw [smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
    · show Real.log ‖(bwd (s, t)).val‖ = t
      rw [hn, Real.log_exp]
  continuous_toFun := by
    have hc : Continuous fun p : Punctured => ‖p.val‖ := continuous_subtype_val.norm
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact (hc.inv₀ fun p => (pnorm_pos p).ne').smul continuous_subtype_val
    · exact hc.log fun p => (pnorm_pos p).ne'
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Real.continuous_exp.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)

noncomputable def F (p : Punctured) : Sphere3 × AddCircle (1 : ℝ) :=
  Prod.map id (fun t : ℝ => (t : AddCircle (1 : ℝ))) (homeo p)

lemma coe_eq_iff (a b : ℝ) :
    (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) ↔ ∃ n : ℤ, a = n + b := by
  constructor
  · intro h
    have h' := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).mp h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h'
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    push_cast
    linarith
  · rintro ⟨n, rfl⟩
    apply (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).mpr
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    push_cast
    ring

lemma bwd_fwd (p : Punctured) : p.val = Real.exp (homeo p).2 • ((homeo p).1).val := by
  have := congrArg Subtype.val (homeo.symm_apply_apply p)
  exact this.symm

lemma F_eq_iff (p q : Punctured) :
    F p = F q ↔ ∃ n : ℤ, p.val = Real.exp (n : ℝ) • q.val := by
  have hp := bwd_fwd p
  have hq := bwd_fwd q
  constructor
  · intro h
    simp only [F, Prod.map, id, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨n, hn⟩ := (coe_eq_iff _ _).mp h2
    refine ⟨n, ?_⟩
    rw [hp, hq, h1, hn, smul_smul, ← Real.exp_add]
  · rintro ⟨n, hn⟩
    have e1 : (homeo p).1 = (homeo q).1 := by
      apply Subtype.ext
      show ‖p.val‖⁻¹ • p.val = ‖q.val‖⁻¹ • q.val
      have hq0 := (pnorm_pos q).ne'
      have he0 := (Real.exp_pos (n : ℝ)).ne'
      rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), smul_smul]
      congr 1
      field_simp
    have e2 : (homeo p).2 = n + (homeo q).2 := by
      show Real.log ‖p.val‖ = n + Real.log ‖q.val‖
      rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.log_mul (Real.exp_pos _).ne' (pnorm_pos q).ne', Real.log_exp]
    simp only [F, Prod.map, id, Prod.mk.injEq]
    exact ⟨e1, (coe_eq_iff _ _).mpr ⟨n, e2⟩⟩

lemma F_open : IsOpenQuotientMap F := by
  have hm : IsOpenMap (fun t : ℝ => (t : AddCircle (1 : ℝ))) :=
    QuotientAddGroup.isOpenMap_coe
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨s, c⟩ := y
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine ⟨homeo.symm (s, t), ?_⟩
    simp only [F, Homeomorph.apply_symm_apply, Prod.map, id]
  · exact (continuous_id.prodMap (continuous_quotient_mk')).comp homeo.continuous
  · exact (IsOpenMap.id.prodMap hm).comp homeo.isOpenMap

noncomputable def homEquiv : (ℤ →+ ℚ) ≃ₗ[ℚ] ℚ where
  toFun f := f 1
  invFun c := zmultiplesHom ℚ c
  map_add' f g := rfl
  map_smul' c f := rfl
  left_inv f := by
    apply AddMonoidHom.ext_int
    simp
  right_inv c := by simp

end OMA.P_mo_359235

open OMA.P_mo_359235

theorem OMA.solution : type_of% @OMA.S_mo_359235.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    by_contra h
    push Not at h
    apply p.2
    show p.val = 0
    exact Prod.ext h.1 (by simpa using h.2)
  · intro p hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold chartX
      have h1 : DifferentiableAt ℂ (fun q : Plane => q.2 * q.1⁻¹) p :=
        differentiableAt_snd.mul (differentiableAt_fst.inv hp)
      simp only [div_eq_mul_inv]
      exact h1.prodMk differentiableAt_fst
    · simp only [undoX, chartX]
      rw [div_mul_cancel₀ _ hp]
    · intro a ha
      simp only [chartX, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
      rw [mul_div_mul_left _ _ ha']
    · intro h2
      refine ⟨?_, ?_⟩
      · simp only [chartX, switchChart, Prod.fst_swap, Prod.snd_swap]
        rw [inv_div, div_mul_cancel₀ _ hp]
      · unfold switchChart
        have hz : (chartX p).1 ≠ 0 := div_ne_zero h2 hp
        have h1 : DifferentiableAt ℂ (fun q : Plane => q.1⁻¹) (chartX p) :=
          differentiableAt_fst.inv hz
        have h2 : DifferentiableAt ℂ (fun q : Plane => q.1 * q.2) (chartX p) :=
          differentiableAt_fst.mul differentiableAt_snd
        exact h1.prodMk h2
  · intro p hp
    refine ⟨?_, ?_⟩
    · unfold undoX
      have h2 : DifferentiableAt ℂ (fun q : Plane => q.1 * q.2) p :=
        differentiableAt_fst.mul differentiableAt_snd
      exact differentiableAt_snd.prodMk h2
    · simp only [undoX, chartX]
      rw [mul_div_cancel_right₀ _ hp]
  · exact ⟨F, F_open, F_eq_iff⟩
  · rintro ⟨k, hk⟩
    rw [homEquiv.finrank_eq, Module.finrank_self] at hk
    omega
