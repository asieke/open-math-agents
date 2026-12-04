import OMAStatements.S_mo_173099

namespace OMA

open MeasureTheory
open S_mo_173099 (besselI0)

private theorem period_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos

private theorem weight_continuous (κ : ℝ) :
    Continuous (fun x => Real.exp (κ * Real.cos x)) :=
  Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)

private theorem weight_integral_pos (κ : ℝ) :
    0 < ∫ t in (0 : ℝ)..(2 * Real.pi), Real.exp (κ * Real.cos t) :=
  intervalIntegral.intervalIntegral_pos_of_pos ((weight_continuous κ).intervalIntegrable _ _)
    (fun _ => Real.exp_pos _) period_pos

private noncomputable def density (κ x : ℝ) : ℝ :=
  (besselI0 κ)⁻¹ * Real.exp (κ * Real.cos x)

private theorem density_pos (κ x : ℝ) : 0 < density κ x :=
  mul_pos (inv_pos.mpr (mul_pos (inv_pos.mpr period_pos) (weight_integral_pos κ)))
    (Real.exp_pos _)

private noncomputable def cumulative (κ x : ℝ) : ℝ :=
  (besselI0 κ)⁻¹ * ∫ t in (0 : ℝ)..x, Real.exp (κ * Real.cos t)

private theorem cumulative_hasDerivAt (κ x : ℝ) :
    HasDerivAt (cumulative κ) (density κ x) x := by
  have h := weight_continuous κ
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_mul _

private theorem cumulative_add_period (κ x : ℝ) :
    cumulative κ (x + 2 * Real.pi) = cumulative κ x + 2 * Real.pi := by
  have periodic : Function.Periodic (fun t => Real.exp (κ * Real.cos t)) (2 * Real.pi) :=
    Real.cos_periodic.comp (fun r => Real.exp (κ * r))
  have hnorm : (besselI0 κ)⁻¹ *
      (∫ t in (0 : ℝ)..(2 * Real.pi), Real.exp (κ * Real.cos t)) = 2 * Real.pi := by
    rw [besselI0, mul_inv_rev, inv_inv, mul_right_comm,
      inv_mul_cancel₀ (weight_integral_pos κ).ne', one_mul]
  unfold cumulative
  rw [periodic.intervalIntegral_add_eq_add 0 x (fun a b =>
    (weight_continuous κ).intervalIntegrable a b), zero_add, mul_add, hnorm]

private theorem cumulative_surjective (κ : ℝ) : Function.Surjective (cumulative κ) := by
  have continuous : Continuous (cumulative κ) :=
    continuous_iff_continuousAt.mpr fun x => (cumulative_hasDerivAt κ x).continuousAt
  have periodic : Function.Periodic (fun x => cumulative κ x - x) (2 * Real.pi) := by
    intro x
    change cumulative κ (x + 2 * Real.pi) - (x + 2 * Real.pi) = cumulative κ x - x
    rw [cumulative_add_period, add_sub_add_right_eq_sub]
  have hzero : cumulative κ 0 = 0 := by simp [cumulative]
  have hfixed (n : ℤ) : cumulative κ (n • (2 * Real.pi)) = (n : ℝ) * (2 * Real.pi) := by
    have h := periodic.zsmul_eq n
    change cumulative κ (n • (2 * Real.pi)) - n • (2 * Real.pi) = cumulative κ 0 - 0 at h
    rw [hzero, sub_zero] at h
    rw [← zsmul_eq_mul]
    exact sub_eq_zero.mp h
  intro y
  obtain ⟨m, hm⟩ := exists_int_lt (y / (2 * Real.pi))
  obtain ⟨n, hn⟩ := exists_int_gt (y / (2 * Real.pi))
  exact mem_range_of_exists_le_of_exists_ge continuous
    ⟨m • (2 * Real.pi), by rw [hfixed]; exact ((lt_div_iff₀ period_pos).mp hm).le⟩
    ⟨n • (2 * Real.pi), by rw [hfixed]; exact ((div_lt_iff₀ period_pos).mp hn).le⟩

private noncomputable def cumulativeOrderIso (κ : ℝ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfRightInverse (cumulative κ)
    (strictMono_of_hasDerivAt_pos (cumulative_hasDerivAt κ) (density_pos κ)) _
    (Function.rightInverse_surjInv (cumulative_surjective κ))

private theorem circle_bijection {p : ℝ} (e : ℝ ≃ ℝ)
    (he : ∀ x, e (x + p) = e x + p) :
    ∃ S : AddCircle p → AddCircle p, Function.Bijective S ∧
      ∀ x : ℝ, S (x : AddCircle p) = (e x : AddCircle p) := by
  have periodic {f : ℝ → ℝ} (hf : ∀ x, f (x + p) = f x + p) :
      Function.Periodic (fun x => (f x : AddCircle p)) p := by
    intro x
    change (f (x + p) : AddCircle p) = (f x : AddCircle p)
    rw [hf, AddCircle.coe_add_period]
  have hinv (x : ℝ) : e.symm (x + p) = e.symm x + p := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  let S : AddCircle p → AddCircle p := (periodic he).lift
  let R : AddCircle p → AddCircle p := (periodic hinv).lift
  have hs (x : ℝ) : S (x : AddCircle p) = (e x : AddCircle p) := rfl
  have hr (x : ℝ) : R (x : AddCircle p) = (e.symm x : AddCircle p) := rfl
  have hleft : Function.LeftInverse R S := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [hs, hr, e.symm_apply_apply]
  have hright : Function.RightInverse R S := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [hr, hs, e.apply_symm_apply]
  exact ⟨S, ⟨hleft.injective, hright.surjective⟩, hs⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_173099.main := by
  intro κ _
  let F := cumulativeOrderIso κ
  let G := cumulativeOrderIso 1
  let T := F.trans G.symm
  have hcomp (x : ℝ) : cumulative 1 (T x) = cumulative κ x :=
    G.apply_symm_apply (F x)
  have hshift (x : ℝ) : T (x + 2 * Real.pi) = T x + 2 * Real.pi := by
    apply G.injective
    change cumulative 1 (T (x + 2 * Real.pi)) = cumulative 1 (T x + 2 * Real.pi)
    rw [hcomp, cumulative_add_period κ x, cumulative_add_period 1 (T x), hcomp]
  have hd (x : ℝ) : HasDerivAt (fun y => T y) (density κ x / density 1 (T x)) x :=
    HasDerivAt.of_comp_left T.continuous.continuousAt (cumulative_hasDerivAt 1 (T x))
      (cumulative_hasDerivAt κ x) (density_pos 1 (T x)).ne'
      (Filter.Eventually.of_forall hcomp)
  refine ⟨T, fun x => (hd x).differentiableAt, circle_bijection T.toEquiv hshift, ?_⟩
  intro x
  rw [(hd x).deriv, abs_of_pos (div_pos (density_pos κ x) (density_pos 1 (T x)))]
  calc
    _ = (density κ x / density 1 (T x)) * density 1 (T x) := by
      simp only [density, one_mul]
      ring
    _ = density κ x := div_mul_cancel₀ _ (density_pos 1 (T x)).ne'
    _ = _ := rfl
