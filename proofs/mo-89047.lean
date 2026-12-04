import OMAStatements.S_mo_89047

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_89047.main := by
  intro Ω _ μ _ X Y hX hY hXY
  let a := ∫ ω, X ω ∂μ
  let b := ∫ ω, Y ω ∂μ
  change (∫ ω, X ω * Y ω ∂μ) = a * b + ∫ ω, (X ω - a) * (Y ω - b) ∂μ
  have hXb : Integrable (fun ω => X ω * b) μ := hX.mul_const b
  have haY : Integrable (fun ω => a * Y ω) μ := hY.const_mul a
  have hConst : (∫ _ : Ω, a * b ∂μ) = a * b := by simp
  have hExpand : (fun ω => (X ω - a) * (Y ω - b)) =
      (fun ω => X ω * Y ω - X ω * b - a * Y ω + a * b) := by
    funext ω
    ring
  rw [hExpand, integral_add ((hXY.sub' hXb).sub' haY) (integrable_const (a * b)),
    integral_sub (hXY.sub' hXb) haY, integral_sub hXY hXb,
    integral_mul_const b X, integral_const_mul a Y, hConst]
  ring
