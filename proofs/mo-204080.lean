import OMAStatements.S_mo_204080

namespace OMA.Mo204080

open OMA.S_mo_204080
open ContinuousLinearMap

noncomputable def reflection : E →L[ℝ] E :=
  (fst ℝ ℝ ℝ).prod (-snd ℝ ℝ ℝ)

lemma reflection_apply (a : E) : reflection a = (a.1, -a.2) := rfl

noncomputable def oneTensor : E →L[ℝ] E :=
  (snd ℝ ℝ ℝ).smulRight ((1, 0) : E)

lemma oneTensor_apply (a : E) : oneTensor a = (a.2, 0) := by
  change (a.2 * 1, a.2 * 0) = (a.2, 0)
  rw [mul_one, mul_zero]

noncomputable def twoTensor : E →L[ℝ] E →L[ℝ] E :=
  let x := fst ℝ ℝ ℝ
  let y := snd ℝ ℝ ℝ
  ((-2 : ℝ) • x).smulRight oneTensor +
    y.smulRight (((-2 : ℝ) • x + y).smulRight ((1, 0) : E))

lemma twoTensor_apply (a b : E) :
    twoTensor a b = (-2 * (a.1 * b.2 + a.2 * b.1) + a.2 * b.2, 0) := by
  change ((-2 * a.1) * (b.2 * 1) + a.2 * ((-2 * b.1 + b.2) * 1),
    (-2 * a.1) * (b.2 * 0) + a.2 * ((-2 * b.1 + b.2) * 0)) = _
  simp only [mul_one, mul_zero, add_zero]
  congr 1
  ring

lemma pullOne_difference (x a : E) :
    pullOne reflection (fun _ => oneTensor) x a - oneTensor a = (-2 * a.2, 0) := by
  simp only [pullOne, oneTensor_apply, reflection_apply, neg_zero]
  change (-a.2 - a.2, (0 : ℝ) - 0) = _
  congr 1 <;> ring

end OMA.Mo204080

open OMA.S_mo_204080 OMA.Mo204080

theorem OMA.solution : type_of% @OMA.S_mo_204080.main := by
  refine ⟨reflection, fun _ => (1, 0), fun _ => oneTensor, fun _ => twoTensor,
    ?_, map_zero _, reflection.contDiff, contDiff_const, contDiff_const, contDiff_const,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simp only [reflection_apply, neg_neg, Prod.eta]
  · intro x
    simp [pullVector, reflection_apply]
  · intro x a b
    simp only [twoTensor_apply]
    congr 1
    ring
  · intro x a
    rw [pullOne_difference, twoTensor_apply]
    simp
  · intro x
    refine ⟨(0, 1), ?_⟩
    rw [pullOne_difference]
    intro h
    have hfst := congrArg Prod.fst h
    change (-2 : ℝ) * 1 = 0 at hfst
    norm_num at hfst
  · rintro ⟨Q, hQ⟩
    -- Both input signs cancel at the origin, and reflection fixes the first output coordinate.
    let v : E := (0, 1)
    have hv : reflection v = -v := by
      rw [reflection_apply]
      change (0, -(1 : ℝ)) = (-(0 : ℝ), -(1 : ℝ))
      rw [neg_zero]
    have h := hQ 0 v v
    simp only [pullTwo, map_zero, hv, ContinuousLinearMap.map_neg,
      neg_apply, neg_neg, twoTensor_apply] at h
    have hfst := congrArg Prod.fst h
    change (Q 0 v v).1 - (Q 0 v v).1 =
      -2 * ((0 : ℝ) * 1 + 1 * 0) + 1 * 1 at hfst
    norm_num at hfst
