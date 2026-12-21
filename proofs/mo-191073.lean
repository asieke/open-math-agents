import OMAStatements.S_mo_191073
import Mathlib

open OMA.S_mo_191073

theorem OMA.solution : type_of% @OMA.S_mo_191073.main := by
  refine ⟨fun R _ => ⟨?_, ?_, ?_, ?_, ?_⟩, fun K _ => ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun A _ P Q => ⟨?_, ?_⟩,
    fun R A V _ _ _ _ P Q => ⟨?_, ?_⟩⟩
  · simp [modelE, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  · rw [WeierstrassCurve.Projective.equation_iff]
    simp [modelE, ptP]
  · rw [WeierstrassCurve.Projective.equation_iff]
    simp [modelE, ptQ]
    ring
  · funext i
    fin_cases i <;> simp [WeierstrassCurve.Projective.neg, WeierstrassCurve.Projective.negY,
      modelE, ptP]
  · funext i
    fin_cases i <;> simp [WeierstrassCurve.Projective.neg, WeierstrassCurve.Projective.negY,
      modelE, ptQ]
    ring
  · intro c h
    have := congrFun h 2
    simp [ptP, neutral] at this
  · intro h2 c h
    have := congrFun h 0
    simp [ptQ, neutral] at this
    exact h2 this
  · funext i
    fin_cases i <;> decide
  · simp [modelE, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    decide
  · intro x y
    simp only [sameClass, Prod.mk_add_mk, Prod.mk.injEq, and_true, zero_add]
    exact or_congr_right (and_congr_right fun _ => eq_comm)
  · intro hP
    simp only [sameClass, Prod.mk_add_mk, Prod.mk.injEq, and_true, zero_add]
    constructor
    · intro h hQ
      exact hP (h P 0 (Or.inr ⟨by simp, hQ.symm⟩))
    · intro hQ x y h
      rcases h with h | ⟨-, h2⟩
      · exact h
      · exact absurd h2.symm hQ
  · rintro ⟨⟨a1, a2⟩, v⟩ h
    refine ⟨v, ?_, ?_⟩
    · simp only [sameClass] at h ⊢
      rcases h with h | h
      · left
        simp only [Prod.mk.injEq] at h ⊢
        simp_all
      · right
        simp only [Prod.mk_add_mk, Prod.mk.injEq, zero_add, add_zero] at h ⊢
        simp_all
    · intro w hw
      simp only [sameClass, Prod.mk_add_mk, Prod.mk.injEq, zero_add, add_zero] at hw
      rcases hw with ⟨-, hw⟩ | ⟨-, hw⟩ <;> exact hw.symm
  · refine ⟨LinearMap.fst R V V, fun v w h => ?_⟩
    simp only [sameClass, Prod.mk_add_mk, Prod.mk.injEq, zero_add, add_zero] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [← h]
