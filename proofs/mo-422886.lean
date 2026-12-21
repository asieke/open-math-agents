import OMAStatements.S_mo_422886
import Mathlib

open OMA.S_mo_422886 in
theorem OMA.solution : type_of% @OMA.S_mo_422886.main := by
  intro k _ n A σ
  have hcomp_add : ∀ x y : Fin n → k, (σ ∘ (x + y)) = σ ∘ x + σ ∘ y := fun x y => by
    funext i; simp
  have hadd : ∀ x y : Fin n → k, semiMap A σ (x + y) = semiMap A σ x + semiMap A σ y := by
    intro x y; simp only [semiMap, hcomp_add, Matrix.mulVec_add]
  have hsmul : ∀ (c : k) (x : Fin n → k), semiMap A σ (c • x) = σ c • semiMap A σ x := by
    intro c x
    have : (σ ∘ (c • x)) = σ c • (σ ∘ x) := by funext i; simp
    simp only [semiMap, this, Matrix.mulVec_smul]
  have hinvA : ∀ v : Fin n → k, (A : Matrix (Fin n) (Fin n) k).mulVec v = 0 ↔ v = 0 := by
    intro v
    constructor
    · intro h
      have := congrArg (fun w => ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) :
        Matrix (Fin n) (Fin n) k).mulVec w) h
      simpa [Matrix.mulVec_mulVec] using this
    · rintro rfl; simp
  have hzero : ∀ x : Fin n → k, semiMap A σ x = 0 ↔ x = 0 := by
    intro x
    rw [semiMap, hinvA]
    constructor
    · intro h; funext i; have := congrFun h i; simpa using this
    · rintro rfl; funext i; simp
  have hinj : Function.Injective (semiMap A σ) := by
    intro x y h
    have : semiMap A σ (x + (-1 : k) • y) = 0 := by
      rw [hadd, hsmul, h]; simp
    have := (hzero _).1 this
    have h2 : x = -((-1 : k) • y) := eq_neg_of_add_eq_zero_left this
    rw [h2]; simp
  have hsurj : Function.Surjective (semiMap A σ) := by
    intro y
    refine ⟨σ.symm ∘ ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec y, ?_⟩
    have : σ ∘ (σ.symm ∘ ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) :
        Matrix (Fin n) (Fin n) k).mulVec y) =
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec y := by
      funext i; simp
    simp only [semiMap, this, Matrix.mulVec_mulVec]
    simp
  refine ⟨hadd, hsmul, hzero, ⟨hinj, hsurj⟩, ?_, ?_⟩
  · intro B τ x
    simp only [semiMap]
    have : σ ∘ ((B : Matrix (Fin n) (Fin n) k).mulVec (τ ∘ x)) =
        ((B : Matrix (Fin n) (Fin n) k).map σ).mulVec ((τ.trans σ) ∘ x) := by
      funext i
      simp only [Function.comp_apply]
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply,
        RingEquiv.trans_apply, Function.comp_apply]
    rw [this, Matrix.mulVec_mulVec]
  · rintro x y ⟨c, hc, rfl⟩
    exact ⟨σ c, by simpa using hc, hsmul c y⟩
