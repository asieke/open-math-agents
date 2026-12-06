import OMAStatements.S_mo_76525

/-!
Proof sketch. Write `A = k[G]` with `k = ZMod p`. The coefficient array
`regMat a = (a.coeff (g * h⁻¹))_{g,h}` is the matrix of left multiplication by `a`, so
`regMat` is multiplicative, sends `1` to `1`, and is injective.

* `x` lies in the Jacobson radical iff every `y * x + 1` has a left inverse
  (`Ideal.mem_jacobson_iff`).
* If `z * (y * x + 1) = 1` then `regMat z * regMat (y * x + 1) = 1`, so the determinant is
  nonzero.
* Conversely, if the determinant of `regMat (y * x + 1)` is nonzero then the matrix is a unit,
  so right multiplication by `y * x + 1` is an injective `k`-linear endomorphism of the
  finite-dimensional space `A`, hence surjective, which produces the left inverse.
-/

namespace OMA.S_mo_76525.Aux

/-- The coefficient array of `a`, i.e. the matrix of left multiplication by `a`. -/
def regMat {k G : Type} [CommRing k] [Group G] (a : MonoidAlgebra k G) : Matrix G G k :=
  Matrix.of fun g h : G => a.coeff (g * h⁻¹)

theorem regMat_mul {k G : Type} [CommRing k] [Group G] [Fintype G]
    (a b : MonoidAlgebra k G) : regMat (a * b) = regMat a * regMat b := by
  ext g l
  simp only [regMat, Matrix.of_apply, Matrix.mul_apply]
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ (by simp)]
  refine Fintype.sum_equiv (Equiv.mulRight l) _ _ ?_
  intro h
  simp [mul_assoc]

theorem regMat_one {k G : Type} [CommRing k] [Group G] [DecidableEq G] :
    regMat (1 : MonoidAlgebra k G) = 1 := by
  ext g h
  simp [regMat, MonoidAlgebra.one_def, Matrix.one_apply, Finsupp.single_apply, mul_inv_eq_one,
    eq_comm]

theorem regMat_eq_zero {k G : Type} [CommRing k] [Group G] {a : MonoidAlgebra k G}
    (h : regMat a = 0) : a = 0 := by
  ext g
  have := congrFun (congrFun h g) 1
  simpa [regMat] using this

end OMA.S_mo_76525.Aux

open OMA.S_mo_76525.Aux

theorem OMA.solution : type_of% @OMA.S_mo_76525.main := by
  intro p _ G _ _ _ x
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  constructor
  · intro h y
    obtain ⟨z, hz⟩ := h y
    have hz' : z * (y * x + 1) = 1 := by
      rw [Ideal.mem_bot] at hz
      rw [mul_add, mul_one, ← mul_assoc]
      exact sub_eq_zero.mp hz
    have hm := congrArg regMat hz'
    rw [regMat_mul, regMat_one] at hm
    have hd := congrArg Matrix.det hm
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact right_ne_zero_of_mul_eq_one hd
  · intro h y
    have hdet : (regMat (y * x + 1)).det ≠ 0 := h y
    have hunit : IsUnit (regMat (y * x + 1)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinj : Function.Injective
        (LinearMap.mulRight (ZMod p) (y * x + 1) :
          MonoidAlgebra (ZMod p) G →ₗ[ZMod p] MonoidAlgebra (ZMod p) G) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      have hz0 : z * (y * x + 1) = 0 := hz
      have hm := congrArg regMat hz0
      rw [regMat_mul] at hm
      apply regMat_eq_zero
      have : regMat z * regMat (y * x + 1) = 0 := by rw [hm]; rfl
      exact (hunit.mul_left_eq_zero).mp this
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hinj 1
    refine ⟨z, ?_⟩
    have hz1 : z * (y * x + 1) = 1 := hz
    rw [Ideal.mem_bot, sub_eq_zero, ← hz1, mul_add, mul_one, mul_assoc]
