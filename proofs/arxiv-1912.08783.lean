import OMAStatements.S_arxiv_1912_08783

open Coalgebra HopfAlgebra WithConv

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08783.main := by
  intro k H _ _ _ z
  let right := toConv (LinearMap.mulRight k z)
  let left := toConv (LinearMap.mulLeft k z)
  let identity := toConv (LinearMap.id : H →ₗ[k] H)
  let antipodeMap := toConv (antipode k (A := H))
  let leftMultiply (f : WithConv (H →ₗ[k] H)) :=
    toConv ((LinearMap.mulLeft k z).comp f.ofConv)
  have leftMultiply_conv (f g : WithConv (H →ₗ[k] H)) :
      leftMultiply f * g = leftMultiply (f * g) := by
    apply WithConv.ext
    apply LinearMap.ext
    intro h
    let repr := Coalgebra.Repr.arbitrary k h
    change (leftMultiply f * g) h = z * (f * g) h
    rw [repr.convMul_apply, repr.convMul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_assoc z (f (repr.left i)) (g (repr.right i))
  have left_eq : leftMultiply identity = left := by
    simp [leftMultiply, identity, left]
  have inverse_left : antipodeMap * identity = 1 := LinearMap.antipode_mul_id
  have inverse_right : identity * antipodeMap = 1 := LinearMap.id_mul_antipode
  have left_adjoint (h : H) : (left * antipodeMap) h = counit (R := k) h • z := by
    rw [← left_eq, leftMultiply_conv, inverse_right]
    change z * (1 : WithConv (H →ₗ[k] H)) h = _
    rw [LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  rw [Semigroup.mem_center_iff]
  constructor
  · intro invariant h
    have conv_eq : right * antipodeMap = left * antipodeMap := by
      apply WithConv.ext
      apply LinearMap.ext
      intro x
      change OMA.S_arxiv_1912_08783.adjointAction (k := k) x z = (left * antipodeMap) x
      rw [invariant, left_adjoint]
    have maps_eq : right = left := by
      simpa only [mul_assoc, inverse_left, mul_one] using
        congrArg (fun f => f * identity) conv_eq
    exact congrArg (fun f : WithConv (H →ₗ[k] H) => f h) maps_eq
  · intro central h
    have maps_eq : right = left := WithConv.ext (LinearMap.ext central)
    change (right * antipodeMap) h = _
    rw [maps_eq, left_adjoint]
