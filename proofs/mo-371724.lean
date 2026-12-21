import OMAStatements.S_mo_371724
import Mathlib

open OMA.S_mo_371724 Polynomial

namespace OMA.P_mo_371724

variable {K B : Type} [Field K] [Ring B] [Algebra K B]

lemma tm_fst (x y : B × Module.Dual K B) : (trivialExtMul x y).1 = x.1 * y.1 := rfl
lemma tm_snd (x y : B × Module.Dual K B) (b : B) :
    (trivialExtMul x y).2 b = y.2 (b * x.1) + x.2 (y.1 * b) := rfl

def trivRing : Ring (B × Module.Dual K B) :=
  { (inferInstance : AddCommGroup (B × Module.Dual K B)) with
    mul := trivialExtMul
    one := (1, 0)
    mul_assoc := fun x y z => by
      show trivialExtMul (trivialExtMul x y) z = trivialExtMul x (trivialExtMul y z)
      refine Prod.ext (by simp only [tm_fst, mul_assoc]) (LinearMap.ext fun b => ?_)
      simp only [tm_snd, tm_fst, map_add, mul_assoc]
      abel
    one_mul := fun x => by
      show trivialExtMul (1, 0) x = x
      refine Prod.ext (by simp only [tm_fst, one_mul]) (LinearMap.ext fun b => ?_)
      simp [tm_snd]
    mul_one := fun x => by
      show trivialExtMul x (1, 0) = x
      refine Prod.ext (by simp only [tm_fst, mul_one]) (LinearMap.ext fun b => ?_)
      simp [tm_snd]
    left_distrib := fun x y z => by
      show trivialExtMul x (y + z) = trivialExtMul x y + trivialExtMul x z
      refine Prod.ext (by simp only [tm_fst, Prod.fst_add, mul_add]) (LinearMap.ext fun b => ?_)
      simp only [tm_snd, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, add_mul, mul_add, map_add]
      abel
    right_distrib := fun x y z => by
      show trivialExtMul (x + y) z = trivialExtMul x z + trivialExtMul y z
      refine Prod.ext (by simp only [tm_fst, Prod.fst_add, add_mul]) (LinearMap.ext fun b => ?_)
      simp only [tm_snd, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, add_mul, mul_add, map_add]
      abel
    zero_mul := fun x => by
      show trivialExtMul 0 x = 0
      refine Prod.ext (by simp only [tm_fst, Prod.fst_zero, zero_mul]) (LinearMap.ext fun b => ?_)
      simp [tm_snd]
    mul_zero := fun x => by
      show trivialExtMul x 0 = 0
      refine Prod.ext (by simp only [tm_fst, Prod.fst_zero, mul_zero]) (LinearMap.ext fun b => ?_)
      simp [tm_snd] }

lemma finrank_te [Module.Finite K B] :
    Module.finrank K (B × Module.Dual K B) = 2 * Module.finrank K B := by
  rw [Module.finrank_prod, Subspace.dual_finrank_eq]; ring

lemma finrank_q (n : ℕ) :
    Module.finrank K (Polynomial K ⧸ Ideal.span ({(X : Polynomial K) ^ n} : Set (Polynomial K))) = n := by
  have := (AdjoinRoot.powerBasis' (monic_X_pow n : (X ^ n : K[X]).Monic)).finrank
  exact this.trans (natDegree_X_pow n)

lemma dual_apply' (f : Module.Dual K K) (t : K) : f t = t * f 1 := by
  conv_lhs => rw [← mul_one t, ← smul_eq_mul, map_smul, smul_eq_mul]

noncomputable def L2 : (K × Module.Dual K K) →ₗ[K] (K[X] ⧸ Ideal.span ({(X : K[X]) ^ 2} : Set K[X])) where
  toFun x := Ideal.Quotient.mk _ (C x.1 + C (x.2 1) * X)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, C_add, map_add, add_mul]
    ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, smul_eq_mul, C_mul, RingHom.id_apply]
    change Ideal.Quotient.mkₐ K _ _ = c • Ideal.Quotient.mkₐ K _ _
    rw [← map_smul, smul_eq_C_mul]
    congr 1
    ring

lemma L2_apply (x : K × Module.Dual K K) : L2 x = Ideal.Quotient.mk _ (C x.1 + C (x.2 1) * X) := rfl

lemma L2_inj : Function.Injective (L2 (K := K)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  rw [L2_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  have hdeg : (C x.1 + C (x.2 1) * X).degree < ((X : K[X]) ^ 2).degree := by
    rw [degree_X_pow]
    have h1 : (C x.1 + C (x.2 1) * X).degree ≤ 1 :=
      (degree_add_le _ _).trans (max_le (degree_C_le.trans zero_le_one) (degree_C_mul_X_le _))
    exact h1.trans_lt (by norm_num)
  have h0 := eq_zero_of_dvd_of_degree_lt hx hdeg
  have ha : x.1 = 0 := by
    have := congrArg (fun p => coeff p 0) h0
    simpa using this
  have hc : x.2 1 = 0 := by
    have := congrArg (fun p => coeff p 1) h0
    simpa using this
  refine Prod.ext ha (LinearMap.ext fun t => ?_)
  rw [dual_apply', hc, mul_zero]; rfl

end OMA.P_mo_371724

open OMA.P_mo_371724 in
theorem OMA.solution : type_of% @OMA.S_mo_371724.main := by
  intro K _
  refine ⟨fun B _ _ _ => ⟨finrank_te, trivRing, rfl, rfl, fun x y => rfl⟩, ?_, fun B _ _ _ => ⟨fun e => ?_⟩⟩
  · have hfr : Module.finrank K (K × Module.Dual K K) =
        Module.finrank K (K[X] ⧸ Ideal.span ({(X : K[X]) ^ 2} : Set K[X])) := by
      rw [finrank_te, finrank_q, Module.finrank_self]
    haveI : Module.Finite K (K[X] ⧸ Ideal.span ({(X : K[X]) ^ 2} : Set K[X])) :=
      (AdjoinRoot.powerBasis' (monic_X_pow 2 : (X ^ 2 : K[X]).Monic)).finite
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 L2_inj
    have hbij : Function.Bijective (L2 (K := K)) := ⟨L2_inj, hsurj⟩
    refine ⟨LinearEquiv.ofBijective L2 hbij, ?_, fun x y => ?_⟩
    · show L2 ((1 : K), (0 : Module.Dual K K)) = 1
      rw [L2_apply]; simp
    · show L2 (trivialExtMul x y) = L2 x * L2 y
      simp only [L2_apply, ← map_mul]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-C (x.2 1 * y.2 1), ?_⟩
      rw [tm_fst, tm_snd, one_mul, mul_one, dual_apply' y.2 x.1, dual_apply' x.2 y.1]
      simp only [C_add, C_mul]
      ring
  · have h1 := e.finrank_eq
    rw [finrank_te, finrank_q] at h1
    omega
