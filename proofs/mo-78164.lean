import OMAStatements.S_mo_78164

namespace OMA.MO78164

open Polynomial
open scoped BigOperators

section AlgebraicLine

variable {R : Type*} [Ring R] [Algebra ℂ R]

/- Evaluate the polynomial with operator coefficients at a central scalar, then take
   the chosen linear coordinate of each coefficient. -/
lemma exists_coordinate_polynomial (f : R →ₗ[ℂ] ℂ) (x y : R) (n : ℕ) :
    ∃ p : ℂ[X], ∀ z : ℂ, p.eval z = f ((x + z • y) ^ n) := by
  let q : R[X] := (C x + X * C y) ^ n
  have hq (z : ℂ) :
      q.eval₂ (RingHom.id R) (algebraMap ℂ R z) = (x + z • y) ^ n := by
    let e := Polynomial.eval₂RingHom' (RingHom.id R) (algebraMap ℂ R z)
      (fun a => Algebra.commute_algebraMap_right z a)
    change e q = _
    rw [show q = (C x + X * C y) ^ n from rfl, map_pow, map_add, map_mul]
    congr 1
    change eval₂ (RingHom.id R) (algebraMap ℂ R z) (C x) +
      eval₂ (RingHom.id R) (algebraMap ℂ R z) X *
        eval₂ (RingHom.id R) (algebraMap ℂ R z) (C y) = _
    simp [Algebra.smul_def]
  refine ⟨∑ j ∈ Finset.range (q.natDegree + 1), monomial j (f (q.coeff j)), fun z => ?_⟩
  rw [← hq z, eval₂_eq_sum_range]
  rw [← coe_evalRingHom, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coe_evalRingHom, eval_monomial, RingHom.id_apply, ← map_pow,
    (Algebra.commute_algebraMap_right (z ^ j) (q.coeff j)).eq, ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul, mul_comm]

lemma powers_independent_of_transcendental {a : R} (ha : Transcendental ℂ a) (n : ℕ) :
    LinearIndependent ℂ (fun j : Fin n => a ^ (j : ℕ)) := by
  have hl := (basisMonomials ℂ).linearIndependent.map' (aeval a).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ha))
  have hp : LinearIndependent ℂ (fun j : ℕ => a ^ j) := by
    simpa [Function.comp_def, coe_basisMonomials, monomial_one_right_eq_X_pow] using hl
  exact hp.comp _ Fin.val_injective

lemma dependent_of_annihilator {a : R} {p : ℂ[X]} (hp : p ≠ 0)
    (ha : aeval a p = 0) :
    ¬ LinearIndependent ℂ (fun j : Fin (p.natDegree + 1) => a ^ (j : ℕ)) := by
  intro hi
  rw [aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at ha
  have hz := Fintype.linearIndependent_iff.mp hi
    (fun j => p.coeff (j : ℕ)) ha
    (⟨p.natDegree, Nat.lt_succ_self _⟩ : Fin (p.natDegree + 1))
  exact hp (leadingCoeff_eq_zero.mp hz)

/- Use a left inverse for the independent powers at z₀. The resulting coordinate
   matrix specializes to the identity there. -/
lemma dependent_parameters_finite (x y : R) (z₀ : ℂ) (n : ℕ)
    (h : LinearIndependent ℂ (fun j : Fin n => (x + z₀ • y) ^ (j : ℕ))) :
    Set.Finite {z : ℂ | ¬ LinearIndependent ℂ (fun j : Fin n => (x + z • y) ^ (j : ℕ))} := by
  classical
  let v : Fin n → R := fun j => (x + z₀ • y) ^ (j : ℕ)
  let F := Fintype.linearCombination ℂ v
  obtain ⟨L, hL⟩ := F.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h.fintypeLinearCombination_injective)
  have hLv (i j : Fin n) : L (v j) i = if i = j then 1 else 0 := by
    let e : Fin n → ℂ := fun k => if k = j then 1 else 0
    have he : F e = v j := by
      simp [F, Fintype.linearCombination_apply, e, ite_smul, Finset.sum_ite_eq']
    have hLe := congrFun (DFunLike.congr_fun hL e) i
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, he] using hLe
  choose entry hentry using fun i j : Fin n =>
    exists_coordinate_polynomial ((LinearMap.proj i).comp L) x y (j : ℕ)
  let M : Matrix (Fin n) (Fin n) ℂ[X] := Matrix.of entry
  have hM (z : ℂ) : (M.det).eval z =
      (Matrix.of fun i j : Fin n => L ((x + z • y) ^ (j : ℕ)) i).det := by
    change (evalRingHom z) M.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact hentry i j z
  have hn : M.det ≠ 0 := by
    intro hz
    have hId : (Matrix.of fun i j : Fin n => L ((x + z₀ • y) ^ (j : ℕ)) i) = 1 := by
      ext i j
      exact (hLv i j).trans Matrix.one_apply.symm
    have hz₀ := hM z₀
    rw [hz, eval_zero, hId, Matrix.det_one] at hz₀
    exact zero_ne_one hz₀
  refine (finite_setOfPred_isRoot hn).subset ?_
  intro z hz
  change M.det.eval z = 0
  rw [hM]
  apply Matrix.det_eq_zero_of_not_linearIndependent_cols
  intro hcols
  apply hz
  exact hcols.of_comp L

lemma algebraic_of_real_pencil (x y : R) (z₀ : ℂ)
    (h : ∀ t : ℝ, IsAlgebraic ℂ (x + (t : ℂ) • y)) :
    IsAlgebraic ℂ (x + z₀ • y) := by
  classical
  by_contra h₀
  let bad (n : ℕ) : Set ℝ :=
    {t | ¬ LinearIndependent ℂ (fun j : Fin n => (x + (t : ℂ) • y) ^ (j : ℕ))}
  have hfin (n : ℕ) : (bad n).Finite :=
    (dependent_parameters_finite x y z₀ n
      (powers_independent_of_transcendental h₀ n)).preimage Complex.ofReal_injective.injOn
  have hcover : (⋃ n, bad n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨p, hp, ht⟩ := h t
    exact Set.mem_iUnion.mpr ⟨p.natDegree + 1, dependent_of_annihilator hp ht⟩
  exact not_countable (Set.countable_univ_iff.mp
    (hcover ▸ Set.countable_iUnion (fun n => (hfin n).countable)))

end AlgebraicLine

section Operator

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma algebraic_of_finite_spectrum (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (hfin : (spectrum ℂ T).Finite) : IsAlgebraic ℂ T := by
  classical
  let p : ℂ[X] := ∏ w ∈ hfin.toFinset, (X - C w)
  have hp : p.Monic := monic_prod_X_sub_C id hfin.toFinset
  refine ⟨p, hp.ne_zero, ?_⟩
  rw [← cfc_polynomial p T hT.isStarNormal]
  refine (cfc_congr (g := fun _ => 0) ?_).trans (cfc_const_zero ℂ T)
  intro z hz
  change p.eval z = 0
  simp only [p, ← coe_evalRingHom, map_prod]
  apply Finset.prod_eq_zero (hfin.mem_toFinset.mpr hz)
  simp

lemma nilpotent_of_algebraic_spectrum [Nontrivial H] (A : H →L[ℂ] H)
    (hσ : spectrum ℂ A ⊆ {0}) (halg : IsAlgebraic ℂ A) : IsNilpotent A := by
  obtain ⟨p, hp, hA⟩ := halg
  -- Remove the full power of X so that the remaining factor evaluates to a unit at A.
  let n := p.rootMultiplicity 0
  let q := p /ₘ X ^ n
  have hq : q.eval 0 ≠ 0 := by
    simpa [q, n] using eval_divByMonic_pow_rootMultiplicity_ne_zero 0 hp
  have hpq : X ^ n * q = p := by
    simpa [q, n] using pow_mul_divByMonic_rootMultiplicity_eq p 0
  have hu : IsUnit (aeval A q) := by
    apply (spectrum.zero_notMem_iff (R := ℂ)).mp
    rw [spectrum.map_polynomial_aeval]
    rintro ⟨z, hz, hzq⟩
    have hz₀ : z = 0 := hσ hz
    exact hq (hz₀ ▸ hzq)
  rw [← hpq, map_mul, aeval_X_pow] at hA
  exact ⟨n, hu.mul_right_cancel (hA.trans (zero_mul _).symm)⟩

end Operator

end OMA.MO78164

open OMA.MO78164

theorem OMA.solution : type_of% @OMA.S_mo_78164.main := by
  intro H _ _ _ A hσ hfin
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact ⟨1, Subsingleton.elim _ _⟩
  -- The affine family is self-adjoint on the real axis and equals A at −i.
  let x : H →L[ℂ] H := (2 : ℂ)⁻¹ • (A + star A)
  let y : H →L[ℂ] H := (2 : ℂ)⁻¹ • (Complex.I • (A - star A))
  have hA : x + (-Complex.I) • y = A := by
    dsimp [x, y]
    have hI : (-Complex.I) * ((2 : ℂ)⁻¹ * Complex.I) = (2 : ℂ)⁻¹ := by
      rw [mul_left_comm, neg_mul, Complex.I_mul_I, neg_neg, mul_one]
    rw [smul_smul, smul_smul, mul_assoc, hI, ← smul_add]
    module
  apply nilpotent_of_algebraic_spectrum A hσ
  rw [← hA]
  apply algebraic_of_real_pencil
  intro t
  apply algebraic_of_finite_spectrum
  · change star (x + (t : ℂ) • y) = x + (t : ℂ) • y
    simp only [x, y, star_add, star_sub, star_smul, star_star, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, map_inv₀, map_ofNat]
    module
  · apply hfin
    let S := NonUnitalAlgebra.adjoin ℂ
      ({A, ContinuousLinearMap.adjoint A} : Set (H →L[ℂ] H))
    have ha : A ∈ S := NonUnitalAlgebra.subset_adjoin ℂ (by simp)
    have has : star A ∈ S := NonUnitalAlgebra.subset_adjoin ℂ
      (by simp [ContinuousLinearMap.star_eq_adjoint])
    exact add_mem (SMulMemClass.smul_mem _ (add_mem ha has))
      (SMulMemClass.smul_mem _ (SMulMemClass.smul_mem _
        (SMulMemClass.smul_mem _ (sub_mem ha has))))
