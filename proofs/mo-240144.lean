import OMAStatements.S_mo_240144

open Polynomial

namespace OMA.S_mo_240144

theorem diskLift_obstruction {B : Type} [CommRing B] [Algebra K B]
    {d : B → B} (ρ : B →ₐ[K] K[X]) (x : B) (hx : ρ x = X)
    (hboundary : ∀ t, ρ (d t) = 0) : ¬ DiskLift B d := by
  rintro ⟨A, _, _, δ, φ, hsurj, _, hcomm, hexact⟩
  obtain ⟨a, ha⟩ := hsurj x
  have htwo : (2 : A) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap K A) (show (2 : K) = 0 by decide)
  have hcycle : δ (a ^ 2) = 0 := by
    rw [pow_two, δ.leibniz, ← two_mul, htwo, zero_mul]
  obtain ⟨c, b, hb⟩ := hexact (a ^ 2) hcycle
  have hpoly : (X : K[X]) ^ 2 = C c := by
    calc
      (X : K[X]) ^ 2 = ρ (φ (a ^ 2)) := by rw [map_pow, map_pow, ha, hx]
      _ = C c := by
        rw [hb, map_add, map_add, φ.commutes, ρ.commutes, hcomm, hboundary, add_zero,
          Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  have hcoeff := congrArg (fun p : K[X] => p.coeff 2) hpoly
  simp at hcoeff

end OMA.S_mo_240144

open OMA.S_mo_240144

theorem OMA.solution : type_of% @OMA.S_mo_240144.main := by
  constructor
  · apply diskLift_obstruction (TrivSqZeroExt.fstHom K K[X] K[X])
      (TrivSqZeroExt.inl X) rfl
    intro t
    rfl
  · let evalVar (i : Bool) : K[X] := if i then 0 else X
    refine diskLift_obstruction (MvPolynomial.aeval evalVar) (MvPolynomial.X false) ?_ ?_
    · rw [MvPolynomial.aeval_X]
      rfl
    · intro t
      simp [gradedDifferential, evalVar]
