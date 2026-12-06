import OMAStatements.S_mo_120589
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.PrincipalIdealDomain

open Polynomial

lemma oma120589_clear (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (b : ℤ), b ≠ 0 ∧ P.map (Int.castRingHom ℚ) = C (b : ℚ) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, b, nonZeroDivisors.ne_zero hb, ?_⟩
  have : (algebraMap ℤ ℚ) = Int.castRingHom ℚ := rfl
  rw [this] at h
  rw [h, zsmul_eq_mul]
  simp

lemma oma120589_const (c : ℤ) (hc : c ≠ 0) (f : ℤ[X]) (g : ℤ[X]) (hf : f = C c) :
    {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n ∧ (p : ℤ) ∣ g.eval n}.Finite := by
  refine (Nat.divisors c.natAbs).finite_toSet.subset ?_
  rintro p ⟨hp, n, h1, -⟩
  subst hf
  simp only [eval_C] at h1
  simp only [Finset.mem_coe, Nat.mem_divisors]
  exact ⟨Int.natCast_dvd.mp h1, by simpa using hc⟩

lemma oma120589_bez (f g : ℤ[X]) (hf : Irreducible f)
    (hna : ¬ Associated f g) (hg : Irreducible g) (hf0 : f.natDegree ≠ 0) :
    ∃ (A B : ℤ[X]) (D : ℤ), D ≠ 0 ∧ A * f + B * g = C D := by
  have hfp : f.IsPrimitive := hf.isPrimitive hf0
  have hfq : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfp).mp hf
  have hndvd : ¬ f.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) := by
    intro h
    have h2 : f ∣ g := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast f g hfp).mpr h
    obtain ⟨h, rfl⟩ := h2
    rcases hg.isUnit_or_isUnit rfl with hu | hu
    · exact hf.not_isUnit hu
    · exact hna (by obtain ⟨u, rfl⟩ := hu; exact ⟨u, rfl⟩)
  have hcop := (Irreducible.coprime_iff_not_dvd hfq).mpr hndvd
  obtain ⟨a, b, hab⟩ := hcop
  obtain ⟨A, b1, hb1, hA⟩ := oma120589_clear a
  obtain ⟨B, b2, hb2, hB⟩ := oma120589_clear b
  refine ⟨C b2 * A, C b1 * B, b1 * b2, mul_ne_zero hb1 hb2, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA, hB]
  simp only [eq_intCast, Int.cast_mul, C_mul]
  have : (a * f.map (Int.castRingHom ℚ) + b * g.map (Int.castRingHom ℚ)) = 1 := hab
  linear_combination (C (b1 : ℚ) * C (b2 : ℚ)) * this

theorem OMA.solution : type_of% @OMA.S_mo_120589.main := by
  intro f g hf hg hna
  by_cases hf0 : f.natDegree = 0
  · have h := eq_C_of_natDegree_eq_zero hf0
    refine oma120589_const (f.coeff 0) ?_ f g h
    intro h0
    rw [h0] at h
    simp at h
    exact hf.ne_zero h
  by_cases hg0 : g.natDegree = 0
  · have h := eq_C_of_natDegree_eq_zero hg0
    have := oma120589_const (g.coeff 0) (by
      intro h0
      rw [h0] at h
      simp at h
      exact hg.ne_zero h) g f h
    refine this.subset ?_
    rintro p ⟨hp, n, h1, h2⟩
    exact ⟨hp, n, h2, h1⟩
  obtain ⟨A, B, D, hD, hAB⟩ := oma120589_bez f g hf hna hg hf0
  refine (Nat.divisors D.natAbs).finite_toSet.subset ?_
  rintro p ⟨hp, n, h1, h2⟩
  have h3 := congrArg (eval n) hAB
  simp only [eval_add, eval_mul, eval_C] at h3
  have h4 : (p : ℤ) ∣ D := by
    rw [← h3]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  simp only [Finset.mem_coe, Nat.mem_divisors]
  exact ⟨Int.natCast_dvd.mp h4, by simpa using hD⟩
