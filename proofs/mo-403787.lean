import OMAStatements.S_mo_403787
import Mathlib.Algebra.MvPolynomial.Nilpotent

open MvPolynomial in
lemma OMA.mo403787_complex (n : ℕ) (p q : MvPolynomial (Fin n) ℂ) (h : p ^ 2 + q ^ 2 = 1) :
    p = C (p.coeff 0) ∧ q = C (q.coeff 0) := by
  have hI2 : (C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hmul : (p + C Complex.I * q) * (p - C Complex.I * q) = 1 := by
    rw [← h]
    linear_combination (-q ^ 2) * hI2
  have hu1 : IsUnit (p + C Complex.I * q) := IsUnit.of_mul_eq_one _ hmul
  have hu2 : IsUnit (p - C Complex.I * q) := IsUnit.of_mul_eq_one_right _ hmul
  obtain ⟨a, -, ha⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu1
  obtain ⟨b, -, hb⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu2
  have hp : p = C ((a + b) / 2) := by
    have e : (C ((a + b) / 2) : MvPolynomial (Fin n) ℂ) = C (1 / 2) * (C a + C b) := by
      rw [← map_add, ← map_mul]; ring_nf
    have hh : (C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) * 2 = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    rw [e]
    linear_combination C (1 / 2 : ℂ) * (ha + hb) - p * hh
  have hq : q = C ((-Complex.I / 2) * (a - b)) := by
    have e : (C ((-Complex.I / 2) * (a - b)) : MvPolynomial (Fin n) ℂ)
        = C (-Complex.I / 2) * (C a - C b) := by
      rw [← map_sub, ← map_mul]
    have hh : (C (-Complex.I / 2) : MvPolynomial (Fin n) ℂ) * (2 * C Complex.I) = 1 := by
      rw [← map_ofNat C 2, ← map_mul, ← map_mul, ← map_one C]
      congr 1
      ring_nf; rw [Complex.I_sq]; ring
    rw [e]
    linear_combination C (-Complex.I / 2) * (ha - hb) - q * hh
  constructor
  · conv_rhs => rw [hp]
    rw [coeff_zero_C]; exact hp
  · conv_rhs => rw [hq]
    rw [coeff_zero_C]; exact hq

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by
  refine ⟨OMA.mo403787_complex, ?_⟩
  intro n p q h
  have hinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  have hmap : map (algebraMap ℝ ℂ) p ^ 2 + map (algebraMap ℝ ℂ) q ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, h, map_one]
  obtain ⟨h1, h2⟩ := OMA.mo403787_complex n _ _ hmap
  constructor
  · apply map_injective _ hinj
    rw [map_C, ← coeff_map]; exact h1
  · apply map_injective _ hinj
    rw [map_C, ← coeff_map]; exact h2
