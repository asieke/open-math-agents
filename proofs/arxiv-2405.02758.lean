import OMAStatements.S_arxiv_2405_02758

open Finset

namespace OMA.S_arxiv_2405_02758

lemma angularPart_pow (n : ℕ) (t : ℝ) :
    angularPart t ^ n = angularPart (n * t) := by
  simpa only [angularPart, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul,
    Complex.ofReal_natCast] using Complex.cos_add_sin_mul_I_pow n (t : ℂ)

lemma sum_card_Ioi_fin_mul_two (d : ℕ) :
    (∑ i : Fin d, (Ioi i).card) * 2 = d * (d - 1) := by
  calc
    (∑ i : Fin d, (Ioi i).card) * 2 =
        (∑ j ∈ range d, (d - 1 - j)) * 2 := by
          simp only [Fin.card_Ioi, Fin.sum_univ_eq_sum_range]
    _ = (∑ j ∈ range d, j) * 2 := by
          exact congrArg (fun x : ℕ => x * 2) (sum_range_reflect (fun j : ℕ => j) d)
    _ = d * (d - 1) := sum_range_id_mul_two d

end OMA.S_arxiv_2405_02758

open OMA.S_arxiv_2405_02758

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_02758.main := by
  intro E _ _ α _ q g n _ _ pb hgen hdim e θ hθ
  dsimp only
  constructor
  · rw [Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    rw [hgen, map_pow, map_pow]
    exact sub_sq_comm _ _
  · have hcount : (∑ i : Fin pb.dim, (Ioi i).card) = g * (2 * g - 1) := by
      rw [hdim]
      have h := sum_card_Ioi_fin_mul_two (2 * g)
      rw [show 2 * g * (2 * g - 1) = g * (2 * g - 1) * 2 by ac_rfl] at h
      omega
    have hsqrt : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
    have hradial : ((Real.sqrt q : ℂ) ^ n) ^ 2 = (q : ℂ) ^ n := by
      rw [pow_right_comm, hsqrt]
    have hpow (i : Fin pb.dim) :
        e i α ^ n = (Real.sqrt q : ℂ) ^ n * angularPart (n * θ i) := by
      rw [hθ i, mul_pow, angularPart_pow]
    have hpair (i j : Fin pb.dim) :
        (e i α ^ n - e j α ^ n) ^ 2 =
          (q : ℂ) ^ n * (angularPart (n * θ i) - angularPart (n * θ j)) ^ 2 := by
      rw [hpow i, hpow j, ← mul_sub, mul_pow, hradial]
    simp_rw [hpair, prod_mul_distrib, prod_const]
    rw [prod_pow_eq_pow_sum, hcount, ← pow_mul, ← Nat.mul_assoc]
