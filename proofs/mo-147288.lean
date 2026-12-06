import OMAStatements.S_mo_147288

open MeasureTheory Set
open scoped BigOperators

namespace OMA.S_mo_147288

lemma norm_cis_eq (u : ℝ) : ‖cis u‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I u

lemma norm_cis_sub_le (u v : ℝ) : ‖cis u - cis v‖ ≤ |u - v| := by
  have h : cis u - cis v =
      cis v * (Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1) := by
    unfold cis
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_cis_eq, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma norm_wave_eq (k x : Point) : ‖wave k x‖ = 1 := norm_cis_eq _

lemma norm_wave_sub_le (k x y : Point) :
    ‖wave k x - wave k y‖ ≤ 2 * Real.pi * ‖k‖ * ‖x - y‖ := by
  unfold wave
  refine (norm_cis_sub_le _ _).trans ?_
  have h : 2 * Real.pi * inner ℝ k x - 2 * Real.pi * inner ℝ k y =
      2 * Real.pi * inner ℝ k (x - y) := by
    rw [inner_sub_right]; ring
  rw [h, abs_mul, abs_of_pos Real.two_pi_pos]
  calc 2 * Real.pi * |inner ℝ k (x - y)|
      ≤ 2 * Real.pi * (‖k‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm k (x - y)) Real.two_pi_pos.le
    _ = 2 * Real.pi * ‖k‖ * ‖x - y‖ := by ring

end OMA.S_mo_147288

open OMA.S_mo_147288

theorem OMA.solution : type_of% @OMA.S_mo_147288.main := by
  intro n cells _ nodes samples radius err f k value tolerance hcover hint hdata hcompute
  have hfield : field f k = ∑ i, ∫ x, f x * wave k x ∂cells i := by
    unfold field
    rw [hcover]
    exact integral_finsetSum_measure (fun i _ => hint i)
  have hrule : rule cells nodes samples k =
      ∑ i, ∫ _x, samples i * wave k (nodes i) ∂cells i := by
    unfold rule
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const]
  have hdiff : field f k - rule cells nodes samples k =
      ∑ i, ∫ x, (f x * wave k x - samples i * wave k (nodes i)) ∂cells i := by
    rw [hfield, hrule, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_sub (hint i) (integrable_const _)]
  have hbound : ‖field f k - rule cells nodes samples k‖ ≤
      ∑ i, (err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i)) *
        (cells i).real univ := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [hdata i] with x hx
    have e : f x * wave k x - samples i * wave k (nodes i) =
        (f x - samples i) * wave k x + samples i * (wave k x - wave k (nodes i)) := by
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_wave_eq, mul_one]
    refine add_le_add hx.2 ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_wave_sub_le k x (nodes i)).trans ?_
    exact mul_le_mul_of_nonneg_left hx.1 (by positivity)
  have hsplit : field f k - value =
      (field f k - rule cells nodes samples k) + (rule cells nodes samples k - value) := by
    ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hbound hcompute)
