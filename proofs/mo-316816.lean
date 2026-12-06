import OMAStatements.S_mo_316816

open Filter Asymptotics Polynomial

namespace OMA.P_mo_316816
open OMA.S_mo_316816

lemma node_inj (T : ℕ) : Set.InjOn (node (T := T)) (Finset.univ : Finset (Fin (T + 1))) := by
  intro i _ j _ h
  simp only [node, inv_inj, Nat.cast_inj] at h
  exact Fin.ext (by omega)

lemma sum_weight_pow (T t : ℕ) (ht : t ≤ T) :
    ∑ i : Fin (T + 1), weight i * node i ^ t = (0 : ℝ) ^ t := by
  have hdeg : ((X : ℝ[X]) ^ t).degree < (Finset.univ : Finset (Fin (T + 1))).card := by
    rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le ht
  have h := congrArg (eval 0) (Lagrange.eq_interpolate (node_inj T) hdeg)
  rw [Lagrange.interpolate_apply, eval_finsetSum] at h
  simp only [eval_pow, eval_X, eval_mul, eval_C] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight, mul_comm]

lemma key (T : ℕ) (b : ℕ → ℝ) (c : Fin (T + 1) → ℝ) (g : ℕ) :
    (∑ i : Fin (T + 1), weight i * b (g ^ (i.val + 1))) - c 0 =
      ∑ i : Fin (T + 1), weight i * (b (g ^ (i.val + 1)) -
        ∑ t : Fin (T + 1), c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val) := by
  have hl : ∀ i : Fin (T + 1), (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ =
      node i * (Real.log (g : ℝ))⁻¹ := by
    intro i
    rw [Nat.cast_pow, Real.log_pow, node, mul_inv]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hl, mul_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∑ t : Fin (T + 1), ∑ i : Fin (T + 1),
      weight i * (c t * (node i ^ t.val * (Real.log (g : ℝ))⁻¹ ^ t.val)) = c 0 := by
    have : ∀ t : Fin (T + 1), ∑ i : Fin (T + 1),
        weight i * (c t * (node i ^ t.val * (Real.log (g : ℝ))⁻¹ ^ t.val)) =
        c t * (Real.log (g : ℝ))⁻¹ ^ t.val * ∑ i : Fin (T + 1), weight i * node i ^ t.val := by
      intro t; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    simp_rw [this, sum_weight_pow T _ (Nat.lt_succ_iff.mp (Fin.is_lt _))]
    rw [Fin.sum_univ_succ]
    simp
  rw [this]

theorem sol : ∀ (T : ℕ) (b : ℕ → ℝ) (c : Fin (T + 1) → ℝ),
    (fun g => b g - ∑ t : Fin (T + 1), c t * (Real.log (g : ℝ))⁻¹ ^ t.val)
      =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) →
    (fun g => (∑ i : Fin (T + 1), weight i * b (g ^ (i.val + 1))) - c 0)
      =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
  intro T b c h
  simp_rw [key T b c]
  apply IsBigO.fun_sum
  intro i _
  refine IsBigO.const_mul_left ?_ _
  have htend : Tendsto (fun g : ℕ => g ^ (i.val + 1)) atTop atTop :=
    tendsto_pow_atTop (Nat.succ_ne_zero _)
  refine (h.comp_tendsto htend).trans ?_
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with g hg
  simp only [Function.comp, Nat.cast_pow, norm_inv, norm_pow, Real.norm_natCast, one_mul]
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  apply inv_anti₀ (by positivity)
  exact le_self_pow₀ hg' (Nat.succ_ne_zero _)

end OMA.P_mo_316816

theorem OMA.solution : type_of% @OMA.S_mo_316816.main := by
  exact OMA.P_mo_316816.sol
