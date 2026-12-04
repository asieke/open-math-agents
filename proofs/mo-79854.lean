import OMAStatements.S_mo_79854

open MeasureTheory Filter
open scoped Topology

namespace OMA.S_mo_79854

lemma scaled_pow_entry_bounds {X : Type*} [PseudoMetricSpace X]
    (x : ℕ → X) (m : ℕ) (hm : 0 < (m : ℝ)) {D : ℝ}
    (diam : ∀ a b : X, dist a b ≤ D) (k : ℕ) (i j : Fin m) :
    0 ≤ (scaled x m ^ (k + 1)) i j ∧
      (scaled x m ^ (k + 1)) i j ≤ D ^ (k + 1) / (m : ℝ) := by
  have hscaled (a b : Fin m) :
      0 ≤ scaled x m a b ∧ scaled x m a b ≤ D / (m : ℝ) :=
    ⟨div_nonneg dist_nonneg hm.le, div_le_div_of_nonneg_right (diam _ _) hm.le⟩
  induction k generalizing i j with
  | zero => simpa only [Nat.zero_add, pow_one] using hscaled i j
  | succ k ih =>
    simp only [pow_succ _ (k + 1), Matrix.mul_apply]
    refine ⟨Finset.sum_nonneg (fun a _ => mul_nonneg (ih i a).1 (hscaled a j).1), ?_⟩
    calc
      _ ≤ ∑ _a : Fin m, (D ^ (k + 1) / (m : ℝ)) * (D / (m : ℝ)) :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul (ih i a).2 (hscaled a j).2 (hscaled a j).1
            ((ih i a).1.trans (ih i a).2)
      _ = D ^ (k + 1 + 1) / (m : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          pow_succ D (k + 1)]
        field_simp [ne_of_gt hm]

end OMA.S_mo_79854

open OMA.S_mo_79854

theorem OMA.solution : type_of% @OMA.S_mo_79854.main := by
  intro X instX Ω instΩ μ instμ sample D hD diam p hint
  let moment (n : ℕ) (ω : Ω) : ℝ :=
    ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace / (n + 1 : ℕ)
  have hpoint (n : ℕ) (ω : Ω) :
      0 ≤ moment n ω ∧ moment n ω ≤ D ^ (p + 1) / (n + 1 : ℕ) := by
    have hm : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hentry := scaled_pow_entry_bounds (sample ω) (n + 1) hm diam p
    have htrace :
        0 ≤ ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace ∧
          ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace ≤ D ^ (p + 1) := by
      unfold Matrix.trace
      refine ⟨Finset.sum_nonneg (fun i _ => (hentry i i).1), ?_⟩
      calc
        _ ≤ ∑ _i : Fin (n + 1), D ^ (p + 1) / (n + 1 : ℕ) :=
          Finset.sum_le_sum fun i _ => (hentry i i).2
        _ = D ^ (p + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hm]
    exact ⟨div_nonneg htrace.1 hm.le, div_le_div_of_nonneg_right htrace.2 hm.le⟩
  have hlimit : Tendsto (fun n : ℕ => D ^ (p + 1) / (n + 1 : ℕ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (D ^ (p + 1))).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ => ∫ ω, moment n ω ∂μ) atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimit ?_ ?_
  · intro n
    exact integral_nonneg fun ω => (hpoint n ω).1
  · intro n
    simpa only [integral_const, probReal_univ, one_smul] using
      (integral_mono (hint n) (integrable_const (D ^ (p + 1) / (n + 1 : ℕ)))
        (fun ω => (hpoint n ω).2))
