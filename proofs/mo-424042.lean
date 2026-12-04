import OMAStatements.S_mo_424042

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw hsum
  have htotal : (∑ i, ((u i - v i)^2 + (v i - w i)^2 + (w i - u i)^2)) = 0 := by
    calc
      _ = ∑ i, (3 * ((u i)^2 + (v i)^2 + (w i)^2) - (u i + v i + w i)^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
          Finset.sum_add_distrib, hu, hv, hw, hsum]
        norm_num
  have hnonneg (i : Fin n) : 0 ≤ (u i - v i)^2 + (v i - w i)^2 + (w i - u i)^2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hzero (i : Fin n) : (u i - v i)^2 + (v i - w i)^2 + (w i - u i)^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp htotal i
      (Finset.mem_univ i)
  constructor
  · funext i
    refine sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)
    nlinarith only [hzero i, sq_nonneg (v i - w i), sq_nonneg (w i - u i)]
  · funext i
    refine sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)
    nlinarith only [hzero i, sq_nonneg (u i - v i), sq_nonneg (w i - u i)]
