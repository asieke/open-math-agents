import OMAStatements.S_mo_414824

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_414824.main := by
  intro X Y _ _ _ _ _ _ μ _ s δ f k a hs hδ hf hex hsep
  classical
  set D : ℝ := ∑ i, ∑ j, dist (a i) (a j) with hD
  have hDle : ∀ i j, dist (a i) (a j) ≤ D := by
    intro i j
    have h1 : dist (a i) (a j) ≤ ∑ j', dist (a i) (a j') :=
      Finset.single_le_sum (f := fun j' => dist (a i) (a j')) (fun _ _ => dist_nonneg) (Finset.mem_univ j)
    have h2 : ∑ j', dist (a i) (a j') ≤ D :=
      Finset.single_le_sum (f := fun i' => ∑ j', dist (a i') (a j')) (fun _ _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)) (Finset.mem_univ i)
    linarith
  have hfd : ∀ x y, dist (f x) (f y) ≤ D := by
    intro x y
    obtain ⟨i, hi⟩ := hex x
    obtain ⟨j, hj⟩ := hex y
    rw [hi, hj]; exact hDle i j
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => dist_nonneg))
  set u : X → (Fin k → ℝ) := fun x i => dist (f x) (a i) with hu
  have hdist : ∀ x y, dist (u x) (u y) = dist (f x) (f y) := by
    intro x y
    apply le_antisymm
    · rw [dist_pi_le_iff dist_nonneg]
      intro i
      rw [Real.dist_eq]
      have h1 := dist_triangle (f x) (f y) (a i)
      have h2 := dist_triangle (f y) (f x) (a i)
      rw [dist_comm (f y) (f x)] at h2
      rw [abs_le]
      constructor <;> simp only [hu] <;> linarith
    · obtain ⟨j, hj⟩ := hex x
      have h := dist_le_pi_dist (u x) (u y) j
      rw [Real.dist_eq] at h
      have e1 : u x j = 0 := by simp only [hu, hj, dist_self]
      have e2 : u y j = dist (f y) (f x) := by simp only [hu, hj]
      rw [e1, e2, zero_sub, abs_neg, abs_of_nonneg dist_nonneg, dist_comm] at h
      exact h
  have hmeas : Measurable u := by
    refine measurable_pi_iff.mpr (fun i => ?_)
    exact (continuous_id.dist continuous_const).measurable.comp hf
  have hδs : 0 < δ ^ s := Real.rpow_pos_of_pos hδ s
  have hv : ∀ p : Set.range u, ∃ x, u x = p.1 := fun p => Set.mem_range.mp p.2
  refine ⟨u, fun p => f (Classical.choose (hv p)), hmeas, ?_, hdist, ?_, ?_⟩
  · intro i
    refine ⟨?_, fun _ => D / δ ^ s, integrable_const _, fun _ => by positivity, ∅, by simp, ?_⟩
    · refine Integrable.of_bound (C := D) ?_ ?_
      · exact (measurable_pi_apply i |>.comp hmeas).aestronglyMeasurable
      · refine Filter.Eventually.of_forall (fun x => ?_)
        obtain ⟨j, hj⟩ := hex x
        simp only [hu, hj, Real.norm_eq_abs]
        rw [abs_of_nonneg dist_nonneg]
        exact hDle j i
    · intro x _ y _
      have h1 : dist (u x i) (u y i) ≤ dist (u x) (u y) := dist_le_pi_dist (u x) (u y) i
      rw [hdist] at h1
      by_cases hxy : f x = f y
      · rw [hxy, dist_self] at h1
        refine h1.trans ?_
        positivity
      · have hd := hsep x y hxy
        have h2 : δ ^ s ≤ dist x y ^ s := Real.rpow_le_rpow hδ.le hd hs.le
        have h3 : D ≤ D / δ ^ s * dist x y ^ s := by
          calc D = D / δ ^ s * δ ^ s := by field_simp
            _ ≤ D / δ ^ s * dist x y ^ s := by gcongr
        have h4 : 0 ≤ D / δ ^ s * dist x y ^ s := by positivity
        calc dist (u x i) (u y i) ≤ D := h1.trans (hfd x y)
          _ ≤ D / δ ^ s * dist x y ^ s := h3
          _ ≤ _ := by linarith
  · refine LipschitzWith.of_dist_le_mul (fun p q => ?_)
    have hp := Classical.choose_spec (hv p)
    have hq := Classical.choose_spec (hv q)
    simp only [NNReal.coe_one, one_mul]
    refine le_of_eq ?_
    calc dist (f (Classical.choose (hv p))) (f (Classical.choose (hv q)))
        = dist (u (Classical.choose (hv p))) (u (Classical.choose (hv q))) := (hdist _ _).symm
      _ = dist p q := by rw [hp, hq, Subtype.dist_eq]
  · intro x
    have hp := Classical.choose_spec (hv (Set.rangeFactorization u x))
    have : dist (f (Classical.choose (hv (Set.rangeFactorization u x)))) (f x) = 0 := by
      rw [← hdist, hp]
      simp [Set.rangeFactorization]
    exact dist_eq_zero.mp this
