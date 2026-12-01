import OMAReductions.R_oeis_a356591_R1

open Filter OMA.S_oeis_a356591

theorem OMA.solution : OMA.R_oeis_a356591_R1.H1 := by
  let total (N : ℕ) : Set ℕ := {k | k ∈ S ∧ k ≤ N}
  let odds (N : ℕ) : Set ℕ := {k | k ∈ S ∧ k ≤ N ∧ Odd k}
  let evens (N : ℕ) : Set ℕ := {k | k ∈ S ∧ k ≤ N ∧ Even k}
  intro h
  change Tendsto (fun N => ((odds N).ncard : ℝ) / (total N).ncard)
    atTop (nhds Real.goldenRatio⁻¹) at h
  change Tendsto (fun N => ((evens N).ncard : ℝ) / (total N).ncard)
    atTop (nhds (Real.goldenRatio⁻¹ ^ 2))
  have hφ : 1 - Real.goldenRatio⁻¹ = Real.goldenRatio⁻¹ ^ 2 := by
    rw [Real.inv_goldenRatio, sub_neg_eq_add, neg_sq, Real.goldenConj_sq, add_comm]
  rw [← hφ]
  apply (tendsto_const_nhds.sub h).congr'
  filter_upwards [h.eventually_const_lt (inv_pos.mpr Real.goldenRatio_pos)] with N hpos
  have hne : ((total N).ncard : ℝ) ≠ 0 := by
    intro hz
    simp [hz] at hpos
  have hu : odds N ∪ evens N = total N := by
    ext k
    change (k ∈ S ∧ k ≤ N ∧ Odd k) ∨ (k ∈ S ∧ k ≤ N ∧ Even k) ↔ k ∈ S ∧ k ≤ N
    rcases Nat.even_or_odd k with hk | hk <;> tauto
  have hd : Disjoint (odds N) (evens N) := by
    exact Set.disjoint_left.mpr fun _ ho he => Nat.not_odd_iff_even.mpr he.2.2 ho.2.2
  have hcard := Set.ncard_union_eq hd
    ((Set.finite_Iic N).subset fun _ hk => hk.2.1)
    ((Set.finite_Iic N).subset fun _ hk => hk.2.1)
  rw [hu] at hcard
  have hsum : ((total N).ncard : ℝ) = (odds N).ncard + (evens N).ncard := by
    exact_mod_cast hcard
  change 1 - ((odds N).ncard : ℝ) / (total N).ncard = (evens N).ncard / (total N).ncard
  field_simp [hne]
  linarith
