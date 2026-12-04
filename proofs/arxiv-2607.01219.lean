import OMAStatements.S_arxiv_2607_01219

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_01219.main := by
  intro b L P Δ p hLP hΔ hEven hp _ hb j hj w χ f
  have hw (m : ℤ) (hm : P ≤ m) : w (m + Δ) = w m := by
    change (-1 : ℚ) ^ (m + Δ) * (b (m + Δ) : ℚ) = (-1 : ℚ) ^ m * (b m : ℚ)
    rw [hb m hm, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), hEven.neg_one_zpow, mul_one]
  have hsplit {a c d : ℤ} (hac : a ≤ c) (hcd : c ≤ d) :
      (∑ m ∈ Finset.Ico a c, w m) + (∑ m ∈ Finset.Ico c d, w m) =
        ∑ m ∈ Finset.Ico a d, w m := by
    rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a c d),
      Finset.Ico_union_Ico_eq_Ico hac hcd]
  have hsingle (k : ℤ) : Finset.Ico k (k + 1) = {k} := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  have hwindow (k : ℤ) (hk : P ≤ k) :
      (∑ m ∈ Finset.Ico k (k + Δ), w m) = ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    refine Int.leInduction (motive := fun k _ =>
      (∑ m ∈ Finset.Ico k (k + Δ), w m) = ∑ m ∈ Finset.Ico P (P + Δ), w m)
      rfl ?_ k hk
    intro t ht ih
    have hleft := hsplit (a := t) (c := t + 1) (d := t + Δ + 1) (by omega) (by omega)
    have hright := hsplit (a := t) (c := t + Δ) (d := t + Δ + 1) (by omega) (by omega)
    rw [hsingle, Finset.sum_singleton] at hleft hright
    rw [hw t ht, ih] at hright
    rw [show t + 1 + Δ = t + Δ + 1 by omega]
    linear_combination hleft - hright
  have hmean : (Δ : ℚ) * χ = ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    have hΔq : (Δ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hΔ)
    dsimp only [χ]
    rw [mul_comm, div_mul_cancel₀ _ hΔq]
  have hsum := hsplit (a := L) (c := j + p + 1) (d := j + p + 1 + Δ)
    (by omega) (by omega)
  rw [hwindow (j + p + 1) (by omega), ← hmean] at hsum
  change (j : ℚ) * χ - (∑ m ∈ Finset.Ico L (j + p + 1), w m) =
    ((j + Δ : ℤ) : ℚ) * χ - ∑ m ∈ Finset.Ico L (j + Δ + p + 1), w m
  rw [show j + Δ + p + 1 = j + p + 1 + Δ by omega, ← hsum, Int.cast_add, add_mul]
  ring
