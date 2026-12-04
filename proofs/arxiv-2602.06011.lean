import OMAStatements.S_arxiv_2602_06011

open OMA.S_arxiv_2602_06011

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06011.main := by
  intro V C _ _ _ _ cluster A
  let count (c : C) := (A.filter fun v => cluster v = c).card
  change _ = if ∀ c, Even (count c) then (2 : ℤ) ^ Fintype.card C else 0
  have regroup (spins : C → Bool) :
      (∏ v ∈ A, sign (spins (cluster v))) = ∏ c, sign (spins c) ^ count c := by
    simpa only [Finset.prod_const, count] using
      (Finset.prod_fiberwise' A cluster (fun c => sign (spins c))).symm
  simp_rw [regroup]
  rw [← Fintype.prod_sum (fun c (b : Bool) => sign b ^ count c)]
  have sign_sum (n : ℕ) : (∑ b : Bool, sign b ^ n) = if Even n then 2 else 0 := by
    rw [Fintype.sum_bool]
    by_cases h : Even n
    · simp [sign, h, h.neg_one_pow]
    · simp [sign, h, (Nat.not_even_iff_odd.mp h).neg_one_pow]
  simp_rw [sign_sum]
  by_cases h : ∀ c, Even (count c)
  · simp [h, Finset.prod_const]
  · obtain ⟨c, hc⟩ := not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)

