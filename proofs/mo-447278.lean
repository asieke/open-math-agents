import OMAStatements.S_mo_447278

namespace OMA.S_mo_447278.Pf

/-- The right-hand side of the identity. -/
def R (n : ℕ) : ℚ := ((∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (T n k : ℤ) : ℤ) : ℚ) /
      (((Finset.range (n + 1)).lcm fun k => k + 1 : ℕ) : ℚ)

theorem R_rec : ∀ n : ℕ, n < 31 →
    R n = 1 - ∑ k ∈ Finset.range n, (n.choose k : ℚ) / (n - k + 1) * R k := by
  decide +kernel

theorem bern_eq : ∀ n : ℕ, n < 31 → bernoulli' n = R n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [bernoulli'_def, R_rec n hn]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ih k (Finset.mem_range.mp hk) (lt_trans (Finset.mem_range.mp hk) hn)]

end OMA.S_mo_447278.Pf

theorem OMA.solution : type_of% @OMA.S_mo_447278.main := by
  intro n hn
  exact OMA.S_mo_447278.Pf.bern_eq n (Nat.lt_succ_of_le hn)
