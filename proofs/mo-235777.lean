import OMAStatements.S_mo_235777

theorem OMA.solution : type_of% @OMA.S_mo_235777.main := by
  intro n m z hm hz
  have hpow (j : ℕ) : z ^ j = z ^ (j % m) := by
    calc
      z ^ j = z ^ (j % m + m * (j / m)) :=
        congrArg (fun k : ℕ => z ^ k) (Nat.mod_add_div j m).symm
      _ = z ^ (j % m) := by rw [pow_add, pow_mul, hz, one_pow, mul_one]
  have hmod : ∀ j ∈ Finset.range (n + 1), j % m ∈ Finset.range m :=
    fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hm)
  simp only [Polynomial.bernoulli_def, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    map_mul, map_natCast, Rat.coe_castHom]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => j % m) hmod]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j hj => ?_
  rw [hpow j, (Finset.mem_filter.mp hj).2]
