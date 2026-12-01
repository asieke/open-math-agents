import OMAReductions.R_oeis_a354516_R1

open OMA.S_oeis_a354516

theorem OMA.solution : OMA.R_oeis_a354516_R1.H1 := by
  intro k
  by_cases hk : k = 0
  · subst k
    rw [if_pos rfl, numSol, Set.encard_eq_top_iff]
    apply Set.Infinite.mono _ Nat.infinite_setOfPred_prime
    intro p hp
    change p.Prime at hp
    exact ⟨hp.two_le, by simp [gpf, hp.primeFactors]⟩
  · rw [if_neg hk, numSol]
    have himage : {m : ℕ | 2 ≤ m ∧ m - gpf m = k} =
        (fun p : ℕ => k + p) '' {p : ℕ | p.Prime ∧ p ∣ k ∧ gpf (k + p) = p} := by
      ext m
      constructor
      · rintro ⟨hm, hgap⟩
        obtain ⟨p, hp, hsup⟩ :=
          Finset.exists_mem_eq_sup m.primeFactors (Nat.nonempty_primeFactors.mpr hm) id
        have hmem : gpf m ∈ m.primeFactors := by
          rw [gpf, hsup]
          exact hp
        have hle := Nat.le_of_mem_primeFactors hmem
        have hadd : k + gpf m = m := by omega
        refine ⟨gpf m, ⟨Nat.prime_of_mem_primeFactors hmem, ?_, by rw [hadd]⟩, hadd⟩
        rw [← hgap]
        exact Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hmem) (dvd_refl _)
      · rintro ⟨p, ⟨hp, _, hg⟩, rfl⟩
        exact ⟨hp.two_le.trans (Nat.le_add_left p k), by simp [hg]⟩
    rw [himage]
    have hinj : Function.Injective (fun p : ℕ => k + p) := fun _ _ h => Nat.add_left_cancel h
    exact hinj.encard_image _
