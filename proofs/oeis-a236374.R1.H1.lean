import OMAReductions.R_oeis_a236374_R1

namespace OMA.R_oeis_a236374_R1

open OMA.S_oeis_a236374

lemma good_of_sum {n k : ℕ}
    (h : 4 * Nat.totient k + Nat.totient (n - k) ∈ ([24, 56, 96, 120] : List ℕ)) :
    Good n k := by
  have h3 : Nat.totient 3 = 2 := by decide +kernel
  have h7 : Nat.totient 7 = 6 := by decide +kernel
  have h12 : Nat.totient 12 = 4 := by decide +kernel
  have h15 : Nat.totient 15 = 8 := by decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> norm_num [Good, h, h3, h7, h12, h15]

-- Entry zero supplies the witness for n = 32.
def witness (n : ℕ) : ℕ :=
  ([8, 13, 1, 2, 4, 3, 4, 22, 6, 21, 12, 3, 4, 1,
    2, 23, 28, 8, 15, 1, 2, 12, 6, 2, 22, 42, 7, 11,
    5, 16, 22, 3, 4, 10, 6, 1, 2, 4, 22, 6, 16, 9,
    23, 7, 20, 9, 14, 27, 5, 17, 14, 8, 44, 10, 16, 5,
    16, 9, 8, 18, 10, 5, 12, 6, 8, 17, 10, 15, 12] : List ℕ).getD (n - 32) 0

end OMA.R_oeis_a236374_R1

open OMA.R_oeis_a236374_R1

theorem OMA.solution : OMA.R_oeis_a236374_R1.H1 := by
  intro n hn h31
  refine ⟨witness n, ?_⟩
  interval_cases n <;> exact ⟨by decide, by decide, good_of_sum (by decide +kernel)⟩
