import OMAReductions.R_Erdos396_erdos_396_R25
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R25.H1 := by
  have hA : ∀ n m : ℕ, m ≤ n → n.descFactorial m * (n - m).factorial = n.factorial := by
    intro n m hm
    rw [Nat.mul_comm]
    exact Nat.factorial_mul_descFactorial hm
  have hB : ∀ n : ℕ, n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    intro n
    have h := Nat.add_choose_mul_factorial_mul_factorial n n
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h2 : 2 * n = n + n := by ring
    rw [h2]
    exact h
  refine ⟨hA, hB, ?_⟩
  intro k n hkn
  have hm : k + 1 ≤ n := hkn
  have hdesc : (n - (k + 1)).factorial * n.descFactorial (k + 1) = n.factorial :=
    Nat.factorial_mul_descFactorial hm
  have hcent : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := hB n
  have hf_ne : (n - (k + 1)).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hg_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero _
  have hc_ne : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  have hd_ne : n.descFactorial (k + 1) ≠ 0 := (Nat.descFactorial_pos.mpr hm).ne'
  have ht_pos : 0 < (n - (k + 1)).factorial * n.factorial ^ 2 :=
    Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.factorial_pos _) 2)
  have e_left : ((n - (k + 1)).factorial * n.factorial ^ 2) * n.descFactorial (k + 1) =
      n.factorial ^ 3 := by
    have h1 : ((n - (k + 1)).factorial * n.factorial ^ 2) * n.descFactorial (k + 1) =
        ((n - (k + 1)).factorial * n.descFactorial (k + 1)) * n.factorial ^ 2 := by ring
    rw [h1, hdesc]
    ring
  have e_right : ((n - (k + 1)).factorial * n.factorial ^ 2) * n.centralBinom =
      (2 * n).factorial * (n - (k + 1)).factorial := by
    have h1 : ((n - (k + 1)).factorial * n.factorial ^ 2) * n.centralBinom =
        (n - (k + 1)).factorial * (n.centralBinom * n.factorial * n.factorial) := by ring
    rw [h1, hcent]
    ring
  refine ⟨?_, ?_⟩
  · have hiff := (Nat.mul_dvd_mul_iff_left ht_pos (b := n.descFactorial (k + 1)) (c := n.centralBinom))
    rw [e_left, e_right] at hiff
    exact hiff.symm
  · intro p
    have e1 : (n - (k + 1)).factorial.factorization p +
        (n.descFactorial (k + 1)).factorization p = n.factorial.factorization p := by
      have h := congrArg (fun x : ℕ => x.factorization p) hdesc
      rw [Nat.factorization_mul hf_ne hd_ne, Finsupp.add_apply] at h
      exact h
    have e2 : n.centralBinom.factorization p + n.factorial.factorization p +
        n.factorial.factorization p = (2 * n).factorial.factorization p := by
      have h := congrArg (fun x : ℕ => x.factorization p) hcent
      rw [Nat.factorization_mul (Nat.mul_ne_zero hc_ne hg_ne) hg_ne,
        Nat.factorization_mul hc_ne hg_ne, Finsupp.add_apply, Finsupp.add_apply] at h
      exact h
    constructor <;> intro hle <;> omega
