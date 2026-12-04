import OMAStatements.S_mo_271626

namespace OMA.S_mo_271626

def counterA : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => if n % 2 = 0 then counterA (n / 2) else counterA (n / 2 / 2)
termination_by n => n
decreasing_by all_goals omega

lemma counterA_even (k : ℕ) : counterA (2 * k + 2) = counterA k := by
  rw [counterA, if_pos (show 2 * k % 2 = 0 by omega), show 2 * k / 2 = k by omega]

lemma counterA_odd (k : ℕ) : counterA (2 * k + 3) = counterA (k / 2) := by
  rw [show 2 * k + 3 = (2 * k + 1) + 2 by omega, counterA,
    if_neg (show (2 * k + 1) % 2 ≠ 0 by omega), show (2 * k + 1) / 2 = k by omega]

lemma counterA_bounds (n : ℕ) : 0 ≤ counterA n ∧ counterA n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [counterA]
    | succ n =>
      cases n with
      | zero => simp [counterA]
      | succ n =>
        rw [counterA]
        split
        · exact ih (n / 2) (by omega)
        · exact ih (n / 2 / 2) (by omega)

def counterY (k : ℕ) : ℝ := counterA (k / 2)

lemma counterY_pair (k : ℕ) : counterY (2 * k + 2) = counterY (2 * k + 3) := by
  unfold counterY
  rw [show (2 * k + 2) / 2 = k + 1 by omega, show (2 * k + 3) / 2 = k + 1 by omega]

lemma counterY_first (k : ℕ) : counterY (4 * k + 5) = counterY (2 * k + 1) := by
  unfold counterY
  rw [show (4 * k + 5) / 2 = 2 * k + 2 by omega, counterA_even,
    show (2 * k + 1) / 2 = k by omega]

lemma counterY_second (k : ℕ) : counterY (4 * k + 7) = counterY k := by
  unfold counterY
  rw [show (4 * k + 7) / 2 = 2 * k + 3 by omega, counterA_odd]

def counterX : ℕ → ℝ
  | 0 => 0
  | n + 1 => if n % 2 = 0 then counterY (n / 2) else 1 - counterY (n / 2)

lemma counterX_odd (k : ℕ) : counterX (2 * k + 1) = counterY k := by
  rw [counterX, if_pos (show 2 * k % 2 = 0 by omega), show 2 * k / 2 = k by omega]

lemma counterX_even (k : ℕ) : counterX (2 * k + 2) = 1 - counterY k := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, counterX,
    if_neg (show (2 * k + 1) % 2 ≠ 0 by omega), show (2 * k + 1) / 2 = k by omega]

end OMA.S_mo_271626

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271626.main) := by
  open OMA.S_mo_271626 in
  intro bound
  have h1 : counterX 1 = 0 := by
    change counterX (2 * 0 + 1) = 0
    rw [counterX_odd]
    change counterA 0 = 0
    rw [counterA]
  have h3 : counterX 3 = 0 := by
    change counterX (2 * 1 + 1) = 0
    rw [counterX_odd]
    change counterA 0 = 0
    rw [counterA]
  have h7 : counterX 7 = 1 := by
    change counterX (2 * 3 + 1) = 1
    rw [counterX_odd]
    change counterA 1 = 1
    rw [counterA]
  have feasible : Feasible counterX := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      rw [counterX]
      unfold counterY
      split
      · exact (counterA_bounds (n / 2 / 2)).1
      · exact sub_nonneg.mpr (counterA_bounds (n / 2 / 2)).2
    · intro k
      rw [counterX_odd, counterX_even]
      ring
    · norm_num [h1, h3]
    · norm_num [h1, h3, h7]
    · intro k
      rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by omega,
        show 4 * k + 5 = 2 * (2 * k + 2) + 1 by omega,
        show 4 * k + 7 = 2 * (2 * k + 3) + 1 by omega,
        show 8 * k + 11 = 2 * (4 * k + 5) + 1 by omega]
      simp only [counterX_odd, counterY_pair, counterY_first]
      ring
    · intro k
      rw [show 4 * k + 5 = 2 * (2 * k + 2) + 1 by omega,
        show 4 * k + 7 = 2 * (2 * k + 3) + 1 by omega,
        show 8 * k + 15 = 2 * (4 * k + 7) + 1 by omega]
      simp only [counterX_odd, counterY_pair, counterY_second]
      ring
  have lower := bound counterX feasible
  rw [h3] at lower
  norm_num at lower
