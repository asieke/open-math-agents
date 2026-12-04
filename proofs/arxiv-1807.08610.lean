import OMAStatements.S_arxiv_1807_08610

namespace OMA.S_arxiv_1807_08610

lemma walks_swap (S : Steps) (n : ℕ) (x y : ℤ) :
    walks S n x y = walks S n y x := by
  induction n generalizing x y with
  | zero => simp only [walks, and_comm]
  | succ n ih =>
    by_cases h : x < 0 ∧ y < 0
    · simp only [walks, if_pos h, if_pos h.symm]
    · have h' : ¬ (y < 0 ∧ x < 0) := fun h' => h h'.symm
      simp only [walks, if_neg h, if_neg h']
      rw [ih (x - 1) (y - 1), ih (x + 1) (y + 1), ih (x - 1) y, ih x (y - 1),
        ih (x + 1) y, ih x (y + 1)]
      ring

lemma walks_forbidden (S : Steps) (n : ℕ) (x y : ℤ) (hx : x < 0) (hy : y < 0) :
    walks S n x y = 0 := by
  cases n with
  | zero =>
    have hx' : x ≠ 0 := by omega
    simp [walks, hx']
  | succ n => simp [walks, hx, hy]

def lower_diag_weight (x y : ℤ) : ℤ :=
  if 0 ≤ x ∧ y < x then 2 else if 0 ≤ x ∧ x = y then 1 else 0

lemma lower_diag_weighted (f : ℤ → ℤ → ℤ) (x y : ℤ) :
    2 * lower f x y + diag f x y = lower_diag_weight x y * f x y := by
  unfold lower_diag_weight lower diag
  split_ifs <;> omega

lemma weight_ne (f : ℤ → ℤ → ℤ)
    (hzero : ∀ x y, x < 0 → y < 0 → f x y = 0) (x y : ℤ) :
    lower_diag_weight x y * f (x - 1) (y - 1) =
      2 * lower f (x - 1) (y - 1) + diag f (x - 1) (y - 1) := by
  unfold lower_diag_weight lower diag
  split_ifs <;> (try omega) <;>
    rw [hzero (x - 1) (y - 1) (by omega) (by omega)] <;> omega

lemma weight_sw (f : ℤ → ℤ → ℤ) (x y : ℤ) :
    lower_diag_weight x y * f (x + 1) (y + 1) =
      2 * lower f (x + 1) (y + 1) + diag f (x + 1) (y + 1) -
        2 * axis f (x + 1) (y + 1) - origin f (x + 1) (y + 1) := by
  unfold lower_diag_weight lower diag axis origin
  split_ifs <;> (try omega)
  have hx : x + 1 = 0 := by omega
  have hy : y + 1 = 0 := by omega
  rw [hx, hy]
  omega

lemma weight_en (f : ℤ → ℤ → ℤ)
    (hzero : ∀ x y, x < 0 → y < 0 → f x y = 0)
    (hsym : ∀ x y, f x y = f y x) (x y : ℤ) :
    lower_diag_weight x y * (f (x - 1) y + f x (y - 1)) =
      2 * (lower f (x - 1) y + lower f x (y - 1) + diag f (x - 1) y) := by
  unfold lower_diag_weight lower diag
  split_ifs <;> (try omega)
  all_goals
    first
    | rw [hzero (x - 1) y (by omega) (by omega)]
      omega
    | rw [hsym (x - 1) y, show y = x by omega]
      omega

lemma weight_ws (f : ℤ → ℤ → ℤ) (hsym : ∀ x y, f x y = f y x) (x y : ℤ) :
    lower_diag_weight x y * (f (x + 1) y + f x (y + 1)) =
      2 * (lower f (x + 1) y + lower f x (y + 1) + diag f x (y + 1) -
        axis f (x + 1) y) := by
  unfold lower_diag_weight lower diag axis
  split_ifs <;> (try omega)
  rw [hsym (x + 1) y, show y = x by omega]
  omega

end OMA.S_arxiv_1807_08610

open OMA.S_arxiv_1807_08610

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_08610.main := by
  intro S x y
  constructor
  · by_cases h : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp [walks, lower, diag]
    · simp [walks, lower, diag, h]
  · intro n
    dsimp only
    rw [lower_diag_weighted, walks]
    have hcut (a : ℤ) : lower_diag_weight x y * (if x < 0 ∧ y < 0 then 0 else a) =
        lower_diag_weight x y * a := by
      by_cases h : x < 0 ∧ y < 0
      · have hx : ¬ 0 ≤ x := by omega
        simp [lower_diag_weight, h, hx]
      · simp [h]
    rw [hcut, mul_add, mul_add, mul_add]
    simp only [mul_left_comm (lower_diag_weight x y)]
    rw [weight_ne (walks S n) (walks_forbidden S n), weight_sw,
      weight_en (walks S n) (walks_forbidden S n) (walks_swap S n),
      weight_ws (walks S n) (walks_swap S n)]
    ring
