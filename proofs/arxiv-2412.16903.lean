import OMAStatements.S_arxiv_2412_16903

namespace OMA.Work241216903
open OMA.S_arxiv_2412_16903

variable (S : Set ℕ)

lemma mul_zero_left (v : ℕ+ →₀ ℤ) : mul S 0 v = 0 := by simp [mul]
lemma mul_zero_right (u : ℕ+ →₀ ℤ) : mul S u 0 = 0 := by simp [mul]

lemma mul_add_left (u₁ u₂ v : ℕ+ →₀ ℤ) : mul S (u₁ + u₂) v = mul S u₁ v + mul S u₂ v := by
  unfold mul
  rw [Finsupp.sum_add_index']
  · intro s; simp
  · intro s a b; simp [add_mul, add_smul, Finsupp.sum_add]

lemma mul_add_right (u v₁ v₂ : ℕ+ →₀ ℤ) : mul S u (v₁ + v₂) = mul S u v₁ + mul S u v₂ := by
  unfold mul
  rw [← Finsupp.sum_add]
  congr 1
  funext s a
  rw [Finsupp.sum_add_index']
  · intro t; simp
  · intro t b c; simp [mul_add, add_smul]

lemma mul_single_single (s t : ℕ+) (a b : ℤ) :
    mul S (Finsupp.single s a) (Finsupp.single t b) = (a * b) • bp S s t := by
  simp [mul, Finsupp.sum_single_index]

lemma mul_comm' (u v : ℕ+ →₀ ℤ) : mul S u v = mul S v u := by
  unfold mul
  rw [Finsupp.sum_comm]
  congr 1
  funext t b
  congr 1
  funext s a
  have : bp S s t = bp S t s := by
    unfold bp
    by_cases h : (s : ℕ) = t
    · have : s = t := PNat.coe_injective h
      subst this; rfl
    · rw [if_neg h, if_neg (Ne.symm h), min_comm]
  rw [this, _root_.mul_comm]

lemma mul_zsmul_left (k : ℤ) (u v : ℕ+ →₀ ℤ) : mul S (k • u) v = k • mul S u v := by
  have := map_zsmul (AddMonoidHom.mk' (fun u => mul S u v) (fun a b => mul_add_left S a b v)) k u
  simpa using this

lemma mul_zsmul_right (k : ℤ) (u v : ℕ+ →₀ ℤ) : mul S u (k • v) = k • mul S u v := by
  rw [mul_comm', mul_zsmul_left, mul_comm']

lemma single_eq_x (s : ℕ+) : Finsupp.single s (1 : ℤ) = x (s : ℕ) := by
  simp [x]

lemma xx_ne (m n : ℕ) (h : m ≠ n) : mul S (x m) (x n) = 2 • x (min m n) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp [x, mul_zero_left]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [x, mul_zero_right]
  lift m to ℕ+ using hm
  lift n to ℕ+ using hn
  rw [← single_eq_x, ← single_eq_x, mul_single_single]
  simp [bp, h]

lemma xx_self_mem (n : ℕ) (hn : 0 < n) (h : n ∈ S) :
    mul S (x n) (x n) = x (n - 1) + x (n + 1) := by
  lift n to ℕ+ using hn
  rw [← single_eq_x, mul_single_single]
  simp [bp, h]

lemma xx_self_not_mem (n : ℕ) (hn : 0 < n) (h : n ∉ S) :
    mul S (x n) (x n) = 2 • x n := by
  lift n to ℕ+ using hn
  have e := single_eq_x n
  rw [← e, mul_single_single, e]
  simp [bp, h]

lemma swap_lt (hS : ∀ n, n ∈ S → n + 1 ∉ S) (s t r : ℕ) (hs : 0 < s) (ht : 0 < t)
    (htr : t < r) :
    mul S (mul S (x s) (x t)) (x r) = mul S (mul S (x s) (x r)) (x t) := by
  have hr : 0 < r := by omega
  by_cases hst : s = t
  · subst hst
    rw [xx_ne S s r (by omega), min_eq_left (by omega)]
    by_cases hm : s ∈ S
    · rw [xx_self_mem S s hs hm]
      simp only [two_nsmul, mul_add_left]
      rw [xx_self_mem S s hs hm, xx_ne S (s - 1) r (by omega), min_eq_left (by omega)]
      by_cases h1 : s + 1 = r
      · subst h1
        rw [xx_self_not_mem S (s + 1) (by omega) (hS s hm)]
        simp only [two_nsmul]
        abel
      · rw [xx_ne S (s + 1) r h1, min_eq_left (by omega)]
        simp only [two_nsmul]
        abel
    · rw [xx_self_not_mem S s hs hm]
      simp only [two_nsmul, mul_add_left]
      rw [xx_self_not_mem S s hs hm, xx_ne S s r (by omega), min_eq_left (by omega)]
  · rw [xx_ne S s t hst]
    simp only [two_nsmul, mul_add_left]
    rw [xx_ne S (min s t) r (by omega)]
    by_cases hsr : s = r
    · subst hsr
      have e : min (min s t) s = t := by omega
      rw [e]
      by_cases hm : s ∈ S
      · rw [xx_self_mem S s hs hm, mul_add_left, xx_ne S (s + 1) t (by omega)]
        have e2 : min (s + 1) t = t := by omega
        rw [e2]
        by_cases h1 : s - 1 = t
        · have h2 : t ∉ S := fun h => hS t h (by rwa [show t + 1 = s by omega])
          rw [h1, xx_self_not_mem S t ht h2]
        · rw [xx_ne S (s - 1) t h1]
          have e3 : min (s - 1) t = t := by omega
          rw [e3]
      · rw [xx_self_not_mem S s hs hm]
        simp only [two_nsmul, mul_add_left]
        rw [xx_ne S s t hst]
        have e3 : min s t = t := by omega
        rw [e3]
        simp only [two_nsmul]
    · rw [xx_ne S s r hsr]
      simp only [two_nsmul, mul_add_left]
      rw [xx_ne S (min s r) t (by omega)]
      have e : min (min s t) r = min (min s r) t := by omega
      rw [e]
      simp only [two_nsmul]

lemma swap (hS : ∀ n, n ∈ S → n + 1 ∉ S) (s t r : ℕ) (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    mul S (mul S (x s) (x t)) (x r) = mul S (mul S (x s) (x r)) (x t) := by
  rcases Nat.lt_trichotomy t r with h | h | h
  · exact swap_lt S hS s t r hs ht h
  · subst h; rfl
  · exact (swap_lt S hS s r t hs hr h).symm

lemma assoc_basis (hS : ∀ n, n ∈ S → n + 1 ∉ S) (s t r : ℕ+) :
    mul S (mul S (Finsupp.single s 1) (Finsupp.single t 1)) (Finsupp.single r 1) =
      mul S (Finsupp.single s 1) (mul S (Finsupp.single t 1) (Finsupp.single r 1)) := by
  rw [single_eq_x, single_eq_x, single_eq_x]
  rw [mul_comm' S (x s) (mul S (x t) (x r)), swap S hS t r s t.pos r.pos s.pos,
    mul_comm' S (x t) (x s)]

lemma assoc (hS : ∀ n, n ∈ S → n + 1 ∉ S) (u v w : ℕ+ →₀ ℤ) :
    mul S (mul S u v) w = mul S u (mul S v w) := by
  induction u using Finsupp.induction_linear with
  | zero => simp [mul_zero_left]
  | add u₁ u₂ h₁ h₂ => simp [mul_add_left, h₁, h₂]
  | single s a =>
    induction v using Finsupp.induction_linear with
    | zero => simp [mul_zero_left, mul_zero_right]
    | add v₁ v₂ h₁ h₂ => simp [mul_add_left, mul_add_right, h₁, h₂]
    | single t b =>
      induction w using Finsupp.induction_linear with
      | zero => simp [mul_zero_right]
      | add w₁ w₂ h₁ h₂ => simp [mul_add_right, h₁, h₂]
      | single r c =>
        rw [← Finsupp.smul_single_one s a, ← Finsupp.smul_single_one t b,
          ← Finsupp.smul_single_one r c]
        simp only [mul_zsmul_left, mul_zsmul_right]
        rw [assoc_basis S hS]

lemma x_nonneg (n : ℕ) (r : ℕ+) : 0 ≤ x n r := by
  unfold x
  split_ifs
  · rw [Finsupp.single_apply]
    split_ifs <;> simp
  · simp

lemma bp_nonneg (s t r : ℕ+) : 0 ≤ bp S s t r := by
  unfold bp
  split_ifs
  · simp only [Finsupp.add_apply]
    exact add_nonneg (x_nonneg _ _) (x_nonneg _ _)
  · simp only [Finsupp.smul_apply]
    exact nsmul_nonneg (x_nonneg _ _) _
  · simp only [Finsupp.smul_apply]
    exact nsmul_nonneg (x_nonneg _ _) _

lemma f_x (n : ℕ) : f (x n) = n := by
  unfold f x
  split_ifs with h
  · simp [Finsupp.sum_single_index, PNat.toPNat'_coe h]
  · have : n = 0 := by omega
    subst this; simp

lemma f_add (u v : ℕ+ →₀ ℤ) : f (u + v) = f u + f v := by
  unfold f
  rw [Finsupp.sum_add_index']
  · intro s; simp
  · intro s a b; ring

lemma f_bp (s t : ℕ+) : f (bp S s t) = 2 * min (s : ℤ) t := by
  unfold bp
  split_ifs with h1 h2
  · have hs := s.pos
    rw [f_add, f_x, f_x, ← h1]
    simp only [min_self]
    push_cast [Nat.cast_sub hs]
    ring
  · rw [two_nsmul, f_add, f_x, ← h1]
    simp only [min_self]
    ring
  · rw [two_nsmul, f_add, f_x]
    push_cast
    ring

end OMA.Work241216903

open OMA.S_arxiv_2412_16903 OMA.Work241216903

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16903.main := by
  intro S hS
  refine ⟨assoc S hS, mul_comm' S, ?_, ?_, ?_⟩
  · intro s t r
    rw [mul_single_single]
    simpa using bp_nonneg S s t r
  · rw [mul_single_single]
    have e : Nat.toPNat' 1 = 1 := rfl
    simp [bp, x, e]
  · intro s t
    rw [mul_single_single]
    simpa using f_bp S s t
