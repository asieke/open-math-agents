import OMAReductions.R_oeis_a400649_R1

namespace A400649Roundoff

open OMA.S_oeis_a400649

def advance {K : Type*} [Field K] (u x : K) : K := x ^ 2 / (2 * (u + x))

def exactError {K : Type*} [Field K] (u : K) (k : ℕ) : K :=
  2 * u / (((u + 1) / (u - 1)) ^ (2 ^ k) - 1)

def intError (Q : ℕ) : ℕ → ℕ
  | 0 => Q * (Q - 1)
  | k + 1 => (intError Q k) ^ 2 / (2 * (Q + intError Q k))

lemma integer_step (Q d : ℕ) (hQ : 0 < Q) :
    step Q (Q + d) = Q + d ^ 2 / (2 * (Q + d)) := by
  let x := Q + d
  have hx : 0 < x := by dsimp [x]; omega
  change (x + Q ^ 2 / x) / 2 = _
  calc
    _ = ((Q ^ 2 + x * x) / x) / 2 := by rw [Nat.add_mul_div_right _ _ hx, Nat.add_comm x]
    _ = (Q ^ 2 + x * x) / (x * 2) := Nat.div_div_eq_div_mul _ _ _
    _ = (d ^ 2 + Q * (x * 2)) / (x * 2) := by congr 1; dsimp [x]; ring
    _ = Q + d ^ 2 / (2 * (Q + d)) := by
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm Q, Nat.mul_comm x 2]

lemma orbit (Q k : ℕ) (hQ : 0 < Q) :
    (step Q)^[k] (Q ^ 2) = Q + intError Q k := by
  induction k with
  | zero =>
    change Q ^ 2 = Q + Q * (Q - 1)
    have h : Q - 1 + 1 = Q := by omega
    calc
      Q ^ 2 = Q * (Q - 1 + 1) := by rw [h, pow_two]
      _ = _ := by ring
  | succ k ih => rw [Function.iterate_succ_apply', ih, integer_step Q _ hQ]; rfl

lemma ratio_gt_one {u : ℝ} (hu : 1 < u) : 1 < (u + 1) / (u - 1) := by
  apply (lt_div_iff₀ (by linarith)).2
  linarith

lemma exact_zero {u : ℝ} (hu : 1 < u) : exactError u 0 = u * (u - 1) := by
  have h := ratio_gt_one hu
  simp only [exactError, pow_zero, pow_one]
  field_simp [ne_of_gt (sub_pos.mpr h), ne_of_gt (sub_pos.mpr hu)]
  ring

lemma exact_succ {u : ℝ} (hu : 1 < u) (k : ℕ) :
    exactError u (k + 1) = advance u (exactError u k) := by
  let a := ((u + 1) / (u - 1)) ^ (2 ^ k)
  have ha : 1 < a := one_lt_pow₀ (ratio_gt_one hu) (by positivity)
  have hs : 0 < a ^ 2 - 1 := by nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < a + 1 by linarith)]
  simp only [exactError, pow_succ (2 : ℕ) k, pow_mul, advance]
  change 2 * u / (a ^ 2 - 1) = (2 * u / (a - 1)) ^ 2 / (2 * (u + 2 * u / (a - 1)))
  have hb : 0 < u + 2 * u / (a - 1) := by
    have : 0 < u := by linarith
    have : 0 < a - 1 := by linarith
    positivity
  apply (div_eq_div_iff (ne_of_gt hs) (mul_ne_zero (by norm_num) (ne_of_gt hb))).2
  field_simp [ne_of_gt (sub_pos.mpr ha)]
  ring

lemma difference {u x y : ℝ} (hu : 0 < u) (hy : 0 ≤ y) (hyx : y ≤ x) :
    advance u x - advance u y =
      (x - y) / 2 * (1 - u / (u + x) * (u / (u + y))) := by
  have hx' : 0 < u + x := by linarith
  have hy' : 0 < u + y := by linarith
  unfold advance
  field_simp
  ring

lemma comparison {u x y : ℝ} (hu : 0 < u) (hy : 0 ≤ y) (hyx : y ≤ x) :
    advance u y ≤ advance u x ∧ advance u x - advance u y ≤ (x - y) / 2 := by
  have hx' : 0 < u + x := by linarith
  have hy' : 0 < u + y := by linarith
  have a : u / (u + x) ≤ 1 := (div_le_one hx').2 (by linarith)
  have b : u / (u + y) ≤ 1 := (div_le_one hy').2 (by linarith)
  have p := mul_le_mul a b (by positivity : 0 ≤ u / (u + y)) zero_le_one
  have pp : 0 ≤ u / (u + x) * (u / (u + y)) := by positivity
  have hd := difference hu hy hyx
  have hn : 0 ≤ (x - y) / 2 := by linarith
  constructor
  · have := mul_nonneg hn (show 0 ≤ 1 - u / (u + x) * (u / (u + y)) by linarith)
    linarith
  · have := mul_nonneg hn pp
    linarith

lemma small_comparison {u x y : ℝ} (hu : 0 < u) (hy : 0 ≤ y)
    (hyx : y ≤ x) (hx : x ≤ u / 8) :
    advance u x - advance u y ≤ (x - y) / 8 := by
  have hx' : 0 < u + x := by linarith
  have hy' : 0 < u + y := by linarith
  have a : (7 : ℝ) / 8 ≤ u / (u + x) := (le_div_iff₀ hx').2 (by linarith)
  have b : (7 : ℝ) / 8 ≤ u / (u + y) := (le_div_iff₀ hy').2 (by linarith)
  have p := mul_le_mul a b (by norm_num : (0 : ℝ) ≤ 7 / 8) (by positivity)
  have pc : u / (u + x) * (u / (u + y)) ≥ 3 / 4 := by linarith
  have := mul_nonneg (show 0 ≤ (x - y) / 2 by linarith) (sub_nonneg.mpr pc)
  linarith [difference hu hy hyx]

lemma rounded (Q k : ℕ) (hQ : 0 < Q) :
    (intError Q (k+1) : ℝ) ≤ advance (Q : ℝ) (intError Q k) ∧
    advance (Q : ℝ) (intError Q k) < (intError Q (k+1) : ℝ) + 1 := by
  let d := intError Q k
  let n := 2 * (Q + d)
  have hn : 0 < n := by dsimp [n]; omega
  have hr : (0 : ℝ) < n := by exact_mod_cast hn
  change ((d ^ 2 / n : ℕ) : ℝ) ≤ advance (Q : ℝ) d ∧
    advance (Q : ℝ) d < ((d ^ 2 / n : ℕ) : ℝ) + 1
  have he : advance (Q : ℝ) d = (d : ℝ) ^ 2 / (n : ℝ) := by simp [advance, n]
  rw [he]
  constructor
  · apply (le_div_iff₀ hr).2
    exact_mod_cast Nat.div_mul_le_self (d ^ 2) n
  · apply (div_lt_iff₀ hr).2
    exact_mod_cast (by simpa [Nat.mul_comm n] using Nat.lt_mul_div_succ (d ^ 2) hn :
      d ^ 2 < (d ^ 2 / n + 1) * n)

lemma lag (Q k : ℕ) (hQ : 2 ≤ Q) :
    (intError Q k : ℝ) ≤ exactError (Q : ℝ) k ∧
    exactError (Q : ℝ) k - (intError Q k : ℝ) < 2 := by
  have hQr : (1 : ℝ) < Q := by exact_mod_cast (show 1 < Q by omega)
  induction k with
  | zero =>
    rw [exact_zero hQr]
    simp [intError, Nat.cast_sub (show 1 ≤ Q by omega)]
  | succ k ih =>
    rw [exact_succ hQr]
    obtain ⟨mono, dist⟩ := comparison (by linarith : 0 < (Q : ℝ))
      (show 0 ≤ (intError Q k : ℝ) by positivity) ih.1
    obtain ⟨down, up⟩ := rounded Q k (by omega)
    exact ⟨down.trans mono, by linarith [ih.2]⟩

lemma crossing (Q m t : ℕ) (hQ : 2 ≤ Q)
    (small : exactError (Q : ℝ) t ≤ (Q : ℝ) / 8)
    (lo : (m : ℝ) + 5 / 4 ≤ exactError (Q : ℝ) (t+1))
    (hi : exactError (Q : ℝ) (t+1) < (m : ℝ) + 2) :
    intError Q (t+1) = m + 1 := by
  have hQr : (1 : ℝ) < Q := by exact_mod_cast (show 1 < Q by omega)
  obtain ⟨below, dist⟩ := lag Q t hQ
  have upper := (lag Q (t+1) hQ).1.trans_lt hi
  have h := small_comparison (by linarith : 0 < (Q : ℝ))
    (show 0 ≤ (intError Q t : ℝ) by positivity) below small
  rw [exact_succ hQr] at lo
  have lower : (m : ℝ) < (intError Q (t+1) : ℝ) := by
    linarith [(rounded Q t (by omega)).2]
  have h₁ : m < intError Q (t+1) := by exact_mod_cast lower
  have h₂ : intError Q (t+1) < m + 2 := by exact_mod_cast upper
  omega

lemma zero_later {Q i j : ℕ} (hij : i ≤ j) (hi : intError Q i = 0) :
    intError Q j = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction n with
  | zero => exact hi
  | succ n ih => simp [intError, ih]

lemma first_hit {Q k : ℕ} (hQ : 0 < Q) (hp : 0 < intError Q k)
    (hz : intError Q (k+1) = 0) : FirstHit Q (k+1) := by
  constructor
  · change (step Q)^[k+1] (Q ^ 2) = Q
    rw [orbit Q _ hQ, hz, Nat.add_zero]
  · intro i hi
    change (step Q)^[i] (Q ^ 2) = Q at hi
    rw [orbit Q _ hQ] at hi
    by_contra! h
    have := zero_later (show i ≤ k by omega) (show intError Q i = 0 by omega)
    omega

end A400649Roundoff

open A400649Roundoff

theorem OMA.solution : OMA.R_oeis_a400649_R1.H2 := by
  intro q m t hq square window
  have cross (Q : ℕ) (h : Q = q ∨ Q = q+1) : intError Q (t+1) = m+1 := by
    obtain ⟨small, lo, hi⟩ := window Q h
    exact crossing Q m t (by omega) small lo hi
  have turn : (m+1)^2 = 2 * (q + (m+1)) := by nlinarith
  have left : intError q (t+2) = 1 := by
    change intError q (t+1) ^ 2 / (2 * (q + intError q (t+1))) = 1
    rw [cross q (Or.inl rfl), turn, Nat.div_self (by omega)]
  have last : intError q (t+3) = 0 := by
    change intError q (t+2) ^ 2 / (2 * (q + intError q (t+2))) = 0
    rw [left, one_pow]
    apply Nat.div_eq_of_lt
    omega
  have right : intError (q+1) (t+2) = 0 := by
    change intError (q+1) (t+1) ^ 2 / (2 * (q+1 + intError (q+1) (t+1))) = 0
    rw [cross (q+1) (Or.inr rfl), turn]
    apply Nat.div_eq_of_lt
    omega
  exact ⟨first_hit (by omega) (by omega : 0 < intError q (t+2)) last,
    first_hit (by omega) (by rw [cross (q+1) (Or.inr rfl)]; omega) right⟩
