import OMAStatements.S_arxiv_2208_02623

namespace P2208

open Real Finset

lemma tangent (A β p m : ℝ) (hA : 0 < A) (hβ : 0 < β) (hp : 0 ≤ p) (hm : 0 ≤ m) :
    p / (A + β * p) ≤ m / (A + β * m) + A / (A + β * m) ^ 2 * p - A / (A + β * m) ^ 2 * m := by
  have h1 : 0 < A + β * p := by positivity
  have h2 : 0 < A + β * m := by positivity
  have key : m / (A + β * m) + A / (A + β * m) ^ 2 * p - A / (A + β * m) ^ 2 * m - p / (A + β * p)
      = A * β * (p - m) ^ 2 / ((A + β * m) ^ 2 * (A + β * p)) := by
    field_simp
    ring
  have : 0 ≤ A * β * (p - m) ^ 2 / ((A + β * m) ^ 2 * (A + β * p)) := by positivity
  linarith

lemma jensen (s : Finset ℕ) (A β : ℝ) (hA : 0 < A) (hβ : 0 < β) :
    ∑ p ∈ s, (p : ℝ) / (A + β * p) ≤
      (∑ p ∈ s, (p : ℝ)) * s.card / (A * s.card + β * ∑ p ∈ s, (p : ℝ)) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  have hS : (0 : ℝ) ≤ ∑ p ∈ s, (p : ℝ) := sum_nonneg (fun _ _ => by positivity)
  set S := ∑ p ∈ s, (p : ℝ) with hSdef
  set n := (s.card : ℝ) with hndef
  have hm : 0 ≤ S / n := by positivity
  have h2 : 0 < A + β * (S / n) := by positivity
  calc ∑ p ∈ s, (p : ℝ) / (A + β * p)
      ≤ ∑ p ∈ s, ((S / n) / (A + β * (S / n)) + A / (A + β * (S / n)) ^ 2 * p
          - A / (A + β * (S / n)) ^ 2 * (S / n)) :=
        sum_le_sum (fun p _ => tangent A β p (S / n) hA hβ (by positivity) hm)
    _ = n * ((S / n) / (A + β * (S / n))) + A / (A + β * (S / n)) ^ 2 * S
          - n * (A / (A + β * (S / n)) ^ 2 * (S / n)) := by
        rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum, nsmul_eq_mul,
          nsmul_eq_mul]
    _ = S * n / (A * n + β * S) := by
        have : A * n + β * S = n * (A + β * (S / n)) := by field_simp
        rw [this]
        field_simp
        ring

lemma chord (G x r p : ℝ) (hG : 0 < G) (hx : 0 < x) (hr : 1 ≤ r) (h1 : x ≤ p) (h2 : p ≤ r * x) :
    x / (G + 1) + G / ((G + r) * (G + 1)) * p - G / ((G + r) * (G + 1)) * x ≤ p / (G + p / x) := by
  have hp : 0 < p := by linarith
  have key : p / (G + p / x) - (x / (G + 1) + G / ((G + r) * (G + 1)) * p
      - G / ((G + r) * (G + 1)) * x) = G * (p - x) * (r * x - p) / ((G + 1) * (G * x + p) * (G + r)) := by
    field_simp
    ring
  have : 0 ≤ G * (p - x) * (r * x - p) / ((G + 1) * (G * x + p) * (G + r)) := by
    apply div_nonneg
    · apply mul_nonneg (mul_nonneg hG.le (by linarith)) (by linarith)
    · positivity
  linarith

lemma chordSum (s : Finset ℕ) (G x r : ℝ) (hG : 0 < G) (hx : 0 < x) (hr : 1 ≤ r)
    (hmem : ∀ p ∈ s, x ≤ (p : ℝ) ∧ (p : ℝ) ≤ r * x) :
    (s.card : ℝ) * x / (G + 1) + G * ((∑ p ∈ s, (p : ℝ)) - s.card * x) / ((G + r) * (G + 1))
      ≤ ∑ p ∈ s, (p : ℝ) / (G + p / x) := by
  calc (s.card : ℝ) * x / (G + 1) + G * ((∑ p ∈ s, (p : ℝ)) - s.card * x) / ((G + r) * (G + 1))
      = ∑ p ∈ s, (x / (G + 1) + G / ((G + r) * (G + 1)) * p - G / ((G + r) * (G + 1)) * x) := by
        rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum, nsmul_eq_mul,
          nsmul_eq_mul]
        ring
    _ ≤ _ := sum_le_sum (fun p hp => chord G x r p hG hx hr (hmem p hp).1 (hmem p hp).2)

lemma log_chord (y r : ℝ) (hr : 1 < r) (hy1 : 1 ≤ y) (hy2 : y ≤ r) :
    log r * (y - 1) / (r - 1) ≤ log y := by
  have hr1 : (0 : ℝ) < r - 1 := by linarith
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show r ∈ Set.Ioi 0 by simp; linarith)
    (div_nonneg (by linarith : (0:ℝ) ≤ r - y) hr1.le)
    (div_nonneg (by linarith : (0:ℝ) ≤ y - 1) hr1.le) (by field_simp; ring)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add, mul_one] at h
  have e : (r - y) / (r - 1) + (y - 1) / (r - 1) * r = y := by field_simp; ring
  rw [e] at h
  calc log r * (y - 1) / (r - 1) = (y - 1) / (r - 1) * log r := by ring
    _ ≤ _ := h

lemma log_r_bounds : (19802627296 / 1000000000000 : ℝ) ≤ log (51 / 50) ∧
    log (51 / 50) ≤ 19802627297 / 1000000000000 := by
  have h := abs_log_sub_add_sum_range_le (x := -1 / 50) (by norm_num [abs_div]) 8
  have e : (1 : ℝ) - -1 / 50 = 51 / 50 := by norm_num
  rw [e] at h
  norm_num [Finset.sum_range_succ, abs_div] at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

lemma log_three_gt : (217 / 200 : ℝ) < log 3 := by
  have h := abs_log_sub_add_sum_range_le (x := -1 / 2) (by norm_num [abs_div]) 8
  have e : (1 : ℝ) - -1 / 2 = 3 / 2 := by norm_num
  rw [e] at h
  norm_num [Finset.sum_range_succ, abs_div] at h
  rw [abs_le] at h
  have h3 : log 3 = log 2 + log (3 / 2) := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  linarith [h.1, h.2, log_two_gt_d9]

end P2208

namespace P2208

open Real Finset

def isPr (n : ℕ) : Bool :=
  cond (Nat.ble n 1000)
    (cond (Nat.ble n 31)
      (cond (Nat.ble n 5) (Nat.beq n 2 || Nat.beq n 3 || Nat.beq n 5)
        (Nat.beq (Nat.gcd n (Nat.factorial 5)) 1))
      (Nat.beq (Nat.gcd n (Nat.factorial 31)) 1))
    (Nat.beq (Nat.gcd n (Nat.factorial 1000)) 1)

def g (n : ℕ) : ℕ := cond (isPr n) (n + 1099511627776) 0

noncomputable def rsum (j : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun a len => cond (Nat.beq len 0) 0 (g a))
    (fun _ ih a len => cond (Nat.ble len 1) (cond (Nat.beq len 0) 0 (g a))
      (Nat.add (ih a (Nat.div len 2)) (ih (Nat.add a (Nat.div len 2)) (Nat.sub len (Nat.div len 2))))) j

def N (k : ℕ) : ℕ := (2 * 51 ^ k + 50 ^ k - 1) / 50 ^ k
def c (k : ℕ) : ℕ := min (max 3 (N k)) 1000001
noncomputable def cs (k : ℕ) : ℕ := rsum 21 (c k) (c (k + 1) - c k)
noncomputable def cnt (k : ℕ) : ℕ := cs k / 1099511627776
noncomputable def sm (k : ℕ) : ℕ := cs k % 1099511627776

lemma pr_iff_gcd (k n : ℕ) (hk : k < n) (hn : n < (k + 1) * (k + 1)) :
    Nat.Prime n ↔ Nat.gcd n k.factorial = 1 := by
  constructor
  · intro hp
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
      have := (hp.dvd_factorial).1 h; omega)
  · intro h
    have hn2 : 2 ≤ n := by
      rcases k with _ | k
      · simp at hn; omega
      · omega
    by_contra hnp
    have hmf := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hle : n.minFac ≤ k := by
      by_contra hc
      rw [not_le] at hc
      have : (k + 1) * (k + 1) ≤ n.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hc hc
      omega
    have hd : n.minFac ∣ Nat.gcd n k.factorial :=
      Nat.dvd_gcd (Nat.minFac_dvd n) ((hmf.dvd_factorial).2 hle)
    rw [h] at hd
    exact hmf.one_lt.ne' (Nat.dvd_one.1 hd)

lemma isPr_iff (n : ℕ) (h : n ≤ 1000000) : isPr n = true ↔ Nat.Prime n := by
  unfold isPr
  by_cases h1 : n ≤ 1000
  · have e1 : Nat.ble n 1000 = true := by simpa using h1
    rw [e1, cond_true]
    by_cases h2 : n ≤ 31
    · have e2 : Nat.ble n 31 = true := by simpa using h2
      rw [e2, cond_true]
      by_cases h3 : n ≤ 5
      · have e3 : Nat.ble n 5 = true := by simpa using h3
        rw [e3, cond_true]
        interval_cases n <;> simp <;> norm_num
      · have e3 : Nat.ble n 5 = false := Bool.eq_false_iff.2 (by simpa using h3)
        rw [e3, cond_false, pr_iff_gcd 5 n (by omega) (by omega)]
        simp
    · have e2 : Nat.ble n 31 = false := Bool.eq_false_iff.2 (by simpa using h2)
      rw [e2, cond_false, pr_iff_gcd 31 n (by omega) (by omega)]
      simp
  · have e1 : Nat.ble n 1000 = false := Bool.eq_false_iff.2 (by simpa using h1)
    rw [e1, cond_false, pr_iff_gcd 1000 n (by omega) (by omega)]
    simp

lemma rsum_eq (j : ℕ) : ∀ a len, len ≤ 2 ^ j → rsum j a len = ∑ i ∈ range len, g (a + i) := by
  induction j with
  | zero =>
    intro a len h
    change cond (Nat.beq len 0) 0 (g a) = _
    simp at h
    interval_cases len <;> first | rfl | simp
  | succ j ih =>
    intro a len h
    change cond (Nat.ble len 1) (cond (Nat.beq len 0) 0 (g a))
      (Nat.add (rsum j a (Nat.div len 2))
        (rsum j (Nat.add a (Nat.div len 2)) (Nat.sub len (Nat.div len 2)))) = _
    by_cases hl : len ≤ 1
    · have e : Nat.ble len 1 = true := by simpa using hl
      rw [e, cond_true]
      interval_cases len <;> first | rfl | simp
    · have e : Nat.ble len 1 = false := Bool.eq_false_iff.2 (by simpa using hl)
      rw [e, cond_false]
      have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      have h1 : len / 2 ≤ 2 ^ j := by omega
      have h2 : len - len / 2 ≤ 2 ^ j := by omega
      change rsum j a (len / 2) + rsum j (a + len / 2) (len - len / 2) = _
      rw [ih a _ h1, ih _ _ h2]
      conv_rhs => rw [show len = len / 2 + (len - len / 2) by omega, sum_range_add]
      simp [add_assoc]

def blk (k : ℕ) : Finset ℕ := (Ico (c k) (c (k + 1))).filter Nat.Prime

lemma c_ge (k : ℕ) : 3 ≤ c k := by
  simp only [c]; omega

lemma c_le (k : ℕ) : c k ≤ 1000001 := by
  simp only [c]; omega

lemma cs_eq (k : ℕ) (_hk : c k ≤ c (k + 1)) :
    cs k = (∑ p ∈ blk k, p) + 1099511627776 * (blk k).card := by
  unfold cs
  rw [rsum_eq 21 _ _ (by have := c_le (k + 1); norm_num; omega), ← sum_Ico_eq_sum_range]
  rw [blk, sum_filter, card_eq_sum_ones, sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  rw [mem_Ico] at hn
  have h3 := c_ge k
  have h4 := c_le (k + 1)
  have hi := isPr_iff n (by omega)
  unfold g
  by_cases hp : Nat.Prime n
  · rw [hi.2 hp]; simp [hp]
  · have : isPr n = false := Bool.eq_false_iff.2 (fun h' => hp (hi.1 h'))
    rw [this]; simp [hp]

lemma blk_sum_lt (k : ℕ) : ∑ p ∈ blk k, p < 1099511627776 := by
  have h1 : ∑ p ∈ blk k, p ≤ ∑ p ∈ range 1000001, p := by
    apply sum_le_sum_of_subset
    intro p hp
    simp only [blk, mem_filter, mem_Ico] at hp
    have := c_le (k + 1)
    simp; omega
  have h2 : ∑ p ∈ range 1000001, p = 500000500000 := by
    rw [sum_range_id]
  omega

lemma cnt_eq (k : ℕ) (hk : c k ≤ c (k + 1)) : cnt k = (blk k).card := by
  unfold cnt
  rw [cs_eq k hk, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (blk_sum_lt k)]
  simp

lemma sm_eq (k : ℕ) (hk : c k ≤ c (k + 1)) : sm k = ∑ p ∈ blk k, p := by
  unfold sm
  rw [cs_eq k hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (blk_sum_lt k)]

lemma N_bounds (k : ℕ) : 2 * (51 / 50 : ℝ) ^ k ≤ N k ∧ (N k : ℝ) < 2 * (51 / 50 : ℝ) ^ k + 1 := by
  have hd : 0 < 50 ^ k := by positivity
  have h1 : (2 * 51 ^ k + 50 ^ k - 1) / 50 ^ k * 50 ^ k ≤ 2 * 51 ^ k + 50 ^ k - 1 :=
    Nat.div_mul_le_self _ _
  have h2 : 2 * 51 ^ k + 50 ^ k - 1 < (2 * 51 ^ k + 50 ^ k - 1) / 50 ^ k * 50 ^ k + 50 ^ k :=
    Nat.lt_div_mul_add hd
  have a1 : 2 * 51 ^ k ≤ N k * 50 ^ k := by unfold N; omega
  have a2 : N k * 50 ^ k < 2 * 51 ^ k + 50 ^ k := by unfold N; omega
  have b1 : (2 * 51 ^ k : ℝ) ≤ N k * 50 ^ k := by exact_mod_cast a1
  have b2 : (N k : ℝ) * 50 ^ k < 2 * 51 ^ k + 50 ^ k := by exact_mod_cast a2
  have hd' : (0 : ℝ) < 50 ^ k := by positivity
  have e : 2 * (51 / 50 : ℝ) ^ k = 2 * 51 ^ k / 50 ^ k := by rw [div_pow]; ring
  rw [e]
  constructor
  · rw [div_le_iff₀ hd']; exact b1
  · rw [div_add_one hd'.ne', lt_div_iff₀ hd']; exact b2

lemma blk_mem (k : ℕ) (p : ℕ) (hp : p ∈ blk k) :
    2 * (51 / 50 : ℝ) ^ k ≤ p ∧ (p : ℝ) ≤ 51 / 50 * (2 * (51 / 50 : ℝ) ^ k) ∧
      3 ≤ p ∧ p ≤ 1000000 ∧ Nat.Prime p := by
  simp only [blk, mem_filter, mem_Ico] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have hc1 := c_le (k + 1)
  have hc0 := c_ge k
  have hck : N k ≤ c k := by simp only [c] at h1 h2 hc1 ⊢; omega
  have hck1 : p + 1 ≤ N (k + 1) := by simp only [c] at h1 h2 hc0 ⊢; omega
  have nb := N_bounds k
  have nb1 := N_bounds (k + 1)
  have q1 : (N k : ℝ) ≤ p := by exact_mod_cast hck.trans h1
  have q2 : (p : ℝ) + 1 ≤ N (k + 1) := by exact_mod_cast hck1
  refine ⟨by linarith [nb.1], ?_, by omega, by omega, h3⟩
  have : 51 / 50 * (2 * (51 / 50 : ℝ) ^ k) = 2 * (51 / 50 : ℝ) ^ (k + 1) := by ring
  rw [this]; linarith [nb1.2]

end P2208
namespace P2208

open Real Finset OMA.S_arxiv_2208_02623

noncomputable def sumTo (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun k ih => ih + f k) n

def xq (k : ℕ) : ℚ := ((2 * 51 ^ k : ℕ) : ℚ) / ((50 ^ k : ℕ) : ℚ)
def l2 : ℚ := 6931471803 / 10000000000
def u2 : ℚ := 6931471808 / 10000000000
def lr : ℚ := 19802627296 / 1000000000000
def ur : ℚ := 19802627297 / 1000000000000
def Bu : ℚ := 433 / 400
def Bl : ℚ := 217 / 200
def Aq (k : ℕ) : ℚ := l2 + k * lr - Bu - 50 * lr
def Gq (k : ℕ) : ℚ := u2 + k * ur - Bl - 1
noncomputable def ub (k : ℕ) : ℚ :=
  if 0 < Aq k then ((sm k : ℚ) * cnt k) / (Aq k * cnt k + 50 * lr / xq k * sm k)
  else (sm k : ℚ) / (Aq k + 50 * lr)
noncomputable def lb (k : ℕ) : ℚ :=
  if 0 < Gq k then (cnt k : ℚ) * xq k / (Gq k + 1) +
    Gq k * ((sm k : ℚ) - cnt k * xq k) / ((Gq k + 51 / 50) * (Gq k + 1))
  else (sm k : ℚ) / (Gq k + 51 / 50)

noncomputable def side (k : ℕ) : Bool :=
  Nat.ble (c k) (c (k + 1)) &&
    (Nat.beq (cnt k) 0 || (decide (0 < Aq k + 50 * lr) && decide (0 < Gq k + 51 / 50)))

noncomputable def allSide (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => ih && side k) n

set_option maxHeartbeats 0 in
theorem big : allSide 663 = true ∧ sumTo (fun k => (cnt k : ℤ)) 663 = 78497 ∧
    sumTo (fun k => ⌈ub k⌉) 663 < 3081085747 ∧ 3081085747 < sumTo (fun k => ⌊lb k⌋) 663 := by
  decide +kernel

lemma sumTo_eq (f : ℕ → ℤ) (n : ℕ) : sumTo f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumTo f n + f n = _
    rw [ih, sum_range_succ]

lemma allSide_spec (n : ℕ) (h : allSide n = true) : ∀ k < n, side k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have h' : (allSide n && side n) = true := h
    rw [Bool.and_eq_true] at h'
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih h'.1 k hk
    · exact h'.2

lemma xq_cast (k : ℕ) : (xq k : ℝ) = 2 * (51 / 50 : ℝ) ^ k := by
  simp only [xq]
  push_cast
  rw [div_pow]; ring

lemma logp_lower (k : ℕ) (L R : ℝ) (hL : L ≤ log 2) (hR : R ≤ log (51 / 50)) (hR0 : 0 < R)
    (p : ℝ) (h1 : 2 * (51 / 50 : ℝ) ^ k ≤ p) (h2 : p ≤ 51 / 50 * (2 * (51 / 50 : ℝ) ^ k)) :
    L + k * R - 50 * R + 50 * R / (2 * (51 / 50 : ℝ) ^ k) * p ≤ log p := by
  set x := 2 * (51 / 50 : ℝ) ^ k with hxdef
  have hx : 0 < x := by positivity
  have hlx : log x = log 2 + k * log (51 / 50) := by
    rw [hxdef, log_mul (by norm_num) (by positivity), log_pow]
  have hy1 : 1 ≤ p / x := by rw [le_div_iff₀ hx]; linarith
  have hy2 : p / x ≤ 51 / 50 := by rw [div_le_iff₀ hx]; linarith
  have hc := log_chord (p / x) (51 / 50) (by norm_num) hy1 hy2
  have hpx : 0 < p / x := div_pos (by linarith) hx
  have hp : log p = log x + log (p / x) := by
    rw [← log_mul hx.ne' hpx.ne']; congr 1; field_simp
  have e : 50 * R / x * p = 50 * R * (p / x) := by field_simp
  rw [e, hp, hlx]
  have hk : (0 : ℝ) ≤ k := by positivity
  have h3 : k * R ≤ k * log (51 / 50) := mul_le_mul_of_nonneg_left hR hk
  have h4 : R * (p / x - 1) ≤ log (51 / 50) * (p / x - 1) :=
    mul_le_mul_of_nonneg_right hR (by linarith)
  have h5 : log (51 / 50) * (p / x - 1) / (51 / 50 - 1) = 50 * (log (51 / 50) * (p / x - 1)) := by
    ring
  rw [h5] at hc
  nlinarith

lemma logp_upper (k : ℕ) (U V : ℝ) (hU : log 2 ≤ U) (hV : log (51 / 50) ≤ V)
    (p : ℝ) (h1 : 2 * (51 / 50 : ℝ) ^ k ≤ p) :
    log p ≤ U + k * V - 1 + p / (2 * (51 / 50 : ℝ) ^ k) := by
  set x := 2 * (51 / 50 : ℝ) ^ k with hxdef
  have hx : 0 < x := by positivity
  have hlx : log x = log 2 + k * log (51 / 50) := by
    rw [hxdef, log_mul (by norm_num) (by positivity), log_pow]
  have hpx : 0 < p / x := div_pos (by linarith) hx
  have hp : log p = log x + log (p / x) := by
    rw [← log_mul hx.ne' hpx.ne']; congr 1; field_simp
  have hl := log_le_sub_one_of_pos hpx
  have hk : (0 : ℝ) ≤ k := by positivity
  have h3 : k * log (51 / 50) ≤ k * V := mul_le_mul_of_nonneg_left hV hk
  rw [hp, hlx]
  linarith

lemma blockUp (s : Finset ℕ) (k : ℕ) (B L R : ℝ) (hL : L ≤ log 2) (hR : R ≤ log (51 / 50))
    (hR0 : 0 < R)
    (hmem : ∀ p ∈ s, 2 * (51 / 50 : ℝ) ^ k ≤ p ∧ (p : ℝ) ≤ 51 / 50 * (2 * (51 / 50 : ℝ) ^ k))
    (hB : ∀ p ∈ s, B < log p) :
    (0 < L + k * R - B - 50 * R → ∑ p ∈ s, (p : ℝ) / (log p - B) ≤
      (∑ p ∈ s, (p : ℝ)) * s.card / ((L + k * R - B - 50 * R) * s.card +
        50 * R / (2 * (51 / 50 : ℝ) ^ k) * ∑ p ∈ s, (p : ℝ))) ∧
    ((s.card = 0 ∨ 0 < L + k * R - B - 50 * R + 50 * R) → ∑ p ∈ s, (p : ℝ) / (log p - B) ≤
      (∑ p ∈ s, (p : ℝ)) / (L + k * R - B - 50 * R + 50 * R)) := by
  have hx : 0 < 2 * (51 / 50 : ℝ) ^ k := by positivity
  have key : ∀ p ∈ s, L + k * R - B - 50 * R + 50 * R / (2 * (51 / 50 : ℝ) ^ k) * p
      ≤ log p - B := by
    intro p hp
    have := logp_lower k L R hL hR hR0 p (hmem p hp).1 (hmem p hp).2
    linarith
  constructor
  · intro hA
    refine le_trans (sum_le_sum (fun p hp => ?_)) (jensen s _ _ hA (by positivity))
    have h0 : 0 < L + k * R - B - 50 * R + 50 * R / (2 * (51 / 50 : ℝ) ^ k) * p := by
      have : 0 ≤ 50 * R / (2 * (51 / 50 : ℝ) ^ k) * p := by positivity
      linarith
    exact div_le_div_of_nonneg_left (by positivity) h0 (key p hp)
  · intro hside
    rcases hside with h0 | h0
    · rw [card_eq_zero] at h0; subst h0; simp
    rw [sum_div]
    refine sum_le_sum (fun p hp => ?_)
    have h1 : 50 * R ≤ 50 * R / (2 * (51 / 50 : ℝ) ^ k) * p := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hx]
      have := (hmem p hp).1
      nlinarith
    exact div_le_div_of_nonneg_left (by positivity) h0 (by linarith [key p hp])

lemma blockLo (s : Finset ℕ) (k : ℕ) (B U V : ℝ) (hU : log 2 ≤ U) (hV : log (51 / 50) ≤ V)
    (hmem : ∀ p ∈ s, 2 * (51 / 50 : ℝ) ^ k ≤ p ∧ (p : ℝ) ≤ 51 / 50 * (2 * (51 / 50 : ℝ) ^ k))
    (hB : ∀ p ∈ s, B < log p) :
    (0 < U + k * V - B - 1 →
      (s.card : ℝ) * (2 * (51 / 50 : ℝ) ^ k) / (U + k * V - B - 1 + 1) +
        (U + k * V - B - 1) * ((∑ p ∈ s, (p : ℝ)) - s.card * (2 * (51 / 50 : ℝ) ^ k)) /
          ((U + k * V - B - 1 + 51 / 50) * (U + k * V - B - 1 + 1))
        ≤ ∑ p ∈ s, (p : ℝ) / (log p - B)) ∧
    ((s.card = 0 ∨ 0 < U + k * V - B - 1 + 51 / 50) →
      (∑ p ∈ s, (p : ℝ)) / (U + k * V - B - 1 + 51 / 50) ≤ ∑ p ∈ s, (p : ℝ) / (log p - B)) := by
  have hx : 0 < 2 * (51 / 50 : ℝ) ^ k := by positivity
  have key : ∀ p ∈ s, log p - B ≤ U + k * V - B - 1 + p / (2 * (51 / 50 : ℝ) ^ k) := by
    intro p hp
    have := logp_upper k U V hU hV p (hmem p hp).1
    linarith
  constructor
  · intro hG
    refine le_trans (chordSum s _ _ (51 / 50) hG hx (by norm_num) hmem) (sum_le_sum (fun p hp => ?_))
    have hp0 : (0 : ℝ) ≤ p := by have := (hmem p hp).1; linarith
    exact div_le_div_of_nonneg_left hp0 (by linarith [hB p hp]) (key p hp)
  · intro hside
    rcases hside with h0 | h0
    · rw [card_eq_zero] at h0; subst h0; simp
    rw [sum_div]
    refine sum_le_sum (fun p hp => ?_)
    have hp0 : (0 : ℝ) ≤ p := by have := (hmem p hp).1; linarith
    have h1 : (p : ℝ) / (2 * (51 / 50 : ℝ) ^ k) ≤ 51 / 50 := by
      rw [div_le_iff₀ hx]; linarith [(hmem p hp).2]
    exact div_le_div_of_nonneg_left hp0 (by linarith [hB p hp]) (by linarith [key p hp])

lemma l2_le : ((l2 : ℚ) : ℝ) ≤ log 2 := by
  have : ((l2 : ℚ) : ℝ) = 0.6931471803 := by norm_num [l2]
  rw [this]; exact log_two_gt_d9.le

lemma u2_ge : log 2 ≤ ((u2 : ℚ) : ℝ) := by
  have : ((u2 : ℚ) : ℝ) = 0.6931471808 := by norm_num [u2]
  rw [this]; exact log_two_lt_d9.le

lemma lr_le : ((lr : ℚ) : ℝ) ≤ log (51 / 50) := by
  have : ((lr : ℚ) : ℝ) = 19802627296 / 1000000000000 := by norm_num [lr]
  rw [this]; exact log_r_bounds.1

lemma ur_ge : log (51 / 50) ≤ ((ur : ℚ) : ℝ) := by
  have : ((ur : ℚ) : ℝ) = 19802627297 / 1000000000000 := by norm_num [ur]
  rw [this]; exact log_r_bounds.2

lemma lr_pos : (0 : ℝ) < ((lr : ℚ) : ℝ) := by
  have : ((lr : ℚ) : ℝ) = 19802627296 / 1000000000000 := by norm_num [lr]
  rw [this]; norm_num

lemma Bu_cast : ((Bu : ℚ) : ℝ) = 433 / 400 := by norm_num [Bu]
lemma Bl_cast : ((Bl : ℚ) : ℝ) = 217 / 200 := by norm_num [Bl]

lemma log_gt_of_mem (p : ℕ) (hp : 3 ≤ p) : (217 / 200 : ℝ) < log p := by
  have : log 3 ≤ log p := log_le_log (by norm_num) (by exact_mod_cast hp)
  linarith [log_three_gt]

lemma block_ub (k : ℕ) (hs : side k = true) :
    ∑ p ∈ blk k, (p : ℝ) / (log p - (433 / 400 : ℝ)) ≤ ((ub k : ℚ) : ℝ) := by
  simp only [side, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
  have hck : c k ≤ c (k + 1) := by simpa using hs.1
  have hmem := fun p hp => (blk_mem k p hp)
  have hB : ∀ p ∈ blk k, (433 / 400 : ℝ) < log p := fun p hp => by
    have := log_gt_of_mem p (hmem p hp).2.2.1; linarith
  have H := blockUp (blk k) k (433 / 400) (l2 : ℝ) (lr : ℝ) l2_le lr_le lr_pos
    (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1⟩) hB
  have hsm : ((sm k : ℕ) : ℝ) = ∑ p ∈ blk k, (p : ℝ) := by rw [sm_eq k hck]; push_cast; rfl
  have hcn : ((cnt k : ℕ) : ℝ) = ((blk k).card : ℝ) := by rw [cnt_eq k hck]
  have hAc : ((Aq k : ℚ) : ℝ) = (l2 : ℝ) + k * (lr : ℝ) - 433 / 400 - 50 * (lr : ℝ) := by
    simp only [Aq]; push_cast; rw [Bu_cast]
  unfold ub
  split_ifs with hA
  · have hA' : (0 : ℝ) < (l2 : ℝ) + k * (lr : ℝ) - 433 / 400 - 50 * (lr : ℝ) := by
      rw [← hAc]; exact_mod_cast hA
    push_cast
    rw [hAc, xq_cast, hsm, hcn]
    exact H.1 hA'
  · push_cast
    rw [hAc, hsm]
    apply H.2
    rcases hs.2 with h | h
    · left; rw [← cnt_eq k hck]; simpa using h
    · right
      have := h.1
      have h' : (0 : ℝ) < ((Aq k + 50 * lr : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at h'; rw [hAc] at h'; exact h'

lemma block_lb (k : ℕ) (hs : side k = true) :
    ((lb k : ℚ) : ℝ) ≤ ∑ p ∈ blk k, (p : ℝ) / (log p - (217 / 200 : ℝ)) := by
  simp only [side, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
  have hck : c k ≤ c (k + 1) := by simpa using hs.1
  have hmem := fun p hp => (blk_mem k p hp)
  have hB : ∀ p ∈ blk k, (217 / 200 : ℝ) < log p := fun p hp => log_gt_of_mem p (hmem p hp).2.2.1
  have H := blockLo (blk k) k (217 / 200) (u2 : ℝ) (ur : ℝ) u2_ge ur_ge
    (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1⟩) hB
  have hsm : ((sm k : ℕ) : ℝ) = ∑ p ∈ blk k, (p : ℝ) := by rw [sm_eq k hck]; push_cast; rfl
  have hcn : ((cnt k : ℕ) : ℝ) = ((blk k).card : ℝ) := by rw [cnt_eq k hck]
  have hGc : ((Gq k : ℚ) : ℝ) = (u2 : ℝ) + k * (ur : ℝ) - 217 / 200 - 1 := by
    simp only [Gq]; push_cast; rw [Bl_cast]
  unfold lb
  split_ifs with hG
  · have hG' : (0 : ℝ) < (u2 : ℝ) + k * (ur : ℝ) - 217 / 200 - 1 := by
      rw [← hGc]; exact_mod_cast hG
    push_cast
    rw [hGc, xq_cast, hsm, hcn]
    exact H.1 hG'
  · push_cast
    rw [hGc, hsm]
    apply H.2
    rcases hs.2 with h | h
    · left; rw [← cnt_eq k hck]; simpa using h
    · right
      have := h.2
      have h' : (0 : ℝ) < ((Gq k + 51 / 50 : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at h'; rw [hGc] at h'; exact h'

lemma c0 : c 0 = 3 := by decide +kernel
lemma c663 : c 663 = 1000001 := by decide +kernel

lemma part (F : ℕ → ℝ) (hmono : ∀ k < 663, c k ≤ c (k + 1)) :
    ∀ m ≤ 663, ∑ p ∈ (Ico 3 (c m)).filter Nat.Prime, F p = ∑ k ∈ range m, ∑ p ∈ blk k, F p := by
  intro m
  induction m with
  | zero => intro _; rw [c0]; simp
  | succ m ih =>
    intro hm
    rw [sum_range_succ, ← ih (by omega), blk, sum_filter, sum_filter, sum_filter]
    exact (sum_Ico_consecutive _ (c_ge m) (hmono m (by omega))).symm

lemma S_eq : samplePrimes = (Ico 3 (c 663)).filter Nat.Prime := by
  have e : Icc 3 (10 ^ 6) = Ico 3 1000001 := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [c663, samplePrimes, e]

lemma pc_eq (p : ℕ) (hp : p ∈ samplePrimes) :
    Nat.primeCounting p = 1 + (samplePrimes.filter (· ≤ p)).card := by
  have hp' := hp
  simp only [samplePrimes, mem_filter, mem_Icc] at hp'
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range]
  have e : (range (p + 1)).filter Nat.Prime = insert 2 (samplePrimes.filter (· ≤ p)) := by
    ext q
    simp only [samplePrimes, mem_filter, mem_range, mem_Icc, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      have := h2.two_le
      by_cases hq : q = 2
      · left; exact hq
      · right; exact ⟨⟨⟨by omega, by omega⟩, h2⟩, by omega⟩
    · rintro (rfl | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, h3⟩
  rw [e, card_insert_of_notMem]
  · ring
  · simp [samplePrimes]

lemma tri (S : Finset ℕ) : 2 * ∑ p ∈ S, (S.filter (· ≤ p)).card = S.card * (S.card + 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hna : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [sum_insert hna, card_insert_of_notMem hna]
    have e1 : (insert a s).filter (· ≤ a) = insert a s := by
      apply filter_true_of_mem
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact le_refl _
      · exact (ha x hx).le
    have e2 : ∑ x ∈ s, ((insert a s).filter (· ≤ x)).card = ∑ x ∈ s, (s.filter (· ≤ x)).card := by
      apply sum_congr rfl
      intro x hx
      rw [filter_insert, if_neg (not_le.2 (ha x hx))]
    rw [e1, e2, card_insert_of_notMem hna, mul_add, ih]
    ring

noncomputable def phi (B : ℝ) : ℝ := ∑ p ∈ samplePrimes, (p : ℝ) / (log p - B)

lemma mem_S (p : ℕ) (hp : p ∈ samplePrimes) : 3 ≤ p := by
  simp only [samplePrimes, mem_filter, mem_Icc] at hp; omega

lemma mean_gen (S : Finset ℕ) (hpc : ∀ p ∈ S, Nat.primeCounting p = 1 + (S.filter (· ≤ p)).card)
    (hcard : S.card = 78497) (f : ℕ → ℝ) :
    (∑ p ∈ S, (f p - Nat.primeCounting p - 1)) / (S.card : ℝ) = (∑ p ∈ S, f p - 3081085747) / 78497 := by
  have h1 : ∑ p ∈ S, Nat.primeCounting p = 3081007250 := by
    rw [sum_congr rfl hpc, sum_add_distrib]
    have := tri S
    rw [hcard] at this
    simp only [sum_const, smul_eq_mul, mul_one, hcard]
    omega
  have h1' : ∑ p ∈ S, (Nat.primeCounting p : ℝ) = 3081007250 := by exact_mod_cast h1
  have hc : (S.card : ℝ) = 78497 := by exact_mod_cast hcard
  rw [sum_sub_distrib, sum_sub_distrib, h1', sum_const, nsmul_eq_mul, hc]
  ring

lemma mean_eq (hcard : samplePrimes.card = 78497) (B : ℝ) :
    meanError B = (phi B - 3081085747) / 78497 :=
  mean_gen samplePrimes pc_eq hcard (fun p => (p : ℝ) / (log p - B))

lemma phi_lt (B B' : ℝ) (h : B < B') (h' : B' < log 3) : phi B < phi B' := by
  unfold phi
  apply sum_lt_sum_of_nonempty
  · exact ⟨3, by simp [samplePrimes]; norm_num⟩
  · intro p hp
    have h3 := mem_S p hp
    have hl : log 3 ≤ log p := log_le_log (by norm_num) (by exact_mod_cast h3)
    exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)

end P2208

open P2208 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_02623.main := by
  obtain ⟨hall, hcnt, hup, hlo⟩ := big
  have hside := allSide_spec 663 hall
  have hmono : ∀ k < 663, c k ≤ c (k + 1) := fun k hk => by
    have := hside k hk
    simp only [side, Bool.and_eq_true] at this
    simpa using this.1
  have hpart := fun F => part F hmono 663 le_rfl
  rw [← S_eq] at hpart
  have hcard : OMA.S_arxiv_2208_02623.samplePrimes.card = 78497 := by
    have h1 := hpart (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at h1
    rw [sumTo_eq] at hcnt
    have h2 : ∑ k ∈ Finset.range 663, ((blk k).card : ℝ) = 78497 := by
      have : ∑ k ∈ Finset.range 663, ((cnt k : ℤ) : ℝ) = 78497 := by exact_mod_cast hcnt
      rw [← this]
      apply sum_congr rfl
      intro k hk
      have := hmono k (Finset.mem_range.1 hk)
      rw [cnt_eq k this]; simp
    exact_mod_cast h1.trans h2
  have hup' : phi (433 / 400) < 3081085747 := by
    unfold phi
    rw [hpart]
    rw [sumTo_eq] at hup
    have hup2 : ((∑ k ∈ Finset.range 663, ⌈ub k⌉ : ℤ) : ℝ) < 3081085747 := by exact_mod_cast hup
    push_cast at hup2
    refine lt_of_le_of_lt (sum_le_sum (fun k hk => ?_)) hup2
    refine le_trans (block_ub k (hside k (Finset.mem_range.1 hk))) ?_
    have := Int.le_ceil (ub k)
    exact_mod_cast this
  have hlo' : 3081085747 < phi (217 / 200) := by
    unfold phi
    rw [hpart]
    rw [sumTo_eq] at hlo
    have hlo2 : (3081085747 : ℝ) < ((∑ k ∈ Finset.range 663, ⌊lb k⌋ : ℤ) : ℝ) := by
      exact_mod_cast hlo
    push_cast at hlo2
    refine lt_of_lt_of_le hlo2 (sum_le_sum (fun k hk => ?_))
    refine le_trans ?_ (block_lb k (hside k (Finset.mem_range.1 hk)))
    have := Int.floor_le (lb k)
    exact_mod_cast this
  have hcont : ContinuousOn phi (Set.Icc (433 / 400) (217 / 200)) := by
    unfold phi
    apply continuousOn_finsetSum
    intro p hp
    apply ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
    intro B hB
    have := log_gt_of_mem p (mem_S p hp)
    have := hB.2
    show Real.log p - B ≠ 0
    exact ne_of_gt (by linarith)
  obtain ⟨B₀, hB₀, hphi⟩ := intermediate_value_Icc (by norm_num) hcont ⟨hup'.le, hlo'.le⟩
  have h3 := log_three_gt
  refine ⟨B₀, by linarith [hB₀.2], ?_, ⟨by norm_num; linarith [hB₀.1], by norm_num; linarith [hB₀.2]⟩, ?_⟩
  · rw [mean_eq hcard, hphi]; ring
  · intro B hB hm
    rw [mean_eq hcard] at hm
    have hpB : phi B = 3081085747 := by linarith
    rcases lt_trichotomy B B₀ with h | h | h
    · have := phi_lt B B₀ h (by linarith [hB₀.2]); linarith
    · exact h
    · have := phi_lt B₀ B h hB; linarith
