import OMAReductions.R_oeis_a137051_R1_H3_R1
import Mathlib

open OMA.S_oeis_a137051

def dFull (d : ℕ) : Bool := d == 1 || d == 4 || d == 5 || d == 8 || d == 9
def d145 (d : ℕ) : Bool := d == 1 || d == 4 || d == 5
def d1458 (d : ℕ) : Bool := d == 1 || d == 4 || d == 5 || d == 8
def dNo5 (d : ℕ) : Bool := d == 1 || d == 4 || d == 8 || d == 9

def lowAll (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n => p (n % 10) && lowAll p k (n / 10)

def allDig (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, n => n == 0
  | f + 1, n => if n < 10 then p n else (p (n % 10) && allDig p f (n / 10))

lemma dFull_of_mem {d : ℕ} (h : d ∈ ({1, 4, 5, 8, 9} : Finset ℕ)) : dFull d = true := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

lemma d145_of_mem {d : ℕ} (h : d ∈ ({1, 4, 5} : Finset ℕ)) : d145 d = true := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> rfl

lemma dNo5_of_mem {d : ℕ} (h : d ∈ ({1, 4, 5, 8, 9} : Finset ℕ)) (h5 : d ≠ 5) : dNo5 d = true := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact absurd rfl h5
  · rfl
  · rfl

lemma d1458_of_mem {d : ℕ} (h : d ∈ ({1, 4, 5, 8, 9} : Finset ℕ)) (h9 : d ≠ 9) : d1458 d = true := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h9

lemma dFull_of_dNo5 {d : ℕ} (h : dNo5 d = true) : dFull d = true := by
  simp only [dNo5, Bool.or_eq_true, beq_iff_eq] at h
  simp only [dFull, Bool.or_eq_true, beq_iff_eq]
  tauto

lemma digits_full_of_uses {n : ℕ} (h : UsesDigits n) : ∀ d ∈ Nat.digits 10 n, dFull d = true :=
  fun d hd => dFull_of_mem (h d hd)

lemma digits_div_subset {n d : ℕ} (h : d ∈ Nat.digits 10 (n / 10)) : d ∈ Nat.digits 10 n := by
  by_cases hn : n = 0
  · subst hn; simp at h
  · rw [Nat.digits_eq_cons_digits_div (by norm_num) hn]
    exact List.mem_cons_of_mem _ h

lemma digits_div_pow_subset : ∀ (i : ℕ) {n d : ℕ}, d ∈ Nat.digits 10 (n / 10 ^ i) → d ∈ Nat.digits 10 n := by
  intro i
  induction i with
  | zero => intro n d h; simpa using h
  | succ i ih =>
    intro n d h
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at h
    exact digits_div_subset (ih h)

lemma digit_mem {n i : ℕ} (h : 10 ^ i ≤ n) : n / 10 ^ i % 10 ∈ Nat.digits 10 n := by
  have hm : n / 10 ^ i ≠ 0 := by
    rw [← Nat.pos_iff_ne_zero]
    exact Nat.div_pos h (by positivity)
  have head : (n / 10 ^ i) % 10 ∈ Nat.digits 10 (n / 10 ^ i) := by
    rw [Nat.digits_eq_cons_digits_div (by norm_num) hm]
    exact List.mem_cons_self
  exact digits_div_pow_subset i head

lemma lowAll_of_digits {p : ℕ → Bool} : ∀ {k n : ℕ},
    (∀ d ∈ Nat.digits 10 n, p d = true) → k ≤ (Nat.digits 10 n).length → lowAll p k n = true := by
  intro k
  induction k with
  | zero => intro n _ _; rfl
  | succ k ih =>
    intro n h hk
    have hn : n ≠ 0 := by
      intro hn0; subst hn0; simp at hk
    show (p (n % 10) && lowAll p k (n / 10)) = true
    rw [Bool.and_eq_true]
    constructor
    · apply h
      have := digit_mem (n := n) (i := 0) (by simp; omega)
      simpa using this
    · apply ih
      · intro d hd; exact h d (digits_div_subset hd)
      · have hlen := congrArg List.length (Nat.digits_eq_cons_digits_div (b := 10) (n := n) (by norm_num) hn)
        simp at hlen
        omega

lemma len_gt_of_pow_le {n k : ℕ} (h : 10 ^ k ≤ n) : k < (Nat.digits 10 n).length :=
  (Nat.lt_digits_length_iff (by norm_num) n).mpr h

lemma lowAll_mono {p q : ℕ → Bool} (h : ∀ d, p d = true → q d = true) :
    ∀ {k n : ℕ}, lowAll p k n = true → lowAll q k n = true := by
  intro k
  induction k with
  | zero => intro n _; rfl
  | succ k ih =>
    intro n hn
    simp only [lowAll, Bool.and_eq_true] at hn ⊢
    exact ⟨h _ hn.1, ih hn.2⟩

lemma div10_mod (m K : ℕ) (hK : 0 < K) : (m / 10) % K = (m % (10 * K)) / 10 := by
  conv_lhs => rw [← Nat.mod_add_div m (10 * K)]
  have h10 : (0:ℕ) < 10 := by norm_num
  have e1 : (m % (10 * K) + 10 * K * (m / (10 * K))) / 10 = m % (10 * K) / 10 + K * (m / (10 * K)) := by
    rw [show 10 * K * (m / (10 * K)) = 10 * (K * (m / (10 * K))) by ring]
    exact Nat.add_mul_div_left _ _ h10
  rw [e1, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mod_lt _ (by positivity)))

lemma lowAll_congr {p : ℕ → Bool} : ∀ (k : ℕ) {m n : ℕ}, m % 10 ^ k = n % 10 ^ k → lowAll p k m = lowAll p k n := by
  intro k
  induction k with
  | zero => intro m n _; rfl
  | succ k ih =>
    intro m n h
    show (p (m % 10) && lowAll p k (m / 10)) = (p (n % 10) && lowAll p k (n / 10))
    have hdvd : (10:ℕ) ∣ 10 ^ (k + 1) := by
      rw [pow_succ']; exact dvd_mul_right 10 _
    have h10 : m % 10 = n % 10 := by
      rw [← Nat.mod_mod_of_dvd m hdvd, ← Nat.mod_mod_of_dvd n hdvd, h]
    have hdiv : (m / 10) % 10 ^ k = (n / 10) % 10 ^ k := by
      rw [div10_mod m _ (by positivity), div10_mod n _ (by positivity)]
      have e : (10:ℕ) * 10 ^ k = 10 ^ (k + 1) := by rw [pow_succ']
      rw [e]
      rw [h]
    rw [h10, ih hdiv]

lemma allDig_of_digits {p : ℕ → Bool} : ∀ {f n : ℕ}, n ≠ 0 → n < 10 ^ f →
    (∀ d ∈ Nat.digits 10 n, p d = true) → allDig p f n = true := by
  intro f
  induction f with
  | zero => intro n hn hlt _; simp at hlt; omega
  | succ f ih =>
    intro n hn hlt h
    show (if n < 10 then p n else (p (n % 10) && allDig p f (n / 10))) = true
    by_cases h10 : n < 10
    · rw [if_pos h10]
      apply h
      have hm : n % 10 ∈ Nat.digits 10 n := by
        simpa using digit_mem (n := n) (i := 0) (by simp; omega)
      rwa [Nat.mod_eq_of_lt h10] at hm
    · rw [if_neg h10, Bool.and_eq_true]
      constructor
      · apply h
        have := digit_mem (n := n) (i := 0) (by simp; omega)
        simpa using this
      · apply ih
        · rw [← Nat.pos_iff_ne_zero]; exact Nat.div_pos (by omega) (by norm_num)
        · rw [pow_succ] at hlt
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt)
        · intro d hd; exact h d (digits_div_subset hd)

lemma mem_of_digit_eq {n i d : ℕ} (hge : 10 ^ i ≤ n) (heq : n / 10 ^ i % 10 = d) :
    d ∈ Nat.digits 10 n := by
  rw [← heq]; exact digit_mem hge

def preOk (q : ℕ) : Bool :=
  d1458 (q % 10) && d1458 (q / 10 % 10) && d1458 (q / 100 % 10) &&
  d1458 (q / 1000 % 10) && d1458 (q / 10000 % 10) &&
  (q < 100000 || d1458 (q / 100000 % 10))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem Fsmall : ∀ r ∈ List.range 10000, allDig dFull 8 (r ^ 2) = true →
    allDig dFull 16 (r ^ 4) = true → r = 1 ∨ r = 3 ∨ r = 21 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem F4 : ∀ a ∈ List.range 10000, lowAll dFull 4 (a ^ 2) = true →
    lowAll dFull 4 (a ^ 4) = true → a ^ 2 % 10000 = 5441 ∧ a ∈ [1271, 2479, 2521, 3729, 6271, 7479, 7521, 8729] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem F5 : ∀ c ∈ [1271, 2479, 2521, 3729, 6271, 7479, 7521, 8729],
    ∀ t ∈ List.range 10, lowAll d145 5 ((c + 10000 * t) ^ 2) = true →
    lowAll dFull 5 ((c + 10000 * t) ^ 4) = true →
    c + 10000 * t ∈ [2479, 16271, 33729, 47521, 52479, 66271, 83729, 97521] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem F6 : ∀ c ∈ [2479, 16271, 33729, 47521, 52479, 66271, 83729, 97521],
    ∀ t ∈ List.range 10, lowAll d145 6 ((c + 100000 * t) ^ 2) = true →
    lowAll dFull 6 ((c + 100000 * t) ^ 4) = true →
    c + 100000 * t ∈ [83729, 197521, 302479, 416271, 583729, 697521, 802479, 916271] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem F7 : ∀ c ∈ [83729, 197521, 302479, 416271, 583729, 697521, 802479, 916271],
    ∀ t ∈ List.range 10, lowAll d145 7 ((c + 1000000 * t) ^ 2) = true →
    lowAll dNo5 7 ((c + 1000000 * t) ^ 4) = true → False := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem Fh : ∀ h ∈ List.range 1000, 100 ≤ h → d145 (h % 10) = true →
    d145 (h / 10 % 10) = true → d145 (h / 100 % 10) = true →
    h ∈ [111, 114, 115, 141, 144, 145, 151, 154, 155, 411, 414, 415, 441, 444, 445, 451, 454, 455, 511, 514, 515, 541, 544, 545, 551, 554, 555] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem Fpre : ∀ h ∈ [111, 114, 115, 141, 144, 145, 151, 154, 155, 411, 414, 415, 441, 444, 445, 451, 454, 455, 511, 514, 515, 541, 544, 545, 551, 554, 555],
    ∀ t ∈ List.range (2 * h + 1), preOk (h ^ 2 + t) = false := by
  decide +kernel


theorem OMA.solution : OMA.R_oeis_a137051_R1_H3_R1.H1 := by
  intro r hr hsq hfour hcard
  by_cases hrlt : r < 10000
  · have h2lt : r ^ 2 < 10 ^ 8 := by
      calc r ^ 2 < 10000 ^ 2 := Nat.pow_lt_pow_left hrlt (by norm_num)
      _ = 10 ^ 8 := by norm_num
    have h4lt : r ^ 4 < 10 ^ 16 := by
      calc r ^ 4 < 10000 ^ 4 := Nat.pow_lt_pow_left hrlt (by norm_num)
      _ = 10 ^ 16 := by norm_num
    have ha2 : allDig dFull 8 (r ^ 2) = true :=
      allDig_of_digits (pow_ne_zero 2 (by omega)) h2lt (digits_full_of_uses hsq)
    have ha4 : allDig dFull 16 (r ^ 4) = true :=
      allDig_of_digits (pow_ne_zero 4 (by omega)) h4lt (digits_full_of_uses hfour)
    rcases Fsmall r (List.mem_range.mpr hrlt) ha2 ha4 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · have hrge : 10000 ≤ r := by omega
    have hr2ge : 10 ^ 8 ≤ r ^ 2 := by
      calc (10:ℕ) ^ 8 = 10000 ^ 2 := by norm_num
      _ ≤ r ^ 2 := Nat.pow_le_pow_left hrge 2
    have hr4ge : 10 ^ 16 ≤ r ^ 4 := by
      calc (10:ℕ) ^ 16 = 10000 ^ 4 := by norm_num
      _ ≤ r ^ 4 := Nat.pow_le_pow_left hrge 4
    have hlenSq : 8 < (Nat.digits 10 (r ^ 2)).length := len_gt_of_pow_le hr2ge
    have hlen4 : 16 < (Nat.digits 10 (r ^ 4)).length := len_gt_of_pow_le hr4ge
    have hSq4 : lowAll dFull 4 (r ^ 2) = true :=
      lowAll_of_digits (digits_full_of_uses hsq) (by omega)
    have hFour4 : lowAll dFull 4 (r ^ 4) = true :=
      lowAll_of_digits (digits_full_of_uses hfour) (by omega)
    have hmodSq : (r % 10000) ^ 2 % 10000 = (r ^ 2) % 10000 :=
      (Nat.mod_modEq r 10000).pow 2
    have hmodFour : (r % 10000) ^ 4 % 10000 = (r ^ 4) % 10000 :=
      (Nat.mod_modEq r 10000).pow 4
    have haSq4 : lowAll dFull 4 ((r % 10000) ^ 2) = true := by
      have hcc : lowAll dFull 4 ((r % 10000) ^ 2) = lowAll dFull 4 (r ^ 2) :=
        lowAll_congr 4 hmodSq
      rw [hcc]; exact hSq4
    have haFour4 : lowAll dFull 4 ((r % 10000) ^ 4) = true := by
      have hcc : lowAll dFull 4 ((r % 10000) ^ 4) = lowAll dFull 4 (r ^ 4) :=
        lowAll_congr 4 hmodFour
      rw [hcc]; exact hFour4
    obtain ⟨hsuffA, ha4mem⟩ := F4 (r % 10000) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num))) haSq4 haFour4
    have hsuffR : (r ^ 2) % 10000 = 5441 := by rw [← hmodSq]; exact hsuffA
    have e0 : r ^ 2 % 10 = 1 := by omega
    have e1 : r ^ 2 / 10 % 10 = 4 := by omega
    have e3 : r ^ 2 / 1000 % 10 = 5 := by omega
    have mem1Sq : 1 ∈ Nat.digits 10 (r ^ 2) :=
      mem_of_digit_eq (i := 0) (by simp; omega) (by simpa using e0)
    have mem4Sq : 4 ∈ Nat.digits 10 (r ^ 2) :=
      mem_of_digit_eq (i := 1) (by norm_num; omega) (by simpa using e1)
    have mem5Sq : 5 ∈ Nat.digits 10 (r ^ 2) :=
      mem_of_digit_eq (i := 3) (by norm_num; omega) (by norm_num; omega)
    have h145sub : ({1, 4, 5} : Finset ℕ) ⊆ (Nat.digits 10 (r ^ 2)).toFinset := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact List.mem_toFinset.mpr mem1Sq
      · exact List.mem_toFinset.mpr mem4Sq
      · exact List.mem_toFinset.mpr mem5Sq
    have hSeq : (Nat.digits 10 (r ^ 2)).toFinset = {1, 4, 5} := by
      have hcard145 : (({1, 4, 5} : Finset ℕ)).card = 3 := by decide
      exact (Finset.eq_of_subset_of_card_le h145sub (by omega)).symm
    have hsuffFour : (r ^ 4) % 10000 = 4481 := by
      have e : r ^ 4 = (r ^ 2) ^ 2 := by ring
      rw [e, Nat.pow_mod, hsuffR]
    have f0 : r ^ 4 % 10 = 1 := by omega
    have f1 : r ^ 4 / 10 % 10 = 8 := by omega
    have f2 : r ^ 4 / 100 % 10 = 4 := by omega
    have mem1Four : 1 ∈ Nat.digits 10 (r ^ 4) :=
      mem_of_digit_eq (i := 0) (by simp; omega) (by simpa using f0)
    have mem8Four : 8 ∈ Nat.digits 10 (r ^ 4) :=
      mem_of_digit_eq (i := 1) (by norm_num; omega) (by simpa using f1)
    have mem4Four : 4 ∈ Nat.digits 10 (r ^ 4) :=
      mem_of_digit_eq (i := 2) (by norm_num; omega) (by norm_num; omega)
    have hSq145 : ∀ d ∈ Nat.digits 10 (r ^ 2), d145 d = true := by
      intro d hd
      apply d145_of_mem
      have hd2 : d ∈ (Nat.digits 10 (r ^ 2)).toFinset := List.mem_toFinset.mpr hd
      rwa [hSeq] at hd2
    have mem5Four : 5 ∈ Nat.digits 10 (r ^ 4) := by
      by_contra h5not
      have hFoNo5 : ∀ d ∈ Nat.digits 10 (r ^ 4), dNo5 d = true := by
        intro d hd
        refine dNo5_of_mem (hfour d hd) (fun he => ?_)
        rw [he] at hd; exact h5not hd
      have lowSq5 : lowAll d145 5 (r ^ 2) = true := lowAll_of_digits hSq145 (by omega)
      have lowSq6 : lowAll d145 6 (r ^ 2) = true := lowAll_of_digits hSq145 (by omega)
      have lowSq7 : lowAll d145 7 (r ^ 2) = true := lowAll_of_digits hSq145 (by omega)
      have lowFo5 : lowAll dNo5 5 (r ^ 4) = true := lowAll_of_digits hFoNo5 (by omega)
      have lowFo6 : lowAll dNo5 6 (r ^ 4) = true := lowAll_of_digits hFoNo5 (by omega)
      have lowFo7 : lowAll dNo5 7 (r ^ 4) = true := lowAll_of_digits hFoNo5 (by omega)
      have lowFoFull5 : lowAll dFull 5 (r ^ 4) = true :=
        lowAll_mono (fun d hd => dFull_of_dNo5 hd) lowFo5
      have lowFoFull6 : lowAll dFull 6 (r ^ 4) = true :=
        lowAll_mono (fun d hd => dFull_of_dNo5 hd) lowFo6
      have ha5eq : r % 100000 = (r % 10000) + 10000 * ((r / 10000) % 10) := by omega
      have ha5Sq : lowAll d145 5 ((r % 100000) ^ 2) = true := by
        rw [lowAll_congr 5 ((Nat.mod_modEq r 100000).pow 2)]; exact lowSq5
      have ha5Fo : lowAll dFull 5 ((r % 100000) ^ 4) = true := by
        rw [lowAll_congr 5 ((Nat.mod_modEq r 100000).pow 4)]; exact lowFoFull5
      have ha5mem : (r % 100000) ∈ [2479, 16271, 33729, 47521, 52479, 66271, 83729, 97521] := by
        have hres := F5 (r % 10000) ha4mem ((r / 10000) % 10)
          (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
          (by rw [← ha5eq]; exact ha5Sq) (by rw [← ha5eq]; exact ha5Fo)
        rwa [← ha5eq] at hres
      have ha6eq : r % 1000000 = (r % 100000) + 100000 * ((r / 100000) % 10) := by omega
      have ha6Sq : lowAll d145 6 ((r % 1000000) ^ 2) = true := by
        rw [lowAll_congr 6 ((Nat.mod_modEq r 1000000).pow 2)]; exact lowSq6
      have ha6Fo : lowAll dFull 6 ((r % 1000000) ^ 4) = true := by
        rw [lowAll_congr 6 ((Nat.mod_modEq r 1000000).pow 4)]; exact lowFoFull6
      have ha6mem : (r % 1000000) ∈ [83729, 197521, 302479, 416271, 583729, 697521, 802479, 916271] := by
        have hres := F6 (r % 100000) ha5mem ((r / 100000) % 10)
          (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
          (by rw [← ha6eq]; exact ha6Sq) (by rw [← ha6eq]; exact ha6Fo)
        rwa [← ha6eq] at hres
      have ha7eq : r % 10000000 = (r % 1000000) + 1000000 * ((r / 1000000) % 10) := by omega
      have ha7Sq : lowAll d145 7 ((r % 10000000) ^ 2) = true := by
        rw [lowAll_congr 7 ((Nat.mod_modEq r 10000000).pow 2)]; exact lowSq7
      have ha7Fo : lowAll dNo5 7 ((r % 10000000) ^ 4) = true := by
        rw [lowAll_congr 7 ((Nat.mod_modEq r 10000000).pow 4)]; exact lowFo7
      exact F7 (r % 1000000) ha6mem ((r / 1000000) % 10)
        (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
        (by rw [← ha7eq]; exact ha7Sq) (by rw [← ha7eq]; exact ha7Fo)
    have mem9Four : 9 ∈ Nat.digits 10 (r ^ 4) := by
      by_contra h9not
      set lg := Nat.log 10 (r ^ 2) with hlgdef
      have hlgge : 8 ≤ lg := Nat.le_log_of_pow_le (by norm_num) hr2ge
      set t := lg - 2 with htdef
      have ht2 : t + 2 = lg := by omega
      have ht3 : t + 3 = lg + 1 := by omega
      have hpowlg : 10 ^ lg ≤ r ^ 2 := Nat.pow_log_le_self 10 (pow_ne_zero 2 (by omega))
      have hltlg : r ^ 2 < 10 ^ (lg + 1) := Nat.lt_pow_succ_log_self (by norm_num) (r ^ 2)
      set hh := (r ^ 2) / 10 ^ t with hhdef
      have hP : 0 < 10 ^ t := by positivity
      have hh100 : 100 ≤ hh := by
        rw [hhdef, Nat.le_div_iff_mul_le hP]
        calc 100 * 10 ^ t = 10 ^ lg := by rw [← ht2, pow_add]; norm_num; ring
        _ ≤ r ^ 2 := hpowlg
      have hh1000 : hh < 1000 := by
        rw [hhdef, Nat.div_lt_iff_lt_mul hP]
        calc r ^ 2 < 10 ^ (lg + 1) := hltlg
        _ = 1000 * 10 ^ t := by rw [← ht3, pow_add]; norm_num; ring
      have g0 : hh % 10 ∈ Nat.digits 10 (r ^ 2) := by
        have a : hh % 10 ∈ Nat.digits 10 hh :=
          mem_of_digit_eq (i := 0) (by simp; omega) (by simp)
        rw [hhdef] at a; exact digits_div_pow_subset t a
      have g1 : hh / 10 % 10 ∈ Nat.digits 10 (r ^ 2) := by
        have a : hh / 10 % 10 ∈ Nat.digits 10 hh :=
          mem_of_digit_eq (i := 1) (by norm_num; omega) (by norm_num)
        rw [hhdef] at a; exact digits_div_pow_subset t a
      have g2 : hh / 100 % 10 ∈ Nat.digits 10 (r ^ 2) := by
        have a : hh / 100 % 10 ∈ Nat.digits 10 hh :=
          mem_of_digit_eq (i := 2) (by norm_num; omega) (by norm_num)
        rw [hhdef] at a; exact digits_div_pow_subset t a
      have hmem27 : hh ∈ [111, 114, 115, 141, 144, 145, 151, 154, 155, 411, 414, 415, 441, 444, 445, 451, 454, 455, 511, 514, 515, 541, 544, 545, 551, 554, 555] :=
        Fh hh (List.mem_range.mpr hh1000) hh100 (hSq145 _ g0) (hSq145 _ g1) (hSq145 _ g2)
      set qq := (r ^ 4) / 10 ^ (2 * t) with qqdef
      have hPow2t : (10 ^ t) ^ 2 = 10 ^ (2 * t) := by rw [← pow_mul, mul_comm]
      have hlow : hh ^ 2 ≤ qq := by
        rw [qqdef, Nat.le_div_iff_mul_le (by positivity)]
        have a1 : hh * 10 ^ t ≤ r ^ 2 := by rw [hhdef]; exact Nat.div_mul_le_self _ _
        have a2 : (hh * 10 ^ t) ^ 2 ≤ (r ^ 2) ^ 2 := Nat.pow_le_pow_left a1 2
        have e1 : (hh * 10 ^ t) ^ 2 = hh ^ 2 * 10 ^ (2 * t) := by rw [mul_pow, hPow2t]
        have e2 : (r ^ 2) ^ 2 = r ^ 4 := by ring
        rwa [e1, e2] at a2
      have hhigh : qq < (hh + 1) ^ 2 := by
        rw [qqdef, Nat.div_lt_iff_lt_mul (by positivity)]
        have a1 : r ^ 2 < (hh + 1) * 10 ^ t := by
          have hlt := Nat.mod_lt (r ^ 2) hP
          calc r ^ 2 = 10 ^ t * hh + (r ^ 2) % 10 ^ t := by
                rw [hhdef, add_comm]; exact (Nat.mod_add_div _ _).symm
          _ < 10 ^ t * hh + 10 ^ t := Nat.add_lt_add_left hlt _
          _ = (hh + 1) * 10 ^ t := by ring
        have a2 : (r ^ 2) ^ 2 < ((hh + 1) * 10 ^ t) ^ 2 := Nat.pow_lt_pow_left a1 (by norm_num)
        have e1 : ((hh + 1) * 10 ^ t) ^ 2 = (hh + 1) ^ 2 * 10 ^ (2 * t) := by rw [mul_pow, hPow2t]
        have e2 : (r ^ 2) ^ 2 = r ^ 4 := by ring
        rwa [e1, e2] at a2
      have htmem : qq - hh ^ 2 ∈ List.range (2 * hh + 1) := by
        apply List.mem_range.mpr
        have e : (hh + 1) ^ 2 = hh ^ 2 + 2 * hh + 1 := by ring
        omega
      have hpreFalse : preOk qq = false := by
        have hres := Fpre hh hmem27 (qq - hh ^ 2) htmem
        rwa [Nat.add_sub_cancel' hlow] at hres
      have hqge : 10000 ≤ qq := by
        calc (10000:ℕ) = 100 ^ 2 := by norm_num
        _ ≤ hh ^ 2 := Nat.pow_le_pow_left hh100 2
        _ ≤ qq := hlow
      have hdig : ∀ {i : ℕ}, 10 ^ i ≤ qq → d1458 (qq / 10 ^ i % 10) = true := by
        intro i hi
        have a : qq / 10 ^ i % 10 ∈ Nat.digits 10 qq := digit_mem hi
        have b : qq / 10 ^ i % 10 ∈ Nat.digits 10 (r ^ 4) := by
          rw [qqdef] at a; exact digits_div_pow_subset (2 * t) a
        refine d1458_of_mem (hfour _ b) (fun he => ?_)
        rw [he] at b; exact h9not b
      have hpreTrue : preOk qq = true := by
        simp only [preOk, Bool.and_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · have h0 := hdig (i := 0) (by simp; omega); simpa using h0
        · have h1 := hdig (i := 1) (by norm_num; omega); simpa using h1
        · have h2 := hdig (i := 2) (by norm_num; omega); norm_num at h2 ⊢; exact h2
        · have h3 := hdig (i := 3) (by norm_num; omega); norm_num at h3 ⊢; exact h3
        · have h4 := hdig (i := 4) (by norm_num; omega); norm_num at h4 ⊢; exact h4
        · by_cases hq : qq < 100000
          · exact Or.inl (by rw [decide_eq_true_eq]; exact hq)
          · right
            have h5 := hdig (i := 5) (by norm_num; omega); norm_num at h5 ⊢; exact h5
      rw [hpreTrue] at hpreFalse
      exact absurd hpreFalse (by decide)
    have hTeq : (Nat.digits 10 (r ^ 4)).toFinset = {1, 4, 5, 8, 9} := by
      ext d
      constructor
      · intro hd
        exact hfour d (List.mem_toFinset.mp hd)
      · intro hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · exact List.mem_toFinset.mpr mem1Four
        · exact List.mem_toFinset.mpr mem4Four
        · exact List.mem_toFinset.mpr mem5Four
        · exact List.mem_toFinset.mpr mem8Four
        · exact List.mem_toFinset.mpr mem9Four
    exact Or.inr (Or.inr (Or.inr ⟨hrge, hSeq, hTeq⟩))
