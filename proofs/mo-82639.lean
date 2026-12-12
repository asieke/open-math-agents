import OMAStatements.S_mo_82639

/-!
# Counting collisions in the prime bit sequence

Source: https://mathoverflow.net/questions/82639 by user19727.
Credit: @asieke, GPT-6.3 Astra.

Use Mastrostefano's short interval theorem for three primes
(doi:10.1017/S0004972719000467) as specified in the statement.
A short triple occupies at most two bins. Charge its start to a
noninitial prime in its bin. One prime can absorb only logarithmically
many starts, even when the short intervals overlap arbitrarily.
-/

open Filter Asymptotics Finset MeasureTheory OMA.S_mo_82639
open scoped Classical
noncomputable section
namespace PrimeBins

lemma integ {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => 2 / Real.log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro t ht
  have h : 1 < t := lt_of_lt_of_le (by linarith : 1 < a) ht.1
  exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
    (Real.log_pos h).ne').continuousWithinAt

lemma step {p r : ℕ} (hp : 2 ≤ p) (hpr : p ≤ r) :
    0 ≤ clock r - clock p ∧
    clock r - clock p ≤ ((r : ℝ) - p) * (2 / Real.log p) := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h' : (p : ℝ) ≤ r := by exact_mod_cast hpr
  have hi := integ h h'
  unfold clock
  rw [← intervalIntegral.integral_add_adjacent_intervals (integ le_rfl h) hi,
    add_sub_cancel_left]
  constructor
  · apply intervalIntegral.integral_nonneg h'
    intro t ht
    exact div_nonneg (by norm_num) (Real.log_pos (by linarith [ht.1] : 1 < t)).le
  · have hle := intervalIntegral.integral_mono_on h' hi
      (intervalIntegrable_const (c := (2 / Real.log p : ℝ))) (by
        intro t ht
        exact div_le_div_of_nonneg_left (by norm_num)
          (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) ht.1))
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hle

lemma narrow {a p r : ℕ} (ha : 3 ≤ a) (hp : a ≤ p) (hr : p ≤ r)
    (h : 4 * ((r : ℝ) - a) ≤ Real.log a) : bin r ≤ bin p + 1 := by
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hp' : (a : ℝ) ≤ p := by exact_mod_cast hp
  have hl : 0 < Real.log p := Real.log_pos (by linarith)
  have hle : ((r : ℝ) - p) * (2 / Real.log p) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hl]
    linarith [Real.log_le_log (by linarith : (0 : ℝ) < a) hp']
  apply Nat.ceil_le.mpr
  push_cast
  unfold bin
  linarith [(step (by omega : 2 ≤ p) hr).2, Nat.le_ceil (clock p)]

def lost (x : ℕ) := (primes x).filter fun p =>
  ∃ q ∈ primes x, q < p ∧ bin q = bin p

lemma size (x : ℕ) : (lost x).card ≤ (primes x).card - (occupied x).card := by
  let R := primes x \ lost x
  have hs : lost x ⊆ primes x := filter_subset _ _
  have sub : occupied x ⊆ R.image bin := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    let A := (primes x).filter fun q => bin q = bin p
    have hA : A.Nonempty := ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
    have hm := mem_filter.mp (A.min'_mem hA)
    refine mem_image.mpr ⟨A.min' hA, mem_sdiff.mpr ⟨hm.1, ?_⟩, hm.2⟩
    intro hh
    obtain ⟨q, hq, lt, e⟩ := (mem_filter.mp hh).2
    exact (not_le.mpr lt) (A.min'_le q (mem_filter.mpr ⟨hq, e.trans hm.2⟩))
  have hle : (occupied x).card ≤ R.card := (card_le_card sub).trans card_image_le
  dsimp [R] at hle
  rw [card_sdiff_of_subset hs] at hle
  have := card_le_card hs
  omega

lemma collision {a x : ℕ} (h : a ∈ starts x) :
    ∃ s ∈ lost x, a ≤ s ∧ 4 * ((s : ℝ) - a) ≤ Real.log a := by
  obtain ⟨ha, p, hp, q, hq, r, hr, ap, pq, qr, win⟩ := mem_filter.mp h
  have h3 := (mem_Icc.mp ha).1
  have e₁ : bin p ≤ bin q :=
    Nat.ceil_mono (sub_nonneg.mp (step (by omega : 2 ≤ p) pq.le).1)
  have e₂ : bin q ≤ bin r :=
    Nat.ceil_mono (sub_nonneg.mp (step (by omega : 2 ≤ q) qr.le).1)
  have e₃ := narrow h3 ap (pq.trans qr).le win
  by_cases hq' : bin p = bin q
  · refine ⟨q, mem_filter.mpr ⟨hq, p, hp, pq, hq'⟩, by omega, ?_⟩
    linarith [show (q : ℝ) < r by exact_mod_cast qr]
  · exact ⟨r, mem_filter.mpr ⟨hr, q, hq, qr, by omega⟩, by omega, win⟩

lemma count (x : ℕ) : (starts x).card ≤
    (⌈Real.log x⌉₊ + 1) * ((primes x).card - (occupied x).card) := by
  let L := ⌈Real.log x⌉₊
  let W (s : ℕ) := Icc (s - L) s
  have sub : starts x ⊆ (lost x).biUnion W := by
    intro a ha
    obtain ⟨s, hs, hle, win⟩ := collision ha
    obtain ⟨h3, hx⟩ := mem_Icc.mp (mem_filter.mp ha).1
    have hl : Real.log a ≤ (L : ℝ) :=
      (Real.log_le_log (by exact_mod_cast (show 0 < a by omega))
        (by exact_mod_cast hx : (a : ℝ) ≤ x)).trans (Nat.le_ceil _)
    have hn : (a : ℝ) ≤ s := by exact_mod_cast hle
    have hs' : s ≤ a + L := by exact_mod_cast (by linarith : (s : ℝ) ≤ a + L)
    exact mem_biUnion.mpr ⟨s, hs, mem_Icc.mpr ⟨by omega, hle⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ s ∈ lost x, (W s).card := card_biUnion_le
    _ ≤ ∑ _s ∈ lost x, (L + 1) := by
      apply sum_le_sum
      intro s _
      unfold W
      rw [Nat.card_Icc]
      omega
    _ = (L + 1) * (lost x).card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (size x)

end PrimeBins
end

noncomputable section
namespace PrimeBins

lemma pos {p : ℕ} (hp : 2 < p) : 0 < clock p := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  have hlog : 0 < Real.log p := Real.log_pos (by linarith)
  have low := intervalIntegral.integral_mono_on hp'.le
    (intervalIntegrable_const (c := (2 / Real.log p : ℝ))) (integ le_rfl hp'.le) (by
      intro t ht
      exact div_le_div_of_nonneg_left (by norm_num)
        (Real.log_pos (by linarith [ht.1])) (Real.log_le_log (by linarith [ht.1]) ht.2))
  rw [intervalIntegral.integral_const, smul_eq_mul] at low
  exact lt_of_lt_of_le (mul_pos (by linarith) (div_pos (by norm_num) hlog)) low

lemma tally {X : ℕ → ℕ} (he : Endpoints X) (n : ℕ) : total n = signedBits X n := by
  let U := (range n).filter hit
  have h : U.image Nat.succ = occupied (X n) := by
    ext j
    obtain ⟨hx, low, high⟩ := he.2 n
    constructor
    · intro hj
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
      obtain ⟨hkn, p, hp, hp2, hl, hu⟩ := mem_filter.mp hk
      have hk' := mem_range.mp hkn
      have px : p ≤ X n := by
        by_contra! hh
        have hle : clock (X n + 1) ≤ clock p :=
          sub_nonneg.mp (step (by omega) (by omega)).1
        have hk'' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk'
        linarith
      refine mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp2, px⟩, hp⟩, ?_⟩
      have h₁ : bin p ≤ k + 1 := Nat.ceil_le.mpr (by push_cast; exact hu)
      have h₂ : ¬ bin p ≤ k := fun heq => (not_le.mpr hl) (Nat.ceil_le.mp heq)
      omega
    · intro hj
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
      obtain ⟨hx', hp'⟩ := mem_filter.mp hp
      obtain ⟨hp2, hpx⟩ := mem_Ioc.mp hx'
      have hle : clock p ≤ clock (X n) := sub_nonneg.mp (step hp2.le hpx).1
      have hn : bin p ≤ n := Nat.ceil_le.mpr (hle.trans low)
      have hpos : 0 < bin p := Nat.ceil_pos.mpr (pos hp2)
      refine mem_image.mpr ⟨bin p - 1, mem_filter.mpr ⟨mem_range.mpr (by omega),
        p, hp', hp2, ?_, ?_⟩, by omega⟩
      · by_contra! heq
        have : bin p ≤ bin p - 1 := Nat.ceil_le.mpr heq
        omega
      · have hm : bin p ≤ bin p - 1 + 1 := by omega
        have hh := Nat.ceil_le.mp hm
        push_cast at hh
        exact hh
  have e : (occupied (X n)).card = U.card := by
    rw [← h, card_image_of_injective _ Nat.succ_injective]
  unfold total signedBits
  rw [e]
  have hsum : (∑ k ∈ range n, if hit k then (1 : ℝ) else -1) =
      ∑ k ∈ range n, ((if hit k then (2 : ℝ) else 0) - 1) := by
    apply sum_congr rfl
    intro k _
    split <;> norm_num
  rw [hsum, sum_sub_distrib, ← sum_filter]
  simp [U, mul_comm]

end PrimeBins
end

noncomputable section
namespace PrimeBins

lemma loss {x : ℕ} {c : ℝ} (hlog : 1 ≤ Real.log x)
    (hc : c * x ≤ ((starts x).card : ℝ)) :
    c * x ≤ 3 * Real.log x * (((primes x).card : ℝ) - (occupied x).card) := by
  have hcard : (occupied x).card ≤ (primes x).card := card_image_le
  have h := (show ((starts x).card : ℝ) ≤
      ((⌈Real.log x⌉₊ : ℝ) + 1) * (((primes x).card : ℝ) - (occupied x).card) by
    have h' := Nat.cast_le (α := ℝ) |>.mpr (count x)
    push_cast [Nat.cast_sub hcard] at h'
    exact h')
  apply (hc.trans h).trans
  apply mul_le_mul_of_nonneg_right
  · linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log x)]
  · exact sub_nonneg.mpr (by exact_mod_cast hcard)

lemma bias (h : Clusters) {X : ℕ → ℕ} (he : Endpoints X) (hp : PNT) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, signedBits X n ≤ -δ * n := by
  obtain ⟨c, hc, good⟩ := h
  have hl : Tendsto (fun n => Real.log (X n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp he.1)
  refine ⟨c / 12, by positivity, ?_⟩
  filter_upwards [he.1.eventually good, hl.eventually (eventually_ge_atTop 1),
    he.1.eventually hp.1, he.1.eventually (hp.2 (c / 12) (by positivity))] with n hg hlog hX' hn'
  have hX := (mul_le_mul_of_nonneg_right (he.2 n).2.2.le
    (by linarith : 0 ≤ Real.log (X n))).trans hX'
  have hn := hn'.trans (mul_le_mul_of_nonneg_left (he.2 n).2.1 (by positivity))
  have h₁ := loss hlog hg
  have h₂ : c * n ≤ 12 * (((primes (X n)).card : ℝ) - (occupied (X n)).card) := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < Real.log (X n))
    nlinarith only [h₁, mul_le_mul_of_nonneg_left hX hc.le]
  unfold signedBits
  linarith

lemma power {X : ℕ → ℕ} {δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ n : ℕ in atTop, signedBits X n ≤ -δ * n) {t : ℝ} (ht : t ≤ 1) :
    ¬ (signedBits X =o[atTop] fun n : ℕ => (n : ℝ) ^ t) := by
  intro ho
  obtain ⟨n, hn, hs, he⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (h.and (ho.bound (show 0 < δ / 2 by positivity)))).exists
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht' : (n : ℝ) ^ t ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' ht
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) t)] at he
  have h' := (neg_le_abs (signedBits X n)).trans
    (he.trans (mul_le_mul_of_nonneg_left ht' (by positivity)))
  nlinarith

end PrimeBins
end

theorem OMA.solution : type_of% @OMA.S_mo_82639.main := by
  refine ⟨PrimeBins.count, fun _ he => PrimeBins.tally he, ?_⟩
  intro hc hp X he
  obtain ⟨δ, hd, h⟩ := PrimeBins.bias hc he hp
  rw [show total = signedBits X from funext (PrimeBins.tally he)]
  exact ⟨⟨δ, hd, h⟩, fun _ ht => PrimeBins.power hd h ht⟩
