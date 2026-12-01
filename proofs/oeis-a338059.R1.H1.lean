import OMAReductions.R_oeis_a338059_R1

open OMA.S_oeis_a338059

namespace A338059Proof

lemma tab_grows (n : ℕ) : ∃ x, wtab (n + 1) = wtab n ++ [x] := by
  cases n with
  | zero => exact ⟨1, rfl⟩
  | succ n =>
    cases n with
    | zero => exact ⟨2, rfl⟩
    | succ n => exact ⟨_, rfl⟩

lemma tab_length (n : ℕ) : (wtab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x, hx⟩ := tab_grows n
    simp [hx, ih]

lemma tab_step (n : ℕ) : wtab (n + 1) = wtab n ++ [W (n + 1)] := by
  obtain ⟨x, hx⟩ := tab_grows n
  have hlast : W (n + 1) = x := by
    simp only [W, Nat.add_sub_cancel, hx]
    rw [List.getD_append_right _ _ _ _ (by rw [tab_length]), tab_length]
    simp
  rw [hlast, hx]

def choices (n : ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ∉ wtab (n + 2) ∧
    1 < Nat.gcd m (W (n + 2)) ∧ Nat.gcd m (W (n + 1)) = 1 ∧
    ¬ m.primeFactors ⊆ (W (n + 2)).primeFactors}

lemma greedy_value (n : ℕ) : W (n + 3) = sInf (choices n) := by
  have hprev : (wtab (n + 2)).getD n 0 = W (n + 1) := by
    rw [tab_step (n + 1), List.getD_append _ _ _ _ (by rw [tab_length]; omega)]
    simp [W]
  have hlast : (wtab (n + 2)).getD (n + 1) 0 = W (n + 2) := rfl
  have hstep : wtab (n + 3) = wtab (n + 2) ++ [sInf (choices n)] := by
    conv_lhs => rw [wtab]
    simp only [hprev, hlast, choices]
  have h := (tab_step (n + 2)).symm.trans hstep
  simpa using h

lemma choices_exist (n p : ℕ) (hp : p.Prime) (hpv : p ∣ W (n + 2))
    (hpu : ¬ p ∣ W (n + 1)) (hu : 0 < W (n + 1)) (hv : 0 < W (n + 2)) :
    (choices n).Nonempty := by
  -- A prime larger than the table sum makes the product unused.
  obtain ⟨q, hqbound, hq⟩ :=
    Nat.exists_infinite_primes ((wtab (n + 2)).sum + W (n + 1) + W (n + 2) + 1)
  have hqu : ¬ q ∣ W (n + 1) := fun hd => by
    have := Nat.le_of_dvd hu hd
    omega
  have hqv : ¬ q ∣ W (n + 2) := fun hd => by
    have := Nat.le_of_dvd hv hd
    omega
  have hprod : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hd₁ : p ∣ p * q := dvd_mul_right _ _
  have hd₂ : q ∣ p * q := dvd_mul_left _ _
  refine ⟨p * q, hprod, ?_, ?_, ?_, ?_⟩
  · intro hm
    have := List.le_sum_of_mem hm
    have := Nat.le_of_dvd hprod hd₂
    omega
  · exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hprod)
      (Nat.dvd_gcd hd₁ hpv))
  · exact (hp.coprime_iff_not_dvd.mpr hpu).mul_left (hq.coprime_iff_not_dvd.mpr hqu)
  · intro hs
    exact hqv (Nat.dvd_of_mem_primeFactors (hs (Nat.mem_primeFactors.mpr ⟨hq, hd₂, hprod.ne'⟩)))

def fresh_factor (n : ℕ) : Prop :=
  0 < W (n + 1) ∧ 0 < W (n + 2) ∧
    ∃ p : ℕ, p.Prime ∧ p ∣ W (n + 2) ∧ ¬ p ∣ W (n + 1)

lemma least_mem (n : ℕ) (h : fresh_factor n) : W (n + 3) ∈ choices n := by
  obtain ⟨hu, hv, p, hp, hpv, hpu⟩ := h
  rw [greedy_value]
  exact Nat.sInf_mem (choices_exist n p hp hpv hpu hu hv)

lemma has_fresh_factor (n : ℕ) : fresh_factor n := by
  induction n with
  | zero => exact ⟨by decide, by decide, 2, Nat.prime_two, by decide, by decide⟩
  | succ n ih =>
    have h := least_mem n ih
    obtain ⟨p, hp, hpv⟩ := Finset.not_subset.mp h.2.2.2.2
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨ih.2.1, h.1, p, hprime, hd,
      fun hv => hpv (Nat.mem_primeFactors.mpr ⟨hprime, hv, ih.2.1.ne'⟩)⟩

lemma greedy_mem (n : ℕ) : W (n + 3) ∈ choices n := least_mem n (has_fresh_factor n)

lemma greedy_not_prime_pow (n : ℕ) : ¬ IsPrimePow (W (n + 3)) := by
  -- One prime factor is new and another divides the common divisor.
  have h := greedy_mem n
  obtain ⟨p, hp, hpold⟩ := Finset.not_subset.mp h.2.2.2.2
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h.2.2.1)
  have hqnew : q ∈ (W (n + 3)).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq, hd.trans (Nat.gcd_dvd_left _ _), ne_of_gt h.1⟩
  have hqold : q ∈ (W (n + 2)).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq, hd.trans (Nat.gcd_dvd_right _ _), (has_fresh_factor n).2.1.ne'⟩
  intro hpow
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (isPrimePow_iff_card_primeFactors_eq_one.mp hpow)
  rw [hr, Finset.mem_singleton] at hp hqnew
  exact hpold (hp.trans hqnew.symm ▸ hqold)

def inserts (xs : List ℕ) (bound curr prev : ℕ) : List ℕ :=
  (List.range bound).filter fun q => decide
    (IsPrimePow q ∧ q ∉ xs ∧ q ≠ curr ∧ 1 < Nat.gcd q curr ∧ Nat.gcd q prev = 1)

lemma blocks_step (i : ℕ) : blocks (i + 1) =
    blocks i ++ W (i + 1) :: inserts (blocks i) (W (i + 2)) (W (i + 1)) (W i) := by
  rw [blocks]
  simp only [List.append_assoc, List.cons_append, List.nil_append, inserts]

lemma insert_info {xs : List ℕ} {bound curr prev q : ℕ} (h : q ∈ inserts xs bound curr prev) :
    IsPrimePow q ∧ q ∉ xs ∧ q ≠ curr := by
  obtain ⟨_, hf⟩ := List.mem_filter.mp h
  have hi := of_decide_eq_true hf
  exact ⟨hi.1, hi.2.1, hi.2.2.1⟩

lemma block_mem (i q : ℕ) (h : q ∈ blocks i) : q ∈ wtab i ∨ IsPrimePow q := by
  induction i with
  | zero => simp [blocks] at h
  | succ i ih =>
    rw [blocks_step] at h
    rw [tab_step]
    rcases List.mem_append.mp h with hold | htail
    · rcases ih hold with htab | hpow
      · exact Or.inl (List.mem_append_left _ htab)
      · exact Or.inr hpow
    · rcases List.mem_cons.mp htail with heq | hins
      · simp [heq]
      · exact Or.inr (insert_info hins).1

lemma next_unused (i : ℕ) : W (i + 1) ∉ blocks i := by
  cases i with
  | zero => simp [blocks]
  | succ i =>
    cases i with
    | zero => decide +kernel
    | succ n =>
      intro hm
      rcases block_mem _ _ hm with ht | hp
      · exact (greedy_mem n).2.1 ht
      · exact greedy_not_prime_pow n hp

lemma blocks_nodup (i : ℕ) : (blocks i).Nodup := by
  induction i with
  | zero => simp [blocks]
  | succ i ih =>
    rw [blocks_step]
    apply ih.append
    · apply List.nodup_cons.mpr
      refine ⟨fun hm => (insert_info hm).2.2 rfl, ?_⟩
      exact List.nodup_range.filter _
    · apply List.disjoint_left.mpr
      intro q hq hm
      rcases List.mem_cons.mp hm with heq | hi
      · exact next_unused i (heq ▸ hq)
      · exact (insert_info hi).2.1 hq

lemma blocks_length (i : ℕ) : i ≤ (blocks i).length := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [blocks_step, List.length_append, List.length_cons]
    omega

lemma blocks_extend (i k : ℕ) (h : i ≤ k) : ∃ t, blocks k = blocks i ++ t := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ k hk ih =>
    obtain ⟨t, ht⟩ := ih
    rw [blocks_step, ht, List.append_assoc]
    exact ⟨_, rfl⟩

lemma read_index (i k : ℕ) (hi : 1 ≤ i) (hk : i ≤ k) :
    a i = (blocks k).getD (i - 1) 0 := by
  obtain ⟨t, ht⟩ := blocks_extend i k hk
  have hl := blocks_length i
  rw [a, ht, List.getD_append _ _ _ _ (by omega)]

end A338059Proof

open A338059Proof

theorem OMA.solution : OMA.R_oeis_a338059_R1.H1 := by
  intro n m hn hm heq
  let k := n + m
  have hnk : n ≤ k := Nat.le_add_right _ _
  have hmk : m ≤ k := Nat.le_add_left _ _
  rw [read_index n k hn hnk, read_index m k hm hmk] at heq
  have hl := blocks_length k
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq
  have hij := (blocks_nodup k).getElem_inj_iff.mp heq
  omega
