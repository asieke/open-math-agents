import OMAStatements.S_oeis_a340797

namespace OMA.A340797P

open OMA.S_oeis_a340797

def SortedFrom (L m : ℕ) : Prop :=
  ∀ p q k : ℕ, p.Prime → q.Prime → L ≤ p → p < q → q ^ k ∣ m → p ^ k ∣ m

lemma tau_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : tau (p ^ k) = k + 1 := by
  unfold tau
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

lemma tau_mul {a b : ℕ} (h : Nat.Coprime a b) : tau (a * b) = tau a * tau b := by
  unfold tau
  exact Nat.Coprime.card_divisors_mul h

lemma swap_step (L m : ℕ) (hm : 0 < m) (h : ¬ SortedFrom L m) :
    ∃ m', 0 < m' ∧ m' < m ∧ tau m' = tau m ∧
      ∀ d, (∀ r, r.Prime → r ∣ d → r < L) → (d ∣ m' ↔ d ∣ m) := by
  unfold SortedFrom at h
  push Not at h
  obtain ⟨p, q, k, hp, hq, hLp, hpq, hqk, hpk⟩ := h
  obtain ⟨a, m1, hpm1, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.one_lt.ne'
  have hm1 : m1 ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨b, r, hqr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm1 q hq.one_lt.ne'
  have hpr : ¬ p ∣ r := fun h => hpm1 (dvd_mul_of_dvd_right h _)
  have hr0 : r ≠ 0 := by rintro rfl; simp at hm1
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq.ne
  have cpr : Nat.Coprime p r := (Nat.Prime.coprime_iff_not_dvd hp).2 hpr
  have cqr : Nat.Coprime q r := (Nat.Prime.coprime_iff_not_dvd hq).2 hqr
  have hkb : k ≤ b := by
    have h1 : q ^ k ∣ q ^ b * r := by
      have cc : Nat.Coprime (q ^ k) (p ^ a) := (cpq.symm.pow k a)
      exact (Nat.Coprime.dvd_mul_left cc).1 hqk
    have h2 : q ^ k ∣ q ^ b := (Nat.Coprime.dvd_mul_right (cqr.pow_left k)).1 h1
    exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).1 h2
  have hak : a < k := by
    by_contra hh
    push Not at hh
    exact hpk (dvd_mul_of_dvd_left (pow_dvd_pow p hh) _)
  refine ⟨p ^ b * (q ^ a * r), ?_, ?_, ?_, ?_⟩
  · have := hp.pos; have := hq.pos; positivity
  · obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
    have hc : c ≠ 0 := by omega
    have hpc : p ^ c < q ^ c := Nat.pow_lt_pow_left hpq hc
    have hpos : 0 < p ^ a * q ^ a * r := by
      have := hp.pos; have := hq.pos; positivity
    calc p ^ (a + c) * (q ^ a * r) = (p ^ a * q ^ a * r) * p ^ c := by ring
      _ < (p ^ a * q ^ a * r) * q ^ c := Nat.mul_lt_mul_of_pos_left hpc hpos
      _ = p ^ a * (q ^ (a + c) * r) := by ring
  · rw [tau_mul (Nat.Coprime.mul_right (cpq.pow b a) (cpr.pow_left b)),
      tau_mul (cqr.pow_left a), tau_pow hp, tau_pow hq,
      tau_mul (Nat.Coprime.mul_right (cpq.pow a b) (cpr.pow_left a)),
      tau_mul (cqr.pow_left b), tau_pow hp, tau_pow hq]
    ring
  · intro d hd
    have cdp : Nat.Coprime d p := by
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hpd
      have := hd p hp hpd
      omega
    have cdq : Nat.Coprime d q := by
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hq]
      intro hqd
      have := hd q hq hqd
      omega
    rw [Nat.Coprime.dvd_mul_left (cdp.pow_right b), Nat.Coprime.dvd_mul_left (cdq.pow_right a),
      Nat.Coprime.dvd_mul_left (cdp.pow_right a), Nat.Coprime.dvd_mul_left (cdq.pow_right b)]

lemma reduce (L : ℕ) : ∀ m, 0 < m → ∃ m', 0 < m' ∧ m' ≤ m ∧ SortedFrom L m' ∧ tau m' = tau m ∧
    ∀ d, (∀ r, r.Prime → r ∣ d → r < L) → (d ∣ m' ↔ d ∣ m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hs : SortedFrom L m
    · exact ⟨m, hm, le_rfl, hs, rfl, fun _ _ => Iff.rfl⟩
    · obtain ⟨m1, h0, hlt, ht, hd⟩ := swap_step L m hm hs
      obtain ⟨m2, h0', hle, hs2, ht2, hd2⟩ := ih m1 hlt h0
      exact ⟨m2, h0', hle.trans hlt.le, hs2, ht2.trans ht,
        fun d hd' => (hd2 d hd').trans (hd d hd')⟩

lemma reduce_strict (L m : ℕ) (hm : 0 < m) (hs : ¬ SortedFrom L m) :
    ∃ m', 0 < m' ∧ m' < m ∧ tau m' = tau m := by
  obtain ⟨m1, h0, hlt, ht, -⟩ := swap_step L m hm hs
  exact ⟨m1, h0, hlt, ht⟩

lemma braz_ab (a b : ℕ) (ha : 2 ≤ a) (hab : a + 2 ≤ b) : Brazilian (a * b) := by
  have h2 : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha
  refine ⟨⟨b - 1, by omega⟩, by simp; omega, by simp; omega, ?_⟩
  simp only
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hc : a < c := by omega
  have e1 : a * (c + 1) = a + c * a := by ring
  rw [show c + 1 - 1 = c by omega, e1, Nat.digits_add c (by omega) a a (by omega) (by omega),
    Nat.digits_of_lt c a (by omega) hc]
  simp

lemma braz7 : Brazilian 7 := ⟨⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
lemma braz13 : Brazilian 13 := ⟨⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

lemma nbraz1 : ¬ Brazilian 1 := by
  rintro ⟨⟨b, hb⟩, h1, h2, -⟩
  simp only at h1 h2
  omega
lemma nbraz2 : ¬ Brazilian 2 := by
  rintro ⟨⟨b, hb⟩, h1, h2, -⟩
  simp only at h1 h2
  omega
lemma nbraz3 : ¬ Brazilian 3 := by
  rintro ⟨⟨b, hb⟩, h1, h2, -⟩
  simp only at h1 h2
  omega
lemma nbraz4 : ¬ Brazilian 4 := by
  rintro ⟨⟨b, hb⟩, h1, h2, h3⟩
  simp only at h1 h2 h3
  interval_cases b <;> first | omega | (norm_num at h3)
lemma nbraz6 : ¬ Brazilian 6 := by
  rintro ⟨⟨b, hb⟩, h1, h2, h3⟩
  simp only at h1 h2 h3
  interval_cases b <;> first | omega | (norm_num at h3)


def PR : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]
def val (es : List ℕ) : ℕ := (List.zipWith (· ^ ·) PR es).prod
def tf (es : List ℕ) : ℕ := (es.map (· + 1)).prod

lemma coprime_zip (p : ℕ) : ∀ (ps es : List ℕ), (∀ q ∈ ps, Nat.Coprime p q) →
    Nat.Coprime p (List.zipWith (· ^ ·) ps es).prod
  | [], es => by intro _; simp
  | q :: ps, [] => by intro _; simp
  | q :: ps, e :: es => by
    intro h
    simp only [List.zipWith_cons_cons, List.prod_cons]
    exact Nat.Coprime.mul_right ((h q (by simp)).pow_right e)
      (coprime_zip p ps es (fun r hr => h r (by simp [hr])))

lemma tau_zip : ∀ (ps es : List ℕ), (∀ p ∈ ps, p.Prime) → ps.Pairwise (· ≠ ·) →
    es.length ≤ ps.length → tau (List.zipWith (· ^ ·) ps es).prod = (es.map (· + 1)).prod
  | [], [], _, _, _ => by simp [tau]
  | [], e :: es, _, _, h => by simp at h
  | p :: ps, [], _, _, _ => by simp [tau]
  | p :: ps, e :: es, hp, hs, hl => by
    simp only [List.zipWith_cons_cons, List.prod_cons, List.map_cons]
    have hpp : p.Prime := hp p (by simp)
    rw [List.pairwise_cons] at hs
    have cop : Nat.Coprime (p ^ e) (List.zipWith (· ^ ·) ps es).prod := by
      apply Nat.Coprime.pow_left
      apply coprime_zip
      intro q hq
      exact (Nat.coprime_primes hpp (hp q (by simp [hq]))).2 (hs.1 q hq)
    rw [tau_mul cop, tau_pow hpp, tau_zip ps es (fun q hq => hp q (by simp [hq])) hs.2
      (by simpa using hl)]

lemma PR_prime : ∀ p ∈ PR, p.Prime := by
  simp only [PR, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

lemma PR_pw : PR.Pairwise (· ≠ ·) := by decide

lemma tau_val (es : List ℕ) (h : es.length ≤ 9) : tau (val es) = tf es :=
  tau_zip PR es PR_prime PR_pw h

lemma val_pf (es : List ℕ) (p : ℕ) (hp : p.Prime) (hd : p ∣ val es) : p ∈ PR := by
  by_contra hn
  have : Nat.Coprime p (val es) := coprime_zip p PR es
    (fun q hq => (Nat.coprime_primes hp (PR_prime q hq)).2 (fun h => hn (h ▸ hq)))
  exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hd)

lemma braz_or (d : ℕ) (hd : 0 < d) :
    d = 1 ∨ d = 6 ∨ d.Prime ∨ (∃ p, p.Prime ∧ d = p ^ 2) ∨ Brazilian d := by
  by_cases h1 : d = 1
  · exact Or.inl h1
  by_cases hpr : d.Prime
  · exact Or.inr (Or.inr (Or.inl hpr))
  have hp : d.minFac.Prime := Nat.minFac_prime h1
  obtain ⟨k, hk⟩ := Nat.minFac_dvd d
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; rw [← hk] at hp; exact absurd hp hpr
    · omega
  have hpk : d.minFac ≤ k := Nat.minFac_le_of_dvd hk2 ⟨d.minFac, by rw [mul_comm]; exact hk⟩
  have h2 : 2 ∣ d → d.minFac ≤ 2 := fun h => Nat.minFac_le_of_dvd (le_refl 2) h
  generalize d.minFac = p at hp hk hpk h2
  subst hk
  rcases Nat.lt_or_ge k (p + 2) with hlt | hge
  · rcases (show k = p ∨ k = p + 1 by omega) with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, by rw [h]; ring⟩)))
    · subst h
      have hp2 : p = 2 := by
        rcases hp.eq_two_or_odd' with h' | h'
        · exact h'
        · exfalso
          obtain ⟨j, hj⟩ := h'
          have h2d : 2 ∣ p * (p + 1) := Dvd.dvd.mul_left ⟨j + 1, by omega⟩ _
          have := h2 h2d
          have := hp.two_le
          omega
      exact Or.inr (Or.inl (by rw [hp2]))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (braz_ab p k hp.two_le hge))))

def EL : List ℕ := [1, 2, 3, 4, 5, 6, 9, 11, 17, 19, 25]
def cntE (n : ℕ) : ℕ := (EL.filter (fun e => decide (e ∣ n))).length
def EU : List ℕ := [1, 2, 3, 4, 6]
def cntU (n : ℕ) : ℕ := (EU.filter (fun e => decide (e ∣ n))).length

lemma braz_lower (n : ℕ) (hn : 0 < n) (hpf : ∀ p, p.Prime → p ∣ n → p ∈ PR)
    (h23 : ¬ 23 ∣ n) (h49 : ¬ 49 ∣ n) (h121 : ¬ 121 ∣ n) (h169 : ¬ 169 ∣ n)
    (h289 : ¬ 289 ∣ n) (h361 : ¬ 361 ∣ n) : tau n - cntE n ≤ brazilCount n := by
  classical
  set F := (EL.filter (fun e => decide (e ∣ n))).toFinset with hF
  have hFc : F.card = cntE n := List.toFinset_card_of_nodup ((by decide : EL.Nodup).filter _)
  have hFsub : F ⊆ n.divisors := by
    intro x hx
    simp only [hF, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
    exact Nat.mem_divisors.2 ⟨hx.2, hn.ne'⟩
  have key : n.divisors \ F ⊆ n.divisors.filter Brazilian := by
    intro d hd
    rw [Finset.mem_sdiff, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, hdF⟩ := hd
    have hdE : d ∉ EL := fun h => hdF (by
      simp only [hF, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]; exact ⟨h, hdn⟩)
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨hdn, hn.ne'⟩, ?_⟩
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    rcases braz_or d hd0 with h | h | h | ⟨p, hp, rfl⟩ | h
    · exact absurd (by simp [EL, h]) hdE
    · exact absurd (by simp [EL, h]) hdE
    · have := hpf d h hdn
      simp only [PR, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact braz7 | exact braz13 | exact absurd hdn h23 | exact absurd (by decide) hdE
    · have := hpf p hp (dvd_trans (dvd_pow_self p two_ne_zero) hdn)
      simp only [PR, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Nat.reducePow] at hdn hdE ⊢ <;>
        first | exact absurd (by decide) hdE | exact absurd hdn h49 | exact absurd hdn h121 | exact absurd hdn h169 | exact absurd hdn h289 | exact absurd hdn h361 | exact absurd (dvd_trans (by norm_num) hdn) h23
    · exact h
  have := Finset.card_le_card key
  rw [Finset.card_sdiff_of_subset hFsub, hFc] at this
  unfold tau brazilCount
  convert this

lemma braz_upper (m : ℕ) (hm : 0 < m) : brazilCount m + cntU m ≤ tau m := by
  classical
  set F := (EU.filter (fun e => decide (e ∣ m))).toFinset with hF
  have hFc : F.card = cntU m := List.toFinset_card_of_nodup ((by decide : EU.Nodup).filter _)
  have hFsub : F ⊆ m.divisors := by
    intro x hx
    simp only [hF, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
    exact Nat.mem_divisors.2 ⟨hx.2, hm.ne'⟩
  have key : m.divisors.filter Brazilian ⊆ m.divisors \ F := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [Finset.mem_sdiff]
    refine ⟨hd.1, fun hdF => ?_⟩
    simp only [hF, EU, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, List.mem_cons,
      List.not_mem_nil, or_false] at hdF
    rcases hdF.1 with rfl | rfl | rfl | rfl | rfl
    exacts [nbraz1 hd.2, nbraz2 hd.2, nbraz3 hd.2, nbraz4 hd.2, nbraz6 hd.2]
  have := Finset.card_le_card key
  rw [Finset.card_sdiff_of_subset hFsub, hFc] at this
  have h2 : cntU m ≤ m.divisors.card := hFc ▸ Finset.card_le_card hFsub
  have h3 : brazilCount m ≤ m.divisors.card - cntU m := by
    unfold brazilCount
    convert this
  unfold tau
  omega

lemma cntU_pos (m : ℕ) : 1 ≤ cntU m := by
  unfold cntU
  apply List.length_pos_of_mem (a := 1)
  simp [EU]


def NN : ℕ := 2095133040

def Hl : List (List ℕ × ℕ × ℕ × ℕ) :=
  [([], 1, 1, 0),
   ([1], 2, 2, 0),
   ([2], 4, 3, 0),
   ([1, 1], 6, 4, 0),
   ([2, 1], 12, 6, 1),
   ([3, 1], 24, 8, 3),
   ([2, 2], 36, 9, 3),
   ([4, 1], 48, 10, 5),
   ([2, 1, 1], 60, 12, 6),
   ([3, 1, 1], 120, 16, 10),
   ([2, 2, 1], 180, 18, 11),
   ([4, 1, 1], 240, 20, 14),
   ([3, 2, 1], 360, 24, 17),
   ([4, 2, 1], 720, 30, 23),
   ([3, 1, 1, 1], 840, 32, 26),
   ([2, 2, 1, 1], 1260, 36, 29),
   ([4, 1, 1, 1], 1680, 40, 34),
   ([3, 2, 1, 1], 2520, 48, 41),
   ([4, 2, 1, 1], 5040, 60, 53),
   ([3, 3, 1, 1], 7560, 64, 57),
   ([5, 2, 1, 1], 10080, 72, 65),
   ([4, 3, 1, 1], 15120, 80, 73),
   ([6, 2, 1, 1], 20160, 84, 77),
   ([4, 2, 2, 1], 25200, 90, 82),
   ([3, 2, 1, 1, 1], 27720, 96, 88),
   ([4, 4, 1, 1], 45360, 100, 93),
   ([5, 2, 2, 1], 50400, 108, 100),
   ([4, 2, 1, 1, 1], 55440, 120, 112),
   ([3, 3, 1, 1, 1], 83160, 128, 120),
   ([5, 2, 1, 1, 1], 110880, 144, 136),
   ([4, 3, 1, 1, 1], 166320, 160, 152),
   ([6, 2, 1, 1, 1], 221760, 168, 160),
   ([4, 2, 2, 1, 1], 277200, 180, 171),
   ([5, 3, 1, 1, 1], 332640, 192, 184),
   ([4, 4, 1, 1, 1], 498960, 200, 192),
   ([5, 2, 2, 1, 1], 554400, 216, 207),
   ([6, 3, 1, 1, 1], 665280, 224, 216),
   ([4, 2, 1, 1, 1, 1], 720720, 240, 232),
   ([3, 3, 1, 1, 1, 1], 1081080, 256, 248),
   ([5, 2, 1, 1, 1, 1], 1441440, 288, 280),
   ([4, 3, 1, 1, 1, 1], 2162160, 320, 312),
   ([6, 2, 1, 1, 1, 1], 2882880, 336, 328),
   ([4, 2, 2, 1, 1, 1], 3603600, 360, 351),
   ([5, 3, 1, 1, 1, 1], 4324320, 384, 376),
   ([4, 4, 1, 1, 1, 1], 6486480, 400, 392),
   ([5, 2, 2, 1, 1, 1], 7207200, 432, 423),
   ([6, 3, 1, 1, 1, 1], 8648640, 448, 440),
   ([4, 3, 2, 1, 1, 1], 10810800, 480, 471),
   ([6, 2, 2, 1, 1, 1], 14414400, 504, 495),
   ([7, 3, 1, 1, 1, 1], 17297280, 512, 504),
   ([5, 3, 2, 1, 1, 1], 21621600, 576, 567),
   ([4, 4, 2, 1, 1, 1], 32432400, 600, 591),
   ([4, 3, 1, 1, 1, 1, 1], 36756720, 640, 631),
   ([6, 3, 2, 1, 1, 1], 43243200, 672, 663),
   ([4, 2, 2, 1, 1, 1, 1], 61261200, 720, 710),
   ([5, 3, 1, 1, 1, 1, 1], 73513440, 768, 759),
   ([4, 4, 1, 1, 1, 1, 1], 110270160, 800, 791),
   ([5, 2, 2, 1, 1, 1, 1], 122522400, 864, 854),
   ([6, 3, 1, 1, 1, 1, 1], 147026880, 896, 887),
   ([4, 3, 2, 1, 1, 1, 1], 183783600, 960, 950),
   ([6, 2, 2, 1, 1, 1, 1], 245044800, 1008, 998),
   ([7, 3, 1, 1, 1, 1, 1], 294053760, 1024, 1015),
   ([5, 3, 2, 1, 1, 1, 1], 367567200, 1152, 1142),
   ([4, 4, 2, 1, 1, 1, 1], 551350800, 1200, 1190),
   ([4, 3, 1, 1, 1, 1, 1, 1], 698377680, 1280, 1270),
   ([6, 3, 2, 1, 1, 1, 1], 735134400, 1344, 1334),
   ([5, 4, 2, 1, 1, 1, 1], 1102701600, 1440, 1430),
   ([5, 3, 1, 1, 1, 1, 1, 1], 1396755360, 1536, 1526),
   ([4, 4, 1, 1, 1, 1, 1, 1], 2095133040, 1600, 1590)]

def HlOK : Bool := Hl.all fun x => decide (x.1.length ≤ 9) && decide (val x.1 = x.2.1) &&
  decide (tf x.1 = x.2.2.1) && decide (x.2.2.2 + cntE x.2.1 ≤ x.2.2.1) &&
  !decide (23 ∣ x.2.1) && !decide (49 ∣ x.2.1) && !decide (121 ∣ x.2.1) &&
  !decide (169 ∣ x.2.1) && !decide (289 ∣ x.2.1) && !decide (361 ∣ x.2.1) && decide (x.2.1 ≤ NN)

def Qb (es : List ℕ) : Bool :=
  Hl.all (fun x => !decide (val es < x.2.1) || (decide (tf es < x.2.2.1) &&
    (!decide (50400 ≤ x.2.1) || decide (tf es ≤ x.2.2.2)))) &&
  Hl.any (fun x => decide (x.2.1 = val es) || (decide (x.2.1 < val es) && decide (tf es ≤ x.2.2.1)))

def chkB : Bool :=
  (List.range 31).all fun a =>
  (List.range (a+1)).all fun b => if 2^a * 3^b ≤ NN then
  (List.range (b+1)).all fun c => if 2^a * 3^b * 5^c ≤ NN then
  (List.range (c+1)).all fun d => if 2^a * 3^b * 5^c * 7^d ≤ NN then
  (List.range (d+1)).all fun e => if 2^a * 3^b * 5^c * 7^d * 11^e ≤ NN then
  (List.range (e+1)).all fun f => if 2^a * 3^b * 5^c * 7^d * 11^e * 13^f ≤ NN then
  (List.range (f+1)).all fun g => if 2^a * 3^b * 5^c * 7^d * 11^e * 13^f * 17^g ≤ NN then
  (List.range (g+1)).all fun h => if 2^a * 3^b * 5^c * 7^d * 11^e * 13^f * 17^g * 19^h ≤ NN then
  (List.range (h+1)).all fun i =>
    if 2^a * 3^b * 5^c * 7^d * 11^e * 13^f * 17^g * 19^h * 23^i ≤ NN then
  Qb [a, b, c, d, e, f, g, h, i] else true else true else true else true else true else true
    else true else true

def Hs : List (ℕ × ℕ) := (Hl.filter (fun x => decide (240 ≤ x.2.1) && decide (x.2.1 < 50400))).map
  (fun x => (x.2.1, x.2.2.2))

def Qs (es : List ℕ) : Bool :=
  Hs.all fun x => !decide (val es < x.1) || decide (tf es < x.2 + cntU (val es))

def chkS : Bool :=
  (List.range 16).all fun a => (List.range 10).all fun b => if 2^a * 3^b < 50400 then
  (List.range 7).all fun c => if 2^a * 3^b * 5^c < 50400 then
  (List.range (c+1)).all fun d => if 2^a * 3^b * 5^c * 7^d < 50400 then
  (List.range (d+1)).all fun e => if 2^a * 3^b * 5^c * 7^d * 11^e < 50400 then
  (List.range (e+1)).all fun f => if 2^a * 3^b * 5^c * 7^d * 11^e * 13^f < 50400 then
  Qs [a, b, c, d, e, f] else true else true else true else true else true


theorem hlok : HlOK = true := by decide +kernel
theorem chkS_ok : chkS = true := by decide +kernel
theorem chkB_ok : chkB = true := by decide +kernel
theorem hlpos : (Hl.all fun x => decide (0 < x.2.1)) = true := by decide +kernel

lemma all_range {n : ℕ} {p : ℕ → Bool} (h : (List.range n).all p = true) {x : ℕ} (hx : x < n) :
    p x = true :=
  List.all_eq_true.1 h x (List.mem_range.2 hx)

lemma ite_tt {P : Prop} [Decidable P] {X : Bool} (h : (if P then X else true) = true) (hp : P) :
    X = true := by
  rw [if_pos hp] at h; exact h

lemma pre {x y N : ℕ} (hy : 0 < y) (h : x * y ≤ N) : x ≤ N :=
  le_trans (Nat.le_mul_of_pos_right x hy) h

lemma chkB_sound (a b c d e f g h i : ℕ) (ha : a < 31) (hb : b ≤ a) (hc : c ≤ b) (hd : d ≤ c)
    (he : e ≤ d) (hf : f ≤ e) (hg : g ≤ f) (hh : h ≤ g) (hi : i ≤ h)
    (hv : 2^a * 3^b * 5^c * 7^d * 11^e * 13^f * 17^g * 19^h * 23^i ≤ NN) :
    Qb [a, b, c, d, e, f, g, h, i] = true := by
  have p8 := pre (by positivity) hv
  have p7 := pre (by positivity) p8
  have p6 := pre (by positivity) p7
  have p5 := pre (by positivity) p6
  have p4 := pre (by positivity) p5
  have p3 := pre (by positivity) p4
  have p2 := pre (by positivity) p3
  have h1 := all_range chkB_ok ha
  have h2 := ite_tt (all_range h1 (show b < a + 1 by omega)) p2
  have h3 := ite_tt (all_range h2 (show c < b + 1 by omega)) p3
  have h4 := ite_tt (all_range h3 (show d < c + 1 by omega)) p4
  have h5 := ite_tt (all_range h4 (show e < d + 1 by omega)) p5
  have h6 := ite_tt (all_range h5 (show f < e + 1 by omega)) p6
  have h7 := ite_tt (all_range h6 (show g < f + 1 by omega)) p7
  have h8 := ite_tt (all_range h7 (show h < g + 1 by omega)) p8
  exact ite_tt (all_range h8 (show i < h + 1 by omega)) hv

lemma chkS_sound (a b c d e f : ℕ) (ha : a < 16) (hb : b < 10) (hc : c < 7) (hd : d ≤ c)
    (he : e ≤ d) (hf : f ≤ e)
    (hv : 2^a * 3^b * 5^c * 7^d * 11^e * 13^f < 50400) :
    Qs [a, b, c, d, e, f] = true := by
  have p5 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hv
  have p4 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) p5
  have p3 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) p4
  have p2 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) p3
  have h1 := all_range chkS_ok ha
  have h2 := ite_tt (all_range h1 hb) p2
  have h3 := ite_tt (all_range h2 hc) p3
  have h4 := ite_tt (all_range h3 (show d < c + 1 by omega)) p4
  have h5 := ite_tt (all_range h4 (show e < d + 1 by omega)) p5
  exact ite_tt (all_range h5 (show f < e + 1 by omega)) hv

lemma fact_le (L m p q : ℕ) (hm : 0 < m) (hs : SortedFrom L m) (hp : p.Prime) (hq : q.Prime)
    (hLp : L ≤ p) (hpq : p < q) : m.factorization q ≤ m.factorization p :=
  (hp.pow_dvd_iff_le_factorization hm.ne').1 (hs p q _ hp hq hLp hpq (Nat.ordProj_dvd m q))

lemma prod_eq (m : ℕ) (hm : 0 < m) (T : List ℕ) (hT : T.Nodup)
    (hpf : ∀ q, q.Prime → q ∣ m → q ∈ T) :
    m = (T.map (fun p => p ^ m.factorization p)).prod := by
  classical
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
  rw [Finsupp.prod_of_support_subset _ (s := T.toFinset) _ _ (fun _ _ => pow_zero _)]
  · exact List.prod_toFinset _ hT
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact List.mem_toFinset.2 (hpf p hp.1 hp.2.1)

lemma exp_lt (m p k : ℕ) (hm : 0 < m) (hp : 1 < p) (hk : m < p ^ k) : m.factorization p < k := by
  have h1 : p ^ m.factorization p ≤ m := Nat.le_of_dvd hm (Nat.ordProj_dvd m p)
  by_contra hc
  push Not at hc
  have := Nat.pow_le_pow_right (by omega : 0 < p) hc
  omega

lemma copr {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (h : q ≠ p) : Nat.Coprime q p :=
  (Nat.coprime_primes hq hp).2 h

lemma ne_of_le_lt {q p B : ℕ} (h : B ≤ q) (hp : p < B) : q ≠ p := by omega

lemma lt_of_le_lt {q p B : ℕ} (h : B ≤ q) (hp : p < B) : p < q := by omega

lemma excl5 (m q : ℕ) (hm : 0 < m) (hmN : m < 50400) (hq : q.Prime) (hq17 : 17 ≤ q)
    (hqm : q ∣ m) (d5 : 5 ∣ m) (d7 : 7 ∣ m) (d11 : 11 ∣ m) (d13 : 13 ∣ m) : False := by
  have e1 : 5 * 7 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d5 d7
  have e2 : 5 * 7 * 11 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) e1 d11
  have e3 : 5 * 7 * 11 * 13 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) e2 d13
  have cq : Nat.Coprime q (5 * 7 * 11 * 13) :=
    (((copr hq (by norm_num) (ne_of_le_lt hq17 (by norm_num))).mul_right
      (copr hq (by norm_num) (ne_of_le_lt hq17 (by norm_num)))).mul_right
      (copr hq (by norm_num) (ne_of_le_lt hq17 (by norm_num)))).mul_right
      (copr hq (by norm_num) (ne_of_le_lt hq17 (by norm_num)))
  have e4 : 5 * 7 * 11 * 13 * q ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd cq.symm e3 hqm
  have h1 := Nat.le_of_dvd hm e4
  have h2 := Nat.mul_le_mul_left (5 * 7 * 11 * 13) hq17
  linarith

lemma excl2 (m q : ℕ) (hm : 0 < m) (hmN : m ≤ NN) (hq : q.Prime) (hq24 : 24 ≤ q)
    (hqm : q ∣ m) (d2 : 2 ∣ m) (d3 : 3 ∣ m) (d5 : 5 ∣ m) (d7 : 7 ∣ m) (d11 : 11 ∣ m)
    (d13 : 13 ∣ m) (d17 : 17 ∣ m) (d19 : 19 ∣ m) (d23 : 23 ∣ m) : False := by
  have e1 : 2 * 3 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2 d3
  have e2 : 2 * 3 * 5 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) e1 d5
  have e3 : 2 * 3 * 5 * 7 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) e2 d7
  have e4 : 2 * 3 * 5 * 7 * 11 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) e3 d11
  have e5 : 2 * 3 * 5 * 7 * 11 * 13 ∣ m :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) e4 d13
  have e6 : 2 * 3 * 5 * 7 * 11 * 13 * 17 ∣ m :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) e5 d17
  have e7 : 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 ∣ m :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) e6 d19
  have e8 : 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 ∣ m :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) e7 d23
  have c : ∀ p, p.Prime → p < 24 → Nat.Coprime q p := fun p hp hp24 =>
    copr hq hp (ne_of_le_lt hq24 hp24)
  have cq : Nat.Coprime q (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23) :=
    ((((((((c 2 (by norm_num) (by norm_num)).mul_right (c 3 (by norm_num) (by norm_num))).mul_right
      (c 5 (by norm_num) (by norm_num))).mul_right (c 7 (by norm_num) (by norm_num))).mul_right
      (c 11 (by norm_num) (by norm_num))).mul_right (c 13 (by norm_num) (by norm_num))).mul_right
      (c 17 (by norm_num) (by norm_num))).mul_right (c 19 (by norm_num) (by norm_num))).mul_right
      (c 23 (by norm_num) (by norm_num))
  have e9 : 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * q ∣ m :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd cq.symm e8 hqm
  have h1 := Nat.le_of_dvd hm e9
  have h2 := Nat.mul_le_mul_left (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23) hq24
  unfold NN at hmN
  linarith

lemma decompS (m : ℕ) (hm : 0 < m) (hmN : m < 50400) (hs : SortedFrom 5 m) :
    ∃ a b c d e f : ℕ, m = val [a, b, c, d, e, f] ∧ a < 16 ∧ b < 10 ∧ c < 7 ∧ d ≤ c ∧ e ≤ d ∧
      f ≤ e := by
  have hpf : ∀ q, q.Prime → q ∣ m → q ∈ [2, 3, 5, 7, 11, 13] := by
    intro q hq hqm
    by_contra hq'
    have hq17 : 17 ≤ q := by
      by_contra hlt
      push Not at hlt
      interval_cases q <;> first | (simp at hq'; done) | (norm_num at hq; done)
    have hd : ∀ p, p.Prime → 5 ≤ p → p < 17 → p ∣ m := by
      intro p hp h5 hpq
      have := hs p q 1 hp hq h5 (lt_of_le_lt hq17 hpq) (by simpa using hqm)
      simpa using this
    exact excl5 m q hm hmN hq hq17 hqm (hd 5 (by norm_num) le_rfl (by norm_num))
      (hd 7 (by norm_num) (by norm_num) (by norm_num)) (hd 11 (by norm_num) (by norm_num) (by norm_num))
      (hd 13 (by norm_num) (by norm_num) (by norm_num))
  have hm' := prod_eq m hm _ (by decide) hpf
  refine ⟨m.factorization 2, m.factorization 3, m.factorization 5, m.factorization 7,
    m.factorization 11, m.factorization 13, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [hm']
    simp only [val, PR, List.zipWith_cons_cons, List.zipWith_nil_right, List.prod_cons,
      List.prod_nil, List.map_cons, List.map_nil]
  · exact exp_lt m 2 16 hm (by norm_num) (by norm_num; omega)
  · exact exp_lt m 3 10 hm (by norm_num) (by norm_num; omega)
  · exact exp_lt m 5 7 hm (by norm_num) (by norm_num; omega)
  · exact fact_le 5 m 5 7 hm hs (by norm_num) (by norm_num) le_rfl (by norm_num)
  · exact fact_le 5 m 7 11 hm hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact fact_le 5 m 11 13 hm hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma decompB (m : ℕ) (hm : 0 < m) (hmN : m ≤ NN) (hs : SortedFrom 2 m) :
    ∃ a b c d e f g h i : ℕ, m = val [a, b, c, d, e, f, g, h, i] ∧ a < 31 ∧ b ≤ a ∧ c ≤ b ∧
      d ≤ c ∧ e ≤ d ∧ f ≤ e ∧ g ≤ f ∧ h ≤ g ∧ i ≤ h := by
  have hpf : ∀ q, q.Prime → q ∣ m → q ∈ PR := by
    intro q hq hqm
    by_contra hq'
    have hq24 : 24 ≤ q := by
      by_contra hlt
      push Not at hlt
      interval_cases q <;> first | (simp [PR] at hq'; done) | (norm_num at hq; done)
    have hd : ∀ p, p.Prime → 2 ≤ p → p < 24 → p ∣ m := by
      intro p hp h5 hpq
      have := hs p q 1 hp hq h5 (lt_of_le_lt hq24 hpq) (by simpa using hqm)
      simpa using this
    exact excl2 m q hm hmN hq hq24 hqm (hd 2 (by norm_num) le_rfl (by norm_num))
      (hd 3 (by norm_num) (by norm_num) (by norm_num)) (hd 5 (by norm_num) (by norm_num) (by norm_num))
      (hd 7 (by norm_num) (by norm_num) (by norm_num)) (hd 11 (by norm_num) (by norm_num) (by norm_num))
      (hd 13 (by norm_num) (by norm_num) (by norm_num)) (hd 17 (by norm_num) (by norm_num) (by norm_num))
      (hd 19 (by norm_num) (by norm_num) (by norm_num)) (hd 23 (by norm_num) (by norm_num) (by norm_num))
  have hm' := prod_eq m hm PR (by decide) hpf
  refine ⟨m.factorization 2, m.factorization 3, m.factorization 5, m.factorization 7,
    m.factorization 11, m.factorization 13, m.factorization 17, m.factorization 19,
    m.factorization 23, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [hm']
    simp only [val, PR, List.zipWith_cons_cons, List.zipWith_nil_right, List.prod_cons,
      List.prod_nil, List.map_cons, List.map_nil]
  · exact exp_lt m 2 31 hm (by norm_num) (by unfold NN at hmN; norm_num; omega)
  · exact fact_le 2 m 2 3 hm hs (by norm_num) (by norm_num) le_rfl (by norm_num)
  · exact fact_le 2 m 3 5 hm hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact fact_le 2 m 5 7 hm hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact fact_le 2 m 7 11 hm hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact fact_le 2 m 11 13 hm hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact fact_le 2 m 13 17 hm hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact fact_le 2 m 17 19 hm hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact fact_le 2 m 19 23 hm hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma val9 (a b c d e f g h i : ℕ) : val [a, b, c, d, e, f, g, h, i] =
    2^a * 3^b * 5^c * 7^d * 11^e * 13^f * 17^g * 19^h * 23^i := by
  simp only [val, PR, List.zipWith_cons_cons, List.zipWith_nil_right, List.prod_cons,
    List.prod_nil]
  ring

lemma val6 (a b c d e f : ℕ) : val [a, b, c, d, e, f] =
    2^a * 3^b * 5^c * 7^d * 11^e * 13^f := by
  simp only [val, PR, List.zipWith_cons_cons, List.zipWith_nil_right, List.prod_cons,
    List.prod_nil]
  ring

/-- Every positive `m ≤ NN` has a sorted representative with the same number of divisors. -/
lemma big_rep (m : ℕ) (hm : 0 < m) (hmN : m ≤ NN) :
    ∃ es : List ℕ, val es ≤ m ∧ tau m = tf es ∧ Qb es = true := by
  obtain ⟨m', h0, hle, hs, ht, -⟩ := reduce 2 m hm
  obtain ⟨a, b, c, d, e, f, g, h, i, hv, ha, hb, hc, hd, he, hf, hg, hh, hi⟩ :=
    decompB m' h0 (hle.trans hmN) hs
  refine ⟨[a, b, c, d, e, f, g, h, i], hv ▸ hle, ?_, ?_⟩
  · rw [← ht, hv, tau_val _ (by simp)]
  · apply chkB_sound a b c d e f g h i ha hb hc hd he hf hg hh hi
    rw [← val9, ← hv]
    exact hle.trans hmN

lemma Qb_spec (es : List ℕ) (h : Qb es = true) :
    (∀ x ∈ Hl, val es < x.2.1 → tf es < x.2.2.1 ∧ (50400 ≤ x.2.1 → tf es ≤ x.2.2.2)) ∧
    (∃ x ∈ Hl, x.2.1 = val es ∨ (x.2.1 < val es ∧ tf es ≤ x.2.2.1)) := by
  unfold Qb at h
  rw [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  refine ⟨fun x hx hlt => ?_, ?_⟩
  · have := h.1 x hx
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
      decide_eq_true_eq] at this
    rcases this with h1 | h1
    · exact absurd hlt h1
    · exact ⟨h1.1, fun h2 => by
        rcases h1.2 with h3 | h3
        · exact absurd h2 h3
        · exact h3⟩
  · obtain ⟨x, hx, h1⟩ := h.2
    refine ⟨x, hx, ?_⟩
    simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h1

lemma Hl_spec (x : List ℕ × ℕ × ℕ × ℕ) (hx : x ∈ Hl) :
    x.1.length ≤ 9 ∧ val x.1 = x.2.1 ∧ tf x.1 = x.2.2.1 ∧ x.2.2.2 + cntE x.2.1 ≤ x.2.2.1 ∧
    ¬ 23 ∣ x.2.1 ∧ ¬ 49 ∣ x.2.1 ∧ ¬ 121 ∣ x.2.1 ∧ ¬ 169 ∣ x.2.1 ∧ ¬ 289 ∣ x.2.1 ∧
    ¬ 361 ∣ x.2.1 ∧ x.2.1 ≤ NN := by
  have := List.all_eq_true.1 hlok x hx
  simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    and_assoc] using this

lemma Hl_pos (x : List ℕ × ℕ × ℕ × ℕ) (hx : x ∈ Hl) : 0 < x.2.1 := by
  have := List.all_eq_true.1 hlpos x hx
  simpa using this


lemma tau_H (x : List ℕ × ℕ × ℕ × ℕ) (hx : x ∈ Hl) : tau x.2.1 = x.2.2.1 := by
  obtain ⟨hl, hv, ht, -⟩ := Hl_spec x hx
  rw [← hv, tau_val _ hl, ht]

lemma lb_H (x : List ℕ × ℕ × ℕ × ℕ) (hx : x ∈ Hl) : x.2.2.2 ≤ brazilCount x.2.1 := by
  obtain ⟨-, hv, -, hlb, h23, h49, h121, h169, h289, h361, -⟩ := Hl_spec x hx
  have hpf : ∀ p, p.Prime → p ∣ x.2.1 → p ∈ PR := fun p hp hd => val_pf x.1 p hp (hv ▸ hd)
  have := braz_lower x.2.1 (Hl_pos x hx) hpf h23 h49 h121 h169 h289 h361
  rw [tau_H x hx] at this
  omega

lemma record_H (x : List ℕ × ℕ × ℕ × ℕ) (hx : x ∈ Hl) : Record tau x.2.1 := by
  refine ⟨Hl_pos x hx, fun m hm hmh => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hN⟩ := Hl_spec x hx
  obtain ⟨es, hle, ht, hq⟩ := big_rep m hm (by omega)
  rw [ht, tau_H x hx]
  exact ((Qb_spec es hq).1 x hx (by omega)).1

lemma mem_H (n : ℕ) (hn : 0 < n) (hnN : n ≤ NN) (hr : Record tau n) :
    ∃ x ∈ Hl, x.2.1 = n := by
  by_cases hs : SortedFrom 2 n
  · obtain ⟨a, b, c, d, e, f, g, h, i, hv, ha, hb, hc, hd, he, hf, hg, hh, hi⟩ :=
      decompB n hn hnN hs
    have hq := chkB_sound a b c d e f g h i ha hb hc hd he hf hg hh hi
      (by rw [← val9, ← hv]; exact hnN)
    obtain ⟨x, hx, h1⟩ := (Qb_spec _ hq).2
    rcases h1 with h1 | ⟨h1, h2⟩
    · exact ⟨x, hx, h1.trans hv.symm⟩
    · exfalso
      have := hr.2 x.2.1 (Hl_pos x hx) (by rw [hv]; exact h1)
      rw [tau_H x hx, hv, tau_val _ (by simp)] at this
      omega
  · obtain ⟨m, hm, hmn, ht⟩ := reduce_strict 2 n hn hs
    have := hr.2 m hm hmn
    rw [ht] at this
    exact absurd this (lt_irrefl _)

lemma braz_big (x : List ℕ × ℕ × ℕ × ℕ) (hx : x ∈ Hl) (hbig : 50400 ≤ x.2.1) (m : ℕ)
    (hm : 0 < m) (hmh : m < x.2.1) : brazilCount m < x.2.2.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hN⟩ := Hl_spec x hx
  obtain ⟨es, hle, ht, hq⟩ := big_rep m hm (by omega)
  have h1 := ((Qb_spec es hq).1 x hx (by omega)).2 hbig
  have h2 := braz_upper m hm
  have h3 := cntU_pos m
  omega

lemma cntU_eq (m m' : ℕ) (hd : ∀ d, (∀ r, r.Prime → r ∣ d → r < 5) → (d ∣ m' ↔ d ∣ m)) :
    cntU m' = cntU m := by
  unfold cntU
  congr 1
  apply List.filter_congr
  intro e he
  have hsm : ∀ r, r.Prime → r ∣ e → r < 5 := by
    intro r hr hre
    simp only [EU, List.mem_cons, List.not_mem_nil, or_false] at he
    have hr' : r ≤ e :=
      Nat.le_of_dvd (by rcases he with rfl | rfl | rfl | rfl | rfl <;> norm_num) hre
    rcases he with rfl | rfl | rfl | rfl | rfl <;> interval_cases r <;>
      first | omega | (norm_num at hre; done) | (norm_num at hr; done)
  rw [decide_eq_decide]
  exact hd e hsm

lemma braz_small (x : List ℕ × ℕ × ℕ × ℕ) (hx : x ∈ Hl) (h240 : 240 ≤ x.2.1)
    (hsmall : x.2.1 < 50400) (m : ℕ) (hm : 0 < m) (hmh : m < x.2.1) :
    brazilCount m < x.2.2.2 := by
  obtain ⟨m', h0, hle, hs, ht, hd⟩ := reduce 5 m hm
  obtain ⟨a, b, c, d, e, f, hv, ha, hb, hc, hd', he, hf⟩ := decompS m' h0 (by omega) hs
  have hq := chkS_sound a b c d e f ha hb hc hd' he hf (by rw [← val6, ← hv]; omega)
  unfold Qs at hq
  have hmem : (x.2.1, x.2.2.2) ∈ Hs := by
    unfold Hs
    exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [h240, hsmall]⟩, rfl⟩
  have h1 := List.all_eq_true.1 hq _ hmem
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h1
  rw [← hv] at h1
  have h2 : tf [a, b, c, d, e, f] = tau m := by rw [← ht, hv, tau_val _ (by simp)]
  have h3 := braz_upper m hm
  have h4 := cntU_eq m m' hd
  rcases h1 with h1 | h1
  · exact absurd (by omega) h1
  · omega

lemma rank_eq (n0 : ℕ) (hn0 : n0 ≤ NN) :
    rank tau n0 = ((Hl.map (fun x => x.2.1)).filter (fun n => decide (n ≤ n0))).length := by
  classical
  have hnd : (Hl.map (fun x => x.2.1)).Nodup := by decide +kernel
  unfold rank
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, List.mem_filter, List.mem_map,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, hr⟩
    obtain ⟨x, hx, rfl⟩ := mem_H n (by omega) (by omega) hr
    exact ⟨⟨x, hx, rfl⟩, h2⟩
  · rintro ⟨⟨x, hx, rfl⟩, h2⟩
    exact ⟨⟨Hl_pos x hx, h2⟩, record_H x hx⟩

theorem main_proof : Record tau 240 ∧ rank tau 240 = 12 ∧
    Record tau 2095133040 ∧ rank tau 2095133040 = 69 ∧
    ∀ n, 240 ≤ n → n ≤ 2095133040 → Record tau n → Record brazilCount n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact record_H ([4, 1, 1], 240, 20, 14) (by decide +kernel)
  · rw [rank_eq 240 (by unfold NN; norm_num)]
    decide +kernel
  · exact record_H ([4, 4, 1, 1, 1, 1, 1, 1], 2095133040, 1600, 1590) (by decide +kernel)
  · rw [rank_eq 2095133040 (by unfold NN; norm_num)]
    decide +kernel
  · intro n h1 h2 hr
    obtain ⟨x, hx, rfl⟩ := mem_H n (by omega) (by unfold NN; omega) hr
    refine ⟨Hl_pos x hx, fun m hm hmn => ?_⟩
    have hlb := lb_H x hx
    rcases Nat.lt_or_ge x.2.1 50400 with hs | hb
    · exact lt_of_lt_of_le (braz_small x hx h1 hs m hm hmn) hlb
    · exact lt_of_lt_of_le (braz_big x hx hb m hm hmn) hlb

end OMA.A340797P

theorem OMA.solution : type_of% @OMA.S_oeis_a340797.main := by
  exact OMA.A340797P.main_proof
