import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H1_R41

/-! A unitary perfect number prime to 3 has even 2-adic exponent at least 50.

Each exact prime power and its successor divide `2n`, so no exact prime power is
`0` or `-1` modulo `3`; hence all are `1` modulo `3` and the exponent of `2` is even.
The odd exact prime powers are distinct numbers `1` modulo `6`, each contributing a
factor `2` to the product formula, so there are at most `a + 1` of them.  Bounding the
product of `1 + 1/q` by the smallest such values and checking two rational bounds
rules out every even `a` below `50`. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace OMA1052H1

def prodA : ℕ → ℕ
  | 0 => 1
  | (k + 1) => prodA k * (6 * k + 8)

def prodB : ℕ → ℕ
  | 0 => 1
  | (k + 1) => prodB k * (6 * k + 7)

lemma prodA_succ (k : ℕ) : prodA (k + 1) = prodA k * (6 * k + 8) := rfl

lemma prodB_succ (k : ℕ) : prodB (k + 1) = prodB k * (6 * k + 7) := rfl

lemma prodB_pos : ∀ k : ℕ, 0 < prodB k
  | 0 => by norm_num [prodB]
  | (k + 1) => by
      rw [prodB_succ]
      exact Nat.mul_pos (prodB_pos k) (by omega)

lemma num11 : 5 * prodA 11 < 8 * prodB 11 := by decide +kernel

lemma num49 : 1025 * prodA 49 < 2048 * prodB 49 := by decide +kernel

lemma anti_term {x y : ℕ} (hxy : x ≤ y) :
    1 + 1 / ((6 * y + 1 : ℕ) : ℚ) ≤ 1 + 1 / ((6 * x + 1 : ℕ) : ℚ) := by
  have hpos : (0 : ℚ) < ((6 * x + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 6 * x + 1)
  have hle : ((6 * x + 1 : ℕ) : ℚ) ≤ ((6 * y + 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 6 * x + 1 ≤ 6 * y + 1)
  have h := one_div_le_one_div_of_le hpos hle
  linarith

lemma prod_le_range (W : Finset ℕ) (hW : ∀ t ∈ W, 1 ≤ t) :
    ∏ t ∈ W, (1 + 1 / ((6 * t + 1 : ℕ) : ℚ)) ≤
      ∏ j ∈ Finset.range W.card, (1 + 1 / ((6 * (j + 1) + 1 : ℕ) : ℚ)) := by
  set e := W.orderEmbOfFin rfl with he
  have he_mem : ∀ i : Fin W.card, e i ∈ W := fun i => Finset.orderEmbOfFin_mem W rfl i
  have hmap : Finset.univ.map e.toEmbedding = W := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx
      exact he_mem i
    · simp
  have hprod : ∏ t ∈ W, (1 + 1 / ((6 * t + 1 : ℕ) : ℚ)) =
      ∏ i : Fin W.card, (1 + 1 / ((6 * e i + 1 : ℕ) : ℚ)) := by
    have h := congrArg (fun S : Finset ℕ => ∏ t ∈ S, (1 + 1 / ((6 * t + 1 : ℕ) : ℚ))) hmap
    rw [Finset.prod_map] at h
    exact h.symm
  have hlb_aux : ∀ m : ℕ, ∀ i : Fin W.card, (i : ℕ) = m → m + 1 ≤ e i := by
    intro m
    induction m with
    | zero =>
        intro i _
        exact hW _ (he_mem i)
    | succ m ih =>
        intro i hi
        have hm : m < W.card := by
          have hlt := i.isLt
          omega
        set j : Fin W.card := ⟨m, hm⟩ with hj
        have hji : j < i := by
          rw [Fin.lt_def]
          simp [hj, hi]
        have hlt : e j < e i := e.lt_iff_lt.mpr hji
        have hle := ih j rfl
        omega
  have hlb : ∀ i : Fin W.card, (i : ℕ) + 1 ≤ e i := fun i => hlb_aux (i : ℕ) i rfl
  calc ∏ t ∈ W, (1 + 1 / ((6 * t + 1 : ℕ) : ℚ))
      = ∏ i : Fin W.card, (1 + 1 / ((6 * e i + 1 : ℕ) : ℚ)) := hprod
    _ ≤ ∏ i : Fin W.card, (1 + 1 / ((6 * ((i : ℕ) + 1) + 1 : ℕ) : ℚ)) := by
        apply Finset.prod_le_prod
        · intro i _
          have hpos : (0 : ℚ) < ((6 * e i + 1 : ℕ) : ℚ) := by
            exact_mod_cast (by omega : 0 < 6 * e i + 1)
          positivity
        · intro i _
          exact anti_term (hlb i)
    _ = ∏ j ∈ Finset.range W.card, (1 + 1 / ((6 * (j + 1) + 1 : ℕ) : ℚ)) :=
        Fin.prod_univ_eq_prod_range (fun j => 1 + 1 / ((6 * (j + 1) + 1 : ℕ) : ℚ)) W.card

lemma range_prod_eq (k : ℕ) :
    ∏ j ∈ Finset.range k, (1 + 1 / ((6 * (j + 1) + 1 : ℕ) : ℚ)) =
      (prodA k : ℚ) / (prodB k : ℚ) := by
  induction k with
  | zero => norm_num [prodA, prodB]
  | succ k ih =>
      rw [Finset.prod_range_succ, ih, prodA_succ, prodB_succ]
      have h7 : ((6 * (k + 1) + 1 : ℕ) : ℚ) = 6 * (k : ℚ) + 7 := by push_cast; ring
      have hpos : ((6 * (k + 1) + 1 : ℕ) : ℚ) ≠ 0 := by
        rw [h7]; positivity
      have hterm : 1 + 1 / ((6 * (k + 1) + 1 : ℕ) : ℚ) =
          ((6 * k + 8 : ℕ) : ℚ) / ((6 * k + 7 : ℕ) : ℚ) := by
        have h8 : ((6 * k + 8 : ℕ) : ℚ) = 6 * (k : ℚ) + 8 := by push_cast; ring
        have h7' : ((6 * k + 7 : ℕ) : ℚ) = 6 * (k : ℚ) + 7 := by push_cast; ring
        rw [h7, h8, h7']
        field_simp
        ring
      rw [hterm]
      push_cast
      rw [div_mul_div_comm]

lemma term_ge_one (j : ℕ) : (1 : ℚ) ≤ 1 + 1 / ((6 * (j + 1) + 1 : ℕ) : ℚ) := by
  have hpos : (0 : ℚ) ≤ 1 / ((6 * (j + 1) + 1 : ℕ) : ℚ) := by positivity
  linarith

lemma range_prod_nonneg (k : ℕ) :
    (0 : ℚ) ≤ ∏ j ∈ Finset.range k, (1 + 1 / ((6 * (j + 1) + 1 : ℕ) : ℚ)) :=
  Finset.prod_nonneg fun j _ => by positivity

lemma range_prod_mono {k m : ℕ} (hkm : k ≤ m) :
    ∏ j ∈ Finset.range k, (1 + 1 / ((6 * (j + 1) + 1 : ℕ) : ℚ)) ≤
      ∏ j ∈ Finset.range m, (1 + 1 / ((6 * (j + 1) + 1 : ℕ) : ℚ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
      have hsucc : (∏ j ∈ Finset.range (k + (d + 1)), (1 + 1 / ((6 * (j + 1) + 1 : ℕ) : ℚ))) =
          (∏ j ∈ Finset.range (k + d), (1 + 1 / ((6 * (j + 1) + 1 : ℕ) : ℚ))) *
            (1 + 1 / ((6 * (k + d + 1) + 1 : ℕ) : ℚ)) := by
        have h : k + (d + 1) = (k + d) + 1 := by ring
        rw [h, Finset.prod_range_succ]
      rw [hsucc]
      exact le_trans (ih (by omega)) (le_mul_of_one_le_right (range_prod_nonneg _) (term_ge_one _))

end OMA1052H1

open OMA1052H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H1_R41.H1 := by
  intro n hn h3
  set S := n.primeFactors with hS
  set a := padicValNat 2 n with ha
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfact2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2dvd : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have h2mem : 2 ∈ S := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have ha1 : 1 ≤ a := by
    have h := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp (pow_one 2 ▸ h2dvd)
    omega
  have hprod : ∏ p ∈ S, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hself : ∏ p ∈ S, p ^ n.factorization p = n := prod_primeFactors_pow_self hn0
  have hmod : ∀ p ∈ S, p ^ n.factorization p % 3 = 1 := by
    intro p hp
    have hqdvd : p ^ n.factorization p ∣ n := by
      have hd := Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hp
      rwa [hself] at hd
    have h1dvd : 1 + p ^ n.factorization p ∣ 2 * n := by
      have hd := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
      rwa [hprod] at hd
    have hne0 : p ^ n.factorization p % 3 ≠ 0 := by
      intro h0
      exact h3 ((Nat.dvd_of_mod_eq_zero h0).trans hqdvd)
    have hne2 : p ^ n.factorization p % 3 ≠ 2 := by
      intro h2mod
      have h3d : 3 ∣ 1 + p ^ n.factorization p := by omega
      have h32 := h3d.trans h1dvd
      rcases (Nat.prime_three.dvd_mul.mp h32) with h | h
      · norm_num at h
      · exact h3 h
    have hlt : p ^ n.factorization p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    omega
  have hmod2 : 2 ^ a % 3 = 1 := by
    have h := hmod 2 h2mem
    rwa [hfact2] at h
  have hEven : Even a := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hdvd : 3 ∣ 2 ^ a + 1 := three_dvd_two_pow_add_one (Nat.odd_iff.mp hodd)
    omega
  refine ⟨hEven, ?_, fun p hp _ => hmod p hp⟩
  by_contra hge50
  have hlt50 : a < 50 := by omega
  have ha2 : 2 ≤ a := by
    obtain ⟨r, hr⟩ := hEven
    omega
  set T := S.erase 2 with hT
  have hTS : T ⊆ S := Finset.erase_subset 2 S
  have hfactpos : ∀ p ∈ S, n.factorization p ≠ 0 := by
    intro p hp
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  have hTeven : ∀ p ∈ T, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpS := hTS hp
    have hpp := Nat.prime_of_mem_primeFactors hpS
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    have hev := hodd.add_one
    rwa [add_comm, even_iff_two_dvd] at hev
  have hk_le : T.card ≤ a + 1 := by
    have h1 : 2 ^ T.card ∣ ∏ p ∈ T, (1 + p ^ n.factorization p) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ hTeven
    have h2 : (∏ p ∈ T, (1 + p ^ n.factorization p)) ∣ 2 * n := by
      have hmul := Finset.mul_prod_erase S (fun p => 1 + p ^ n.factorization p) h2mem
      rw [hprod] at hmul
      exact ⟨1 + 2 ^ n.factorization 2, by rw [← hmul]; ring⟩
    have h2k : 2 ^ T.card ∣ 2 * n := h1.trans h2
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by simp [hn0])).mp h2k
    have hfact : (2 * n).factorization 2 = a + 1 := by
      rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply, hfact2,
        Nat.prime_two.factorization, Finsupp.single_eq_same]
      omega
    omega
  have hratio : ∏ p ∈ S, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
    have hterm : ∀ p ∈ S, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
        ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hne : ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast pow_ne_zero _ hpp.ne_zero
      field_simp
      push_cast
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, ← Nat.cast_prod,
      ← Nat.cast_prod, hprod, hself]
    have hne : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    push_cast
    exact mul_div_cancel_right₀ 2 hne
  have hsplit : (1 + 1 / ((2 ^ a : ℕ) : ℚ)) *
      ∏ p ∈ T, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
    have hmul := Finset.mul_prod_erase S
      (fun p => 1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) h2mem
    rw [hratio, hfact2] at hmul
    exact hmul
  have ha48 : a ≤ 48 := by
    obtain ⟨r, hr⟩ := hEven
    omega
  have hq6 : ∀ p ∈ T, p ^ n.factorization p % 6 = 1 ∧ 7 ≤ p ^ n.factorization p := by
    intro p hp
    have hpS := hTS hp
    have hpp := Nat.prime_of_mem_primeFactors hpS
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    have h3m := hmod p hpS
    have h2m : p ^ n.factorization p % 2 = 1 := Nat.odd_iff.mp hodd
    have hp3 : 3 ≤ p := by
      have h := hpp.two_le
      omega
    have hqge : 3 ≤ p ^ n.factorization p :=
      le_trans hp3 (Nat.le_self_pow (hfactpos p hpS) p)
    have h6 : p ^ n.factorization p % 6 = 1 := by omega
    exact ⟨h6, by omega⟩
  set wf : ℕ → ℕ := fun p => (p ^ n.factorization p - 1) / 6 with hwf
  have hwf_eq : ∀ p ∈ T, 6 * wf p + 1 = p ^ n.factorization p := by
    intro p hp
    have h6 := (hq6 p hp).1
    have h7 := (hq6 p hp).2
    show 6 * ((p ^ n.factorization p - 1) / 6) + 1 = p ^ n.factorization p
    omega
  have hwf_inj : ∀ p ∈ T, ∀ r ∈ T, wf p = wf r → p = r := by
    intro p hp r hr he
    have hqeq : p ^ n.factorization p = r ^ n.factorization r := by
      have h1 := hwf_eq p hp
      have h2 := hwf_eq r hr
      omega
    have hpS := hTS hp
    have hrS := hTS hr
    have hpp := Nat.prime_of_mem_primeFactors hpS
    have hpr := Nat.prime_of_mem_primeFactors hrS
    have hdvd : p ∣ r ^ n.factorization r := by
      rw [← hqeq]
      exact dvd_pow_self p (hfactpos p hpS)
    have hdvd2 : p ∣ r := hpp.dvd_of_dvd_pow hdvd
    exact (Nat.prime_dvd_prime_iff_eq hpp hpr).mp hdvd2
  set W := T.image wf with hWdef
  have hWcard : W.card = T.card :=
    Finset.card_image_of_injOn (fun p hp r hr he => hwf_inj p hp r hr he)
  have hoddprod_eq : ∏ p ∈ T, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
      ∏ t ∈ W, (1 + 1 / ((6 * t + 1 : ℕ) : ℚ)) := by
    have h1 : ∏ p ∈ T, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
        ∏ p ∈ T, (1 + 1 / ((6 * wf p + 1 : ℕ) : ℚ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hwf_eq p hp]
    rw [h1]
    exact (Finset.prod_image (g := wf) (f := fun t : ℕ => 1 + 1 / ((6 * t + 1 : ℕ) : ℚ))
      (fun p hp r hr he => hwf_inj p hp r hr he)).symm
  have hW1 : ∀ t ∈ W, 1 ≤ t := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    have h7 := (hq6 p hp).2
    have h1 := hwf_eq p hp
    omega
  have hodd_bound_card : ∏ p ∈ T, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
      ∏ j ∈ Finset.range T.card, (1 + 1 / ((6 * (j + 1) + 1 : ℕ) : ℚ)) := by
    rw [hoddprod_eq, ← hWcard]
    exact prod_le_range W hW1
  have hodd_bound : ∀ m : ℕ, T.card ≤ m →
      ∏ p ∈ T, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
        ∏ j ∈ Finset.range m, (1 + 1 / ((6 * (j + 1) + 1 : ℕ) : ℚ)) :=
    fun m hm => le_trans hodd_bound_card (range_prod_mono hm)
  have hodd_nonneg : (0 : ℚ) ≤
      ∏ p ∈ T, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hfirst_le : ∀ b : ℕ, b ≤ a →
      1 + 1 / ((2 ^ a : ℕ) : ℚ) ≤ 1 + 1 / ((2 ^ b : ℕ) : ℚ) := by
    intro b hb
    have hle : ((2 ^ b : ℕ) : ℚ) ≤ ((2 ^ a : ℕ) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hb
    have hpos : (0 : ℚ) < ((2 ^ b : ℕ) : ℚ) := by
      exact_mod_cast pow_pos (by norm_num : 0 < 2) b
    have h := one_div_le_one_div_of_le hpos hle
    linarith
  have hnum11 : (5 : ℚ) / 4 * ((prodA 11 : ℚ) / (prodB 11 : ℚ)) < 2 := by
    have hB : (0 : ℚ) < (prodB 11 : ℚ) := by exact_mod_cast prodB_pos 11
    have hcast : (5 : ℚ) * (prodA 11 : ℚ) < 8 * (prodB 11 : ℚ) := by
      exact_mod_cast num11
    rw [div_mul_div_comm, div_lt_iff₀ (by positivity : (0 : ℚ) < 4 * (prodB 11 : ℚ))]
    linarith
  have hnum49 : (1025 : ℚ) / 1024 * ((prodA 49 : ℚ) / (prodB 49 : ℚ)) < 2 := by
    have hB : (0 : ℚ) < (prodB 49 : ℚ) := by exact_mod_cast prodB_pos 49
    have hcast : (1025 : ℚ) * (prodA 49 : ℚ) < 2048 * (prodB 49 : ℚ) := by
      exact_mod_cast num49
    rw [div_mul_div_comm, div_lt_iff₀ (by positivity : (0 : ℚ) < 1024 * (prodB 49 : ℚ))]
    linarith
  rcases (by omega : a ≤ 10 ∨ 10 < a) with ha10 | ha10
  · have hf : 1 + 1 / ((2 ^ a : ℕ) : ℚ) ≤ 5 / 4 := by
      have h := hfirst_le 2 ha2
      have h4 : ((2 ^ 2 : ℕ) : ℚ) = 4 := by norm_num
      rw [h4] at h
      linarith
    have ho : ∏ p ∈ T, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
        (prodA 11 : ℚ) / (prodB 11 : ℚ) := by
      have h := hodd_bound 11 (by omega)
      rwa [range_prod_eq] at h
    have hle : (1 + 1 / ((2 ^ a : ℕ) : ℚ)) *
        ∏ p ∈ T, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
        (5 / 4) * ((prodA 11 : ℚ) / (prodB 11 : ℚ)) :=
      mul_le_mul hf ho hodd_nonneg (by norm_num)
    rw [hsplit] at hle
    linarith
  · have hf : 1 + 1 / ((2 ^ a : ℕ) : ℚ) ≤ 1025 / 1024 := by
      have h := hfirst_le 10 (by omega)
      have h1024 : ((2 ^ 10 : ℕ) : ℚ) = 1024 := by norm_num
      rw [h1024] at h
      have heq : (1 : ℚ) + 1 / 1024 = 1025 / 1024 := by norm_num
      linarith
    have ho : ∏ p ∈ T, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
        (prodA 49 : ℚ) / (prodB 49 : ℚ) := by
      have h := hodd_bound 49 (by omega)
      rwa [range_prod_eq] at h
    have hle : (1 + 1 / ((2 ^ a : ℕ) : ℚ)) *
        ∏ p ∈ T, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
        (1025 / 1024) * ((prodA 49 : ℚ) / (prodB 49 : ℚ)) :=
      mul_le_mul hf ho hodd_nonneg (by norm_num)
    rw [hsplit] at hle
    linarith

