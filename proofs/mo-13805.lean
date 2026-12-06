import OMAStatements.S_mo_13805

lemma oma13805_key (m n d e : ℕ) (hd0 : 0 < d) (he0 : 0 < e) (hd : d ∣ m) (hd2 : d ∣ n)
    (he : e ∣ Nat.gcd (m / d) (n / d)) :
    m / d * (n / d) / e ^ 2 = m * n / (d * e) ^ 2 := by
  obtain ⟨a, rfl⟩ := hd
  obtain ⟨b, rfl⟩ := hd2
  rw [Nat.mul_div_cancel_left _ hd0, Nat.mul_div_cancel_left _ hd0] at he ⊢
  obtain ⟨a', rfl⟩ : e ∣ a := he.trans (Nat.gcd_dvd_left _ _)
  obtain ⟨b', rfl⟩ : e ∣ b := he.trans (Nat.gcd_dvd_right _ _)
  have h1 : e * a' * (e * b') = e ^ 2 * (a' * b') := by ring
  have h2 : d * (e * a') * (d * (e * b')) = (d * e) ^ 2 * (a' * b') := by ring
  have hde : 0 < (d * e) ^ 2 := by positivity
  rw [h1, h2, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_div_cancel_left _ hde]

lemma oma13805_swap {R : Type} [CommRing R] (g : ℕ) (f : ℕ → R) :
    ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : R) * ∑ e ∈ (g / d).divisors, f (d * e)
      = ∑ t ∈ g.divisors, (∑ d ∈ t.divisors, (ArithmeticFunction.moebius d : R)) * f t := by
  have h1 : ∀ d ∈ g.divisors, ∑ e ∈ (g / d).divisors, f (d * e)
      = ∑ t ∈ g.divisors.filter (fun t => d ∣ t), f t := by
    intro d hd
    have hd' : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hg : g ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    obtain ⟨c, hc⟩ := hd'
    have hgc : g / d = c := by rw [hc, Nat.mul_div_cancel_left _ hd0]
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
    rw [hgc]
    apply Finset.sum_nbij' (fun e => d * e) (fun t => t / d)
    · intro e he
      simp only [Nat.mem_divisors, Finset.mem_filter] at he ⊢
      refine ⟨⟨?_, hg⟩, Dvd.intro _ rfl⟩
      rw [hc]; exact Nat.mul_dvd_mul_left d he.1
    · intro t ht
      simp only [Nat.mem_divisors, Finset.mem_filter] at ht ⊢
      obtain ⟨⟨h1, _⟩, ⟨k, rfl⟩⟩ := ht
      rw [Nat.mul_div_cancel_left _ hd0]
      refine ⟨?_, hc0⟩
      rw [hc] at h1; exact Nat.dvd_of_mul_dvd_mul_left hd0 h1
    · intro e _; simp [Nat.mul_div_cancel_left _ hd0]
    · intro t ht
      simp only [Finset.mem_filter] at ht
      obtain ⟨_, k, rfl⟩ := ht
      simp [Nat.mul_div_cancel_left _ hd0]
    · intro e _; rfl
  rw [Finset.sum_congr rfl (fun d hd => by rw [h1 d hd])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := g.divisors) (s' := fun t => t.divisors)]
  · simp_rw [Finset.sum_mul]
  · intro d t
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, hg⟩, ⟨ht, _⟩, hdt⟩
      have : t ≠ 0 := fun h => hg (by subst h; exact zero_dvd_iff.mp ht)
      exact ⟨⟨hdt, this⟩, ht, hg⟩
    · rintro ⟨⟨hdt, ht0⟩, ht, hg⟩
      exact ⟨⟨hdt.trans ht, hg⟩, ⟨ht, hg⟩, hdt⟩

lemma oma13805_mu (t : ℕ) :
    ∑ d ∈ t.divisors, ArithmeticFunction.moebius d = if t = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f t) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply] at h
  rw [h]
  simp [ArithmeticFunction.one_apply]

theorem OMA.solution : type_of% @OMA.S_mo_13805.main := by
  intro R _ T h m n hm hn
  have h1 : ∀ d ∈ (Nat.gcd m n).divisors, T (m / d) * T (n / d)
      = ∑ e ∈ ((Nat.gcd m n) / d).divisors, T (m * n / (d * e) ^ 2) := by
    intro d hd
    have hdm : d ∣ m := (Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)).1
    have hdn : d ∣ n := (Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)).2
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [h (m / d) (n / d) (Nat.div_pos (Nat.le_of_dvd hm hdm) hd0)
      (Nat.div_pos (Nat.le_of_dvd hn hdn) hd0), Nat.gcd_div hdm hdn]
    apply Finset.sum_congr rfl
    intro e he
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    have he' : e ∣ Nat.gcd (m / d) (n / d) := by
      rw [Nat.gcd_div hdm hdn]; exact Nat.dvd_of_mem_divisors he
    rw [oma13805_key m n d e hd0 he0 hdm hdn he']
  rw [Finset.sum_congr rfl (fun d hd => by rw [h1 d hd]),
    oma13805_swap (Nat.gcd m n) (fun t => T (m * n / t ^ 2))]
  have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm
  have h2 : ∀ t ∈ (Nat.gcd m n).divisors,
      (∑ d ∈ t.divisors, (ArithmeticFunction.moebius d : R)) * T (m * n / t ^ 2)
        = if t = 1 then T (m * n) else 0 := by
    intro t _
    have := oma13805_mu t
    have h3 : (∑ d ∈ t.divisors, (ArithmeticFunction.moebius d : R))
        = if t = 1 then 1 else 0 := by
      have := congrArg (fun z : ℤ => (z : R)) this
      simpa [Int.cast_sum, apply_ite] using this
    rw [h3]
    split_ifs with ht
    · subst ht; simp
    · simp
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
  simp [hg.ne']
