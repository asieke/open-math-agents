import OMAStatements.S_oeis_a172120

namespace OMA.S_oeis_a172120

lemma adm_iff (k a : ℕ) : Admissible k a ↔
    a ∈ (Finset.Icc 1 ((k - 1) / 2)).filter (fun a => Nat.gcd (Nat.gcd a (k - a)) k = 1) := by
  unfold Admissible
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_, h3⟩
    omega

lemma kernel_ge (k a : ℕ) (h : Admissible k a) : 2 ≤ kernel k a ∧ 3 ≤ k := by
  obtain ⟨h1, h2, h3⟩ := h
  have hk : 3 ≤ k := by omega
  have hne : a * (k - a) * k ≠ 0 := by
    apply Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
  have hgt : 1 < a * (k - a) * k := by
    have : 1 ≤ a * (k - a) := Nat.mul_pos h1 (by omega)
    nlinarith
  obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd (show a * (k - a) * k ≠ 1 by omega)
  refine ⟨?_, hk⟩
  unfold kernel
  have hpm : p ∈ (a * (k - a) * k).primeFactors := Nat.mem_primeFactors.2 ⟨hp.1, hp.2, hne⟩
  calc 2 ≤ p := hp.1.two_le
    _ ≤ _ := Nat.le_of_dvd (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
        (Finset.dvd_prod_of_mem _ hpm)

lemma quality_le_iff (k a x : ℕ) (ha : Admissible k a) (hx : Admissible k x) :
    quality k x ≤ quality k a ↔ kernel k a ≤ kernel k x := by
  obtain ⟨ha2, hk⟩ := kernel_ge k a ha
  obtain ⟨hx2, _⟩ := kernel_ge k x hx
  have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hla : 0 < Real.log (kernel k a : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < kernel k a))
  have hlx : 0 < Real.log (kernel k x : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < kernel k x))
  unfold quality
  rw [div_le_div_iff₀ hlx hla]
  rw [mul_le_mul_iff_right₀ hlk]
  constructor
  · intro h
    have := (Real.log_le_log_iff (by exact_mod_cast (by omega : 0 < kernel k a))
      (by exact_mod_cast (by omega : 0 < kernel k x))).1 h
    exact_mod_cast this
  · intro h
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < kernel k a)) (by exact_mod_cast h)

theorem main_aux :
    ∀ B k : ℕ, k ∈ termsThrough B ↔
      k ≤ B ∧ ∃ a b : ℕ, a ≠ b ∧ Admissible k a ∧ Admissible k b ∧
        ∀ x : ℕ, Admissible k x → quality k x ≤ quality k a ∧ quality k x ≤ quality k b := by
  intro B k
  unfold termsThrough
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  have hlt : k < B + 1 ↔ k ≤ B := Nat.lt_succ_iff
  rw [hlt]
  apply and_congr_right
  intro _
  set S := (Finset.Icc 1 ((k - 1) / 2)).filter (fun a => Nat.gcd (Nat.gcd a (k - a)) k = 1) with hS
  have hmem : ∀ a, a ∈ S ↔ Admissible k a := fun a => (adm_iff k a).symm
  have key : ∀ a ∈ S, ((kernel k a : ℕ) : WithTop ℕ) = (S.image (kernel k)).min ↔
      ∀ x ∈ S, kernel k a ≤ kernel k x := by
    intro a ha
    constructor
    · intro h x hx
      have : (S.image (kernel k)).min ≤ (kernel k x : WithTop ℕ) :=
        Finset.min_le (Finset.mem_image_of_mem _ hx)
      rw [← h] at this
      exact WithTop.coe_le_coe.1 this
    · intro h
      apply le_antisymm
      · apply Finset.le_min
        intro b hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
        exact WithTop.coe_le_coe.2 (h x hx)
      · exact Finset.min_le (Finset.mem_image_of_mem _ ha)
  show 1 < _ ↔ _
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [Finset.mem_filter] at ha hb
    obtain ⟨haS, hka⟩ := ha
    obtain ⟨hbS, hkb⟩ := hb
    have ha' := (hmem a).1 haS
    have hb' := (hmem b).1 hbS
    refine ⟨a, b, hab, ha', hb', fun x hx => ?_⟩
    have h1 := (key a haS).1 hka x ((hmem x).2 hx)
    have h2 := (key b hbS).1 hkb x ((hmem x).2 hx)
    exact ⟨(quality_le_iff k a x ha' hx).2 h1, (quality_le_iff k b x hb' hx).2 h2⟩
  · rintro ⟨a, b, hab, ha, hb, h⟩
    have h1 : ∀ x ∈ S, kernel k a ≤ kernel k x := fun x hx =>
      (quality_le_iff k a x ha ((hmem x).1 hx)).1 (h x ((hmem x).1 hx)).1
    have h2 : ∀ x ∈ S, kernel k b ≤ kernel k x := fun x hx =>
      (quality_le_iff k b x hb ((hmem x).1 hx)).1 (h x ((hmem x).1 hx)).2
    have haS := (hmem a).2 ha
    have hbS := (hmem b).2 hb
    exact ⟨a, Finset.mem_filter.2 ⟨haS, (key a haS).2 h1⟩, b,
      Finset.mem_filter.2 ⟨hbS, (key b hbS).2 h2⟩, hab⟩

end OMA.S_oeis_a172120

theorem OMA.solution : type_of% @OMA.S_oeis_a172120.main := by
  exact OMA.S_oeis_a172120.main_aux
