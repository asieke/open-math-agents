import OMAStatements.S_mo_353604

open OMA.S_mo_353604

lemma mo353604_d2n (a b A c : ℝ) (p q w : ℝ → ℝ) (hab : a < b) (hA : 0 < A)
    (h : ∀ x ∈ Set.Icc a b, 0 < w x ∧ p x * w x = A ∧ q x = c * w x) (L : ℝ)
    (hD : Eigen p q w a b L true) : Eigen p q w a b L false := by
  obtain ⟨y, v, ⟨x0, hx0, hyx0⟩, hode, hbc⟩ := hD
  simp only [if_true] at hbc
  obtain ⟨hya, hyb⟩ := hbc
  have hvne : ∃ x ∈ Set.Icc a b, v x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hd : ∀ x ∈ Set.Icc a b, HasDerivWithinAt y 0 (Set.Icc a b) x := by
      intro x hx
      have := (hode x hx).1
      simpa [hcon x hx] using this
    have hdiff : DifferentiableOn ℝ y (Set.Icc a b) := fun x hx => (hd x hx).differentiableWithinAt
    have hc := constant_of_derivWithin_zero hdiff (fun x hx =>
      (hd x (Set.Ico_subset_Icc_self hx)).derivWithin
        (uniqueDiffOn_Icc hab x (Set.Ico_subset_Icc_self hx)))
    exact hyx0 ((hc x0 hx0).trans hya)
  refine ⟨v, fun x => -(c + L) * A * y x, hvne, ?_, ?_⟩
  · intro x hx
    obtain ⟨hw, hpw, hq⟩ := h x hx
    have hp : p x ≠ 0 := by
      intro h0; rw [h0] at hpw; linarith
    have hAp : A / p x = w x := by
      field_simp; linarith
    refine ⟨?_, ?_⟩
    · have h1 : (-(c + L) * A * y x) / p x = -(q x + L * w x) * y x := by
        rw [hq]
        have : (-(c + L) * A * y x) / p x = -(c + L) * y x * (A / p x) := by ring
        rw [this, hAp]; ring
      rw [h1]
      exact (hode x hx).2
    · have h2 : -(c + L) * A * (v x / p x) = -(q x + L * w x) * v x := by
        rw [hq]
        have : -(c + L) * A * (v x / p x) = -(c + L) * v x * (A / p x) := by ring
        rw [this, hAp]; ring
      rw [← h2]
      exact ((hode x hx).1.const_mul (-(c + L) * A))
  · simp only [if_false]
    simp [hya, hyb]

theorem OMA.solution : type_of% @OMA.S_mo_353604.main := by
  intro a b A c p q w hab hA hc h D N hD hN hD0 hDe hNe i
  have hmem : ∀ k, ∃ j, N j = D k := by
    intro k
    have h1 : Eigen p q w a b (D k) true := (hDe _).2 ⟨k, rfl⟩
    have h2 := mo353604_d2n a b A c p q w hab hA h _ h1
    obtain ⟨j, hj⟩ := (hNe _).1 h2
    exact ⟨j, hj⟩
  choose f hf using hmem
  have hfm : StrictMono f := by
    intro i k hik
    by_contra hle
    push Not at hle
    have h1 := hN.monotone hle
    have h2 := hD hik
    rw [hf, hf] at h1
    linarith
  have hexc : Eigen p q w a b (-c) false := by
    refine ⟨fun _ => 1, fun _ => 0, ⟨a, Set.left_mem_Icc.2 hab.le, one_ne_zero⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨hw, hpw, hq⟩ := h x hx
      refine ⟨?_, ?_⟩
      · simpa using hasDerivWithinAt_const x (Set.Icc a b) (1 : ℝ)
      · have : -(q x + -c * w x) * (1:ℝ) = 0 := by rw [hq]; ring
        rw [this]
        exact hasDerivWithinAt_const x (Set.Icc a b) (0 : ℝ)
    · simp
  obtain ⟨j0, hj0⟩ := (hNe _).1 hexc
  have hj0f : j0 < f 0 := by
    apply hN.lt_iff_lt.1
    rw [hj0, hf]
    linarith
  have hge : ∀ k, f 0 + k ≤ f k := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      have : f n < f (n+1) := hfm (Nat.lt_succ_self n)
      omega
  have hi : i + 1 ≤ f i := by
    have := hge i
    omega
  calc N (i+1) ≤ N (f i) := hN.monotone hi
    _ = D i := hf i
