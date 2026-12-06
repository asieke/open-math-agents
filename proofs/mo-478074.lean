import OMAStatements.S_mo_478074

open OMA.S_mo_478074 MeasureTheory Filter

lemma mo478074_theta_mono (σ : ℝ → ℝ) (hs : ∀ t, 0 < σ t ∧ σ t < 1) (x : Path) (N : ℕ)
    (hx : ∀ i, N ≤ i → x i = false) : ∀ k, theta σ x N ≤ theta σ x (N + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : theta σ x (N + (k + 1)) = theta σ x (N + k) + 2 * (σ (theta σ x (N + k)) - 0) := by
      have := hx (N + k) (by omega)
      show theta σ x (N + k + 1) = _
      simp only [theta, this]
      simp
    have h2 := (hs (theta σ x (N + k))).1
    rw [h1]
    linarith

lemma mo478074_singleton_null (σ : ℝ → ℝ) (hm : Monotone σ) (hs : ∀ t, 0 < σ t ∧ σ t < 1)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (hμ : ∀ x n, μ.real (cylinder x (n+1)) = μ.real (cylinder x n) *
      (if x n then σ (theta σ x n) else 1 - σ (theta σ x n)))
    (x : Path) (N : ℕ) (hx : ∀ i, N ≤ i → x i = false) : μ {x} = 0 := by
  set s := σ (theta σ x N) with hsdef
  have hs0 : 0 < s := (hs _).1
  have hs1 : s < 1 := (hs _).2
  have key : ∀ k, μ.real (cylinder x (N + k)) ≤ (1 - s) ^ k := by
    intro k
    induction k with
    | zero => simpa using measureReal_le_one
    | succ k ih =>
      have e : N + (k + 1) = (N + k) + 1 := by omega
      rw [e, hμ, hx (N + k) (by omega)]
      have hmono := hm (mo478074_theta_mono σ hs x N hx k)
      have h3 : 1 - σ (theta σ x (N + k)) ≤ 1 - s := by linarith
      have h4 : 0 ≤ 1 - σ (theta σ x (N + k)) := by linarith [(hs (theta σ x (N + k))).2]
      simp only [Bool.false_eq_true, if_false]
      rw [pow_succ]
      exact mul_le_mul ih h3 h4 (by positivity)
  have hsing : ∀ k, μ.real {x} ≤ (1 - s) ^ k := by
    intro k
    refine le_trans ?_ (key k)
    apply measureReal_mono
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      intro i _; rfl
    · exact measure_ne_top _ _
  have hlim : Tendsto (fun k : ℕ => (1 - s) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have h0 : μ.real {x} ≤ 0 := ge_of_tendsto' hlim hsing
  have h00 : μ.real {x} = 0 := le_antisymm h0 measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h00
  rcases h00 with h | h
  · exact h
  · exact absurd h (measure_ne_top _ _)

theorem OMA.solution : type_of% @OMA.S_mo_478074.main := by
  intro σ hm hs μ _ hμ
  let f : (Σ N : ℕ, (Fin N → Bool)) → Path := fun p i => if h : i < p.1 then p.2 ⟨i, h⟩ else false
  have hcount : (Set.range f).Countable := Set.countable_range f
  let S : Set Path := {x | ∃ N, ∀ i, N ≤ i → x i = false}
  have hSsub : S ⊆ Set.range f := by
    rintro x ⟨N, hN⟩
    refine ⟨⟨N, fun i => x i⟩, ?_⟩
    funext i
    by_cases h : i < N
    · simp [f, h]
    · simp [f, h, hN i (by omega)]
  have hScount : S.Countable := hcount.mono hSsub
  have hnull : μ S = 0 := by
    have : S = ⋃ x ∈ S, {x} := (Set.biUnion_of_singleton S).symm
    rw [this, measure_biUnion_null_iff hScount]
    rintro x ⟨N, hN⟩
    exact mo478074_singleton_null σ hm hs μ hμ x N hN
  have hae : Sᶜ ∈ ae μ := compl_mem_ae_iff.2 hnull
  filter_upwards [hae] with x hx
  have hmono : Monotone (total x) := by
    apply monotone_nat_of_le_succ
    intro n
    unfold total
    rw [Finset.sum_range_succ]
    omega
  have hmono2 : ∀ b : ℕ, ∃ n, b ≤ total x n := by
    intro b
    induction b with
    | zero => exact ⟨0, by simp⟩
    | succ b ih =>
      obtain ⟨n, hn⟩ := ih
      have : ∃ m, n ≤ m ∧ x m = true := by
        by_contra hcon
        push Not at hcon
        exact hx ⟨n, fun i hi => by simpa using hcon i hi⟩
      obtain ⟨m, hm1, hm2⟩ := this
      refine ⟨m + 1, ?_⟩
      have h1 : total x (m + 1) = total x m + 1 := by
        unfold total
        rw [Finset.sum_range_succ, hm2]
        simp
      have h2 := hmono hm1
      omega
  exact tendsto_atTop_atTop_of_monotone hmono hmono2
