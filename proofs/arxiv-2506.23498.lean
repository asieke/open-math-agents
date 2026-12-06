import OMAStatements.S_arxiv_2506_23498

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_23498.main := by
  intro b hpos hb ε hε
  -- choose N so that the tail of the series beyond N is below ε / 4
  have htend := hb.hasSum.tendsto_sum_nat
  have hlt : (∑' i, b i) - ε / 4 < ∑' i, b i := by linarith
  obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds hlt)).exists
  have htail : ∀ G : Finset ℕ, (∀ j ∈ G, N ≤ j) → ∑ j ∈ G, b j < ε / 4 := by
    intro G hG
    have hdisj : Disjoint G (Finset.range N) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      have h1 := hG j hj
      have h2 := Finset.mem_range.mp hj'
      omega
    have h1 : ∑ j ∈ G ∪ Finset.range N, b j ≤ ∑' i, b i :=
      hb.sum_le_tsum _ (fun i _ => (hpos i).le)
    rw [Finset.sum_union hdisj] at h1
    linarith
  apply Set.Finite.subset (Set.finite_Iic (⌈2 * (N : ℝ) / ε⌉₊))
  rintro m ⟨hm, hle⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hfin : ({j | 1 / (2 * (m : ℝ)) < b j} : Set ℕ).Finite := by
    have h0 := hb.tendsto_cofinite_zero
    have hδ : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
    have h1 := h0.eventually (ge_mem_nhds hδ)
    rw [Filter.eventually_cofinite] at h1
    refine h1.subset ?_
    intro j hj
    simpa using hj
  rw [Set.ncard_eq_toFinset_card _ hfin] at hle
  have hmemF : ∀ j ∈ hfin.toFinset, 1 / (2 * (m : ℝ)) < b j := by
    intro j hj
    simpa using hj
  generalize hfin.toFinset = F at hle hmemF
  have hsplit : F.card = (F.filter (· < N)).card + (F.filter (fun j => ¬ j < N)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have h1 : (F.filter (· < N)).card ≤ N := by
    calc (F.filter (· < N)).card ≤ (Finset.range N).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_filter] at hj
          exact Finset.mem_range.mpr hj.2
      _ = N := Finset.card_range N
  have h2 : ((F.filter (fun j => ¬ j < N)).card : ℝ) * (1 / (2 * (m : ℝ)))
      ≤ ∑ j ∈ F.filter (fun j => ¬ j < N), b j := by
    have h := Finset.card_nsmul_le_sum (F.filter (fun j => ¬ j < N)) b (1 / (2 * (m : ℝ)))
      (fun j hj => (hmemF j (Finset.mem_filter.mp hj).1).le)
    rw [nsmul_eq_mul] at h
    exact h
  have h3 : ∑ j ∈ F.filter (fun j => ¬ j < N), b j < ε / 4 :=
    htail _ (fun j hj => by
      have h := (Finset.mem_filter.mp hj).2
      omega)
  have h4 : ((F.filter (fun j => ¬ j < N)).card : ℝ) < m * ε / 2 := by
    have h : ((F.filter (fun j => ¬ j < N)).card : ℝ) * (1 / (2 * (m : ℝ))) < ε / 4 :=
      lt_of_le_of_lt h2 h3
    rw [mul_one_div, div_lt_iff₀ (by positivity)] at h
    linarith
  have h5 : (F.card : ℝ) ≤ N + m * ε / 2 := by
    rw [hsplit]
    push_cast
    have h : ((F.filter (· < N)).card : ℝ) ≤ N := by exact_mod_cast h1
    linarith
  have h6 : (m : ℝ) ≤ 2 * N / ε := by
    rw [le_div_iff₀ hε]
    linarith
  exact Set.mem_Iic.mpr (Nat.cast_le.mp (h6.trans (Nat.le_ceil _)))
