import OMAStatements.S_mo_137922

-- A tour on at least three vertices has exactly `n` distinct undirected edges.
lemma OMA.cycleEdges_card (n : ℕ) (hn : 3 ≤ n) (p : Equiv.Perm (Fin n)) :
    (OMA.S_mo_137922.cycleEdges n p).card = n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  unfold OMA.S_mo_137922.cycleEdges
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    simp only [Sym2.eq_iff, finRotate_apply, EmbeddingLike.apply_eq_iff_eq] at hij
    rcases hij with ⟨h, _⟩ | ⟨h1, h2⟩
    · exact h
    · exfalso
      subst h1
      have h3 : (1 + 1 : Fin (k + 3)) = 0 := by
        apply add_left_cancel (a := j)
        rw [← add_assoc, h2, add_zero]
      have h4 := congrArg Fin.val h3
      rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h4
      omega

-- All fibres of `π ↦ π (last)` have the same size, so `earlier` holds a fraction
-- `m/(m+1)` of all permutations.
lemma OMA.earlier_count (m : ℕ) :
    (m + 1) * (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
        π (Fin.last m) < Fin.last m)).card
      = m * Fintype.card (Equiv.Perm (Fin (m + 1))) := by
  set N := Fintype.card (Equiv.Perm (Fin (m + 1))) with hN
  set E := (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
        π (Fin.last m) < Fin.last m)).card with hE
  set c := (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
        π (Fin.last m) = Fin.last m)).card with hc
  -- every fibre has size `c`
  have hF : ∀ v : Fin (m + 1), (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
        π (Fin.last m) = v)).card = c := by
    intro v
    rw [hc]
    refine Finset.card_equiv (Equiv.mulLeft (Equiv.swap v (Fin.last m))) ?_
    intro π
    simp [Equiv.swap_apply_eq_iff]
  have h1 : (m + 1) * c = N := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := fun π : Equiv.Perm (Fin (m + 1)) => π (Fin.last m))
      (s := Finset.univ) (t := Finset.univ) (fun x _ => Finset.mem_univ _)
    rw [Finset.sum_congr rfl (fun v _ => hF v)] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    rw [hN]
    exact this.symm
  have h2 : E + c = N := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))))
      (fun π : Equiv.Perm (Fin (m + 1)) => π (Fin.last m) < Fin.last m)
    rw [Finset.card_univ] at this
    rw [hN, ← this, hE, hc]
    congr 2
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Fin.last_le_iff]
  have h3 : (m + 1) * E + (m + 1) * c = (m + 1) * N := by rw [← mul_add, h2]
  have h4 : (m + 1) * N = m * N + N := by ring
  omega

theorem OMA.solution : type_of% @OMA.S_mo_137922.main := by
  intro n m hn hm e
  classical
  refine ⟨fun a => if a ∈ (e (Fin.last m)).val then 1 else 2, ?_, ?_, ?_⟩
  · intro a
    by_cases h : a ∈ (e (Fin.last m)).val <;> simp [h]
  · intro i hi
    have hcard : ∀ t : OMA.S_mo_137922.Tour n, t.val.card = n := by
      rintro ⟨s, p, rfl⟩
      exact OMA.cycleEdges_card n (by omega) p
    have hne : (e i).val ≠ (e (Fin.last m)).val := by
      intro h
      exact hi (e.injective (Subtype.ext h))
    have hnsub : ¬ (e i).val ⊆ (e (Fin.last m)).val := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard]))
    obtain ⟨a, ha, ha'⟩ := Finset.not_subset.mp hnsub
    unfold OMA.S_mo_137922.cost
    have h1 : ∑ a ∈ (e (Fin.last m)).val,
        (if a ∈ (e (Fin.last m)).val then 1 else 2) = n := by
      rw [Finset.sum_congr rfl (fun a ha => if_pos ha)]
      simp [hcard]
    have h2 : n < ∑ a ∈ (e i).val, (if a ∈ (e (Fin.last m)).val then 1 else 2) := by
      have h3 : ∑ _a ∈ (e i).val, 1 = n := by simp [hcard]
      have h4 : ∑ _a ∈ (e i).val, 1
          < ∑ a ∈ (e i).val, (if a ∈ (e (Fin.last m)).val then 1 else 2) := by
        apply Finset.sum_lt_sum
        · intro b _
          by_cases hb : b ∈ (e (Fin.last m)).val <;> simp [hb]
        · exact ⟨a, ha, by simp [ha']⟩
      omega
    rw [h1]
    exact h2
  · intro earlier
    have key := OMA.earlier_count m
    have hpos : 0 < Fintype.card (Equiv.Perm (Fin (m + 1))) := Fintype.card_pos
    refine ⟨?_, key⟩
    rcases Nat.eq_zero_or_pos earlier.card with h0 | h0
    · exfalso
      have h5 : m * Fintype.card (Equiv.Perm (Fin (m + 1))) = 0 := by
        rw [← key]
        show (m + 1) * earlier.card = 0
        rw [h0, mul_zero]
      have h6 : 0 < m * Fintype.card (Equiv.Perm (Fin (m + 1))) := Nat.mul_pos hm hpos
      omega
    · exact h0
