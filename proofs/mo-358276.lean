import OMAStatements.S_mo_358276

open Set OMA.S_mo_358276

theorem OMA.regionCount_one_dim (n : ℕ) (hn : 0 < n) : regionCount n 1 = 1 := by
  have heq : uncutInterior n 1 = openCube n 1 := by
    apply Subset.antisymm
    · exact fun _ hx => hx.1
    · intro x hx
      refine ⟨hx, ?_⟩
      intro p hp _ hspan
      have hr : range p = {p 0} :=
        range_eq_singleton fun i => congrArg p (Fin.eq_zero i)
      rw [hr] at hspan
      have hpoint := (AffineSubspace.mem_affineSpan_singleton ℝ (Point 1)).mp hspan
      subst x
      obtain ⟨a, ha, i, hi⟩ := hp 0
      have hcoord := mem_pi.mp hx i (mem_univ i)
      rw [(ha i).2] at hcoord
      rcases hi with hi | hi
      · rw [hi, Nat.cast_zero] at hcoord
        exact lt_irrefl _ hcoord.1
      · rw [hi] at hcoord
        exact lt_irrefl _ hcoord.2
  have hconn : IsConnected (uncutInterior n 1) := by
    rw [heq]
    have hconv : Convex ℝ (openCube n 1) :=
      convex_pi fun ⦃_⦄ _ => convex_Ioo (0 : ℝ) (n : ℝ)
    obtain ⟨r, hr⟩ := exists_between (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
    exact hconv.isConnected ⟨fun _ => r, mem_pi.mpr fun _ _ => hr⟩
  have : ConnectedSpace (uncutInterior n 1) := isConnected_iff_connectedSpace.mp hconn
  exact Nat.card_unique

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358276.main) := by
  intro h
  have hdiv := h 1 1 le_rfl le_rfl
  rw [regionCount_one_dim 1 Nat.zero_lt_one] at hdiv
  exact (by decide +kernel : ¬ (2 ^ 1 : ℕ) ∣ 1) hdiv
