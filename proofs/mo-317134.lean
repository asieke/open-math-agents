import OMAStatements.S_mo_317134

theorem OMA.solution : type_of% @OMA.S_mo_317134.main := by
  intro n A B hA hB hAne hBne R hR
  constructor
  · intro hd
    have hAc := hA.isClosed
    have hBc := hB.isClosed
    have hApos : ∀ x, x ∈ B → 0 < Metric.infDist x A := by
      intro x hx
      rcases (Metric.infDist_nonneg : 0 ≤ Metric.infDist x A).lt_or_eq with h | h
      · exact h
      · exfalso
        have : x ∈ A := (hAc.mem_iff_infDist_zero hAne).2 h.symm
        exact Set.disjoint_left.1 hd this hx
    have hden : ∀ x, 0 < Metric.infDist x A + Metric.infDist x B := by
      intro x
      have h1 : 0 ≤ Metric.infDist x A := Metric.infDist_nonneg
      have h2 : 0 ≤ Metric.infDist x B := Metric.infDist_nonneg
      rcases h1.lt_or_eq with h | h
      · linarith
      · rcases h2.lt_or_eq with h' | h'
        · linarith
        · exfalso
          have hxA : x ∈ A := (hAc.mem_iff_infDist_zero hAne).2 h.symm
          have hxB : x ∈ B := (hBc.mem_iff_infDist_zero hBne).2 h'.symm
          exact Set.disjoint_left.1 hd hxA hxB
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
        R * (Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)) := by
      refine continuous_const.mul (Continuous.div ?_ ?_ ?_)
      · exact Metric.continuous_infDist_pt A
      · exact (Metric.continuous_infDist_pt A).add (Metric.continuous_infDist_pt B)
      · exact fun x => (hden x).ne'
    have hA0 : ∀ x ∈ A, R * (Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)) = 0 := by
      intro x hx
      simp [Metric.infDist_zero_of_mem hx]
    have hB0 : ∀ y ∈ B, R * (Metric.infDist y A / (Metric.infDist y A + Metric.infDist y B)) = R := by
      intro y hy
      have := hApos y hy
      simp [Metric.infDist_zero_of_mem hy, div_self this.ne']
    refine ⟨?_, hA0, hB0, ?_⟩
    · have hF : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
          (x, R * (Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B))) :=
        continuous_id.prodMk hcont
      exact Topology.IsEmbedding.of_comp hF continuous_fst Topology.IsEmbedding.id
    · intro x hx y hy
      rw [Prod.dist_eq]
      refine le_max_of_le_right ?_
      simp only [Real.dist_eq]
      rw [hA0 x hx, hB0 y hy]
      simp [abs_of_pos hR]
  · intro h
    obtain ⟨_, h1, h2, _⟩ := h
    rw [Set.disjoint_left]
    intro z hzA hzB
    have a := h1 z hzA
    have b := h2 z hzB
    simp only at a b
    linarith
