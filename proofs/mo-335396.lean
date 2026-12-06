import OMAStatements.S_mo_335396

theorem OMA.solution : type_of% @OMA.S_mo_335396.main := by
  intro n ε hε
  intro q R W D
  have h1 : ∀ ξ h i j, D ξ h i j = q ξ * h i j := by
    intro ξ h i j
    have hR : R ξ h i j = q ξ * h i j + ξ i * ξ j * (∑ k, ε k * h k k)
        - ξ i * (∑ k, ε k * (ξ k * h k j)) - ξ j * (∑ k, ε k * (ξ k * h k i)) := by
      have e : ∀ k, ε k * (ξ k ^ 2 * h i j + ξ i * ξ j * h k k - ξ i * ξ k * h k j - ξ j * ξ k * h k i)
          = ε k * ξ k ^ 2 * h i j + ξ i * ξ j * (ε k * h k k) - ξ i * (ε k * (ξ k * h k j))
            - ξ j * (ε k * (ξ k * h k i)) := fun k => by ring
      show ∑ k, ε k * (ξ k ^ 2 * h i j + ξ i * ξ j * h k k - ξ i * ξ k * h k j - ξ j * ξ k * h k i) = _
      rw [Finset.sum_congr rfl (fun k _ => e k)]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    have hW : ∀ j, W ξ h j = (∑ k, ε k * (ξ k * h k j)) - (1/2 : ℝ) * ξ j * (∑ k, ε k * h k k) := by
      intro j
      simp only [W, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    show R ξ h i j + ξ i * W ξ h j + ξ j * W ξ h i = q ξ * h i j
    rw [hR, hW, hW]
    ring
  refine ⟨h1, ?_, ?_⟩
  · constructor
    · intro H i
      by_contra hi
      have hi' : ε i = -1 := (hε i).resolve_left hi
      have := H (fun k => if k = i then 1 else 0) ?_ (fun a b => if a = i ∧ b = i then 1 else 0) ?_ ?_
      · simp only [h1] at this
        have hq : q (fun k => if k = i then (1:ℝ) else 0) = -1 := by
          simp [q, hi']
        rw [hq] at this
        simp [ite_and] at this
        linarith
      · intro h0
        have := congrFun h0 i
        simp at this
      · intro a b
        simp only [and_comm]
      · intro h0
        have := congrFun (congrFun h0 i) i
        simp at this
    · intro H ξ hξ h hs hh
      simp only [h1]
      have hq : 0 < q ξ := by
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hξ
        simp only [q]
        have : ∀ k, ε k = 1 := H
        simp only [this, one_mul]
        refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨k, Finset.mem_univ _, ?_⟩
        exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk))
      have hp : 0 < ∑ i, ∑ j, h i j * h i j := by
        obtain ⟨a, ha⟩ := Function.ne_iff.mp hh
        obtain ⟨b, hb⟩ := Function.ne_iff.mp ha
        refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
          ⟨a, Finset.mem_univ _, ?_⟩
        refine Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨b, Finset.mem_univ _, ?_⟩
        exact mul_self_pos.mpr hb
      calc (0:ℝ) < q ξ * ∑ i, ∑ j, h i j * h i j := mul_pos hq hp
        _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          ring
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : i ≠ j := by
      rintro rfl
      rw [hi] at hj; norm_num at hj
    refine ⟨fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0), ?_, ?_⟩
    · intro h0
      have := congrFun h0 i
      simp [hij] at this
    · simp only [q]
      have : ∀ k, ε k * ((if k = i then (1:ℝ) else 0) + (if k = j then 1 else 0)) ^ 2
          = (if k = i then ε i else 0) + (if k = j then ε j else 0) := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hki]
          · simp [hki, hkj]
      simp only [this, Finset.sum_add_distrib]
      simp [hi, hj]
