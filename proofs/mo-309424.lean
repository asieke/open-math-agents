import OMAStatements.S_mo_309424

theorem OMA.solution : type_of% @OMA.S_mo_309424.main := by
  intro I J _ _ p hp ht r c q S chi embed
  have hq : ∀ a : S, 0 < q a.val := fun a => a.property
  have hterm : ∀ a : S, 0 ≤ (p a.val.1 a.val.2 - q a.val)^2 / q a.val :=
    fun a => div_nonneg (sq_nonneg _) (hq a).le
  have hsr : ∑ i, r i = 1 := by
    simp only [r]; rw [Finset.sum_comm]; exact ht
  have hsc : ∑ j, c j = 1 := ht
  have hpr : ∀ i j, p i j ≤ r i := fun i j =>
    Finset.single_le_sum (f := fun j => p i j) (fun j _ => hp i j) (Finset.mem_univ j)
  have hpc : ∀ i j, p i j ≤ c j := fun i j =>
    Finset.single_le_sum (f := fun i => p i j) (fun i _ => hp i j) (Finset.mem_univ i)
  have h2 : chi = 0 ↔ ∀ i j, p i j = r i * c j := by
    constructor
    · intro h0 i j
      by_cases hij : 0 < q (i, j)
      · have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hterm a)).1 h0
          ⟨(i, j), hij⟩ (Finset.mem_univ _)
        rcases div_eq_zero_iff.1 this with h | h
        · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
          simp only [q] at this; linarith
        · exact absurd h (ne_of_gt hij)
      · have hq0 : r i * c j = 0 := by
          have : 0 ≤ r i * c j := mul_nonneg
            (Finset.sum_nonneg (fun j _ => hp i j)) (Finset.sum_nonneg (fun i _ => hp i j))
          simp only [q] at hij; linarith
        rcases mul_eq_zero.1 hq0 with h | h
        · rw [hq0]; linarith [hpr i j, hp i j]
        · rw [hq0]; linarith [hpc i j, hp i j]
    · intro h
      apply Finset.sum_eq_zero
      intro a _
      simp only [q]
      rw [h a.val.1 a.val.2]; simp
  refine ⟨?_, h2, ?_, ?_⟩
  · simp only [embed, chi]
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Real.dist_eq, sq_abs]
    have h1 := hq a
    have h2 := Real.sq_sqrt h1.le
    have h3 : Real.sqrt (q a.val) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
    field_simp
    rw [h2]
    ring
  · rw [h2]
    constructor
    · intro h
      exact ⟨r, fun i => Finset.sum_nonneg (fun j _ => hp i j), hsr, fun i j => by rw [h]; ring⟩
    · rintro ⟨v, _, hv1, hv⟩ i j
      have hri : r i = v i := by
        have e : r i = ∑ j, c j * v i := Finset.sum_congr rfl (fun j _ => hv i j)
        rw [e, ← Finset.sum_mul, hsc, one_mul]
      rw [hv, hri]; ring
  · intro l u hl hu hb
    constructor
    · rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro a _
      exact div_le_div_of_nonneg_left (sq_nonneg _) (hq a) (hb a).2
    · rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro a _
      exact div_le_div_of_nonneg_left (sq_nonneg _) hl (hb a).1
