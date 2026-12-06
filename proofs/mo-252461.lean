import OMAStatements.S_mo_252461

open Set OMA.S_mo_252461

theorem OMA_mo252461_cont_aux : Continuous (fun p : ℝ × ℝ => squarePower (max p.1 0, max p.2 0)) := by
  unfold squarePower
  simp only
  apply Continuous.if_le
  · apply Continuous.if_le
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
    · intro p h
      simp only [Prod.mk.injEq]
      constructor <;> linarith
  · apply Continuous.if_le
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
    · intro p h
      simp only [Prod.mk.injEq]
      constructor <;> linarith
  · fun_prop
  · fun_prop
  · intro p h
    have h1 : 0 ≤ max p.1 0 := le_max_right _ _
    rw [h]
    split_ifs with a b <;> simp only [Prod.mk.injEq] <;> constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_252461.main := by
  intro S T
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine OMA_mo252461_cont_aux.continuousOn.congr ?_
    rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    simp only at hx0 hy0
    simp [max_eq_left hx0, max_eq_left hy0]
  · ext ⟨u, v⟩
    simp only [mem_image, S, T, mem_prod, mem_Icc, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, h⟩
      unfold squarePower at h
      simp only at h
      split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
      by_cases hA : |v| ≤ u
      · rw [abs_le] at hA
        refine ⟨u, (u+v)/4, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        unfold squarePower
        simp only
        rw [if_pos (by linarith), if_pos (by linarith)]
        refine Prod.ext ?_ ?_ <;> simp only <;> ring
      rw [abs_le, not_and_or, not_le, not_le] at hA
      by_cases hB : 0 < v ∧ -v ≤ u ∧ u < v
      · obtain ⟨b1, b2, b3⟩ := hB
        refine ⟨v, (3*v-u)/4, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        unfold squarePower
        simp only
        rw [if_pos (by linarith), if_neg (by linarith)]
        refine Prod.ext ?_ ?_ <;> simp only <;> ring
      by_cases hC : u < 0 ∧ u ≤ v ∧ v < -u
      · obtain ⟨b1, b2, b3⟩ := hC
        refine ⟨(v-3*u)/4, -u, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        unfold squarePower
        simp only
        rw [if_neg (by linarith), if_pos (by linarith)]
        refine Prod.ext ?_ ?_ <;> simp only <;> ring
      have hD : v < 0 ∧ v < u ∧ u ≤ -v := by
        rw [not_and_or, not_and_or, not_lt, not_le, not_lt] at hB hC
        refine ⟨?_, ?_, ?_⟩
        · rcases hA with h | h <;> rcases hB with h' | h' | h' <;> rcases hC with h'' | h'' | h'' <;>
            linarith
        · rcases hA with h | h <;> rcases hB with h' | h' | h' <;> rcases hC with h'' | h'' | h'' <;>
            linarith
        · rcases hA with h | h <;> rcases hB with h' | h' | h' <;> rcases hC with h'' | h'' | h'' <;>
            linarith
      obtain ⟨b1, b2, b3⟩ := hD
      refine ⟨(-v-u)/4, -v, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
      unfold squarePower
      simp only
      rw [if_neg (by linarith), if_neg (by linarith)]
      refine Prod.ext ?_ ?_ <;> simp only <;> ring
  · unfold squarePower; norm_num
  · rintro t ⟨ht0, ht1⟩
    unfold squarePower
    simp only
    rcases eq_or_lt_of_le ht0 with h | h
    · subst h; norm_num
    · rw [if_pos ht0, if_pos (by linarith), if_neg (by linarith), if_neg (by linarith)]
      refine Prod.ext ?_ ?_ <;> simp only <;> ring
