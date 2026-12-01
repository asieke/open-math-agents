import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2

/-! Count the offsets in every translated window and choose a window of maximum size. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2.H2 := by
  classical
  intro N hN A
  let G := ZMod (4 * N + 1)
  let B (x : G) := (Finset.range N).filter (fun b : ℕ => x + (b : G) ∈ A)
  let f (x : G) : ℕ := if x ∈ A then 1 else 0
  have hcol (b : ℕ) : (∑ x : G, f (x + (b : G))) = A.card := by
    calc
      _ = ∑ x : G, f x := Equiv.sum_comp (Equiv.addRight (b : G)) f
      _ = A.card := by simp [f, Finset.sum_ite_mem]
  have htotal : (∑ x : G, (B x).card) = N * A.card := by
    calc
      _ = ∑ x : G, ∑ b ∈ Finset.range N, f (x + (b : G)) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.card_filter _ _
      _ = ∑ b ∈ Finset.range N, ∑ x : G, f (x + (b : G)) := Finset.sum_comm
      _ = N * A.card := by simp [hcol]
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ
    (fun x : G => (B x).card) Finset.univ_nonempty
  refine ⟨x, B x, Finset.filter_subset _ _, ?_, fun b hb => (Finset.mem_filter.mp hb).2⟩
  apply Nat.le_of_mul_le_mul_left _ hN
  calc
    N * A.card = ∑ y : G, (B y).card := htotal.symm
    _ ≤ Finset.univ.card • (B x).card := Finset.sum_le_card_nsmul _ _ _ hx
    _ = (4 * N + 1) * (B x).card := by simp [G, ZMod.card]
    _ ≤ (N * 5) * (B x).card := Nat.mul_le_mul_right _ (by omega)
    _ = N * (5 * (B x).card) := Nat.mul_assoc _ _ _
