import OMAStatements.S_mo_214771

theorem OMA.solution : type_of% @OMA.S_mo_214771.main := by
  intro n
  let interval := Finset.Icc 1 n
  let pairs := interval.product interval
  let lcms := pairs.image (fun ab => Nat.lcm ab.1 ab.2)
  let products := pairs.image (fun ab => ab.1 * ab.2)
  change lcms.card ≤ products.card ∧ (2 ≤ n → lcms.card < products.card)
  have hsubset : lcms ⊆ products := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨⟨a, b⟩, hab, rfl⟩
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hb
    have hdiv := Nat.gcd_dvd_right a b
    refine Finset.mem_image.mpr
      ⟨(a, b / a.gcd b), Finset.mem_product.mpr ⟨ha, ?_⟩, ?_⟩
    · exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hb1 hdiv) (Nat.gcd_pos_of_pos_right a hb1),
          (Nat.div_le_self b (a.gcd b)).trans hbn⟩
    · change a * (b / a.gcd b) = a * b / a.gcd b
      exact (Nat.mul_div_assoc a hdiv).symm
  refine ⟨Finset.card_le_card hsubset, ?_⟩
  intro hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := hn1
  have hnmem : n ∈ interval := Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset hsubset).mpr
  refine ⟨n * n, Finset.mem_image.mpr
    ⟨(n, n), Finset.mem_product.mpr ⟨hnmem, hnmem⟩, rfl⟩, ?_⟩
  intro hk
  rcases Finset.mem_image.mp hk with ⟨⟨a, b⟩, hab, heq⟩
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hb
  change Nat.lcm a b = n * n at heq
  have hle : Nat.lcm a b ≤ a * b :=
    Nat.le_of_dvd (Nat.mul_pos ha1 hb1) (Nat.lcm_dvd_mul a b)
  rw [heq] at hle
  have haeq : a = n := le_antisymm han (le_of_not_gt fun hlt =>
    (not_lt_of_ge hle) ((Nat.mul_le_mul_left a hbn).trans_lt
      (Nat.mul_lt_mul_of_pos_right hlt hn0)))
  have hbeq : b = n := le_antisymm hbn (le_of_not_gt fun hlt =>
    (not_lt_of_ge hle) ((Nat.mul_le_mul_right b han).trans_lt
      (Nat.mul_lt_mul_of_pos_left hlt hn0)))
  rw [haeq, hbeq, Nat.lcm_self] at heq
  have hlt : n < n * n := by
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < n from hn) hn0
  exact hlt.ne heq
