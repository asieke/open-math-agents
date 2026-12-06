import OMAStatements.S_mo_215062
import Mathlib.Data.Nat.Choose.Sum

theorem OMA.solution : type_of% @OMA.S_mo_215062.main := by
  intro T S N k
  classical
  have key : ∀ A : Finset (Fin T),
      ((Finset.univ.filter (fun x : Fin k → Finset (Fin T ⊕ Fin S) =>
        (∀ t, (x t).card = N) ∧
          A ⊆ Finset.univ.filter (fun j : Fin T => ∀ t, Sum.inl j ∉ x t))).card : ℤ)
        = ((T - A.card + S).choose N : ℤ) ^ k := by
    intro A
    have h1 : (Finset.univ.filter (fun x : Fin k → Finset (Fin T ⊕ Fin S) =>
        (∀ t, (x t).card = N) ∧
          A ⊆ Finset.univ.filter (fun j : Fin T => ∀ t, Sum.inl j ∉ x t)))
        = Fintype.piFinset (fun _ : Fin k =>
            Finset.powersetCard N (Finset.univ.filter
              (fun a : Fin T ⊕ Fin S => ∀ j ∈ A, a ≠ Sum.inl j))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Finset.mem_powersetCard, Finset.subset_iff]
      constructor
      · rintro ⟨h, h2⟩ t
        refine ⟨?_, h t⟩
        intro a ha j hj haj
        subst haj
        exact h2 hj t ha
      · intro h
        refine ⟨fun t => (h t).2, ?_⟩
        intro j hj t ht
        exact (h t).1 ht j hj rfl
    rw [h1, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_powersetCard]
    have h3 : (Finset.univ.filter
              (fun a : Fin T ⊕ Fin S => ∀ j ∈ A, a ≠ Sum.inl j)).card = T - A.card + S := by
      have : (Finset.univ.filter
              (fun a : Fin T ⊕ Fin S => ∀ j ∈ A, a ≠ Sum.inl j)) =
          Finset.univ \ A.map Function.Embedding.inl := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_map, Function.Embedding.inl_apply, not_exists, not_and]
        exact forall₂_congr (fun j _ => by rw [eq_comm])
      rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp only [Finset.card_univ, Finset.card_map, Fintype.card_sum, Fintype.card_fin]
      have : A.card ≤ T := by
        simpa using Finset.card_le_univ A
      omega
    rw [h3]
    push_cast
    rfl
  have main : ∀ x : Fin k → Finset (Fin T ⊕ Fin S),
      (if OMA.S_mo_215062.Good T S N k x then (1 : ℤ) else 0) =
      ∑ A : Finset (Fin T), if ((∀ t, (x t).card = N) ∧
          A ⊆ Finset.univ.filter (fun j : Fin T => ∀ t, Sum.inl j ∉ x t))
        then (-1 : ℤ) ^ A.card else 0 := by
    intro x
    set m := Finset.univ.filter (fun j : Fin T => ∀ t, Sum.inl j ∉ x t) with hm
    have e1 : (∑ A : Finset (Fin T), if A ⊆ m then (-1 : ℤ) ^ A.card else 0)
        = if m = ∅ then 1 else 0 := by
      rw [← Finset.sum_powerset_neg_one_pow_card, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext A; simp
    have e2 : OMA.S_mo_215062.Good T S N k x ↔ ((∀ t, (x t).card = N) ∧ m = ∅) := by
      unfold OMA.S_mo_215062.Good
      rw [hm, Finset.filter_eq_empty_iff]
      simp
    by_cases hc : ∀ t, (x t).card = N
    · have : ∀ A : Finset (Fin T), ((∀ t, (x t).card = N) ∧ A ⊆ m) ↔ A ⊆ m :=
        fun A => ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
      simp only [this]
      rw [e1]
      by_cases hm0 : m = ∅
      · simp [e2, hc, hm0]
      · simp [e2, hc, hm0]
    · simp [e2, hc]
  have hcard : (Nat.card {x : Fin k → Finset (Fin T ⊕ Fin S) //
      OMA.S_mo_215062.Good T S N k x} : ℤ) =
      ∑ x : Fin k → Finset (Fin T ⊕ Fin S), if OMA.S_mo_215062.Good T S N k x then (1 : ℤ) else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  rw [hcard]
  simp only [main]
  rw [Finset.sum_comm]
  have h5 : ∀ A : Finset (Fin T), (∑ x : Fin k → Finset (Fin T ⊕ Fin S),
      if ((∀ t, (x t).card = N) ∧
          A ⊆ Finset.univ.filter (fun j : Fin T => ∀ t, Sum.inl j ∉ x t))
        then (-1 : ℤ) ^ A.card else 0) = (-1 : ℤ) ^ A.card * ((T - A.card + S).choose N : ℤ) ^ k := by
    intro A
    rw [← key A, ← Finset.sum_filter, Finset.sum_const]
    simp [mul_comm]
  simp only [h5]
  have := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin T)))
    (fun i => (-1 : ℤ) ^ i * ((T - i + S).choose N : ℤ) ^ k)
  rw [Finset.powerset_univ] at this
  rw [this]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring
