import OMAStatements.S_mo_181577

open Finset in
theorem OMA.sphere_card_aux {F : Type} [Fintype F] [DecidableEq F] (n e : ℕ) (c : Fin n → F) :
    (univ.filter (fun r : Fin n → F => hammingDist c r = e)).card
      = n.choose e * (Fintype.card F - 1) ^ e := by
  classical
  have h1 : (univ.filter (fun r : Fin n → F => hammingDist c r = e)).card
      = ∑ s ∈ (univ : Finset (Fin n)).powersetCard e,
          (univ.filter (fun r : Fin n → F => (univ.filter (fun i => c i ≠ r i)) = s)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun r : Fin n → F => univ.filter (fun i => c i ≠ r i))
      (t := (univ : Finset (Fin n)).powersetCard e)]
    · refine Finset.sum_congr rfl (fun s hs => ?_)
      congr 1
      ext r
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h
        refine ⟨?_, h⟩
        rw [mem_powersetCard] at hs
        rw [← hs.2, ← h]; rfl
    · intro r hr
      simp only [Finset.coe_filter, Finset.mem_coe, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hr
      rw [Finset.mem_coe, mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [← hr]; rfl
  have h2 : ∀ s ∈ (univ : Finset (Fin n)).powersetCard e,
      (univ.filter (fun r : Fin n → F => (univ.filter (fun i => c i ≠ r i)) = s)).card
        = (Fintype.card F - 1) ^ e := by
    intro s hs
    rw [mem_powersetCard] at hs
    have : (univ.filter (fun r : Fin n → F => (univ.filter (fun i => c i ≠ r i)) = s))
        = Fintype.piFinset (fun i => if i ∈ s then (univ.erase (c i)) else {c i}) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h i
        have := Finset.ext_iff.mp h i
        simp only [mem_filter, mem_univ, true_and] at this
        by_cases hi : i ∈ s
        · simp only [hi, if_true, mem_erase, mem_univ, and_true]
          intro h'; exact (this.2 hi) h'.symm
        · simp only [hi, if_false, mem_singleton]
          by_contra hne
          exact hi (this.1 (Ne.symm hne))
      · intro h
        ext i
        have := h i
        simp only [mem_filter, mem_univ, true_and]
        by_cases hi : i ∈ s
        · simp only [hi, if_true, mem_erase, mem_univ, and_true] at this
          simp only [hi, iff_true]
          exact Ne.symm this
        · simp only [hi, if_false, mem_singleton] at this
          simp only [hi, iff_false]
          simp [this]
    rw [this, Fintype.card_piFinset]
    simp only [apply_ite Finset.card, card_erase_of_mem (mem_univ _), card_univ, card_singleton]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one]
    simp [Finset.filter_mem_eq_inter, hs.2]
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, card_powersetCard]
  simp

open Finset in
theorem OMA.ball_card_aux {F : Type} [Fintype F] [DecidableEq F] (n e : ℕ) (c : Fin n → F) :
    (univ.filter (fun r : Fin n → F => hammingDist c r ≤ e)).card
      = ∑ i ∈ range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun r : Fin n → F => hammingDist c r)
      (t := range (e + 1))]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← OMA.sphere_card_aux n i c]
    congr 1
    ext r
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      rw [mem_range] at hi
      omega
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_coe, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hr
    rw [Finset.mem_coe, mem_range]
    show hammingDist c r < e + 1
    omega

theorem OMA.double_count_aux {F : Type} [Fintype F] (n : ℕ) (C : Set (Fin n → F))
    (Q : (Fin n → F) → (Fin n → F) → Prop) [∀ c r, Decidable (Q c r)] (N : ℕ)
    (hN : ∀ c : Fin n → F, (Finset.univ.filter (fun r : Fin n → F => Q c r)).card = N) :
    ∑ r : Fin n → F, Set.ncard {c : Fin n → F | c ∈ C ∧ Q c r}
      = Set.ncard C * N := by
  classical
  have e1 : ∀ r : Fin n → F, Set.ncard {c : Fin n → F | c ∈ C ∧ Q c r}
      = ∑ c : Fin n → F, if (c ∈ C ∧ Q c r) then 1 else 0 := by
    intro r
    have : {c : Fin n → F | c ∈ C ∧ Q c r}
        = ↑(Finset.univ.filter (fun c : Fin n → F => c ∈ C ∧ Q c r)) := by
      ext c; simp
    rw [this, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Finset.sum_filter]
  have e2 : Set.ncard C = ∑ c : Fin n → F, if c ∈ C then 1 else 0 := by
    have : C = ↑(Finset.univ.filter (fun c : Fin n → F => c ∈ C)) := by
      ext c; simp
    conv_lhs => rw [this]
    rw [Set.ncard_coe_finset, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [e1]
  rw [Finset.sum_comm, e2, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  by_cases hc : c ∈ C
  · simp only [hc, true_and, if_true, one_mul]
    rw [← hN c, Finset.card_filter]
  · simp [hc]

theorem OMA.rs_card_aux {F : Type} [Field F] [Fintype F] (n k : ℕ) (α : Fin n → F)
    (hα : Function.Injective α) (hk : k + 1 ≤ n) :
    Set.ncard (OMA.S_mo_181577.RS n k α) = Fintype.card F ^ (k + 1) := by
  classical
  let g : Polynomial.degreeLT F (k + 1) → (Fin n → F) := fun p i => (p : Polynomial F).eval (α i)
  have hg : Function.Injective g := by
    intro p q hpq
    have hdeg : ((p : Polynomial F) - q).degree < (Finset.univ.image α).card := by
      rw [Finset.card_image_of_injective _ hα, Finset.card_univ, Fintype.card_fin]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · have := Polynomial.mem_degreeLT.mp p.2
        exact lt_of_lt_of_le this (by exact_mod_cast hk)
      · have := Polynomial.mem_degreeLT.mp q.2
        exact lt_of_lt_of_le this (by exact_mod_cast hk)
    have h0 := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (Finset.univ.image α) hdeg ?_
    · exact Subtype.ext (sub_eq_zero.mp h0)
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have := congrFun hpq i
      simp only [g] at this
      simp [this]
  have hrange : OMA.S_mo_181577.RS n k α = Set.range g := by
    ext c
    constructor
    · rintro ⟨p, hp, hc⟩
      exact ⟨⟨p, Polynomial.mem_degreeLT.mpr (by exact_mod_cast hp)⟩, funext (fun i => (hc i).symm)⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p, by exact_mod_cast Polynomial.mem_degreeLT.mp p.2, fun i => rfl⟩
  rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hg, Set.ncard_univ]
  rw [Nat.card_congr (Polynomial.degreeLTEquiv F (k + 1)).toEquiv]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_181577.main := by
  intro F _ _ _ n k e α hα hk
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcard := OMA.rs_card_aux n k α hα hk
  constructor
  · have h := OMA.double_count_aux n (OMA.S_mo_181577.RS n k α)
      (fun c r => hammingDist c r ≤ e)
      (∑ i ∈ Finset.range (e + 1), n.choose i * (Fintype.card F - 1) ^ i)
      (fun c => OMA.ball_card_aux n e c)
    rw [hcard] at h
    have h' := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast [Nat.cast_sub hq] at h'
    rw [h']
  · have h := OMA.double_count_aux n (OMA.S_mo_181577.RS n k α)
      (fun c r => hammingDist c r = e) (n.choose e * (Fintype.card F - 1) ^ e)
      (fun c => OMA.sphere_card_aux n e c)
    rw [hcard] at h
    have h' := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast [Nat.cast_sub hq] at h'
    rw [h']
