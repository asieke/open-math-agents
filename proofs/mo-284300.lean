import OMAStatements.S_mo_284300

open OMA.S_mo_284300
theorem OMA.solution : type_of% @OMA.S_mo_284300.main := by
  intro n d m hn hnm hmd H hinj hrk
  classical
  set S : Finset (V n) := (Finset.univ : Finset (V n)).erase 0 with hS
  set A : Finset (V n) := S.filter (fun x => mult H x ∈ Finset.Icc m d) with hA
  have hmult : ∀ x, mult H x = (Finset.univ.filter fun i => x ∈ H i).card := by
    intro x; unfold mult; congr
  have hsum1 : ∑ k ∈ Finset.Icc m d, t H k = A.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := mult H) (s := A) (t := Finset.Icc m d)
      (fun x hx => (Finset.mem_filter.mp hx).2)]
    apply Finset.sum_congr rfl
    intro k hk
    unfold t
    congr 1
    ext x
    simp only [hA, hS, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hk⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  have hcard : ∀ i, (S.filter (fun x => x ∈ H i)).card = 2^n - 1 := by
    intro i
    have h1 : (Finset.univ.filter (fun x : V n => x ∈ H i)).card = 2^n := by
      have := Module.card_eq_pow_finrank (K := ZMod 2) (V := H i)
      rw [hrk i] at this
      simp only [ZMod.card] at this
      rw [← this]
      rw [← Fintype.card_subtype]
    have h2 : S.filter (fun x => x ∈ H i) = (Finset.univ.filter (fun x : V n => x ∈ H i)).erase 0 := by
      ext x; simp [hS]
    rw [h2, Finset.card_erase_of_mem (by simp), h1]
  have htot : ∑ x ∈ S, mult H x = d * (2^n - 1) := by
    simp_rw [hmult, Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ i : Fin d, ∑ x ∈ S, (if x ∈ H i then 1 else 0) = 2^n - 1 := by
      intro i
      rw [← Finset.card_filter]; exact hcard i
    simp [this]
  rw [hsum1]
  calc m * A.card = ∑ x ∈ A, m := by simp [mul_comm]
    _ ≤ ∑ x ∈ A, mult H x := Finset.sum_le_sum (fun x hx => (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).2).1)
    _ ≤ ∑ x ∈ S, mult H x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := htot
