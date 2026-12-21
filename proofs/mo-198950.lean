import OMAStatements.S_mo_198950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_198950.main := by
  intro _ X hX ⟨S, ⟨e⟩, hS⟩
  classical
  have hinf : Infinite X := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    have := Fintype.ofFinite X
    obtain ⟨x, hx⟩ := hX (Finset.univ : Finset X).toList
    exact hx (by simp)
  -- injection S → Option (X × X)
  let g : S → Option (X × X) := fun A =>
    if h : ∃ x y, x ∈ A.1 ∧ y ∈ A.1 ∧ x ≠ y then some (h.choose, h.choose_spec.choose)
    else if h' : A.1.Nonempty then some (h'.some, h'.some) else none
  have ginj : Function.Injective g := by
    intro A B hAB
    by_contra hne
    have hne' : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    have hsub := hS A.1 A.2 B.1 B.2 hne'
    simp only [g] at hAB
    by_cases hA : ∃ x y, x ∈ A.1 ∧ y ∈ A.1 ∧ x ≠ y
    · by_cases hB : ∃ x y, x ∈ B.1 ∧ y ∈ B.1 ∧ x ≠ y
      · rw [dif_pos hA, dif_pos hB] at hAB
        simp only [Option.some.injEq, Prod.mk.injEq] at hAB
        obtain ⟨h1, h2⟩ := hAB
        have ha := hA.choose_spec.choose_spec
        have hb := hB.choose_spec.choose_spec
        have m1 : hA.choose ∈ B.1 := by rw [h1]; exact hb.1
        have m2 : hA.choose_spec.choose ∈ B.1 := by rw [h2]; exact hb.2.1
        exact ha.2.2 (hsub ⟨ha.1, m1⟩ ⟨ha.2.1, m2⟩)
      · rw [dif_pos hA, dif_neg hB] at hAB
        split_ifs at hAB with hB'
        simp only [Option.some.injEq, Prod.mk.injEq] at hAB
        have ha := hA.choose_spec.choose_spec
        obtain ⟨h1, h2⟩ := hAB
        exact ha.2.2 (h1.trans h2.symm)
    · by_cases hB : ∃ x y, x ∈ B.1 ∧ y ∈ B.1 ∧ x ≠ y
      · rw [dif_neg hA, dif_pos hB] at hAB
        split_ifs at hAB with hA'
        simp only [Option.some.injEq, Prod.mk.injEq] at hAB
        have hb := hB.choose_spec.choose_spec
        obtain ⟨h1, h2⟩ := hAB
        exact hb.2.2 (h1.symm.trans h2)
      · rw [dif_neg hA, dif_neg hB] at hAB
        push Not at hA hB
        by_cases hA' : A.1.Nonempty
        · by_cases hB' : B.1.Nonempty
          · rw [dif_pos hA', dif_pos hB'] at hAB
            simp only [Option.some.injEq, Prod.mk.injEq] at hAB
            apply hne'
            ext z
            constructor
            · intro hz
              have : z = hA'.some := hA z hA'.some hz hA'.some_mem
              rw [this, hAB.1]; exact hB'.some_mem
            · intro hz
              have : z = hB'.some := hB z hB'.some hz hB'.some_mem
              rw [this, ← hAB.1]; exact hA'.some_mem
          · rw [dif_pos hA', dif_neg hB'] at hAB
            exact Option.some_ne_none _ hAB
        · by_cases hB' : B.1.Nonempty
          · rw [dif_neg hA', dif_pos hB'] at hAB
            exact Option.some_ne_none _ hAB.symm
          · apply hne'
            rw [Set.not_nonempty_iff_eq_empty] at hA' hB'
            rw [hA', hB']
  have h1 : Cardinal.mk (Set X) ≤ Cardinal.mk (Option (X × X)) :=
    Cardinal.mk_le_of_injective (f := g ∘ e) (ginj.comp e.injective)
  have h2 : Cardinal.mk (Option (X × X)) = Cardinal.mk X := by
    rw [Cardinal.mk_option, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self
      (Cardinal.aleph0_le_mk X)]
    exact Cardinal.add_one_eq (Cardinal.aleph0_le_mk X)
  have h3 := Cardinal.cantor (Cardinal.mk X)
  rw [← Cardinal.mk_set] at h3
  exact absurd (h1.trans h2.le) (not_le.2 h3)
