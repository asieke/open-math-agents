import OMAStatements.S_arxiv_2606_26802

open OMA.S_arxiv_2606_26802

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_26802.main := by
  intro r d u hu hnondegenerate
  let fiber (a : Fin r) := Finset.univ.filter (fun i => u i = a)
  have mem_fiber (a : Fin r) (i : Fin (r + d)) : i ∈ fiber a ↔ u i = a := by
    simp [fiber]
  have fiber_nonempty (a : Fin r) : (fiber a).Nonempty := by
    obtain ⟨i, hi⟩ := hu a
    exact ⟨i, (mem_fiber a i).2 hi⟩
  let first (a : Fin r) := (fiber a).min' (fiber_nonempty a)
  have first_label (a : Fin r) : u (first a) = a :=
    (mem_fiber a (first a)).1 (Finset.min'_mem _ _)
  have first_le (a : Fin r) (i : Fin (r + d)) (hi : u i = a) : first a ≤ i :=
    Finset.min'_le _ _ ((mem_fiber a i).2 hi)
  have first_injective : Function.Injective first := by
    intro a b h
    simpa only [first_label] using congrArg u h
  let indices := Finset.univ.image first
  have indices_card : indices.card = r := by
    simp [indices, Finset.card_image_of_injective _ first_injective]
  let labelToIndex : Fin r ≃ ↥indices :=
    { toFun := fun a => ⟨first a, Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩⟩
      invFun := fun i => u i.val
      left_inv := first_label
      right_inv := by
        intro i
        obtain ⟨a, _, ha⟩ := Finset.mem_image.1 i.property
        apply Subtype.ext
        change first (u i.val) = i.val
        rw [← ha, first_label] }
  let sorted := indices.orderIsoOfFin indices_card
  let σ : Equiv.Perm (Fin r) := labelToIndex.trans sorted.symm.toEquiv
  have sorted_first (a : Fin r) : (sorted a).val = first (σ.symm a) := by
    change (sorted a).val = (labelToIndex (labelToIndex.symm (sorted a))).val
    rw [labelToIndex.apply_symm_apply]
  refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨fun a => (sorted a).val, sorted.strictMono, ?_, ?_⟩
    · intro a
      change σ (u (sorted a).val) = a
      rw [sorted_first, first_label, σ.apply_symm_apply]
    · intro a i hi
      change (sorted a).val ≤ i
      rw [sorted_first]
      apply first_le
      apply σ.injective
      simpa only [Function.comp_apply, σ.apply_symm_apply] using hi
  · intro i j hij heq
    exact hnondegenerate i j hij (σ.injective heq)
  · intro τ hτ
    obtain ⟨g, hg, g_label, g_le⟩ := hτ.1
    have g_first (a : Fin r) : g a = first (τ.symm a) := by
      apply le_antisymm
      · apply g_le a
        change τ (u (first (τ.symm a))) = a
        rw [first_label, τ.apply_symm_apply]
      · apply first_le
        apply τ.injective
        simpa only [Function.comp_apply, τ.apply_symm_apply] using g_label a
    have comparison : StrictMono (fun a => σ (τ.symm a)) := by
      intro a b hab
      apply sorted.symm.strictMono
      change first (τ.symm a) < first (τ.symm b)
      rw [← g_first, ← g_first]
      exact hg hab
    apply Equiv.ext
    intro a
    have ha := congrFun comparison.eq_id (τ a)
    simpa only [Function.id_def, τ.symm_apply_apply] using ha.symm
