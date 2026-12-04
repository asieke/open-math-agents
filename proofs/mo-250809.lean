import OMAStatements.S_mo_250809

namespace OMA.S_mo_250809

lemma map_evalWord {A B : Type*} [Group A] [Group B] (f : A →* B)
    (x : ℕ → A) (w : List (ℕ × Bool)) :
    f (evalWord x w) = evalWord (fun i => f (x i)) w := by
  induction w with
  | nil => simp [evalWord]
  | cons letter tail ih =>
    obtain ⟨i, b⟩ := letter
    cases b <;> simp [evalWord, ih]

lemma continuous_evalWord {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (w : List (ℕ × Bool)) : Continuous (fun x : ℕ → B => evalWord x w) := by
  induction w with
  | nil => simpa [evalWord] using (continuous_const : Continuous (fun _ : ℕ → B => (1 : B)))
  | cons letter tail ih =>
    obtain ⟨i, b⟩ := letter
    have hi : Continuous (fun x : ℕ → B => x i) := continuous_apply i
    cases b with
    | false => exact hi.mul ih
    | true => exact hi.inv.mul ih

lemma image_wordValues_subset {A B : Type*} [Group A] [Group B] (f : A →* B)
    (words : Set (List (ℕ × Bool))) :
    f '' (wordValues words : Set A) ⊆ (wordValues words : Set B) := by
  rintro _ ⟨_, ⟨w, hw, x, rfl⟩, rfl⟩
  exact ⟨w, hw, fun i => f (x i), (map_evalWord f x w).symm⟩

lemma dense_map_verbal_closure {A B : Type*} [Group A] [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] (f : A →* B) (hf : DenseRange f)
    (words : Set (List (ℕ × Bool))) :
    ((Subgroup.closure (wordValues words : Set A)).map f).topologicalClosure =
      (Subgroup.closure (wordValues words : Set B)).topologicalClosure := by
  rw [f.map_closure]
  apply le_antisymm
  · exact Subgroup.topologicalClosure_mono (Subgroup.closure_mono (image_wordValues_subset f words))
  · apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_topologicalClosure _)
    apply (Subgroup.closure_le _).2
    rintro _ ⟨w, hw, x, rfl⟩
    let mapAssignments : (ℕ → A) → (ℕ → B) := fun y i => f (y i)
    have hdense : DenseRange mapAssignments := DenseRange.piMap (fun _ : ℕ => hf)
    have hmem : evalWord x w ∈ closure ((fun z : ℕ → B => evalWord z w) ''
        Set.range mapAssignments) :=
      (continuous_evalWord w).range_subset_closure_image_dense hdense ⟨x, rfl⟩
    change evalWord x w ∈ closure (↑(Subgroup.closure (f '' wordValues words)) : Set B)
    refine closure_mono ?_ hmem
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact Subgroup.subset_closure ⟨evalWord y w, ⟨w, hw, y, rfl⟩, map_evalWord f y w⟩

lemma map_verbal_closure_equiv {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (e : B ≃* B) (he : Continuous e) (hinv : Continuous e.symm)
    (words : Set (List (ℕ × Bool))) :
    ((Subgroup.closure (wordValues words : Set B)).topologicalClosure).map e.toMonoidHom =
      (Subgroup.closure (wordValues words : Set B)).topologicalClosure := by
  have hwords : e.toMonoidHom '' (wordValues words : Set B) = wordValues words := by
    refine Set.Subset.antisymm (image_wordValues_subset _ _) ?_
    intro g hg
    have hinv_mem : e.symm g ∈ (wordValues words : Set B) :=
      image_wordValues_subset e.symm.toMonoidHom words ⟨g, hg, rfl⟩
    exact ⟨e.symm g, hinv_mem, e.apply_symm_apply g⟩
  let h : B ≃ₜ B := ⟨e.toEquiv, he, hinv⟩
  apply SetLike.coe_injective
  rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe]
  change h '' closure (↑(Subgroup.closure (wordValues words : Set B)) : Set B) = _
  rw [h.image_closure]
  change closure (e.toMonoidHom '' (↑(Subgroup.closure (wordValues words : Set B)) : Set B)) = _
  rw [← Subgroup.coe_map, e.toMonoidHom.map_closure, hwords]

end OMA.S_mo_250809

open OMA.S_mo_250809 ProfiniteGrp.ProfiniteCompletion

theorem OMA.solution : type_of% @OMA.S_mo_250809.main := by
  intro G words
  have h : completedVerbal G words =
      (Subgroup.closure (wordValues words : Set (completion G))).topologicalClosure :=
    dense_map_verbal_closure (eta G).hom (denseRange (G := G)) words
  refine ⟨h, ?_⟩
  intro e he hinv
  rw [h]
  exact map_verbal_closure_equiv e he hinv words
