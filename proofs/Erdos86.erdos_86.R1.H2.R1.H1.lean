import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1

/-! Enumerate the endpoints of a finite family of pairwise disjoint loopless edges. -/

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1.H1 := by
  classical
  intro V M hloop hdisj
  let edge : Fin M.card ≃ ↥M := M.equivFin.symm
  let pick (b : Bool) (i : Fin M.card) : V :=
    if b then (edge i).val.1 else (edge i).val.2
  have hmem (b : Bool) (i : Fin M.card) :
      pick b i ∈ ({(edge i).val.1, (edge i).val.2} : Set V) := by
    cases b <;> simp [pick]
  refine ⟨fun i => (edge i).val.1, fun i => (edge i).val.2, ?_, fun i => (edge i).property⟩
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  change pick a i = pick b j at h
  have hij : i = j := by
    by_contra hne
    have hd := hdisj _ (edge i).property _ (edge j).property
      (fun he => hne (edge.injective (Subtype.ext he)))
    exact Set.disjoint_left.mp hd (hmem a i) (h.symm ▸ hmem b j)
  subst j
  have hn := hloop _ (edge i).property
  cases a <;> cases b
  · rfl
  · exact (hn h.symm).elim
  · exact (hn h).elim
  · rfl
