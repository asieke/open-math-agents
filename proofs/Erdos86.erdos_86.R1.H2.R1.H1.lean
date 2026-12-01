import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1.H1 := by
  classical
  intro V M hloop hdisj
  let edge := M.equivFin.symm
  refine ⟨fun i => (edge i).val.1, fun i => (edge i).val.2, ?_, fun i => (edge i).property⟩
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  by_cases hij : i = j
  · subst j
    have hn := hloop _ (edge i).property
    cases a <;> cases b
    · rfl
    · exact (hn h.symm).elim
    · exact (hn h).elim
    · rfl
  · have hd := hdisj _ (edge i).property _ (edge j).property
      (fun he => hij (edge.injective (Subtype.ext he)))
    cases a <;> cases b <;> simp_all
