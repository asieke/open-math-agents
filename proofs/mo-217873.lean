import OMAStatements.S_mo_217873

theorem OMA.solution : type_of% @OMA.S_mo_217873.main := by
  intro X _ _ _ Y _ I r hr _ hsep hfin
  let F : X → (I → Y) := fun x i => r i x
  have hF : Continuous F := continuous_pi hr
  have hinj : Function.Injective F := fun x z h => hsep x z (fun i => congrFun h i)
  have hclosed : IsClosed (Set.range F) := (isCompact_range hF).isClosed
  have hdense : ∀ f : I → Y, f ∈ closure (Set.range F) := by
    intro f
    choose g hg using fun s : Finset I => hfin s f
    apply mem_closure_of_tendsto (f := fun s => F (g s)) (b := Filter.atTop)
    · rw [tendsto_pi_nhds]
      intro i
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [Filter.eventually_ge_atTop ({i} : Finset I)] with s hs
      exact hg s i (hs (Finset.mem_singleton_self i))
    · exact Filter.Eventually.of_forall (fun s => ⟨g s, rfl⟩)
  have hsurj : Function.Surjective F := by
    intro f
    have := hdense f
    rw [hclosed.closure_eq] at this
    exact this
  exact ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩)⟩
