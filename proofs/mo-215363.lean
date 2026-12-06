import OMAStatements.S_mo_215363

theorem OMA.solution : type_of% @OMA.S_mo_215363.main := by
  intro V _ _ _ _ _ _ _ κ ⟨D, hD, hκ⟩
  have h : ∀ x : V, ∃ s : ℕ → D, Filter.Tendsto (fun n => (s n : V)) Filter.atTop (nhds x) := by
    intro x
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hD x)
    exact ⟨fun n => ⟨u n, hu n⟩, hlim⟩
  choose s hs using h
  have hinj : Function.Injective s := by
    intro x y hxy
    have := hs y
    rw [← hxy] at this
    exact tendsto_nhds_unique (hs x) this
  calc Cardinal.mk V ≤ Cardinal.mk (ℕ → D) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.mk D ^ Cardinal.aleph0 := by simp
    _ ≤ κ ^ Cardinal.aleph0 := Cardinal.power_le_power_right hκ
