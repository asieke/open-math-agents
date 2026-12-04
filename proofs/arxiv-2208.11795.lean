import OMAStatements.S_arxiv_2208_11795

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11795.main := by
  intro X _ _ μ _ U V hU hV hUV hVU
  have closure_subset {A B : Set X} (hA : IsOpen A) (hAB : μ (A \ B) = 0) :
      closure A ⊆ closure B := by
    have hsubset : A \ closure B ⊆ A \ B :=
      fun _ hx => ⟨hx.1, fun hB => hx.2 (subset_closure hB)⟩
    have hempty : A \ closure B = ∅ :=
      (hA.sdiff isClosed_closure).eq_empty_of_measure_zero (measure_mono_null hsubset hAB)
    exact closure_minimal (Set.sdiff_eq_empty.mp hempty) isClosed_closure
  have hUopen : IsOpen U := hU ▸ isOpen_interior
  have hVopen : IsOpen V := hV ▸ isOpen_interior
  have hclosure : closure U = closure V :=
    Set.Subset.antisymm (closure_subset hUopen hUV) (closure_subset hVopen hVU)
  exact hU.symm.trans ((congrArg interior hclosure).trans hV)
