import OMAStatements.S_mo_216313

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_216313.main := by
  intro Ω E _ μ _ _ _ _ _ u Sol hu h1 h2 h3
  -- pathwise: every subsequence has a further subsequence converging to the unique solution
  have key : ∀ᵐ w ∂μ, ∃ x, Sol w x ∧ Tendsto (fun n => u n w) atTop (𝓝 x) := by
    filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
    obtain ⟨r, hr, x, hx⟩ := hw1 id strictMono_id
    have hSx : Sol w x := hw2 r x hr hx
    refine ⟨x, hSx, ?_⟩
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨φ, hφ, hnsφ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨r', hr', y, hy⟩ := hw1 (ns ∘ φ) hnsφ
    have hSy : Sol w y := hw2 (fun n => ns (φ (r' n))) y (hnsφ.comp hr') hy
    have hyx : y = x := hw3 y x hSy hSx
    subst hyx
    exact ⟨fun n => φ (r' n), hy⟩
  classical
  let U : Ω → E := fun w =>
    if h : ∃ x, Sol w x ∧ Tendsto (fun n => u n w) atTop (𝓝 x) then h.choose
    else Classical.arbitrary E
  have hU : ∀ᵐ w ∂μ, Sol w (U w) ∧ Tendsto (fun n => u n w) atTop (𝓝 (U w)) := by
    filter_upwards [key] with w hw
    have hUw : U w = hw.choose := dif_pos hw
    rw [hUw]
    exact hw.choose_spec
  refine ⟨U, ?_, hU⟩
  exact aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hu n).aemeasurable)
    (hU.mono fun w hw => hw.2)
