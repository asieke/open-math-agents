import OMAStatements.S_mo_291032

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_291032.main := by
  intro X _ μ H _ _ _ _ _ _ F
  let S : Submodule ℂ (Lp H 2 μ) :=
    { carrier := {f | ∀ᵐ x ∂μ, F.P x (f x) = f x}
      add_mem' := by
        intro f g hf hg
        filter_upwards [hf, hg, Lp.coeFn_add f g] with x h1 h2 h3
        rw [h3]
        simp only [Pi.add_apply, map_add, h1, h2]
      zero_mem' := by
        filter_upwards [Lp.coeFn_zero H 2 μ] with x h
        show F.P x ((0 : Lp H 2 μ) x) = (0 : Lp H 2 μ) x
        rw [h]
        simp
      smul_mem' := by
        intro c f hf
        filter_upwards [hf, Lp.coeFn_smul c f] with x h1 h2
        rw [h2]
        simp only [Pi.smul_apply, map_smul, h1] }
  refine ⟨S, ?_, fun f => Iff.rfl, fun f g => ?_⟩
  · apply isClosed_of_closure_subset
    intro f hf
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hf
    have hm := tendstoInMeasure_of_tendsto_Lp (p := 2) hlim
    obtain ⟨ns, -, hae⟩ := hm.exists_seq_tendsto_ae
    have hall : ∀ᵐ x ∂μ, ∀ i, F.P x (u i x) = u i x :=
      ae_all_iff.mpr (fun i => hu i)
    show ∀ᵐ x ∂μ, F.P x (f x) = f x
    filter_upwards [hae, hall] with x h1 h2
    have h3 : Filter.Tendsto (fun i => F.P x (u (ns i) x)) Filter.atTop
        (nhds (F.P x (f x))) := ((F.P x).continuous.tendsto _).comp h1
    have h4 : Filter.Tendsto (fun i => F.P x (u (ns i) x)) Filter.atTop
        (nhds (f x)) := by
      simp only [h2]; exact h1
    exact tendsto_nhds_unique h3 h4
  · exact L2.inner_def (f : Lp H 2 μ) (g : Lp H 2 μ)
