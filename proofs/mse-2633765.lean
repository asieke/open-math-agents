import OMAStatements.S_mse_2633765
import Mathlib

open Set Topology MeasureTheory

namespace OMA.P_mse_2633765

lemma countable_preconnected_subsingleton {M : Type*} [MetricSpace M] {S : Set M}
    (hS : IsPreconnected S) (hc : S.Countable) : S.Subsingleton := by
  intro a ha b hb
  by_contra hab
  have hd : 0 < dist a b := dist_pos.mpr hab
  have hT : IsPreconnected ((fun y => dist a y) '' S) :=
    hS.image _ (continuous_const.dist continuous_id).continuousOn
  have hsub : Icc 0 (dist a b) ⊆ (fun y => dist a y) '' S :=
    hT.Icc_subset ⟨a, ha, dist_self a⟩ ⟨b, hb, rfl⟩
  have h0 : volume ((fun y => dist a y) '' S) = 0 := (hc.image _).measure_zero _
  have h1 : volume (Icc 0 (dist a b)) = 0 := measure_mono_null hsub h0
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero] at h1
  linarith

end OMA.P_mse_2633765

open OMA.P_mse_2633765

theorem OMA.solution : type_of% @OMA.S_mse_2633765.main := by
  intro B M P ι _ _ _ X _ F hinj heval c hd
  constructor
  · intro hdisc
    refine ⟨inferInstance, fun i p => ⟨{p}, (isOpen_discrete {p}).mem_nhds rfl, ?_⟩⟩
    rw [image_singleton]
    exact countable_singleton _
  · rintro ⟨hlc, hcount⟩
    -- each Φ_i is locally constant
    have hloc : ∀ i, IsLocallyConstant (fun q => (F q).comp (c i)) := by
      intro i
      rw [IsLocallyConstant.iff_eventually_eq]
      intro p
      obtain ⟨U, hU, hUc⟩ := hcount i p
      obtain ⟨W, ⟨hWo, hpW, hWc⟩, hWU⟩ :=
        (LocallyConnectedSpace.open_connected_basis p).mem_iff.mp hU
      filter_upwards [hWo.mem_nhds hpW] with q hq
      ext x
      have hS : IsPreconnected ((fun r => F r (c i x)) '' W) :=
        hWc.isPreconnected.image _ (heval _).continuousOn
      have hSc : ((fun r => F r (c i x)) '' W).Countable := by
        refine ((hUc.image (fun φ : ContinuousMap (X i) M => φ x))).mono ?_
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨(F r).comp (c i), ⟨r, hWU hr, rfl⟩, rfl⟩
      exact countable_preconnected_subsingleton hS hSc ⟨q, hq, rfl⟩ ⟨p, hpW, rfl⟩
    rw [discreteTopology_iff_isOpen_singleton]
    intro p
    have heq : connectedComponent p = {p} := by
      apply Subset.antisymm
      · intro q hq
        apply hinj
        apply ContinuousMap.ext
        intro b
        have := (F q).continuous.ext_on hd (F p).continuous ?_
        · exact congrFun this b
        · rintro _ hb
          obtain ⟨i, hi⟩ := mem_iUnion.mp hb
          obtain ⟨x, rfl⟩ := hi
          have h := (hloc i).apply_eq_of_isPreconnected isPreconnected_connectedComponent hq
            (mem_connectedComponent)
          exact congrArg (fun φ : ContinuousMap (X i) M => φ x) h
      · rintro _ rfl
        exact mem_connectedComponent
    rw [← heq]
    exact isOpen_connectedComponent
