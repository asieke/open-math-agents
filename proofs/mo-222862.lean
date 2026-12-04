import OMAStatements.S_mo_222862

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_222862.main := by
  intro f M hfPos hfMono _ t hfRight hMRight
  refine ⟨hfRight.rpow hMRight (.inl (hfPos t).ne'), ?_, ?_⟩
  · intro fLeft mLeft hfLeft hMLeft
    have hnear : Ioi (t - 1) ∈ 𝓝 t := Ioi_mem_nhds (sub_lt_self t zero_lt_one)
    have hbound : ∀ᶠ s in 𝓝[<] t, f (t - 1) ≤ f s := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hnear] with s hs
      exact hfMono (mem_Ioi.mp hs).le
    have hpos : 0 < fLeft := (hfPos (t - 1)).trans_le (ge_of_tendsto hfLeft hbound)
    exact tendsto_const_nhds.sub (hfLeft.rpow hMLeft (.inl hpos.ne'))
  · intro df dM hdf hdM
    exact hdf.rpow hdM (hfPos t)
