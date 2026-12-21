import OMAStatements.S_mo_46415
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_46415.main := by
  intro C _ _ A M B D a π j _ _ _ z
  have key : OMA.S_mo_46415.Realises a π j ↔
      ∃ s : D ⟶ cokernel a, s ≫ cokernel.desc a π z = j := by
    constructor
    · rintro ⟨N, n, q, hn, hq, hc, ⟨u, hu⟩, ⟨v, hv⟩⟩
      have hq' : IsColimit (CokernelCofork.ofπ q (kernel.condition q)) :=
        Abelian.epiIsCokernelOfKernel (KernelFork.ofι _ (kernel.condition q)) (kernelIsKernel q)
      have hw : kernel.ι q ≫ n ≫ cokernel.π a = 0 := by
        rw [← Category.assoc, ← hv, Category.assoc, cokernel.condition, comp_zero]
      obtain ⟨s, hs⟩ := CokernelCofork.IsColimit.desc' hq' (n ≫ cokernel.π a) hw
      refine ⟨s, ?_⟩
      rw [← cancel_epi q, ← Category.assoc]
      simp only [CokernelCofork.π_ofπ] at hs
      rw [hs, Category.assoc, cokernel.π_desc, hc]
    · rintro ⟨s, hs⟩
      have hsm : Mono s := by
        have : Mono (s ≫ cokernel.desc a π z) := by rw [hs]; infer_instance
        exact mono_of_mono s (cokernel.desc a π z)
      refine ⟨pullback (cokernel.π a) s, pullback.fst _ _, pullback.snd _ _, inferInstance,
        inferInstance, ?_, ?_, ?_⟩
      · rw [← cokernel.π_desc a π z, ← Category.assoc, pullback.condition, Category.assoc, hs]
      · exact ⟨pullback.lift a 0 (by rw [cokernel.condition, zero_comp]), pullback.lift_fst _ _ _⟩
      · have hl : IsLimit (KernelFork.ofι a (cokernel.condition a)) :=
          Abelian.monoIsKernelOfCokernel (CokernelCofork.ofπ _ (cokernel.condition a)) (cokernelIsCokernel a)
        have hw : (kernel.ι (pullback.snd (cokernel.π a) s) ≫ pullback.fst _ _) ≫
            cokernel.π a = 0 := by
          rw [Category.assoc, pullback.condition, ← Category.assoc, kernel.condition, zero_comp]
        obtain ⟨v, hv⟩ := KernelFork.IsLimit.lift' hl _ hw
        exact ⟨v, hv⟩
  refine ⟨key, ?_⟩
  intro H _ F _ _
  rw [key]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨F.map s, by rw [← F.map_comp, hs]⟩
  · rintro ⟨s, hs⟩
    refine ⟨F.preimage s, F.map_injective ?_⟩
    simp [hs]
