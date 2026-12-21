import OMAStatements.S_mo_270815
import Mathlib

open OMA.S_mo_270815 Metric Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_270815.main := by
  have hn : ∀ z : ℂ, z ≠ 0 → ‖(‖z‖⁻¹ • z)‖ = 1 := fun z hz => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  refine ⟨{ }, isOpen_compl_singleton, dense_compl_singleton 0, by simp [TopLayer],
    isCompact_sphere 0 1, closedBall_mem_nhds _ one_pos, ?_, ?_⟩
  · refine ⟨{
      toFun := fun z => (⟨‖(z : ℂ)‖⁻¹ • (z : ℂ), by simpa using hn z z.2⟩,
        ⟨‖(z : ℂ)‖, norm_pos_iff.mpr z.2⟩)
      invFun := fun p => ⟨(p.2 : ℝ) • (p.1 : ℂ), by
        have h1 : ‖(p.1 : ℂ)‖ = 1 := by simpa using p.1.2
        have h2 : (0 : ℝ) < p.2 := p.2.2
        show _ ∉ ({0} : Set ℂ)
        simp only [mem_singleton_iff, smul_eq_zero, not_or]
        exact ⟨h2.ne', fun h => by simp [h] at h1⟩⟩
      left_inv := fun z => by
        apply Subtype.ext
        simp only
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr z.2), one_smul]
      right_inv := fun p => by
        have h1 : ‖(p.1 : ℂ)‖ = 1 := by simpa using p.1.2
        have h2 : (0 : ℝ) < p.2 := p.2.2
        have hnorm : ‖(p.2 : ℝ) • (p.1 : ℂ)‖ = p.2 := by
          rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos h2]
        ext
        · simp only
          rw [hnorm, smul_smul, inv_mul_cancel₀ h2.ne', one_smul]
        · simp only
          exact hnorm
      continuous_toFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
        · exact ((continuous_subtype_val.norm).inv₀ fun z => norm_ne_zero_iff.mpr z.2).smul
            continuous_subtype_val
        · exact continuous_subtype_val.norm
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtype_val.comp continuous_snd).smul
          (continuous_subtype_val.comp continuous_fst) }⟩
  · let p : Cylinder → ↥Disk := fun a => ⟨a.2.val • a.1.val, by
      have h1 : ‖(a.1 : ℂ)‖ = 1 := by simpa using a.1.2
      have h2 := a.2.2
      show _ ∈ closedBall (0 : ℂ) 1
      rw [mem_closedBall_zero_iff, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_nonneg h2.1]
      exact h2.2⟩
    have hnorm : ∀ a : Cylinder, ‖(p a : ℂ)‖ = a.2.val := fun a => by
      have h1 : ‖(a.1 : ℂ)‖ = 1 := by simpa using a.1.2
      show ‖a.2.val • (a.1 : ℂ)‖ = _
      rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_nonneg a.2.2.1]
    have hcont : Continuous p := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst)
    have hsurj : Function.Surjective p := by
      rintro ⟨z, hz⟩
      have hz1 : ‖z‖ ≤ 1 := by simpa using hz
      by_cases h0 : z = 0
      · refine ⟨(⟨1, by simp⟩, ⟨0, by simp⟩), ?_⟩
        apply Subtype.ext
        simp [p, h0]
      · refine ⟨(⟨‖z‖⁻¹ • z, by simpa using hn z h0⟩, ⟨‖z‖, norm_nonneg _, hz1⟩), ?_⟩
        apply Subtype.ext
        show ‖z‖ • ‖z‖⁻¹ • z = z
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
    refine ⟨p, ?_, fun a => rfl, fun a => ?_, fun a b => ?_⟩
    · exact (hcont.isClosedMap).isQuotientMap hcont hsurj
    · constructor
      · intro h
        have := hnorm a
        rw [h, norm_zero] at this
        exact this.symm
      · intro h
        show a.2.val • (a.1 : ℂ) = 0
        rw [h, zero_smul]
    · constructor
      · intro h
        have ht : a.2.val = b.2.val := by rw [← hnorm a, ← hnorm b, h]
        by_cases h0 : a.2.val = 0
        · exact Or.inr ⟨h0, ht ▸ h0⟩
        · left
          have hv : a.2.val • (a.1 : ℂ) = b.2.val • (b.1 : ℂ) := congrArg Subtype.val h
          rw [← ht] at hv
          have hu : (a.1 : ℂ) = b.1 := smul_right_injective ℂ h0 hv
          exact Prod.ext (Subtype.ext hu) (Subtype.ext ht)
      · rintro (rfl | ⟨ha, hb⟩)
        · rfl
        · apply Subtype.ext
          show a.2.val • (a.1 : ℂ) = b.2.val • (b.1 : ℂ)
          rw [ha, hb, zero_smul, zero_smul]
