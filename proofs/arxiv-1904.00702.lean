import OMAStatements.S_arxiv_1904_00702

open Polynomial

lemma OMA.hajos_card_X_mul (G : ℂ[X]) : G.support.card ≤ (X * G).support.card := by
  have h : G.support.image (fun n => n + 1) ⊆ (X * G).support := by
    intro m hm
    simp only [Finset.mem_image, mem_support_iff] at hm
    obtain ⟨n, hn, rfl⟩ := hm
    rw [mem_support_iff, coeff_X_mul]
    exact hn
  calc G.support.card = (G.support.image (fun n => n + 1)).card :=
        (Finset.card_image_of_injective _ (fun a b h => by simpa using h)).symm
    _ ≤ _ := Finset.card_le_card h

lemma OMA.hajos_card_deriv (F : ℂ[X]) (h0 : F.coeff 0 ≠ 0) :
    (derivative F).support.card + 1 ≤ F.support.card := by
  have h : (derivative F).support.image (fun n => n + 1) ⊆ F.support.erase 0 := by
    intro m hm
    simp only [Finset.mem_image, mem_support_iff] at hm
    obtain ⟨n, hn, rfl⟩ := hm
    rw [Finset.mem_erase, mem_support_iff]
    refine ⟨by omega, ?_⟩
    intro hc
    apply hn
    rw [coeff_derivative, hc, zero_mul]
  have h1 : (0 : ℕ) ∈ F.support := mem_support_iff.mpr h0
  have := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h),
    Finset.card_erase_of_mem h1] at this
  have : 0 < F.support.card := Finset.card_pos.mpr ⟨0, h1⟩
  omega

lemma OMA.hajos_gen (d : ℕ) : ∀ (F : ℂ[X]) (z : ℂ), F.natDegree ≤ d → F ≠ 0 → z ≠ 0 →
    F.rootMultiplicity z ≤ F.support.card - 1 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro F z hd hF hz
  by_cases hr : F.IsRoot z
  swap
  · rw [rootMultiplicity_eq_zero hr]; exact Nat.zero_le _
  by_cases h0 : F.coeff 0 = 0
  · have hFe : F = X * F.divX := by
      have := X_mul_divX_add F
      rw [h0, C_0, add_zero] at this
      exact this.symm
    have hG : F.divX ≠ 0 := by
      intro hc; apply hF; rw [hFe, hc, mul_zero]
    have hdeg : F.divX.natDegree < F.natDegree := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      have : F.natDegree ≠ 0 := by
        intro hc
        rw [natDegree_eq_zero] at hc
        obtain ⟨c, rfl⟩ := hc
        rw [coeff_C_zero] at h0
        exact hF (by rw [h0, C_0])
      omega
    have ihG := ih F.divX.natDegree (by omega) F.divX z le_rfl hG hz
    have hcard := OMA.hajos_card_X_mul F.divX
    rw [← hFe] at hcard
    have hm : F.rootMultiplicity z = F.divX.rootMultiplicity z := by
      conv_lhs => rw [hFe]
      rw [rootMultiplicity_mul (by rw [← hFe]; exact hF)]
      have : rootMultiplicity z (X : ℂ[X]) = 0 := by
        apply rootMultiplicity_eq_zero
        simpa using hz
      rw [this, zero_add]
    omega
  · have hD : derivative F ≠ 0 := by
      intro hc
      have := derivative_eq_zero.mp hc
      rw [natDegree_eq_zero] at this
      obtain ⟨c, rfl⟩ := this
      simp at hr
      exact hF (by rw [hr, C_0])
    have hdeg : (derivative F).natDegree < F.natDegree :=
      natDegree_derivative_lt (fun hc => hD (by
        rw [natDegree_eq_zero] at hc
        obtain ⟨c, rfl⟩ := hc
        simp))
    have ihD := ih _ (by omega) (derivative F) z le_rfl hD hz
    rw [derivative_rootMultiplicity_of_root hr] at ihD
    have hcard := OMA.hajos_card_deriv F h0
    have hpos : 0 < F.rootMultiplicity z := (rootMultiplicity_pos hF).mpr hr
    have : 0 < (derivative F).support.card := Finset.card_pos.mpr (nonempty_support_iff.mpr hD)
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00702.main := by
  intro F z hF hz _
  exact OMA.hajos_gen F.natDegree F z le_rfl hF hz
