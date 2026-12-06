import OMAStatements.S_mo_221017
import Mathlib

open MeasureTheory

lemma OMA_pad_aux {X : Type} {ι : Type} [Fintype ι] (m : ℕ) (hm : Fintype.card ι ≤ m) (x0 : X)
    (z : ι → X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ (x : Fin m → X) (v : Fin m → ℝ), (∀ j, 0 ≤ v j) ∧
      ∀ {V : Type} [AddCommMonoid V] [Module ℝ V] (G : X → V),
        ∑ j, v j • G (x j) = ∑ i, w i • G (z i) := by
  classical
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
  refine ⟨Function.extend e z (fun _ => x0), Function.extend e w 0, ?_, ?_⟩
  · intro j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact hw i
    · rw [Function.extend_apply' _ _ _ h]
      simp
  · intro V _ _ G
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]
      simp [e.injective.extend_apply]
    · intro j _ hj
      have h : ¬ ∃ i, e i = j := by simpa using hj
      rw [Function.extend_apply' _ _ _ h]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_221017.main := by
  intro X _ _ _ _ k f g hf hg ⟨μ0, hμ0⟩
  classical
  let φ : X → (Fin (k+1) → ℝ) := fun x => Fin.snoc (fun i => g i x) (f x)
  have hφ : Continuous φ := by
    refine continuous_pi fun j => ?_
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [φ] using hf
    · simpa [φ] using hg i
  let S : Set ((Fin (k+2) → ℝ) × (Fin (k+2) → X)) := stdSimplex ℝ (Fin (k+2)) ×ˢ Set.univ
  let Φ : (Fin (k+2) → ℝ) × (Fin (k+2) → X) → (Fin (k+1) → ℝ) :=
    fun p => ∑ j, p.1 j • φ (p.2 j)
  let C := Φ '' S
  have hΦ : Continuous Φ := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply j).comp continuous_fst).smul
      (hφ.comp ((continuous_apply j).comp continuous_snd))
  have hCc : IsCompact C := ((isCompact_stdSimplex ℝ (Fin (k+2))).prod isCompact_univ).image hΦ
  have hCeq : C = convexHull ℝ (Set.range φ) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨w, x⟩, ⟨hw, -⟩, rfl⟩
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self _))
    · intro p hp
      obtain ⟨ι, _, z, w, hz, hai, hwpos, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hp
      have hz' : ∀ i, ∃ x, φ x = z i := fun i => hz (Set.mem_range_self i)
      choose z' hz' using hz'
      have hcard : Fintype.card ι ≤ k + 2 := by
        have h1 := hai.card_le_finrank_succ
        have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
        simp at h2
        omega
      have hne : Nonempty ι := by
        by_contra h
        rw [not_nonempty_iff] at h
        simp at hw1
      obtain ⟨x, v, hv, hG⟩ := OMA_pad_aux (k+2) hcard (z' (Classical.arbitrary ι)) z' w
        (fun i => (hwpos i).le)
      refine ⟨(v, x), ⟨⟨hv, ?_⟩, Set.mem_univ _⟩, ?_⟩
      · have := hG (V := ℝ) (fun _ => 1)
        simpa [hw1] using this
      · simp only [Φ]
        rw [hG φ, ← hwz]
        simp [hz']
  let F := C ∩ {p | ∀ i : Fin k, p (Fin.castSucc i) ≤ 0}
  have hFc : IsCompact F := by
    refine hCc.inter_right ?_
    have : {p : Fin (k+1) → ℝ | ∀ i : Fin k, p (Fin.castSucc i) ≤ 0} =
        ⋂ i : Fin k, {p | p (Fin.castSucc i) ≤ 0} := by ext; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply _) continuous_const
  have hmem : ∀ μ, OMA.S_mo_221017.feasible X k g μ → (∫ x, φ x ∂μ) ∈ F := by
    rintro μ ⟨hμ, hgμ⟩
    have hint : ∀ j, Integrable (fun x => φ x j) μ := fun j =>
      ((continuous_apply j).comp hφ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine ⟨?_, ?_⟩
    · rw [hCeq]
      refine (convex_convexHull ℝ _).integral_mem ?_ ?_ (Integrable.of_eval hint)
      · rw [← hCeq]; exact hCc.isClosed
      · exact Filter.Eventually.of_forall fun x => subset_convexHull ℝ _ (Set.mem_range_self x)
    · intro i
      show (∫ x, φ x ∂μ) (Fin.castSucc i) ≤ 0
      rw [eval_integral hint]
      simpa [φ] using hgμ i
  obtain ⟨p, hpF, hpmin⟩ := hFc.exists_isMinOn ⟨_, hmem μ0 hμ0⟩
    (continuous_apply (Fin.last k)).continuousOn
  have hpC : p ∈ convexHull ℝ (Set.range φ) := hCeq ▸ hpF.1
  obtain ⟨ι, _, z, w, hz, hai, hwpos, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hpC
  have hz' : ∀ i, ∃ x, φ x = z i := fun i => hz (Set.mem_range_self i)
  choose z' hz' using hz'
  have hcard2 : Fintype.card ι ≤ k + 2 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    simp at h2
    omega
  have hcard : Fintype.card ι ≤ k + 1 := by
    by_contra hc
    have hc2 : Fintype.card ι = k + 2 := by omega
    have htop : affineSpan ℝ (Set.range z) = ⊤ :=
      hai.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hc2])
    let e : Fin (k+1) → ℝ := Pi.single (Fin.last k) 1
    have hq : p - e ∈ affineSpan ℝ (Set.range z) := by rw [htop]; exact AffineSubspace.mem_top _ _ _
    obtain ⟨a, ha1, hqa⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hq
    rw [Finset.affineCombination_eq_linear_combination _ _ _ ha1] at hqa
    have hev : ∀ᶠ t in nhds (0:ℝ), ∀ i, 0 < (1 - t) * w i + t * a i := by
      refine Filter.eventually_all.2 fun i => ?_
      have hc : Continuous fun t : ℝ => (1 - t) * w i + t * a i := by fun_prop
      exact (hc.tendsto 0).eventually (lt_mem_nhds (by simpa using hwpos i))
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
    set t := ε / 2 with ht
    have ht0 : 0 < t := by positivity
    have htP := hεP (y := t) (by rw [Real.dist_eq]; rw [abs_of_pos (by simpa using ht0)]; linarith)
    have hsum : ∑ i, ((1 - t) * w i + t * a i) • z i = p - t • e := by
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hwz, ← hqa]
      module
    have hmemF : p - t • e ∈ F := by
      refine ⟨?_, ?_⟩
      · rw [hCeq, ← hsum]
        refine (convex_convexHull ℝ _).sum_mem (fun i _ => (htP i).le) ?_
          (fun i _ => subset_convexHull ℝ _ (hz (Set.mem_range_self i)))
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, ha1]
      · intro i
        have := hpF.2 i
        simpa [e, Fin.castSucc_ne_last] using this
    have := hpmin hmemF
    simp [e] at this
    linarith
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  obtain ⟨x, v, hv, hG⟩ := OMA_pad_aux (k+1) hcard (z' (Classical.arbitrary ι)) z' w
    (fun i => (hwpos i).le)
  have hvec : ∑ j, v j • φ (x j) = p := by rw [hG φ, ← hwz]; simp [hz']
  refine ⟨x, v, hv, ?_, ?_, ?_⟩
  · have := hG (V := ℝ) (fun _ => 1)
    simpa [hw1] using this
  · intro i
    have h1 := congrFun hvec (Fin.castSucc i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, φ, Fin.snoc_castSucc] at h1
    rw [h1]; exact hpF.2 i
  · intro μ hμ
    have h1 := congrFun hvec (Fin.last k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, φ, Fin.snoc_last] at h1
    rw [h1]
    have h2 := hpmin (hmem μ hμ)
    have h3 : (∫ x, φ x ∂μ) (Fin.last k) = ∫ x, f x ∂μ := by
      have := hμ.1
      rw [eval_integral]
      · simp [φ]
      · exact fun j => ((continuous_apply j).comp hφ).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    simpa [h3] using h2
