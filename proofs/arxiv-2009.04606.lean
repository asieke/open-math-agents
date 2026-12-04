import OMAStatements.S_arxiv_2009_04606

open scoped ENat SimpleGraph

namespace OMA.S_arxiv_2009_04606

open SimpleGraph

theorem turanGraph_colorable_of_pos {n r : ℕ} (hr : 0 < r) :
    (turanGraph n r).Colorable r := by
  refine ⟨Coloring.mk (fun v => ⟨v.val % r, Nat.mod_lt _ hr⟩) ?_⟩
  intro u v huv heq
  exact turanGraph_adj.mp huv (congrArg Fin.val heq)

theorem colorable_isContained_turanGraph {n r : ℕ} {H : SimpleGraph (Fin n)}
    (h : H.Colorable r) : H ⊑ turanGraph (r * n) r := by
  obtain ⟨C⟩ := h
  have hcopy : H ⊑ completeEquipartiteGraph r n := by
    refine ⟨⟨⟨fun v => (C v, v), ?_⟩, ?_⟩⟩
    · intro u v huv
      exact completeEquipartiteGraph_adj.mpr (C.valid huv)
    · intro u v huv
      exact congrArg Prod.snd huv
  exact hcopy.trans completeEquipartiteGraph.turanGraph.isContained

theorem admissible_iff_add_one_le_inf {F : Set FiniteGraph} {r : ℕ} (hr : 0 < r) :
    admissible F r ↔
      (r : ℕ∞) + 1 ≤ sInf ((fun H : FiniteGraph => H.2.chromaticNumber) '' F) := by
  rw [le_sInf_iff]
  constructor
  · intro hadm c hc
    obtain ⟨H, hH, rfl⟩ := hc
    apply ENat.natCast_add_one_le_iff.mpr
    apply lt_of_not_ge
    intro hχ
    have hcopy := colorable_isContained_turanGraph (chromaticNumber_le_iff_colorable.mp hχ)
    obtain ⟨G, hT, hfree⟩ := hadm (r * H.1)
    exact hfree H hH (hcopy.trans hT)
  · intro h n
    refine ⟨turanGraph n r, IsContained.rfl, ?_⟩
    intro H hH hcopy
    obtain ⟨f⟩ := hcopy
    have hχ := ((turanGraph_colorable_of_pos hr).of_hom f.toHom).chromaticNumber_le
    have hlt := ENat.natCast_add_one_le_iff.mp (h _ ⟨H, hH, rfl⟩)
    exact hlt.not_ge hχ

end OMA.S_arxiv_2009_04606

open OMA.S_arxiv_2009_04606

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04606.main := by
  intro F
  let ranks : Set ℕ∞ := {r | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ admissible F k}
  let values : Set ℕ∞ := (fun G : FiniteGraph => G.2.chromaticNumber) '' F
  change sSup ranks + 1 = max (sInf values) 1
  have hzero : 0 ∈ ranks := Or.inl rfl
  have hone : (1 : ℕ∞) ≤ sSup ranks + 1 := by
    simp
  refine le_antisymm ?_ (max_le ?_ hone)
  · rw [ENat.sSup_add ⟨0, hzero⟩]
    refine iSup₂_le ?_
    intro x hx
    change x = 0 ∨ ∃ k : ℕ, 0 < k ∧ x = k ∧ admissible F k at hx
    rcases hx with h | ⟨k, hk, rfl, ha⟩
    · simp [h]
    · exact ((admissible_iff_add_one_le_inf hk).mp ha).trans (le_max_left _ _)
  · refine ENat.forall_natCast_le_iff_le.mp ?_
    intro n hn
    cases n with
    | zero => simp
    | succ k =>
      have hk : (k : ℕ∞) ∈ ranks := by
        rcases k.eq_zero_or_pos with rfl | hk
        · exact hzero
        · refine Or.inr ⟨k, hk, rfl, (admissible_iff_add_one_le_inf hk).mpr ?_⟩
          simpa only [Nat.cast_succ] using hn
      simpa only [Nat.cast_succ] using add_le_add_left (le_sSup hk) (1 : ℕ∞)
