import OMAStatements.S_mo_477574

namespace OMA.S_mo_477574
open MeasureTheory ProbabilityTheory
open scoped ENNReal

def M1 : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ a.val / 2 = b.val / 2
  symm := ⟨fun a b (h : a ≠ b ∧ _) => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun a (h : a ≠ a ∧ _) => h.1 rfl⟩

def M2 : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ a.val % 2 = b.val % 2
  symm := ⟨fun a b (h : a ≠ b ∧ _) => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun a (h : a ≠ a ∧ _) => h.1 rfl⟩

instance : DecidableRel M1.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ a.val / 2 = b.val / 2))
instance : DecidableRel M2.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ a.val % 2 = b.val % 2))

lemma deg1 (v : Fin 4) : graphDegree M1 v = 1 := by
  unfold graphDegree
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  revert v; decide +kernel

lemma deg2 (v : Fin 4) : graphDegree M2 v = 1 := by
  unfold graphDegree
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  revert v; decide +kernel

lemma M12 : M1 ≠ M2 := by
  intro h
  have : M1.Adj 0 1 := by decide
  rw [h] at this
  revert this; decide

lemma poi : poissonMeasure 1 {1} + (1 / 2 : ℝ≥0∞) < 1 := by
  rw [poissonMeasure_singleton]
  have h2 : (2:ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  have hlt : Real.exp (-1) < 1/2 := by
    rw [Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have : ENNReal.ofReal (Real.exp (-((1:NNReal):ℝ)) * ((1:NNReal):ℝ) ^ 1 / (Nat.factorial 1 : ℝ)) + 1/2
      = ENNReal.ofReal (Real.exp (-1) + 1/2) := by
    rw [ENNReal.ofReal_add (Real.exp_pos _).le (by norm_num)]
    simp
  rw [this, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  linarith

end OMA.S_mo_477574

theorem OMA.solution : type_of% @OMA.S_mo_477574.main := by
  classical
  let S : Finset (SimpleGraph (Fin 4)) := {OMA.S_mo_477574.M1, OMA.S_mo_477574.M2}
  have hS : S.Nonempty := ⟨OMA.S_mo_477574.M1, by simp [S]⟩
  refine ⟨PMF.uniformOfFinset S hS, ⟨OMA.S_mo_477574.M1, OMA.S_mo_477574.M2, OMA.S_mo_477574.M12, ?_, ?_⟩, fun v => ?_⟩
  · rw [PMF.mem_support_uniformOfFinset_iff]; simp [S]
  · rw [PMF.mem_support_uniformOfFinset_iff]; simp [S]
  have hmap : (PMF.uniformOfFinset S hS).map (OMA.S_mo_477574.graphDegree · v) = PMF.pure 1 := by
    have hsupp : ∀ G ∈ (PMF.uniformOfFinset S hS).support, OMA.S_mo_477574.graphDegree G v = 1 := by
      intro G hG
      rw [PMF.mem_support_uniformOfFinset_iff] at hG
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hG
      rcases hG with rfl | rfl
      · exact OMA.S_mo_477574.deg1 v
      · exact OMA.S_mo_477574.deg2 v
    rw [← PMF.map_const (PMF.uniformOfFinset S hS) 1]
    ext b
    rw [PMF.map_apply, PMF.map_apply]
    congr 1
    funext G
    by_cases hG : G ∈ (PMF.uniformOfFinset S hS).support
    · rw [hsupp G hG]; rfl
    · rw [PMF.apply_eq_zero_iff _ _ |>.2 hG]; simp only [ite_self]
  refine ⟨hmap, ?_⟩
  rw [hmap, PMF.pure_apply, if_pos rfl]
  exact OMA.S_mo_477574.poi
