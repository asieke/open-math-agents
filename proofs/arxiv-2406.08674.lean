import OMAStatements.S_arxiv_2406_08674

open scoped BigOperators
open OMA.S_arxiv_2406_08674 (internalDegree)

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_08674.main := by
  intro V _ _ internalEdges boundaryDegree
  have degreeSum : (∑ v : V, internalDegree internalEdges v) = 2 * internalEdges.card := by
    unfold internalDegree
    rw [Multiset.sum_count_eq_card (fun v _ => Finset.mem_univ v),
      Multiset.card_add, Multiset.card_map, Multiset.card_map, two_mul]
  have realDegreeSum :
      (∑ v : V, (internalDegree internalEdges v : ℝ)) = 2 * (internalEdges.card : ℝ) := by
    simp only [← Nat.cast_sum, degreeSum, Nat.cast_mul, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  simp only [Nat.cast_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, realDegreeSum]
  ring
