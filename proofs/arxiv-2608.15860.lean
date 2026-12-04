import OMAStatements.S_arxiv_2608_15860
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

open OMA.S_arxiv_2608_15860

private def basis (i s : Split) : ℤ :=
  if i = s then 1 else 0

private lemma edge_mem (a b c d : Vertex) (distinct : [a, b, c, d].Nodup)
    (v : Split → ℤ) (coordinates : ∀ s, edgeChange a b c d s = v s) :
    v ∈ realizable :=
  AddSubgroup.subset_closure ⟨a, b, c, d, distinct, (funext coordinates).symm⟩

private lemma basis_relations :
    basis 0 + basis 0 ∈ realizable ∧ ∀ i, basis i - basis 0 ∈ realizable := by
  have edge0134 : basis 0 + basis 3 ∈ realizable :=
    edge_mem 0 1 3 4 (by decide +kernel) _ (by decide +kernel)
  have edge0123 : basis 2 + basis 3 ∈ realizable :=
    edge_mem 0 1 2 3 (by decide +kernel) _ (by decide +kernel)
  have edge0124 : basis 1 - basis 3 ∈ realizable :=
    edge_mem 0 1 2 4 (by decide +kernel) _ (by decide +kernel)
  have edge0234 : basis 6 - basis 0 ∈ realizable :=
    edge_mem 0 2 3 4 (by decide +kernel) _ (by decide +kernel)
  have edge0213 : basis 5 + basis 6 ∈ realizable :=
    edge_mem 0 2 1 3 (by decide +kernel) _ (by decide +kernel)
  have edge0214 : basis 4 - basis 6 ∈ realizable :=
    edge_mem 0 2 1 4 (by decide +kernel) _ (by decide +kernel)
  have edge0314 : -basis 4 - basis 8 ∈ realizable :=
    edge_mem 0 3 1 4 (by decide +kernel) _ (by decide +kernel)
  have edge0312 : basis 7 + basis 8 ∈ realizable :=
    edge_mem 0 3 1 2 (by decide +kernel) _ (by decide +kernel)
  have edge0412 : basis 9 - basis 7 ∈ realizable :=
    edge_mem 0 4 1 2 (by decide +kernel) _ (by decide +kernel)
  have edge1234 : basis 0 + basis 7 ∈ realizable :=
    edge_mem 1 2 3 4 (by decide +kernel) _ (by decide +kernel)
  -- The path from coordinate 0 through 6, 4 and 8 gives the difference at 7.
  have diff4 : basis 4 - basis 0 ∈ realizable := by
    convert realizable.add_mem edge0214 edge0234 using 1
    abel
  have diff7 : basis 7 - basis 0 ∈ realizable := by
    convert realizable.add_mem (realizable.add_mem diff4 edge0314) edge0312 using 1
    abel
  have twice : basis 0 + basis 0 ∈ realizable := by
    convert realizable.sub_mem edge1234 diff7 using 1
    abel
  have diff3 : basis 3 - basis 0 ∈ realizable := by
    convert realizable.sub_mem edge0134 twice using 1
    abel
  have diff1 : basis 1 - basis 0 ∈ realizable := by
    convert realizable.add_mem edge0124 diff3 using 1
    abel
  have diff2 : basis 2 - basis 0 ∈ realizable := by
    convert realizable.sub_mem (realizable.sub_mem edge0123 diff3) twice using 1
    abel
  have diff5 : basis 5 - basis 0 ∈ realizable := by
    convert realizable.sub_mem (realizable.sub_mem edge0213 edge0234) twice using 1
    abel
  have diff8 : basis 8 - basis 0 ∈ realizable := by
    convert realizable.sub_mem (realizable.sub_mem edge0312 diff7) twice using 1
    abel
  have diff9 : basis 9 - basis 0 ∈ realizable := by
    convert realizable.add_mem edge0412 diff7 using 1
    abel
  refine ⟨twice, fun i => ?_⟩
  fin_cases i
  · change basis 0 - basis 0 ∈ realizable
    rw [sub_self]
    exact realizable.zero_mem
  · exact diff1
  · exact diff2
  · exact diff3
  · exact diff4
  · exact diff5
  · exact edge0234
  · exact diff7
  · exact diff8
  · exact diff9

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15860.main := by
  intro f hf
  obtain ⟨k, hk⟩ := hf
  have expand : (∑ i, f i • basis i) = f :=
    (pi_eq_sum_univ f).symm
  have sum_diff : (∑ i, f i • (basis i - basis 0)) ∈ realizable :=
    realizable.sum_mem fun i _ => realizable.zsmul_mem (basis_relations.2 i) (f i)
  have sum_base : (∑ i, f i • basis 0) = (k + k) • basis 0 := by
    rw [← Finset.sum_smul, hk]
  have even_base : (k + k) • basis 0 ∈ realizable := by
    rw [add_zsmul, ← smul_add]
    exact realizable.zsmul_mem basis_relations.1 k
  have diff_eq : (∑ i, f i • (basis i - basis 0)) = f - (k + k) • basis 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, expand, sum_base]
  rw [diff_eq] at sum_diff
  simpa only [sub_add_cancel] using realizable.add_mem sum_diff even_base
