import OMAStatements.S_mo_157840

namespace OMA.Mo157840

open SimpleGraph S_mo_157840

lemma noInducedCopyInComplete {V W : Type} {G : SimpleGraph V}
    {a b : V} (hne : a ≠ b) (hnadj : ¬ G.Adj a b) :
    ¬ G ⊴ (⊤ : SimpleGraph W) := by
  rintro ⟨f⟩
  exact hnadj (f.map_adj_iff.mp ((top_adj _ _).mpr (f.injective.ne hne)))

abbrev leftChild : TreeVertex 2 := ⟨1, by decide +kernel⟩
abbrev rightChild : TreeVertex 2 := ⟨2, by decide +kernel⟩

lemma rootChildrenNonadjacent (length : TreeEdge 2 → ℕ) :
    ¬ (subdivision 2 length).Adj (.inl leftChild) (.inl rightChild) := by
  rw [subdivision, fromRel_adj]
  rintro ⟨_, ⟨e, _, ha, hb⟩ | ⟨e, _, ha, hb⟩⟩
  · change 1 = e.val / 2 at ha
    change 2 = e.val + 1 at hb
    omega
  · change 2 = e.val / 2 at ha
    change 1 = e.val + 1 at hb
    omega

def firstStep (length : TreeEdge 2 → ℕ) (e : TreeEdge 2) (b : TreeVertex 2) :
    Vertex 2 length :=
  if h : 0 < length e then .inr ⟨e, ⟨0, h⟩⟩ else .inl b

lemma adj_firstStep (length : TreeEdge 2 → ℕ) (e : TreeEdge 2)
    (a b : TreeVertex 2) (ha : a.val = e.val / 2) (hb : b.val = e.val + 1) :
    (subdivision 2 length).Adj (.inl a) (firstStep length e b) := by
  rw [subdivision, fromRel_adj, firstStep]
  split
  · exact ⟨by simp, Or.inl ⟨ha, rfl⟩⟩
  · rename_i h
    have hab : a ≠ b := by
      intro heq
      have hv := congrArg Fin.val heq
      omega
    exact ⟨Sum.inl_injective.ne hab, Or.inl ⟨e, Nat.eq_zero_of_not_pos h, ha, hb⟩⟩

lemma lineGraphHasNonadjacentVertices (length : TreeEdge 2 → ℕ) :
    ∃ a b : (subdivision 2 length).edgeSet,
      a ≠ b ∧ ¬ (subdivision 2 length).lineGraph.Adj a b := by
  -- The first segments of the edges from 1 to 3 and from 2 to 5.
  let leftEdge : TreeEdge 2 := ⟨2, by decide +kernel⟩
  let rightEdge : TreeEdge 2 := ⟨4, by decide +kernel⟩
  let leftEnd : TreeVertex 2 := ⟨3, by decide +kernel⟩
  let rightEnd : TreeVertex 2 := ⟨5, by decide +kernel⟩
  let left := firstStep length leftEdge leftEnd
  let right := firstStep length rightEdge rightEnd
  have leftParent : leftChild.val = leftEdge.val / 2 := by
    change 1 = 2 / 2
    decide +kernel
  have rightParent : rightChild.val = rightEdge.val / 2 := by
    change 2 = 4 / 2
    decide +kernel
  let e : (subdivision 2 length).edgeSet :=
    ⟨s(.inl leftChild, left),
      (mem_edgeSet _).2 (adj_firstStep length leftEdge leftChild leftEnd leftParent rfl)⟩
  let f : (subdivision 2 length).edgeSet :=
    ⟨s(.inl rightChild, right),
      (mem_edgeSet _).2 (adj_firstStep length rightEdge rightChild rightEnd rightParent rfl)⟩
  have disjoint : ¬ ∃ v, v ∈ (e : Sym2 (Vertex 2 length)) ∧
      v ∈ (f : Sym2 (Vertex 2 length)) := by
    change ¬ ∃ v, v ∈ s(.inl leftChild, left) ∧ v ∈ s(.inl rightChild, right)
    by_cases hleft : 0 < length leftEdge <;> by_cases hright : 0 < length rightEdge <;>
      simp only [left, right, firstStep, hleft, hright, dite_true, dite_false] <;>
      simp [Sym2.mem_iff, or_and_right, exists_or, Fin.ext_iff, leftChild, rightChild,
        leftEdge, rightEdge, leftEnd, rightEnd]
  refine ⟨e, f, ?_, fun h => disjoint (lineGraph_adj_iff_exists.mp h).2⟩
  intro heq
  apply disjoint
  refine ⟨.inl leftChild, Sym2.mem_mk_left _ _, ?_⟩
  rw [← heq]
  exact Sym2.mem_mk_left _ _

end OMA.Mo157840

open SimpleGraph OMA.S_mo_157840 OMA.Mo157840

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157840.main) := by
  intro conjecture
  obtain ⟨N, hN⟩ := conjecture 2
  let zeroLength : TreeEdge N → ℕ := fun _ => 0
  have hcopy : subdivision N zeroLength ⊑ (⊤ : SimpleGraph (Vertex N zeroLength)) :=
    IsContained.of_le le_top
  obtain ⟨length, htree | hline⟩ := hN _ _ ⟨zeroLength, hcopy⟩
  · have hne : (Sum.inl leftChild : Vertex 2 length) ≠ .inl rightChild := by
      simp [leftChild, rightChild, Fin.ext_iff]
    exact noInducedCopyInComplete hne (rootChildrenNonadjacent length) htree
  · obtain ⟨a, b, hne, hnadj⟩ := lineGraphHasNonadjacentVertices length
    exact noInducedCopyInComplete hne hnadj hline
