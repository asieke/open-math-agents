import OMAStatements.S_mo_400713

namespace OMA.S_mo_400713

universe u

lemma adjacency_pos {α : Type u} [MetricSpace α] {n : ℕ}
    (p : Fin n → α) (t : ℝ) (i j : Fin n) :
    0 < adjacency p t i j ↔ i ≠ j ∧ t ≤ dist (p i) (p j) := by
  unfold adjacency
  split <;> simp_all

lemma trace_pos_iff {α : Type u} [MetricSpace α] {n : ℕ} (p : Fin n → α) (t : ℝ) :
    let A := adjacency p t
    0 < (A * A * A).trace ↔
      ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ candidate p i j k := by
  have mul_pos_nat (a b : ℕ) : 0 < a * b ↔ 0 < a ∧ 0 < b := by
    simp only [Nat.pos_iff_ne_zero, mul_ne_zero_iff]
  dsimp only
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_pos_iff,
    Finset.mem_univ, true_and, mul_pos_nat, adjacency_pos, candidate, le_min_iff]
  constructor
  · rintro ⟨i, k, ⟨j, ⟨hij, htij⟩, hjk, htjk⟩, hki, htki⟩
    exact ⟨i, j, k, hij, hjk, hki, htij, htjk, htki⟩
  · rintro ⟨i, j, k, hij, hjk, hki, htij, htjk, htki⟩
    exact ⟨i, k, ⟨j, ⟨hij, htij⟩, hjk, htjk⟩, hki, htki⟩

end OMA.S_mo_400713

open OMA.S_mo_400713

theorem OMA.solution : type_of% @OMA.S_mo_400713.main := by
  classical
  intro α _ n p
  refine ⟨trace_pos_iff p, ?_⟩
  intro hn
  let triples : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun v => v.1 ≠ v.2.1 ∧ v.2.1 ≠ v.2.2 ∧ v.2.2 ≠ v.1
  have mem_triples (i j k : Fin n) :
      (i, j, k) ∈ triples ↔ i ≠ j ∧ j ≠ k ∧ k ≠ i := by
    simp [triples]
  have hnonempty : triples.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), ?_⟩
    exact (mem_triples _ _ _).mpr (by simp [Fin.ext_iff])
  obtain ⟨⟨i, j, k⟩, hmem, hmax⟩ :=
    triples.exists_max_image (fun v => candidate p v.1 v.2.1 v.2.2) hnonempty
  obtain ⟨hij, hjk, hki⟩ := (mem_triples i j k).mp hmem
  have threshold_iff (t : ℝ) :
      0 < (adjacency p t * adjacency p t * adjacency p t).trace ↔
        t ≤ candidate p i j k := by
    refine Iff.trans (trace_pos_iff p t) ?_
    constructor
    · rintro ⟨a, b, c, hab, hbc, hca, ht⟩
      exact ht.trans (hmax (a, b, c) ((mem_triples a b c).mpr ⟨hab, hbc, hca⟩))
    · intro ht
      exact ⟨i, j, k, hij, hjk, hki, ht⟩
  unfold candidate at threshold_iff
  rcases min_choice (dist (p i) (p j)) (min (dist (p j) (p k)) (dist (p k) (p i))) with h | h
  · exact ⟨i, j, hij, by simpa only [h] using threshold_iff⟩
  · rcases min_choice (dist (p j) (p k)) (dist (p k) (p i)) with h' | h'
    · exact ⟨j, k, hjk, by simpa only [h.trans h'] using threshold_iff⟩
    · exact ⟨k, i, hki, by simpa only [h.trans h'] using threshold_iff⟩
