import OMAStatements.S_arxiv_2010_00099
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00099.main := by
  intro n V D instV instD δ split iterate
  have inclusion (k : ℕ) (a : ∀ i, V i)
      (ha : ∀ i, k < i.val → a i = 0) (i : Fin (n + 1)) : δ k i (a i) = 0 := by
    rcases le_or_gt i.val k with hi | hi
    · funext w
      have hweight : k + 1 ≤ i.val := calc
        k + 1 = ∑ _ : Fin (k + 1), (1 : ℕ) := by simp
        _ ≤ ∑ j, w.val j := Finset.sum_le_sum fun j _ => w.property.1 j
        _ = i.val := w.property.2
      exact (Nat.not_succ_le_self k (hweight.trans hi)).elim
    · rw [ha i hi, map_zero]
  refine ⟨fun k a ha => inclusion k a ha, ?_⟩
  intro hstrict k
  refine Set.Subset.antisymm (fun a ha => inclusion k a ha) ?_
  intro a ha i hi
  have hzero : δ (i.val - 1) i (a i) = 0 := by
    refine Nat.le_induction (P := fun l _ => δ l i (a i) = 0) (ha i) ?_ _
      (Nat.le_sub_one_of_lt hi)
    intro l _ ih
    rw [iterate l i, AddMonoidHom.comp_apply, ih, map_zero]
  exact hstrict i (Nat.zero_lt_of_lt hi) (hzero.trans (map_zero _).symm)
