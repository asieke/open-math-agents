import OMAStatements.S_arxiv_2009_04585
import Mathlib.Data.Set.Finite.Range

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04585.main := by
  classical
  intro ι N _ _ v q hq w
  let f : (ι → Fin ((q w).toNat + 1)) → (ι → ℕ) := fun b i => (b i).val
  refine (Set.finite_range f).subset ?_
  intro a ha
  change ∑ i, a i • v i = w at ha
  have hsum : ∑ i, (a i : ℤ) * q (v i) = q w := by
    simpa only [map_sum, map_nsmul, Int.nsmul_eq_mul] using congrArg q ha
  have hbound (i : ι) : a i ≤ (q w).toNat := by
    have hone : 1 ≤ q (v i) := by
      simpa only [zero_add] using Int.add_one_le_iff.2 (hq i)
    have hi : (a i : ℤ) ≤ q w := calc
      (a i : ℤ) ≤ (a i : ℤ) * q (v i) := le_mul_of_one_le_right (Int.natCast_nonneg _) hone
      _ ≤ ∑ j, (a j : ℤ) * q (v j) :=
        Finset.single_le_sum (fun j _ => mul_nonneg (Int.natCast_nonneg _) (hq j).le)
          (Finset.mem_univ i)
      _ = q w := hsum
    simpa using Int.toNat_le_toNat hi
  exact ⟨fun i => ⟨a i, Nat.lt_succ_of_le (hbound i)⟩, rfl⟩
