import OMAStatements.S_mo_504059

namespace OMA.S_mo_504059

def counterexample : LatticeComplex where
  cells := {(2, 2), (0, 0), (1, 1), (0, 1)}
  ordered := by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel
  endpoints := by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel
  commonFace := by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    repeat' apply And.intro
    all_goals decide +kernel
  oneDimensional := by
    refine ⟨(0, 1), ?_, ?_⟩ <;> decide +kernel

theorem counterexample_points (t : ℤ) (ht : 0 ≤ t) :
    latticePoints counterexample t = insert (t * 2) (Finset.Icc 0 t) := by
  ext x
  simp only [latticePoints, counterexample, Finset.biUnion_insert, Finset.singleton_biUnion,
    mul_zero, mul_one, Finset.mem_union, Finset.mem_insert, Finset.mem_Icc]
  omega

theorem counterexample_card (t : ℤ) (ht : 0 < t) :
    ((latticePoints counterexample t).card : ℤ) = t + 2 := by
  have h : t * 2 ∉ Finset.Icc 0 t := by
    simp only [Finset.mem_Icc]
    omega
  rw [counterexample_points t ht.le, Finset.card_insert_of_notMem h, Int.natCast_add,
    Int.card_Icc_of_le (a := 0) (b := t) (by omega)]
  omega

end OMA.S_mo_504059

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504059.main) := by
  intro h
  have heval (t : ℤ) (ht : 0 < t) :
      (Polynomial.X + 2 : Polynomial ℤ).eval t =
        ((OMA.S_mo_504059.latticePoints OMA.S_mo_504059.counterexample t).card : ℤ) := by
    rw [OMA.S_mo_504059.counterexample_card t ht]
    simp
  have hneg := h OMA.S_mo_504059.counterexample (Polynomial.X + 2) heval 1 (by decide)
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat] at hneg
  omega
