import OMAStatements.S_mo_364816

namespace OMA.S_mo_364816

lemma mem_tuples_of_forall_mem {α : Type} (values : List α) {n : ℕ}
    (f : Fin n → α) (hf : ∀ i, f i ∈ values) : f ∈ tuples values n := by
  induction n with
  | zero =>
      have h : f = Fin.elim0 := funext fun i => i.elim0
      simp [tuples, h]
  | succ n ih =>
      rw [tuples]
      exact List.mem_flatMap.mpr ⟨f 0, hf 0, List.mem_map.mpr
        ⟨Fin.tail f, ih (Fin.tail f) (fun i => hf i.succ), Fin.cons_self_tail f⟩⟩

lemma mem_candidates_iff_valid {n : ℕ} {R : Relation n} {t : Table n} :
    t ∈ candidates R ↔ Valid R t := by
  simp only [candidates, List.mem_filter, decide_eq_true_eq]
  refine ⟨And.right, fun ht => ⟨?_, ht⟩⟩
  apply mem_tuples_of_forall_mem
  intro i
  apply mem_tuples_of_forall_mem
  intro j
  cases t i j <;> simp

lemma isomorphic_refl {n : ℕ} (R : Relation n) (respectData : Bool) (t : Table n) :
    Isomorphic R respectData t t :=
  ⟨Equiv.refl _, fun _ _ => rfl, fun _ _ _ _ _ => Iff.rfl⟩

lemma isomorphic_symm {n : ℕ} {R : Relation n} {respectData : Bool} {t u : Table n}
    (h : Isomorphic R respectData t u) : Isomorphic R respectData u t := by
  obtain ⟨σ, htable, hdata⟩ := h
  refine ⟨σ.symm, ?_, ?_⟩
  · intro a b
    simpa only [Equiv.apply_symm_apply] using (htable (σ.symm a) (σ.symm b)).symm
  · intro hr a b j m
    simpa only [Equiv.apply_symm_apply] using
      (hdata hr (σ.symm a) (σ.symm b) (σ.symm j) (σ.symm m)).symm

lemma isomorphic_trans {n : ℕ} {R : Relation n} {respectData : Bool}
    {t u v : Table n} (htu : Isomorphic R respectData t u)
    (huv : Isomorphic R respectData u v) : Isomorphic R respectData t v := by
  obtain ⟨σ, hσ, hσdata⟩ := htu
  obtain ⟨τ, hτ, hτdata⟩ := huv
  exact ⟨σ.trans τ, fun a b => (hσ a b).trans (hτ (σ a) (σ b)),
    fun hr a b j m => (hσdata hr a b j m).trans (hτdata hr (σ a) (σ b) (σ j) (σ m))⟩

end OMA.S_mo_364816

open OMA.S_mo_364816

theorem OMA.solution : type_of% @OMA.S_mo_364816.main := by
  intro n R respectData
  dsimp only
  let first (t : Table n) : Option (Table n) :=
    (candidates R).find? fun u => decide (Isomorphic R respectData t u)
  have sameFirst {t u : Table n} (h : Isomorphic R respectData t u) : first t = first u := by
    apply List.find?_congr
    intro v _
    exact decide_eq_decide.mpr ⟨isomorphic_trans (isomorphic_symm h), isomorphic_trans h⟩
  have mem_enumerate (t : Table n) :
      t ∈ enumerate R respectData ↔ t ∈ candidates R ∧ first t = some t := by
    simp only [enumerate, List.mem_dedup, List.mem_filter, decide_eq_true_eq, first]
  refine ⟨List.nodup_dedup _, ?_, ?_, ?_⟩
  · intro t ht
    exact mem_candidates_iff_valid.mp ((mem_enumerate t).mp ht).1
  · intro t ht
    cases hfind : first t with
    | none =>
        have hmem := mem_candidates_iff_valid.mpr ht
        exact False.elim ((List.find?_eq_none.mp hfind) t hmem
          (decide_eq_true (isomorphic_refl R respectData t)))
    | some u =>
        have htu : Isomorphic R respectData t u :=
          of_decide_eq_true (List.find?_some (p := fun v => decide (Isomorphic R respectData t v)) hfind)
        exact ⟨u, (mem_enumerate u).mpr
          ⟨List.mem_of_find?_eq_some hfind, (sameFirst htu).symm.trans hfind⟩, htu⟩
  · intro t ht u hu htu
    apply Option.some.inj
    calc
      some t = first t := ((mem_enumerate t).mp ht).2.symm
      _ = first u := sameFirst htu
      _ = some u := ((mem_enumerate u).mp hu).2
