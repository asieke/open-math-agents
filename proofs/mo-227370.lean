import OMAStatements.S_mo_227370
import Mathlib

open OMA.S_mo_227370 in
theorem OMA.solution : type_of% @OMA.S_mo_227370.main := by
  intro V G k
  constructor
  · rintro ⟨c⟩
    refine ⟨fun v => ⟨(c v).val / 2, by have := (c v).isLt; omega⟩, fun i => ⟨SimpleGraph.Coloring.mk
      (fun v => ⟨(c v.1).val % 2, Nat.mod_lt _ (by norm_num)⟩) ?_⟩⟩
    intro u w huw h
    have hne := c.valid (G.induce_adj.mp huw : G.Adj u.1 w.1)
    have hu := u.2; have hw := w.2
    simp only [Set.mem_ofPred_eq] at hu hw
    have h1 : (c u.1).val / 2 = (c w.1).val / 2 := by
      have := congrArg Fin.val (hu.trans hw.symm); simpa using this
    have h2 : (c u.1).val % 2 = (c w.1).val % 2 := by simpa using congrArg Fin.val h
    exact hne (Fin.ext (by omega))
  · rintro ⟨p, hp⟩
    let f := fun i => (hp i).some
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨2 * (p v).val + (f (p v) ⟨v, rfl⟩).val, by
      have := (p v).isLt; have := (f (p v) ⟨v, rfl⟩).isLt; omega⟩) ?_⟩
    intro u w huw h
    have hv := congrArg Fin.val h
    simp only at hv
    have hu1 := (f (p u) ⟨u, rfl⟩).isLt
    have hw1 := (f (p w) ⟨w, rfl⟩).isLt
    have hpe : p u = p w := Fin.ext (by omega)
    have hfe : (f (p u) ⟨u, rfl⟩).val = (f (p w) ⟨w, rfl⟩).val := by omega
    have tr : ∀ i j (h : i = j) (v : V) (hv : p v = i), (f i ⟨v, hv⟩).val = (f j ⟨v, hv.trans h⟩).val := by
      intro i j h v hv; subst h; rfl
    have key : ∀ i (a b : V) (ha : p a = i) (hb : p b = i), G.Adj a b → f i ⟨a, ha⟩ ≠ f i ⟨b, hb⟩ :=
      fun i a b ha hb hab => (f i).valid (by simpa using hab)
    apply key (p w) u w hpe rfl huw
    apply Fin.ext
    rw [← tr (p u) (p w) hpe u rfl]; exact hfe
