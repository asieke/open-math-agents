import OMAStatements.S_arxiv_1812_03714

inductive OMADisc : Type
  | a : OMADisc
  | b : OMADisc

instance : DecidableEq OMADisc := fun x y =>
  match x, y with
  | .a, .a => isTrue rfl
  | .b, .b => isTrue rfl
  | .a, .b => isFalse (by intro h; cases h)
  | .b, .a => isFalse (by intro h; cases h)

instance : Fintype OMADisc where
  elems := {OMADisc.a, OMADisc.b}
  complete x := by cases x <;> simp

instance : PartialOrder OMADisc where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_03714.main) := by
  intro h
  have h2 := (h OMADisc).2
  have key : ∀ f g : OMADisc, (∃ j, IsLUB ({f, g} : Set OMADisc) j) ∨
      upperBounds ({f, g} : Set OMADisc) = ∅ := by
    intro f g
    by_cases hfg : f = g
    · subst hfg
      left
      refine ⟨f, ?_⟩
      simp [isLUB_singleton]
    · right
      ext x
      constructor
      · intro hx
        exact hfg ((hx (by simp : f ∈ ({f, g} : Set OMADisc))).trans
          (hx (by simp : g ∈ ({f, g} : Set OMADisc))).symm)
      · intro hx
        exact hx.elim
  obtain ⟨m, hm⟩ := h2 key OMADisc.a OMADisc.b
  have h0 : OMADisc.a ≥ m := hm.1 (by simp : OMADisc.a ∈ ({OMADisc.a, OMADisc.b} : Set OMADisc))
  have h1 : OMADisc.b ≥ m := hm.1 (by simp : OMADisc.b ∈ ({OMADisc.a, OMADisc.b} : Set OMADisc))
  have e0 : m = OMADisc.a := h0
  have e1 : m = OMADisc.b := h1
  have := e0.symm.trans e1
  cases this
