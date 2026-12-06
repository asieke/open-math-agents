import OMAStatements.S_mo_191476

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_191476.main := by
  intro C _ A _ G H i p _ _ _
  constructor
  · rintro ⟨s, hs⟩ x
    refine ⟨s.app x, ?_, fun ℓ => s.naturality ℓ⟩
    have := congrArg (fun t => NatTrans.app t x) hs
    simpa using this
  · intro h
    choose σ hσp hσl using h
    let S : Setoid C := ⟨fun x y => Nonempty (x ⟶ y),
      ⟨fun x => ⟨𝟙 x⟩, fun ⟨f⟩ => ⟨Groupoid.inv f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩⟩⟩
    let r : C → C := fun x => (Quotient.mk S x).out
    have hr : ∀ x, Nonempty (r x ⟶ x) := fun x => Quotient.mk_out (s := S) x
    let γ : ∀ x, r x ⟶ x := fun x => Classical.choice (hr x)
    have key : ∀ a b (_ : a = b) (m : a ⟶ b), H.map m ≫ σ b = σ a ≫ G.map m := by
      rintro a b rfl m; exact hσl a m
    refine ⟨{ app := fun x => H.map (Groupoid.inv (γ x)) ≫ σ (r x) ≫ G.map (γ x),
              naturality := ?_ }, ?_⟩
    · intro x y f
      have hxy : r x = r y := by
        simp only [r]; congr 1; exact Quotient.sound ⟨f⟩
      have := key _ _ hxy (γ x ≫ f ≫ Groupoid.inv (γ y))
      have e := congrArg (fun t => H.map (Groupoid.inv (γ x)) ≫ t ≫ G.map (γ y)) this
      simp only [Functor.map_comp, Category.assoc] at e ⊢
      simpa using e
    · ext x : 2
      simp only [NatTrans.comp_app, NatTrans.id_app, Category.assoc]
      rw [p.naturality (γ x), reassoc_of% (hσp (r x)), ← Functor.map_comp]
      simp
