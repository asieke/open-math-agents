import OMAStatements.S_mo_294535

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_294535.main := by
  intro C D _ _ J K F _ _ X
  -- the constant sheaf on a point is terminal, on any site
  have termC : ∀ {E : Type _} [Category.{_} E] (L : GrothendieckTopology E),
      Nonempty (IsTerminal ((constantSheaf L (Type _)).obj PUnit)) := by
    intro E _ L
    have h1 : PreservesLimitsOfShape (Discrete PEmpty.{1})
        (Functor.const Eᵒᵖ : Type _ ⥤ _) := inferInstance
    have h2 : PreservesLimitsOfShape (Discrete PEmpty.{1}) (presheafToSheaf L (Type _)) :=
      inferInstance
    have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (constantSheaf L (Type _)) :=
      comp_preservesLimitsOfShape (Functor.const Eᵒᵖ) (presheafToSheaf L (Type _))
    exact ⟨IsTerminal.isTerminalObj _ _ Types.isTerminalPUnit⟩
  let adj : F ⊣ F.rightAdjoint := Adjunction.ofIsLeftAdjoint F
  let cK := (constantSheaf K (Type _)).obj PUnit
  let cJ := (constantSheaf J (Type _)).obj PUnit
  have tK : IsTerminal cK := (termC K).some
  have tJ : IsTerminal cJ := (termC J).some
  have hFK : IsTerminal (F.obj cK) := IsTerminal.isTerminalObj F _ tK
  let e : F.obj cK ≅ cJ := hFK.uniqueUpToIso tJ
  -- right adjoints: G ⋙ Γ_K ≅ Γ_J
  let i1 : F.rightAdjoint ⋙ Sheaf.Γ K (Type _) ≅
      F.rightAdjoint ⋙ coyoneda.obj (Opposite.op cK) :=
    Functor.isoWhiskerLeft _ (Sheaf.ΓNatIsoCoyoneda K PUnit)
  let i2 : F.rightAdjoint ⋙ coyoneda.obj (Opposite.op cK) ≅
      coyoneda.obj (Opposite.op (F.obj cK)) :=
    NatIso.ofComponents (fun S => ((adj.homEquiv cK S).symm).toIso) (by
      intro S T f
      ext x
      exact (adj.homEquiv_naturality_right_symm x f))
  let i3 : coyoneda.obj (Opposite.op (F.obj cK)) ≅ coyoneda.obj (Opposite.op cJ) :=
    coyoneda.mapIso e.symm.op
  let i4 : coyoneda.obj (Opposite.op cJ) ≅ Sheaf.Γ J (Type _) :=
    (Sheaf.ΓNatIsoCoyoneda J PUnit).symm
  let i := i1 ≪≫ i2 ≪≫ i3 ≪≫ i4
  -- uniqueness of left adjoints
  let adj1 : constantSheaf K (Type _) ⋙ F ⊣ F.rightAdjoint ⋙ Sheaf.Γ K (Type _) :=
    (constantSheafΓAdj K (Type _)).comp adj
  let adj2 : constantSheaf J (Type _) ⊣ F.rightAdjoint ⋙ Sheaf.Γ K (Type _) :=
    (constantSheafΓAdj J (Type _)).ofNatIsoRight i.symm
  exact ⟨(adj1.leftAdjointUniq adj2).app X⟩
