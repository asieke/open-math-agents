import OMAStatements.S_mo_449731

open CategoryTheory

namespace Mo449731

/-- The base: the terminal category. -/
abbrev Base : Cat.{0, 0} := Cat.of (Discrete PUnit.{1})

/-- The total category: two objects, exactly one arrow between any two of them,
projecting to the point. -/
def Tot : BasedCategory.{0, 0} (Base : Type) where
  obj := Codiscrete Bool
  category := Codiscrete.instCategory Bool
  p := (Functor.const (Codiscrete Bool)).obj (⟨PUnit.unit⟩ : Discrete PUnit.{1})

/-- Every arrow of `Tot` lies over every arrow of the base. -/
theorem isHomLift {R S : (Base : Type)} (f : R ⟶ S) {x y : Tot.obj} (g : x ⟶ y) :
    Tot.p.IsHomLift f g := by
  obtain ⟨⟨⟩⟩ := R
  obtain ⟨⟨⟩⟩ := S
  have hsub : Subsingleton ((⟨PUnit.unit⟩ : Discrete PUnit.{1}) ⟶ ⟨PUnit.unit⟩) := inferInstance
  exact IsHomLift.of_fac Tot.p f g rfl rfl (hsub.elim _ _)

/-- Every arrow of `Tot` is invertible. -/
theorem isIso {x y : Tot.obj} (g : x ⟶ y) : IsIso g :=
  ⟨⟨(Codiscrete.iso y x).hom, rfl, rfl⟩⟩

/-- Every arrow of `Tot` is strongly Cartesian over every arrow of the base. -/
theorem isStronglyCartesian {R S : (Base : Type)} (f : R ⟶ S) {x y : Tot.obj} (g : x ⟶ y) :
    Tot.p.IsStronglyCartesian f g :=
  have := isHomLift f g
  have := isIso g
  Functor.IsStronglyCartesian.of_isIso Tot.p f g

theorem isFibered : Tot.p.IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun a _ f =>
    ⟨a, 𝟙 a, isStronglyCartesian f (𝟙 a)⟩

/-- The cleavage all of whose chosen lifts have source `s`. -/
def cleavage (s : Bool) : OMA.S_mo_449731.Cleavage Tot := fun a _ f =>
  { source := (⟨s⟩ : Codiscrete Bool)
    hom := (Codiscrete.iso (⟨s⟩ : Codiscrete Bool) a).hom
    isCartesian := isStronglyCartesian f _ }

end Mo449731

theorem OMA.solution : type_of% @OMA.S_mo_449731.main := by
  refine ⟨Mo449731.Base, Mo449731.Tot, Mo449731.Tot, Mo449731.cleavage true,
    Mo449731.cleavage false, BasedFunctor.id Mo449731.Tot, Mo449731.isFibered,
    Mo449731.isFibered, ?_, ?_⟩
  · intro a a' b b' f g hg
    exact hg
  · refine ⟨(⟨true⟩ : Codiscrete Bool), (⟨PUnit.unit⟩ : Discrete PUnit.{1}), 𝟙 _, ?_⟩
    intro h
    have h2 := congrArg (fun k => k.left.as) h
    exact Bool.noConfusion h2
