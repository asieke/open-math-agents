import Mathlib

/-!
# Recognizing the attaching interval of a hyperspace adjunction

Source https://mathoverflow.net/questions/157802 (Ali Taghavi)

The hyperspace means all nonempty compact subsets with the Vietoris
topology, equivalently the Hausdorff metric here. We take the quotient
of two copies by attaching the singleton x on the left to the singleton
f(x) on the right. Thus several left singletons can be identified.

For the interval question we obtain a topologically defined core. It is
exactly the range of the attaching map in the right singleton interval.
At each point with finite fiber we recover the size of that fiber from
the maximum number of disjoint local branches off the core. This applies in particular
to nonconstant interval polynomials. None of the adjunctions, including
the identity adjunction, is homeomorphic to the original hyperspace.
-/

open Set Topology TopologicalSpace unitInterval
namespace OMA.S_mo_157802

abbrev H := NonemptyCompacts I
abbrev Split := H ⊕ H

def marked (f : C(I,I)) : Split → I → Prop
  | .inl K, t => ∃ x, K = ({x} : H) ∧ f x = t
  | .inr K, t => K = ({t} : H)

def glue (f : C(I,I)) : Setoid Split where
  r a b := a = b ∨ ∃ t, marked f a t ∧ marked f b t
  iseqv := by
    have mark_unique {u : Split} {s t : I}
        (h : marked f u s) (h' : marked f u t) : s = t := by
      cases u with
      | inl K =>
        obtain ⟨a,rfl,rfl⟩ := h
        obtain ⟨b,hb,rfl⟩ := h'
        exact congrArg f (NonemptyCompacts.singleton_inj.mp hb)
      | inr K => exact NonemptyCompacts.singleton_inj.mp ((Eq.symm h).trans h')
    refine ⟨fun _ => .inl rfl, ?_, ?_⟩
    · rintro _ _ (he | ⟨t,h,h'⟩)
      · exact .inl he.symm
      · exact .inr ⟨t,h',h⟩
    · rintro a b c (rfl | ⟨t,h,h'⟩) he
      · exact he
      rcases he with rfl | ⟨s,hs,hs'⟩
      · exact .inr ⟨t,h,h'⟩
      exact .inr ⟨t,h,mark_unique hs h' ▸ hs'⟩

abbrev Glued (f : C(I,I)) := Quotient (glue f)

def point (f : C(I,I)) (t : I) : Glued f := Quotient.mk (glue f) (.inr ({t} : H))

/-- A sign change whose zero set admits continuous injective real labels. -/
def thin {X : Type} [TopologicalSpace X] (u : X → ℝ) : Prop :=
  Continuous u ∧ (∃ x, u x < 0) ∧ (∃ y, 0 < u y) ∧
    ∃ g : X → ℝ, Continuous g ∧ InjOn g {x | u x = 0}

def core (X : Type) [TopologicalSpace X] : Set X :=
  {x | ∀ u : X → ℝ, thin u → u x = 0}

/-- The open branches are disjoint, each approaches z, and together they
cover a neighborhood of z off the intrinsic core. -/
def arms {X : Type} [TopologicalSpace X] (z : X) (m : ℕ) : Prop :=
  ∃ U : Fin m → Set X,
    (∀ i, IsOpen (U i) ∧ Disjoint (U i) (core X) ∧ z ∈ closure (U i)) ∧
    Pairwise (fun i j => Disjoint (U i) (U j)) ∧
    (core X ∪ ⋃ i, U i) ∈ 𝓝 z

theorem main :
    (∀ u : H → ℝ, ¬ thin u) ∧ ∀ f : C(I,I),
      (∃ u : Glued f → ℝ, thin u) ∧
      IsEmpty (Glued f ≃ₜ H) ∧
      core (Glued f) = point f '' range f ∧
      ∀ t ∈ range f, {x | f x = t}.Finite →
        IsGreatest {m : ℕ | arms (point f t) m} ({x | f x = t}.ncard + 1) := by
  sorry

end OMA.S_mo_157802
