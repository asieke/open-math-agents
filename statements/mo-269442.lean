import Mathlib

/-!
# A Roelcke completion with no semigroup law extending the group shifts

Source https://mathoverflow.net/questions/269442

We answer the precise semigroup question negatively. A completion is
specified by a dense injection into a complete separated uniform space
inducing exactly the stated double-neighborhood uniformity. Only the
left and right translations by group elements have to be continuous.
-/

open Set Filter Topology UniformSpace
namespace OMA.S_mo_269442

def Roelcke {G X : Type} [Group G] [TopologicalSpace G] [UniformSpace X]
    (e : G → X) : Prop :=
  Function.Injective e ∧ DenseRange e ∧
  ∀ V : Set (G × G),
    (∃ E ∈ uniformity X, ∀ g h, (e g,e h) ∈ E → (g,h) ∈ V) ↔
    (∃ U ∈ 𝓝 (1 : G), ∀ g, ∀ a ∈ U, ∀ b ∈ U, (g,a*g*b) ∈ V)

def Extends {G X : Type} [Group G] [TopologicalSpace X] (e : G → X) : Prop :=
  ∃ m : X → X → X,
    (∀ x y z, m (m x y) z = m x (m y z)) ∧
    (∀ g h, m (e g) (e h) = e (g*h)) ∧
    (∀ g, Continuous (fun x => m (e g) x) ∧ Continuous (fun x => m x (e g)))

theorem main :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧
      ∃ (X : Type) (_ : UniformSpace X) (e : G → X),
        T2Space X ∧ CompleteSpace X ∧ Roelcke e ∧ ¬ Extends e := by
  sorry

end OMA.S_mo_269442
