import Mathlib

/-!
# Correcting displacements by proximal isometries

Source: https://mathoverflow.net/questions/339981
Question by user470881 (CC BY-SA). Credit: @asieke

The answer is yes, with at most three right multipliers, one the identity.
We prove this for every Gromov hyperbolic metric space. In particular
every complete CAT(-1) space has the product inequality below, even with
a universal constant (Nica and Špakula, *Strong hyperbolicity*, Theorems
1.1 and 1.2). No local compactness, countability or proper action is
required. The representation is written as an isometric group action.

We use twice the Gromov product, and describe the ideal boundary by
Gromov sequences. Two such sequences represent the same point when
their diagonal products tend to infinity. By the product inequality
this also gives divergence of their two-index products. A fixed point
is thus represented by a sequence asymptotic to every one of its
translates. As in the question, we exclude exactly one common fixed
point, and use the infimal displacement as the translation length.

We include an obstruction to achieving this with only two multipliers:
for each h there is some u whose conjugates by the centralizer of h
have unbounded displacement. For example this occurs in a nonabelian
free group acting on its Cayley tree (take u not commuting with a
nonidentity member of the centralizer).

For context see also Delzant, Guichard, Labourie and Mozes on property U
for hyperbolic groups, and Boulanger, Mathieu, Sert and Sisto on Schottky
sets for non-elementary actions, arXiv:2008.02709, Appendix A.
-/

namespace OMA.S_mo_339981

variable {X : Type} [MetricSpace X]

noncomputable def prod (p x y : X) : ℝ := dist p x + dist p y - dist x y

def HyperbolicAt (p : X) (δ : ℝ) : Prop :=
  ∀ x y z, min (prod p x y) (prod p y z) ≤ prod p x z + δ

def SameEnd (p : X) (u v : ℕ → X) : Prop :=
  ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, R ≤ prod p (u n) (v n)

def FixedEnd (Γ : Type) [Group Γ] [MulAction Γ X] (p : X) (u : ℕ → X) : Prop :=
  (∀ R : ℝ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, R ≤ prod p (u i) (u j)) ∧
    ∀ h : Γ, SameEnd p u (fun i => h • u i)

def ExactlyOne (Γ : Type) [Group Γ] [MulAction Γ X] (p : X) : Prop :=
  ∃ u, FixedEnd Γ p u ∧ ∀ v, FixedEnd Γ p v → SameEnd p u v

noncomputable def gap {Γ : Type} [Group Γ] [MulAction Γ X] (p : X) (g : Γ) : ℝ :=
  |dist p (g • p) - ⨅ x : X, dist x (g • x)|

theorem main : ∀ (Γ X : Type) [Group Γ] [MetricSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]
    (p : X) (δ : ℝ), 0 ≤ δ → HyperbolicAt p δ → ¬ ExactlyOne Γ p →
    (∃ (a b : Γ) (C : ℝ), 0 ≤ C ∧
      ∀ g : Γ, gap p g ≤ C ∨ gap p (g * a) ≤ C ∨ gap p (g * b) ≤ C) ∧
    ((∀ h : Γ, ∃ u : Γ, ∀ R : ℝ, ∃ c : Γ, Commute c h ∧ R < dist p ((c*u*c⁻¹) • p)) →
      ∀ (a b : Γ) (C : ℝ), ∃ g : Γ, C < gap p (g*a) ∧ C < gap p (g*b)) := by
  sorry

end OMA.S_mo_339981
