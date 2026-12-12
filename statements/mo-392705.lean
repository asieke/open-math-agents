import Mathlib

/-!
# Planar domains obtainable by maps with constant principal strains

Source: https://mathoverflow.net/questions/392705
Question by Daniel Castro (CC BY-SA). Credit: @asieke

The author specifies cps-homeomorphisms in the comments, citing Gevirtz,
*Boundary values and the transformation problem for constant principal
strain mappings*, DOI 10.1155/S0161171203204166. We use the regularity
on p. 740 (Jacobian locally Lipschitz). Work in the Euclidean plane ℂ.
Take positive = true for the orientation in that paper. We include
the reversing case too. In dimension two the larger singular value is
the operator norm and their product is the absolute determinant.

Here is a criterion for any two nonempty open domains, in particular
for the open unit disk as source. Choose any dense sample sequences in
them. For each prescribed pair 0 < a ≤ b the criterion is feasibility
of a sequence of finite systems under common local bounds. All tests
are on points and real matrices. No derivatives or unknown maps occur
in the systems. They do not require coherent solutions at different
stages. The covering balls need only be chosen once.
-/

namespace OMA.S_mo_392705

open Set Metric

abbrev Mat := ℂ →L[ℝ] ℂ

def Strains (a b : ℝ) (positive : Bool) (A : Mat) : Prop :=
  ‖A‖ = b ∧ A.det = (if positive then a * b else -(a * b)) ∧
    ∀ v, a * ‖v‖ ≤ ‖A v‖

def Attainable (D E : Set ℂ) (a b : ℝ) (positive : Bool) : Prop :=
  ∃ f g : ℂ → ℂ, MapsTo f D E ∧ MapsTo g E D ∧ InvOn g f D E ∧
    ContinuousOn f D ∧ ContinuousOn g E ∧
    (∀ x ∈ D, DifferentiableAt ℝ f x ∧ Strains a b positive (fderiv ℝ f x)) ∧
    LocallyLipschitzOn D (fderiv ℝ f)

structure Patch where
  u : ℂ
  v : ℂ
  r : ℝ
  s : ℝ
  R : ℝ
  L : ℝ

def Valid (D E : Set ℂ) (p : Patch) : Prop :=
  0 < p.r ∧ 0 < p.s ∧ 0 < p.R ∧ 0 ≤ p.L ∧
  ball p.u p.r ⊆ D ∧ ball p.v p.s ⊆ E ∧ closedBall p.v p.R ⊆ E

def Cover (D E : Set ℂ) (p : ℕ → Patch) : Prop :=
  (∀ k, Valid D E (p k)) ∧
  (∀ x ∈ D, ∃ k, x ∈ ball (p k).u (p k).r) ∧
  (∀ y ∈ E, ∃ k, y ∈ ball (p k).v (p k).s)

/-- A source point, a target point and a candidate real Jacobian. -/
abbrev Jet := ℂ × ℂ × Mat
abbrev Tag := ℕ × Bool

def PairTest (a : ℝ) (p : Patch) (j k : Jet) : Prop :=
  (j.1 ∈ ball p.u p.r → j.2.1 ∈ closedBall p.v p.R) ∧
  (j.2.1 ∈ ball p.v p.s → j.1 ∈ closedBall p.u (p.r / 2)) ∧
  (j.1 ∈ ball p.u p.r → k.1 ∈ ball p.u p.r →
    dist j.2.2 k.2.2 ≤ p.L * dist j.1 k.1 ∧
    ‖k.2.1 - j.2.1 - j.2.2 (k.1 - j.1)‖ ≤ p.L * dist k.1 j.1 ^ 2 ∧
    a / 2 * dist k.1 j.1 ≤ dist k.2.1 j.2.1)

def Samples (D : Set ℂ) (d : ℕ → ℂ) : Prop :=
  range d ⊆ D ∧ D ⊆ closure (range d)

def Anchor (d e : ℕ → ℂ) (i : Tag) (j : Jet) : Prop :=
  if i.2 then j.1 = d i.1 else j.2.1 = e i.1

/-- Stage N uses two records for each i < N, anchored at the prescribed
source and target samples respectively, and the first N patches. -/
def Feasible (D E : Set ℂ) (a b : ℝ) (positive : Bool) (d e : ℕ → ℂ) : Prop :=
  ∃ (p : ℕ → Patch) (B : Tag → ℝ), Cover D E p ∧ (∀ i, 0 ≤ B i) ∧
    ∀ N : ℕ, ∃ J : Tag → Jet,
      (∀ i, i.1 < N → ‖J i‖ ≤ B i ∧ Anchor d e i (J i) ∧ Strains a b positive (J i).2.2) ∧
      (∀ i k t, i.1 < N → k.1 < N → t < N → PairTest a (p t) (J i) (J k))

theorem main : ∀ (D E : Set ℂ), IsOpen D → IsOpen E →
    ∀ (a b : ℝ), 0 < a → a ≤ b → ∀ (positive : Bool) (d e : ℕ → ℂ),
    Samples D d → Samples E e →
      (Attainable D E a b positive ↔ Feasible D E a b positive d e) := by
  sorry

end OMA.S_mo_392705
