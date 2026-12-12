import Mathlib

/-!
# Factoring operators through a space with only compact operators to ℓₚ

Source: https://mathoverflow.net/questions/219695
Question by Dongyang Chen (CC BY-SA).
Credit: @asieke

We take Banach spaces over either the real or the complex numbers.
The proposed characterization tests a bounded disk in the given range
space Y. It only uses T through the image of its unit ball. No auxiliary
Banach space or candidate factors occur in the test. The probes are
algebraic linear maps on Y, with no continuity condition in the Y norm.
Boundedness of a probe on the disk must imply relative compactness there.
-/

namespace OMA.S_mo_219695

open Metric Bornology

universe u
variable {K : Type} [RCLike K]
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace K X]
  [NormedAddCommGroup Y] [NormedSpace K Y]
variable (p : ENNReal) [Fact (1 ≤ p)]

def Factors (T : X →L[K] Y) : Prop :=
  ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace K Z) (_ : CompleteSpace Z)
    (A : X →L[K] Z) (B : Z →L[K] Y),
    B.comp A = T ∧ ∀ L : Z →L[K] lp (fun _ : ℕ => K) p, IsCompactOperator L

/-- A bounded absolutely convex set. No ambient closedness is imposed. -/
def Disk (K : Type) [RCLike K] {Y : Type u} [NormedAddCommGroup Y] [NormedSpace K Y]
    (S : Set Y) : Prop :=
  IsBounded S ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ a b : K, ‖a‖ + ‖b‖ ≤ 1 → a • x + b • y ∈ S

def DiskTest (T : X →L[K] Y) : Prop :=
  ∃ S : Set Y, Disk K S ∧ T '' closedBall 0 1 ⊆ S ∧
    ∀ L : Y →ₗ[K] lp (fun _ : ℕ => K) p,
      IsBounded (L '' S) → IsCompact (closure (L '' S))

theorem main :
    ∀ (K : Type) [RCLike K] (X Y : Type u)
      [NormedAddCommGroup X] [NormedSpace K X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace K Y] [CompleteSpace Y]
      (T : X →L[K] Y) (p : ENNReal) (hp : 1 < p), p < ⊤ →
      letI : Fact (1 ≤ p) := ⟨hp.le⟩
      Factors p T ↔ DiskTest p T := by
  sorry

end OMA.S_mo_219695
