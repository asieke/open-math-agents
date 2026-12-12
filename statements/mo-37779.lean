import Mathlib

/-!
# When does a change of coordinates separate a holomorphic integrand?

Source: https://mathoverflow.net/questions/37779
Question by Brendan McKay (CC BY-SA).
Credit: @asieke

The question expressly leaves smoothness and domains open. We solve the
local holomorphic problem for top forms in every positive dimension.
Translate the base point to zero and take coordinates w = g(z). The
pullback of a product in w has coefficient det Dg(z) times that product
evaluated at g(z). Equivalently, substitution z = g⁻¹(w) in the original
form introduces the inverse determinant. This is a complex determinant,
not the absolute Jacobian for 2n-dimensional Lebesgue measure.

The criterion is that the germ is zero or its divisor has normal
crossings with arbitrary multiplicities. The latter means it is a
monomial in regular coordinates times a unit, without any Jacobian
factor in the criterion. No unit is needed in the final product. In
fact we can get just a monomial, absorbing the unit by a single radial
change. The theorem includes the differential equation for this change
and the existence of local inverses. We use complex C¹ regularity for
coordinates, Jacobians and units. This is automatic for holomorphic
data in finite dimensions. Maps outside the neighborhoods do not matter.

This classifies separability of the integrand including its differential.
It makes no assertion of a global change on all of complex space, or
that a prescribed integration domain becomes a Cartesian product.
-/

namespace OMA.S_mo_37779
noncomputable section
open Filter
open scoped Topology

abbrev Space (n : ℕ) := Fin n → ℂ

variable {n : ℕ}

def jac (g : Space n → Space n) (x : Space n) := (fderiv ℂ g x).det

def Chart (g : Space n → Space n) : Prop :=
  g 0 = 0 ∧ ContDiffAt ℂ 1 g 0 ∧ jac g 0 ≠ 0 ∧ ContDiffAt ℂ 1 (jac g) 0

def monoTerm (m : Fin n → ℕ) (x : Space n) := ∏ i, x i ^ m i

def SeparableForm (F : Space n → ℂ) : Prop :=
  ∃ g : Space n → Space n, Chart g ∧ ∃ p : Fin n → ℂ → ℂ,
    (∀ i, AnalyticAt ℂ (p i) 0) ∧
    ∀ᶠ x in 𝓝 0, F x = jac g x * ∏ i, p i (g x i)

def NormalCrossings (F : Space n → ℂ) : Prop :=
  ∃ g : Space n → Space n, Chart g ∧ ∃ (m : Fin n → ℕ) (u : Space n → ℂ),
    ContDiffAt ℂ 1 u 0 ∧ u 0 ≠ 0 ∧
    ∀ᶠ x in 𝓝 0, F x = u x * monoTerm m (g x)

theorem main :
    ∀ n : ℕ, 0 < n →
    (∀ g : Space n → Space n, Chart g → ∃ h : Space n → Space n,
      ContDiffAt ℂ 1 h 0 ∧ (∀ᶠ x in 𝓝 0, h (g x) = x) ∧ (∀ᶠ x in 𝓝 0, g (h x) = x)) ∧
    (∀ (m : Fin n → ℕ) (u : Space n → ℂ), ContDiffAt ℂ 1 u 0 → u 0 ≠ 0 →
      ∃ v : Space n → ℂ, Chart (fun x => v x • x) ∧
        ∀ᶠ x in 𝓝 0, jac (fun y => v y • y) x * v x ^ (∑ i, m i) = u x) ∧
    ∀ F : Space n → ℂ,
      (SeparableForm F ↔ (∀ᶠ x in 𝓝 0, F x = 0) ∨ NormalCrossings F) ∧
      (NormalCrossings F → ∃ (g : Space n → Space n) (m : Fin n → ℕ),
        Chart g ∧ ∀ᶠ x in 𝓝 0, F x = jac g x * monoTerm m (g x)) := by
  sorry

end
end OMA.S_mo_37779
