import Mathlib

/-!
# Recognizing the ordinary virtual character rings of finite groups

Source https://mathoverflow.net/questions/215770 by Dmitrii Korshunov.

An intrinsic order test followed by a finite table test. Take any
commutative ring with a finite free additive group, in any integral
basis. No positive basis, involution or lambda operations are supplied.

First list the integral ring maps f and solve the simultaneous linear
equations xz = f(x)z on basis elements x. Keep the positive f(z) for
primitive solutions z, meaning that an integral linear functional takes
z to 1. For fixed f two solutions with positive value are proportional
by commutativity, so this only requires a rank-one lattice computation.
The largest number obtained has to be the order of the group, and every value must divide that order.

For that one order, use the ordinary irreducible character tables.
Label the group elements by complex ring maps from the input ring.
For each labeling, express the resulting columns of basis values in
the character table and test whether the coefficient matrix is integral
and unimodular. The linear systems have at most one solution, by
character orthogonality. Thus the criterion uses finite spectra and
integer linear algebra with the tables of a single order. It does not
require testing arbitrary changes of integral basis.

The left side of the equivalence uses exactly the ring of virtual
characters under pointwise operations, expressed by an injective ring
homomorphism with image the integer span of all ordinary characters.
-/

namespace OMA.S_mo_215770
noncomputable section

variable (R : Type*) [CommRing R]

def weights : Set ℕ := {n | 0 < n ∧
  ∃ (f : R →+* ℤ) (z : R) (a : R →+ ℤ),
    (∀ x, x*z = f x • z) ∧ a z = 1 ∧ f z = n}

variable (G : Type) [Group G]

def ordinary : Set (G → ℂ) := {χ |
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), ρ.character = χ}

def Irr : Set (G → ℂ) := {χ |
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ ρ.character = χ}

def Models : Prop :=
  ∃ e : R →+* (G → ℂ), Function.Injective e ∧
    Set.range e = (Submodule.span ℤ (ordinary G) : Set (G → ℂ))

variable {R G} {r : ℕ}

/-- The columns of the table expansion form an integral basis. -/
def TableTest (b : Module.Basis (Fin r) ℤ R) [Fintype (Irr G)]
    (label : G → (R →+* ℂ)) : Prop :=
  ∃ c : Matrix (Irr G) (Fin r) ℤ, Function.Bijective c.mulVec ∧
    ∀ i g, label g (b i) = ∑ χ : Irr G, (c χ i : ℂ) * χ.val g

theorem main : ∀ (R : Type*) [CommRing R] (r : ℕ) (b : Module.Basis (Fin r) ℤ R),
    Finite (R →+* ℂ) ∧ Finite (R →+* ℤ) ∧ (weights R).Finite ∧
    ∀ (G : Type) [Group G] [Fintype G], Finite (Irr G) ∧
      (Models R G ↔ IsGreatest (weights R) (Nat.card G) ∧
        (∀ m ∈ weights R, m ∣ Nat.card G) ∧
        ∃ (_ : Fintype (Irr G)) (label : G → (R →+* ℂ)), TableTest b label) := by
  sorry

end
end OMA.S_mo_215770
