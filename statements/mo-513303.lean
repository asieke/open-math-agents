import Mathlib

/-!
# Computing prime zeta functions with arbitrary splitting conditions

Source: https://mathoverflow.net/questions/513303
Question by Henri Cohen (CC BY-SA). Formalization by @asieke.

Use the unramified Euler data, as in the question. For a number field take
G the group of a Galois closure, P the primes away from the discriminant
(additional primes may be removed), F p a Frobenius element. A splitting
test b on subgroups checks the multiset of orbit lengths on embeddings.
On ⟨F p⟩ these are exactly the residual degrees. This description covers
also unions of splitting types and simultaneous tests in a common closure.
Only conjugacy invariance on cyclic groups matters. The values of b on
noncyclic groups may all be set to zero.

For H ≤ G use the Dedekind zeta function of the fixed field, with factors
outside P removed. Its canonical Euler logarithm at ns is written out
below in total prime-power degree d = n m. The number of cosets fixed by
F p ^ m equals the sum of f over residual degrees f dividing m, with
multiplicities. Hence that summand is exactly the coefficient of the
logarithm of the local product ∏_f (1 − p^(-nsf))⁻¹. This convention
specifies the branch, even for nonreal s.

The question asks for a formula and preferably an algorithm. We specify
both inversions, using only finite rational coefficients and these
Dedekind logs, and give a truncation bound throughout Re s > 1.
As with ordinary prime zeta, numerical evaluation of the zeta functions
themselves is an input. No hypothesis of solvability on G is used.
-/

namespace OMA.S_mo_513303
open Classical Finset
noncomputable section

variable {G : Type} [Group G] [Fintype G]

local instance : LocallyFiniteOrder (Subgroup G) :=
  LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _

def powered (H : Subgroup G) (n : ℕ) : Subgroup G :=
  ⨆ x : H, Subgroup.zpowers ((x : G) ^ n)

def weight (b : Subgroup G → ℤ) (n : ℕ) (H : Subgroup G) : ℂ :=
  ((Nat.card H : ℂ) / Fintype.card G) *
    ∑ K : Subgroup G, (IncidenceAlgebra.mu ℤ H K : ℂ) * b (powered K n)

def mark (H : Subgroup G) (x : G) : ℂ :=
  (∑ y : G, if y * x * y⁻¹ ∈ H then (1 : ℂ) else 0) / Nat.card H

def localLog (H : Subgroup G) (x : G) (z : ℂ) (n d : ℕ) : ℂ :=
  if n ∣ d then mark H (x ^ (d/n)) * z ^ d * n / d else 0

def variableAt (P : Set ℕ) (s : ℂ) (p : ℕ) : ℂ :=
  if p ∈ P then (p : ℂ) ^ (-s) else 0

def dedekindLog (P : Set ℕ) (F : ℕ → G) (s : ℂ) (n : ℕ) (H : Subgroup G) : ℂ :=
  ∑' p : ℕ, ∑' k : ℕ, localLog H (F p) (variableAt P s p) n (k+1)

def primeSum (P : Set ℕ) (F : ℕ → G) (s : ℂ) (b : Subgroup G → ℤ) : ℂ :=
  ∑' p : ℕ, (b (Subgroup.zpowers (F p)) : ℂ) * variableAt P s p

def approxSum (P : Set ℕ) (F : ℕ → G) (s : ℂ) (b : Subgroup G → ℤ) (N : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℂ) / n *
    ∑ H : Subgroup G, weight b n H * dedekindLog P F s n H

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (P : Set ℕ) (_ : ∀ p ∈ P, Nat.Prime p)
      (F : ℕ → G) (b : Subgroup G → ℤ) (_ : ∀ H, b H = 0 ∨ b H = 1)
      (_ : ∀ x y : G, b (Subgroup.zpowers (y * x * y⁻¹)) = b (Subgroup.zpowers x))
      (s : ℂ) (_ : 1 < s.re),
      Filter.Tendsto (approxSum P F s b) Filter.atTop (nhds (primeSum P F s b)) ∧
      ∀ N : ℕ, 0 < N →
        ‖approxSum P F s b N - primeSum P F s b‖ ≤
          (∑' p : ℕ, 1 / (p : ℝ) ^ s.re) *
          ((2 : ℝ) ^ (-s.re)) ^ N / (1 - (2 : ℝ) ^ (-s.re)) := by
  sorry

end
end OMA.S_mo_513303
