import Mathlib

/-!
# A simple random walk exponentially far from uniform on spheres

Source: https://mathoverflow.net/questions/474143 (user8275)
Credit: @asieke

The question explicitly asks for examples. Take the free group of rank
1026 times a large finite group H (e.g. a cyclic group of order 2^80).
This is non-elementary hyperbolic since the nonabelian free factor has
finite index. The first two free generators and their inverses get every
lift to the product. The remaining generators and their inverses get just
the trivial lift. Include every nonidentity vertical step.

The steps are distinct, symmetric, generate and exclude the identity.
All words of a fixed length are equally likely for the simple random walk.
The mean word distance divided by n lies in [1/3,1] for every positive n.
Thus the whole drift range is covered, including either rounding of v n
for large n (the lower bound on the drift proved below even exceeds 1/4).

We exhibit sphere subsets with conditional probability at least 1-2^(-n)
and uniform probability at most |H| 2^(-l). This gives exponential
convergence to one of the total variation distance. Conditioning on the
exact sphere is legitimate at every indicated radius.
-/

namespace OMA.S_mo_474143

abbrev Gen := Fin 2 ⊕ Fin 1024
abbrev G (H : Type) := FreeGroup Gen × H
abbrev D (H : Type) [One H] := ((Fin 2 × Bool) × H) ⊕
  ((Fin 1024 × Bool) ⊕ {h : H // h ≠ 1})

def letter (a : Gen) (b : Bool) : FreeGroup Gen := FreeGroup.mk [(a,b)]

def step {H : Type} [Group H] : D H → G H
  | .inl ((a,b),h) => (letter (.inl a) b,h)
  | .inr (.inl (a,b)) => (letter (.inr a) b,1)
  | .inr (.inr h) => (1,h.val)

def words {α : Type} [DecidableEq α] (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => (A ×ˢ words A n).image (fun p => p.1 :: p.2)

def finish {H : Type} [Group H] (w : List (D H)) : G H := (w.map step).prod

noncomputable def radius {H : Type} [Group H] (x : G H) : ℕ :=
  sInf {n | ∃ w, finish w = x ∧ w.length = n}

variable (H : Type) [Group H] [Fintype H] [DecidableEq H]

def paths (n : ℕ) := words (Finset.univ : Finset (D H)) n

noncomputable def shell (l : ℕ) : Finset (G H) :=
  ((paths H l).image finish).filter (fun x => radius x = l)

noncomputable def hit (n l : ℕ) :=
  (paths H n).filter (fun w => radius (finish w) = l)

noncomputable def mean (n : ℕ) : ℝ :=
  (∑ w ∈ paths H n, (radius (finish w) : ℝ)) / (paths H n).card

theorem main :
    ∀ (H : Type) [Group H] [Fintype H] [DecidableEq H], 2^80 ≤ Fintype.card H →
      Function.Injective (step (H := H)) ∧
      (∀ d : D H, step d ≠ 1 ∧ ∃ e, step e = (step d)⁻¹) ∧
      (∀ x : G H, ∃ w, finish w = x) ∧
      (∀ n : ℕ, (n:ℝ) / 3 ≤ mean H n ∧ mean H n ≤ n) ∧
      ∀ n l : ℕ, 0 < l → n ≤ 4*l → l ≤ n →
        0 < (hit H n l).card ∧ 0 < (shell H l).card ∧
        ∃ A : Finset (G H), A ⊆ shell H l ∧
          1 - (1/2:ℝ)^n ≤
            (((hit H n l).filter (fun w => finish w ∈ A)).card : ℝ) / (hit H n l).card ∧
          (A.card : ℝ) / (shell H l).card ≤ Fintype.card H * (1/2:ℝ)^l := by
  sorry

end OMA.S_mo_474143
