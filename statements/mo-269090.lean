import Mathlib

/-!
# Minimum rootless primitive covolume in a given Niemeier lattice

Source https://mathoverflow.net/questions/269090 (лаетековский чайник)

Interpret size of a fundamental region as its intrinsic 18-volume. The
input is the Gram matrix in any integral basis of the given lattice.
The answer below is a finite test at each positive integer d, with
termination guaranteed. The first success gives volume √d. It determines
the entire squared-covolume spectrum as well.

A primitive sublattice has a basis extendible to an integral basis.
The test uses just six vectors of the dual lattice. Their squared
lengths have product at most (4/3)^15 d, and each remaining vector
has squared length at least two. The coordinate boxes use the diagonal
of the inverse form, so even a poorly conditioned input basis is allowed.
-/

namespace OMA.S_mo_269090
open Matrix
noncomputable section

abbrev Wd := Fin 18
abbrev Cd := Fin 6
abbrev N := Wd ⊕ Cd
abbrev Gram := Matrix N N ℤ

def q (G : Gram) (x : N → ℤ) := x ⬝ᵥ G *ᵥ x

structure Niemeier (G : Gram) : Prop where
  positive : G.PosDef
  unimodular : G.det = 1
  even : ∀ x, 2 ∣ q G x

def realized (G : Gram) (d : ℕ) : Prop :=
  ∃ (W : Matrix N Wd ℤ) (Y : Matrix N Cd ℤ),
    IsUnit (fromCols W Y).det ∧
    (∀ x : Wd → ℤ, q G (W *ᵥ x) ≠ 2) ∧
    (Wᵀ * G * W).det = (d:ℤ)

/-- A box for vectors of squared length at most b in the form H⁻¹. -/
def box (H : Gram) (b : ℤ) : Finset (N → ℤ) :=
  let r := fun i => (Nat.sqrt (b * H i i).toNat : ℤ)
  Finset.Icc (-r) r

def roots (G : Gram) : Finset (N → ℤ) :=
  (box G⁻¹ 2).filter (fun v => q G v = 2)

def short (G : Gram) (d : ℕ) : Finset (N → ℤ) :=
  let b := ((4:ℤ)^15 * d) / (3^15 * 2^5)
  (box G b).filter (fun x => 2 ≤ q G⁻¹ x ∧ q G⁻¹ x ≤ b)

/-- Each unit column has a preimage modulo d. -/
def lifts (R : Matrix Cd N ℤ) (d : ℕ) : Prop :=
  ∀ j : Cd, ∃ c : N → Fin d, ∀ i : Cd,
    (d:ℤ) ∣ (R *ᵥ (fun k => ((c k).val:ℤ))) i - (1 : Matrix Cd Cd ℤ) i j

def test (G : Gram) (d : ℕ) : Prop :=
  0 < d ∧ ∃ rows : Cd → ↥(short G d),
    let R : Matrix Cd N ℤ := Matrix.of (fun i => (rows i).val)
    3^15 * (∏ i, q G⁻¹ (R i)) ≤ (4:ℤ)^15 * d ∧
    (∀ v ∈ roots G, R *ᵥ v ≠ 0) ∧
    (R * G⁻¹ * Rᵀ).det = (d:ℤ) ∧ lifts R d

theorem main :
    ∀ G : Gram, Niemeier G →
      (∀ d, test G d ↔ realized G d) ∧
      ∃ m : ℕ, IsLeast {d | test G d} m ∧
        IsLeast {d | realized G d} m ∧ 0 < m := by
  sorry

end
end OMA.S_mo_269090
