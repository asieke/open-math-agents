import Mathlib

/-!
# Certified initialization of a planar free boundary stencil

Source: https://mathoverflow.net/questions/70986
Credit: @asieke. Problem by Reza. For the obstacle discretization see
F. Bozorgnia and M. Bazarganzadeh, Numerical schemes for multi phase
quadrature domains, and for the positive lattice problem see L. Levine
and Y. Peres, Scaling limits for internal aggregation models.

Use the four axial neighbors with grid spacing h, d = h². A unit point
mass contributes 1 to the cell balance after multiplication by h².
The first part treats any finite signed point source, including the
two-phase extension motivated in the comments. No domain is specified.
The threshold rule gives the five-point equation with sign-dependent
right hand side at active sites, and the complementary inequality
at inactive sites. A sum of compact one-dimensional barriers gives
a finite box guaranteed to contain the unknown support. There is a
geometric a priori error bound from zero and a local residual test
applicable to any proposed initialization in the box.

The second part specializes to the unit mass at the origin. The wet
set is where u > 0. The four first neighbors have identical values,
exactly (1-d)/4 below the center. On every dry-to-wet edge the
one-sided gradient is at most h. This gives the discrete counterpart
of the zero boundary gradient, with no assumption of a circular wet
set. The estimates concern the actual stencil, without a continuum
free-boundary convergence claim.
-/

noncomputable section
namespace OMA.S_mo_70986

abbrev Site := ℤ × ℤ
abbrev Grid := Site → ℝ

def east (z : Site) : Site := (z.1+1,z.2)
def west (z : Site) : Site := (z.1-1,z.2)
def north (z : Site) : Site := (z.1,z.2+1)
def south (z : Site) : Site := (z.1,z.2-1)
def turn (z : Site) : Site := (-z.2,z.1)

def sum4 (u : Grid) (z : Site) := u (east z) + u (west z) + u (north z) + u (south z)

def shrink (d a : ℝ) := (max 0 (a-d) - max 0 (-a-d)) / 4
def step (d : ℝ) (f u : Grid) (z : Site) := shrink d (sum4 u z + f z)
def iterate (d : ℝ) (f : Grid) : ℕ → Grid
  | 0 => fun _ => 0
  | n+1 => step d f (iterate d f n)

def source (S : Finset Site) (m : Grid) (z : Site) :=
  ∑ p ∈ S, if z = p then m p else 0

def mass (S : Finset Site) (m : Grid) := ∑ p ∈ S, |m p|
def delta (z : Site) : ℝ := if z = 0 then 1 else 0

def outside (D : ℕ) (u : Grid) :=
  ∀ z, (D : ℤ) ≤ |z.1| ∨ (D : ℤ) ≤ |z.2| → u z = 0

def weight (D : ℕ) (z : Site) := max 0 ((D : ℝ)^2 - (z.1 : ℝ)^2)
def ratio (D : ℕ) := 1 - 1/(2 * (D : ℝ)^2)

def balance (d : ℝ) (f u : Grid) :=
  ∀ z, (0 < u z → sum4 u z - 4*u z = d - f z) ∧
    (u z < 0 → sum4 u z - 4*u z = -d - f z) ∧
    (u z = 0 → |sum4 u z + f z| ≤ d)

theorem main :
    ∀ (d : ℝ) (R D : ℕ), 0 < d → 0 < R → R ≤ D →
      (0 < ratio D ∧ ratio D < 1) ∧
      (∀ (S : Finset Site) (m : Grid), mass S m ≤ 2*R*d →
        (∀ p ∈ S, |p.1| + (R:ℤ) ≤ (D:ℤ) ∧ |p.2| + (R:ℤ) ≤ (D:ℤ)) →
        ∃ u : Grid, outside D u ∧ u = step d (source S m) u ∧ balance d (source S m) u ∧
          (∀ n z, |iterate d (source S m) n z - u z| ≤
            mass S m / (4*R) * ratio D ^ n * weight D z) ∧
          ∀ (v : Grid) (δ : ℝ), 0 ≤ δ → outside D v →
            (∀ z, |step d (source S m) v z - v z| ≤ δ) →
            ∀ z, |v z - u z| ≤ 2*δ * weight D z) ∧
      (d < 1 → 1 ≤ 2*R*d →
        ∃ u : Grid, outside D u ∧ (∀ z, 0 ≤ u z) ∧ balance d delta u ∧
          (∀ n z, |iterate d delta n z - u z| ≤
            1 / (4*(R:ℝ)) * ratio D ^ n * weight D z) ∧
          (∀ z, u (turn z) = u z) ∧ 0 < u 0 ∧ u 0 - u (1,0) = (1-d)/4 ∧
          ∀ z, u z = 0 → u (east z) ≤ d ∧ u (west z) ≤ d ∧
            u (north z) ≤ d ∧ u (south z) ≤ d) := by
  sorry

end OMA.S_mo_70986
end
