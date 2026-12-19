import Mathlib

/-!
# Minimum overlap under a translation of prescribed length

Source https://mathoverflow.net/questions/168079 (Yenwen)

Use a standard vertical decomposition as input. Cut at vertex abscissae
and take the strips between consecutive lower and upper boundary segments
in each slab. This works for concave and convex polygons alike. Triangles
are allowed as degenerate trapezoids. The boundary convention on the cells
only changes finite unions of line segments, hence does not affect area.

The output is an exact candidate algorithm over the reals. Two rational
semicircle charts cover the possible shifts. Compute the sets below using
polynomial arithmetic, comparisons and real roots of polynomials of degree
at most four. Minimize the stated area formula over the candidates. The
number of directions tested is linear in the number of cell pairs.
-/

namespace OMA.S_mo_168079

open MeasureTheory Polynomial
noncomputable section

abbrev Point := ℝ × ℝ
abbrev Poly := Polynomial ℝ

structure Line where
  m : ℝ
  b : ℝ

def Line.y (a : Line) (x : ℝ) : ℝ := a.m * x + a.b

structure Cell where
  l : ℝ
  r : ℝ
  lo : Line
  hi : Line
  ordered : ∀ x ∈ Set.Ioc l r, lo.y x ≤ hi.y x

def tile (A : Cell) : Set Point :=
  regionBetween A.lo.y A.hi.y (Set.Ioc A.l A.r)

structure Polygon where
  n : ℕ
  cell : Fin n → Cell
  disjoint : ∀ i j, i ≠ j → Disjoint (tile (cell i)) (tile (cell j))

def region (P : Polygon) : Set Point := ⋃ i, tile (P.cell i)

def overlap (P Q : Polygon) (z : Point) : ℝ :=
  volume.real (region P ∩ {p | p - z ∈ region Q})

def D : Poly := 1 + X ^ 2
def U (R : ℝ) : Poly := C R * (1 - X ^ 2)
def Y (R : ℝ) : Poly := C (2 * R) * X

def shift (R t : ℝ) : Point := ((U R).eval t / D.eval t, (Y R).eval t / D.eval t)

/-- One signed integral of the positive part of an affine function.
All horizontal coordinates and the intercept have been multiplied by D. -/
structure Piece where
  l : Poly
  r : Poly
  l' : Poly
  r' : Poly
  slope : ℝ
  offset : Poly
  sign : ℝ

def component (R : ℝ) (A B : Cell) (i j : Bool) : Piece :=
  let a := if i then A.hi else A.lo
  let b := if j then B.hi else B.lo
  ⟨C A.l * D, C A.r * D, C B.l * D + U R, C B.r * D + U R, a.m - b.m,
    C (a.b - b.b) * D + C b.m * U R - Y R, if i = j then -1 else 1⟩

abbrev Index (P Q : Polygon) := Fin P.n × Fin Q.n × Bool × Bool

def parts (P Q : Polygon) (R : ℝ) (k : Index P Q) : Piece :=
  component R (P.cell k.1) (Q.cell k.2.1) k.2.2.1 k.2.2.2

def upper (a b : Poly) (t : ℝ) := if a.eval t < b.eval t then b else a
def lower (a b : Poly) (t : ℝ) := if a.eval t < b.eval t then a else b
def positive (p : Poly) (t : ℝ) := if 0 < p.eval t then p else 0

def height (p : Piece) (x : Poly) : Poly := C p.slope * x + p.offset

def active (p : Piece) (t : ℝ) : Poly :=
  let a := upper p.l p.l' t
  let b := upper a (lower p.r p.r' t) t
  let u := positive (height p a) t
  let v := positive (height p b) t
  C p.sign * (if p.slope = 0 then (b - a) * u
    else C (1 / (2 * p.slope)) * (v ^ 2 - u ^ 2))

def ends (p : Piece) : Finset Poly := {p.l, p.r, p.l', p.r'}

def tests (p : Piece) : Finset Poly :=
  ((ends p).biUnion fun a => (ends p).image fun b => a - b) ∪ (ends p).image (height p)

def rootsOf (p : Poly) : Finset ℝ := p.roots.toFinset

/-- The derivative numerator for p(t) / (1 + t²)², after cancellation. -/
def station (p : Poly) : Poly := derivative p * D - C 4 * X * p

variable {ι : Type} [Fintype ι]

def profile (f : ι → Piece) (t : ℝ) : Poly := ∑ i, active (f i) t

def breaks (f : ι → Piece) : Finset ℝ :=
  insert (-1) (insert 1 ((Finset.univ.biUnion fun i =>
    (tests (f i)).biUnion rootsOf).filter fun t => t ∈ Set.Icc (-1 : ℝ) 1))

def rightEnd (B : Finset ℝ) (a : ℝ) : ℝ :=
  let T := B.filter fun x => a < x
  if h : T.Nonempty then T.min' h else a

def candidates (f : ι → Piece) : Finset ℝ :=
  let B := breaks f
  B ∪ B.biUnion fun a =>
    let b := rightEnd B a
    (rootsOf (station (profile f ((a + b) / 2)))).filter fun t => a < t ∧ t < b

def directions (P Q : Polygon) (r : ℝ) : Finset Point :=
  ((candidates (parts P Q r)).image (shift r)) ∪
    ((candidates (parts P Q (-r))).image (shift (-r)))

theorem main :
    ∀ (P Q : Polygon) (r : ℝ), 0 < r →
      (∀ R t : ℝ, overlap P Q (shift R t) =
        (profile (parts P Q R) t).eval t / (D.eval t) ^ 2) ∧
      (∀ R t : ℝ, (station (profile (parts P Q R) t)).natDegree ≤ 4) ∧
      (directions P Q r).card ≤ 20 + 1600 * P.n * Q.n ∧
      ∃ z ∈ directions P Q r, z.1 ^ 2 + z.2 ^ 2 = r ^ 2 ∧
        ∀ w : Point, w.1 ^ 2 + w.2 ^ 2 = r ^ 2 → overlap P Q z ≤ overlap P Q w := by
  sorry

end
end OMA.S_mo_168079
