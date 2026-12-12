import Mathlib

/-!
# Joint holonomy of a submanifold and the ambient connection

Source: https://mathoverflow.net/questions/491312 by Yuanjiu Lyu
Credit: @asieke

We use the naturality requirement that the map sends transport along
a based loop in N to transport along that same loop in M. The comments
by Robert Bryant give related examples. For arbitrary N take the subgroup
of simultaneous transports. The map exists exactly when the second
transport is trivial whenever the first is. The induced map is then
automatically a homomorphism on the first projection. Values outside
that projection have no significance.

Here is a realization result for the totally geodesic follow-up. Then
ambient transport splits as intrinsic and normal transport. Its image
along loops in N projects onto Hol(N). For the equator in the unit sphere
the normal vector is parallel, giving the usual block inclusion. In general
the normal block need not be determined by the tangent block. Indeed any
countably generated subgroup of O(m) × O(q) can occur as the joint group
of the two blocks after adding two trivial tangent directions, even with
both metrics flat. Completeness is not imposed.

We formalize the flat example by its atlas and transport along polygonal
paths. Use the two open subsets zone false and zone true of the plane.
They are the lower and upper half planes with the disjoint vertical
strips bridge i added to both. Their overlap is exactly these strips.
Take each chart times Euclidean m-space times Euclidean q-space. Glue
over bridge i by the identity on the plane and the orthogonal pair
seam g i on the fibers, from false to true. This is a Euclidean vector
bundle over the union, a smooth Hausdorff manifold. All coordinate
changes are isometries. The last q coordinates zero specify a totally
geodesic subbundle. Its tangent transport is the identity in the two
planar directions together with the first block.

Transport is constant inside each chart. Track records the planar segment
and chart-change rules, with products in transport order. Any piecewise
smooth loop can be subdivided into pieces lying in coordinate balls and
each piece replaced by a chord with the same endpoint data and transport.
Projection discards the fiber coordinates. Conversely every closed track
is realized along the zero section. Thus this description computes the
whole joint group, even for ambient loops. The group calculation is
independent of dimension and works for arbitrary structure groups. For
a concrete obstruction use m=q=1 and B=O(1) with b the reflection.
-/

namespace OMA.S_mo_491312

open Set

abbrev Pt := ℝ × ℝ

def bridge (i : ℕ) (p : Pt) := |p.1 - 3*(i:ℝ)| < 1

def zone (b : Bool) (p : Pt) :=
  (if b then 0 < p.2 else p.2 < 0) ∨ ∃ i, bridge i p

def Line (b : Bool) (p q : Pt) :=
  ∀ t ∈ Icc (0:ℝ) 1, zone b ((1-t) • p + t • q)

variable {G : Type} [Group G]

def seam (g : ℕ → G) : ℕ → G
  | 0 => 1
  | n+1 => g n

inductive Track (g : ℕ → G) : Bool → Pt → Bool → Pt → G → Prop
  | segment {b p q} (h : Line b p q) : Track g b p b q 1
  | changeChart {p i} (h : bridge i p) : Track g false p true p (seam g i)
  | reverse {b p c q x} : Track g b p c q x → Track g c q b p x⁻¹
  | join {b p c q d r x y} : Track g b p c q x → Track g c q d r y → Track g b p d r (y*x)

def Hol (g : ℕ → G) := {x | Track g false 0 false 0 x}

def Descends {A B : Type} (S : Set (A × B)) :=
  ∃ f : A → B, ∀ z ∈ S, f z.1 = z.2

theorem main :
    (∀ (A B : Type) [Group A] [Group B] (S : Subgroup (A × B)),
      Descends (S : Set (A × B)) ↔ ∀ b, (1,b) ∈ S → b = 1) ∧
    (∀ i j p, bridge i p → bridge j p → i = j) ∧
    (∀ p, zone false p ∧ zone true p ↔ ∃ i, bridge i p) ∧
    (∀ (G : Type) [Group G] (g : ℕ → G), Hol g = (Subgroup.closure (range g) : Set G)) ∧
    (∀ (A B : Type) [Group A] [Group B] (b : B), b ≠ 1 →
      ¬ Descends (Hol (fun _ => ((1:A),b)))) := by
  sorry

end OMA.S_mo_491312
