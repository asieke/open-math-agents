import Mathlib

/-!
# A closed Lorentz manifold whose points of spacelike incompleteness do not form an open set

Source: https://mathoverflow.net/questions/470574
Credit: @asieke

Use a suspension of a two-torus times a transverse circle. In coordinates
(u,x,y,z), take z modulo 2π and take (x,y) modulo the lattice
(m+n√2,m−n√2) with m,n integers. Also identify
(u,x,y,z) with (u+T,exp(−T)x,exp(T)y,z), where T = log(3+2√2).
The fiber map in lattice coordinates is the determinant-one integer matrix
with rows (3,−4),(−2,3). The resulting mapping torus is smooth, connected,
compact and without boundary.

Write v,X,p,w for the respective conjugate momenta. Define the inverse
metric by its quadratic form, twice the geodesic Hamiltonian,

  2H = v² + w² + 2Xp + p² exp(2u) (sin² z − sin²(πu/T)).

The (X,p) block has determinant −1. This gives Lorentzian signature (3,1).
The momenta X,p scale by exp(T), exp(−T), respectively. Both Xp and
p² exp(2u) are invariant and B² is periodic, so the form descends.

Both X and p are constants of motion. The flow on the cover reduces to
the four-dimensional smooth Hamilton system below in ((u,v),(z,w)).
The x,y equations just take primitives of p and
X + p exp(2u)(sin² z − sin²(πu/T)), respectively. Thus they exist
throughout every compact interval of existence of the reduced flow.

For an initial point the exponential is undefined on some spacelike
vector precisely when some initial covector with H > 0 has no trajectory
up to some positive time L. Indeed the metric identifies tangent and
cotangent vectors, and rescaling the initial velocity by L turns that
time into time one. A geodesic on the quotient lifts on the same time
interval. The bad set on the cover is independent of the two cyclic
coordinates. An open set downstairs would have open preimage and hence
open intersection with the displayed (u,z) slice.

We exhibit an incomplete spacelike direction at u=z=0. At every point
with sin z ≠ 0, all initial velocities have solutions to arbitrary times.
-/

namespace OMA.S_mo_470574

open Real Set Filter Function
open scoped Topology ContDiff

abbrev State := (ℝ × ℝ) × (ℝ × ℝ)

noncomputable def T : ℝ := log (3+2*√2)
noncomputable def freq := π/T
noncomputable def B (u : ℝ) := sin (freq*u)
noncomputable def W (p u : ℝ) := |p| * exp u

noncomputable def field (p : ℝ) (q : State) : State :=
  ((q.1.2, W p q.1.1 ^ 2 *
      (B q.1.1 ^ 2 + B q.1.1 * freq * cos (freq*q.1.1) - sin q.2.1 ^ 2)),
   (q.2.2, - W p q.1.1 ^ 2 * sin q.2.1 * cos q.2.1))

noncomputable def twiceH (X p : ℝ) (q : State) :=
  q.1.2 ^ 2 + q.2.2 ^ 2 + 2*X*p + W p q.1.1 ^ 2 * (sin q.2.1 ^ 2 - B q.1.1 ^ 2)

def ExistsTo (p : ℝ) (x : State) (L : ℝ) :=
  ∃ q : ℝ → State, q 0 = x ∧ ∀ t ∈ Icc 0 L, HasDerivAt q (field p (q t)) t

def Bad (u z : ℝ) :=
  ∃ v X p w : ℝ, 0 < twiceH X p ((u,v),(z,w)) ∧
    ∃ L : ℝ, 0 < L ∧ ¬ ExistsTo p ((u,v),(z,w)) L

def Descends :=
  (∀ m n : ℤ,
    exp (-T) * (m+n*√2) = ((3*m-4*n:ℤ):ℝ) + ((3*n-2*m:ℤ):ℝ)*√2 ∧
    exp T * (m-n*√2) = ((3*m-4*n:ℤ):ℝ) - ((3*n-2*m:ℤ):ℝ)*√2) ∧
  ∀ X p u v z w : ℝ,
    twiceH (exp T*X) (exp (-T)*p) ((u+T,v),(z,w)) = twiceH X p ((u,v),(z,w))

theorem main :
    Descends ∧ Bad 0 0 ∧ (∀ p : ℝ, ∀ x : State, sin x.2.1 ≠ 0 → ∀ L : ℝ, 0 < L → ExistsTo p x L) ∧
    ¬ IsOpen {q : ℝ × ℝ | Bad q.1 q.2} := by
  sorry

end OMA.S_mo_470574
