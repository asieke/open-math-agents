import Mathlib

/-!
# The positive Ext sum for a representation-finite Schur block

Source: https://mathoverflow.net/questions/283403
Background: Chan and Marczinzik, arXiv:1607.05965, §6.1.
We use Müller's dominant dimension theorem, Rickard's derived
equivalence for Brauer tree algebras, derived invariance of HH,
and the truncated cycle resolution (Bardzell, Locateli and Marcos,
Comm. Algebra 28 (2000), 1615–1639).
Credit: @asieke

We work in the **dimension model of the projective resolutions**.
We derive the comparison with HH in the question from standard
homological data. Here is the dictionary and how one gets the data. Number the vertices 0 through m (n=m+1), with the
zero backtrack at m. Put d=2m. Use the doubled line presentation,
non-backtracking two-steps zero and the two internal backtracks
identified. Then Cartan counts use upward peaks, including stationary
steps. A nonzero backtrack can be written with the up step first.
This also covers m=1, where the corner itself is the dual numbers
and the three-step paths in A vanish by the zero backtrack.
The corner B on vertices below m is the symmetric Brauer line with
m edges, multiplicity one. Write M=Ae, where e defines this corner.
A=End_B(M) has global and dominant dimensions d. Explicitly
M decomposes as B plus the simple at the end m−1. The summand
at m in Ae is the arrow to m−1. In the other direction the
arrow back identifies eA with DM via the symmetrizing form of B
(take value 1 on the surviving backtracks and zero otherwise).
This gives the double centralizer identification by multiplication
on the four corners, including the two one-dimensional off-diagonal
Hom spaces.

* Induce a projective bimodule resolution P of B to the complex
  C = Ae ⊗_B P ⊗_B eA of projective bimodules over A. Its H₀
  is DA by symmetry of B and tensor duality, since eA = DM.
  For positive i its H_i is Tor_i^B(M,DM), zero below d−1 by
  Müller and duality. It is killed by e on both sides, since
  eAe is free over B. It is thus a sum of copies of the simple
  at (m,m). Its Ext into A vanishes below d by tensor-Hom
  adjunction. Indeed, first resolve the right simple into the
  Hom complex with target A. The first d injective terms of A
  are projective-injective with no maps from this simple. Then
  applying derived Hom from the left simple preserves the lower
  bound. These are the two alternatives in the vanishing strip.
* Write B_i for boundaries and Q_i = C_i / B_i. Use Ext into A
  throughout. X,Y,Z record dimensions for Q_i,B_i,C_i and T
  for H_{i+1}. The two long exact sequences come from
  B_i → C_i → Q_i and H_{i+1} → Q_{i+1} → B_i.
  The cochain map on Hom(C,A) has the rank of restriction to
  B_i, since C_{i+1} surjects onto B_i. Thus comparison below
  records cohomology dimensions via adjunction to Hom(P,B).
* For these latter dimensions use derived equivalence to the
  Brauer star (a truncated m-cycle with paths of length m+1
  zero). The standard cochain spaces in degrees 2k,2k+1 have
  one path per start vertex in each length from 0 to m congruent
  to k,k+1 respectively modulo m. The even differential is the
  cyclic difference on the shorter layer. The odd differential
  vanishes except on length zero, where inserting at each of
  m+1 positions gives the full sum plus the starting entry.
  We retain these two linear maps, with their ranks unevaluated.
  For clarity, if a path has length a, the even differential
  extends it to length a+1, with a difference of neighboring
  coefficients. The odd one extends it to length a+m by the
  sum of all insertions. Terms of length above m vanish. Thus
  the common width is m or 2m, and the other layers do not
  change the ranks used in the three adjunction identities.
* Independently use the resolution K ⊗_A DA ⊗_A K with K the
  Koszul bimodule resolution of A (split exact on either side
  when augmented). The quadratic dual is the Auslander algebra
  of the truncated polynomial ring. Indeed the opposite boundary
  backtrack vanishes there, and straightening the peaks to
  valleys gives the usual basis of maps between cyclic modules,
  one through each a ≤ min(i,j), of degree i+j−2a. Equivalently
  this is the quadratic normal form with no overlapping peaks.
  Thus leg counts K-generators. The middle DA and output A
  contribute their two Cartan entries, giving the trace below.
  In internal degree r, the length of the output path plus
  the length of the path dualized in DA is t+r. This follows
  since the bimodule Koszul generators have degrees p and q
  and the DA basis element has negative degree. Hence the
  differential preserves r, raising this sum of lengths by one.
  We allow any homogeneous differential with the stated
  cohomological identifications. No rank, support or nonvanishing
  at the last two degrees is assumed.

These presentations are characteristic-free. Signs between
adjacent backtracks in the quadratic dual are absorbed by rescaling
successive arrows on the line (in characteristic two they agree
already). For m=1 the cyclic difference vanishes and insertion
at the two positions acts by 2, as in the usual periodic dual
numbers resolution.

The theorem evaluates the requested invariant for all such data,
including both final degrees beyond the comparison range.
The six values reported in the question agree in characteristic
three. In that characteristic the formula gives 28, 34 and 36
for n=8,9,10. The field matters already at n=2. It is
a calculation with the two resolutions, taking the above standard
representation-theoretic identifications as inputs. The algebra
and the equivalences of derived categories are not formalized.
-/

namespace OMA.S_mo_283403
open Finset Matrix
open scoped Classical
noncomputable section

abbrev Sq (m : ℕ) := Matrix (Fin (m+1)) (Fin (m+1)) ℤ

def bidiag (m : ℕ) : Sq m := fun i j =>
  (if i = j then 1 else 0) + if i.val+1 = j.val then 1 else 0

def cartan (m : ℕ) := bidiag m * (bidiag m)ᵀ

def leg (m p : ℕ) : Sq m := fun i j =>
  ∑ a ∈ range (min i.val j.val + 1), if i.val+j.val-2*a = p then 1 else 0

def term (m t : ℕ) : ℤ :=
  ∑ p ∈ range (2*m+1), ∑ q ∈ range (2*m+1),
    if p+q=t then trace (leg m p * cartan m * (leg m q * cartan m)) else 0

/-- The three arrow ranks in x_j → y_j → z_j → x_(j+1). -/
structure LES (x y z : ℕ → ℕ) where
  a : ℕ → ℕ
  b : ℕ → ℕ
  c : ℕ → ℕ
  zero : x 0 = a 0
  next : ∀ j, x (j+1) = c j + a (j+1)
  mid : ∀ j, y j = a j + b j
  right : ∀ j, z j = b j + c j

structure Induced (m : ℕ) where
  X : ℕ → ℕ → ℕ
  Y : ℕ → ℕ → ℕ
  Z : ℕ → ℕ → ℕ
  T : ℕ → ℕ → ℕ
  first : ∀ i, LES (X i) (Z i) (Y i)
  second : ∀ i, LES (Y i) (X (i+1)) (T i)
  proj : ∀ i j, Z i (j+1) = 0
  strip : ∀ i j, i+1 < 2*m-1 ∨ j < 2*m → T i j = 0

variable {m : ℕ}

def prev (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => f j

def cohom (R : Induced m) (i : ℕ) : ℤ :=
  (R.Z i 0 : ℤ) - (R.first i).b 0 - prev (fun j => (R.first j).b 0) i

/-- The vertex through which the path factors as an up step
(possibly stationary) followed by a down step (possibly stationary). -/
abbrev Peak {m : ℕ} (i j : Fin (m+1)) :=
  {b : Fin (m+1) // (i = b ∨ i.val+1 = b.val) ∧ (j = b ∨ j.val+1 = b.val)}

abbrev Valley {m : ℕ} (p : ℕ) (i j : Fin (m+1)) :=
  {a : Fin (min i.val j.val+1) // i.val+j.val-2*a.val = p}

/-- Bidegree, four corners, and one basis element on each leg,
in the dual middle and at the output. -/
abbrev Slot (m t : ℕ) :=
  Σ p : Fin (2*m+1), Σ q : Fin (2*m+1),
  Σ i : Fin (m+1), Σ j : Fin (m+1), Σ k : Fin (m+1), Σ l : Fin (m+1),
  Fin (if p.val+q.val=t then 1 else 0) × Valley p.val i j × Peak j k × Valley q.val k l × Peak l i

def plen {m : ℕ} {i j : Fin (m+1)} (b : Peak i j) :=
  (b.val.val - i.val) + (b.val.val - j.val)

def weight {m t : ℕ} : Slot m t → ℕ
  | ⟨_, _, _, _, _, _, _, _, b, _, e⟩ => plen b + plen e

abbrev W (F : Type) (m t : ℕ) := Slot m t → F

structure Graded (F : Type) [Field F] (m : ℕ) where
  d : ∀ t, W F m t →ₗ[F] W F m (t+1)
  chain : ∀ t x, d (t+1) (d t x) = 0
  homogeneous : ∀ t (x : W F m t) (u : Slot m (t+1)),
    (∀ v : Slot m t, weight u = weight v + 1 → x v = 0) → d t x u = 0

variable {F : Type} [Field F]

def boundaries (K : Graded F m) : ∀ t, Submodule F (W F m t)
  | 0 => ⊥
  | t+1 => LinearMap.range (K.d t)

def extK (K : Graded F m) (t : ℕ) :=
  let Z := LinearMap.ker (K.d t)
  Module.finrank F (Z ⧸ (boundaries K t).comap Z.subtype)

variable (F : Type) [Field F] (m : ℕ) [NeZero m]
abbrev V := ZMod m → F

def diff : V F m →ₗ[F] V F m where
  toFun x i := x (i+1) - x i
  map_add' x y := by ext i; simp; ring
  map_smul' a x := by ext i; simp [mul_sub]

def bump : V F m →ₗ[F] V F m where
  toFun x i := x i + ∑ j, x j
  map_add' x y := by ext i; simp [sum_add_distrib]; ring
  map_smul' a x := by ext i; simp [mul_add, mul_sum]

def evenRank : ℤ := Module.finrank F (LinearMap.range (diff F m))

def oddRank (k : ℕ) : ℤ :=
  if m ∣ k+1 then Module.finrank F (LinearMap.range (bump F m)) else 0

def width (k : ℕ) : ℤ := (m : ℤ) + if m ∣ k then (m : ℤ) else 0

structure Block where
  R : Induced m
  adjZero : cohom R 0 = width m 0 - evenRank F m
  adjOdd : ∀ k, cohom R (2*k+1) = width m (k+1) - evenRank F m - oddRank F m k
  adjEven : ∀ k, cohom R (2*k+2) = width m (k+1) - oddRank F m k - evenRank F m
  K : Graded F m
  identify : ∀ t, R.X 0 t = extK K t

def jump : ℕ := if ((m+1 : ℕ) : F) = 0 then 1 else 0

/-- Every degree and the positive sum, uniformly in the cutoff. -/
theorem main : ∀ (F : Type) [Field F] (m : ℕ) [NeZero m] (A : Block F m),
    extK A.K 0 = m+1 ∧
    (∀ k, k < 2*m-1 →
      extK A.K (2*k+1) = 1 + (if k+1 = m then jump F m else 0) ∧
      extK A.K (2*k+2) = 1 + (if k+1 = m then jump F m else 0)) ∧
    extK A.K (4*m-1) = 1 ∧ extK A.K (4*m) = 1 ∧
    (∀ i, 4*m < i → extK A.K i = 0) ∧
    ∀ N, 4*m ≤ N →
      ∑ i ∈ range N, extK A.K (i+1) = 4*m + 2*jump F m := by
  sorry

end
end OMA.S_mo_283403
