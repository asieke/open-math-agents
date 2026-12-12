import Mathlib

/-!
# Enumerating holomorphic eta quotients, with the character free

Source: https://mathoverflow.net/questions/356070
Question by Henri Cohen (CC BY-SA). Formalization by @asieke.

Use the standard arithmetic description. Write N = ∏ pᵢ^eᵢ in distinct
primes, eᵢ > 0. A divisor d has coordinates jᵢ between 0 and eᵢ.
The output exponent vector x denotes ∏_{d∣N} η(dz)^x_d, with negative
exponents allowed. The weight is r/2. For odd r take 4∣N, as usual
for the theta multiplier. We allow the character to vary.

Use the two mod 24 tests (at infinity and zero) and nonnegative cusp
orders. At denominator t with coordinates i, the row before division by
24 gcd(t,N/t) has coefficients

    N gcd(t,d)²/(td) = ∏ pᵢ^(eᵢ − |iᵢ−jᵢ|).

These are the classical Newman and Ligozat criteria. For odd r, divide
by the appropriate power of θ = η(2z)^5/(η(z)^2 η(4z)^2) when checking
the multiplier. This leaves both congruences unchanged modulo 24.
The Lean target is the enumeration algorithm on these arithmetic data,
not a new proof of the transformation or cusp formulas. It applies to
every such prime box, even allowing nonprime radices greater than one.

The first two extra slots are the integer quotients for the mod 24 tests.
After the three equalities use weighted cusp rows in any order without
repetition. Their sum is known in advance. At each step the current
lattice columns are projected onto the next integral kernel using one
Bézout vector. Thus only one arithmetic progression of possible row
values is explored. Each direction is computed once for the whole tree.
-/

open Finset
namespace OMA.S_mo_356070

abbrev Box {n : ℕ} (e : Fin n → ℕ) := (i : Fin n) → Fin (e i+1)
abbrev Slots {n : ℕ} (e : Fin n → ℕ) := Option (Option (Box e))
abbrev Vec (ι : Type) := ι → ℤ
abbrev Form (ι : Type) := Vec ι →ₗ[ℤ] ℤ

variable {ι : Type}

def bez (a : Form ι) (C : ι → Vec ι) : List ι → Vec ι
  | [] => 0
  | j::l =>
    let v := bez a C l
    Int.gcdA (a v) (a (C j)) • v + Int.gcdB (a v) (a (C j)) • C j

def project (a : Form ι) (C : ι → Vec ι) (v : Vec ι) (j : ι) :=
  C j - (a (C j) / a v) • v

def prepare (J : List ι) (C : ι → Vec ι) : List (Form ι × Option ℤ) →
    List (Form ι × Option ℤ × Vec ι)
  | [] => []
  | (a,b)::l =>
    let v := bez a C J
    (a,b,v) :: prepare J (project a C v) l

def choices (s g lo hi : ℤ) : Finset ℤ :=
  if g = 0 then (if lo ≤ s ∧ s ≤ hi then {0} else ∅)
  else
    let left := -((s-lo)/g)
    (range (((hi-s)/g)+1-left).toNat).image (fun n : ℕ => left+(n:ℤ))

def bounds (b : Option ℤ) (B : ℤ) :=
  match b with
  | some c => (c,c)
  | none => (0,B)

def charge (b : Option ℤ) (z : ℤ) := if b.isSome then 0 else z

def walk [Fintype ι] [DecidableEq ι] (x : Vec ι) (B : ℤ) :
    List (Form ι × Option ℤ × Vec ι) → Finset (Vec ι)
  | [] => {x}
  | (a,b,v)::l =>
    let u := bounds b B
    (choices (a x) (a v) u.1 u.2).biUnion fun k =>
      let y := x+k • v
      walk y (B-charge b (a y)) l

variable {n : ℕ} {e : Fin n → ℕ}

def power (p : ℤ) (E : ℕ) (i j : Fin (E+1)) :=
  p^(E-Nat.dist i.val j.val)

def mass (p : ℤ) (E : ℕ) (i : Fin (E+1)) :=
  if i.val = 0 ∨ i.val = E then p else p-1

def entry (p : Fin n → ℕ) (i j : Box e) :=
  ∏ k, power (p k) (e k) (i k) (j k)

def factor (p : Fin n → ℕ) (i : Box e) :=
  ∏ k, mass (p k) (e k) (i k)

def budget (p e : Fin n → ℕ) (r : ℕ) : ℤ :=
  r * ∏ k, (p k+1:ℤ)*(p k:ℤ)^e k

def level (p : Fin n → ℕ) (j : Box e) : ℤ :=
  ∏ k, (p k:ℤ)^(j k).val

def colevel (p : Fin n → ℕ) (j : Box e) : ℤ :=
  ∏ k, (p k:ℤ)^(e k-(j k).val)

def admissible (p : Fin n → ℕ) (r : ℕ) (z : Vec (Box e)) : Prop :=
  ∑ j, z j = r ∧ 24 ∣ ∑ j, level p j * z j ∧ 24 ∣ ∑ j, colevel p j * z j ∧
  ∀ i, 0 ≤ ∑ j, entry p i j * z j

def slot (j : Box e) : Slots e := some (some j)

def dot (f : Box e → ℤ) : Form (Slots e) :=
  ∑ j, f j • LinearMap.proj (slot j)

def eqs (p e : Fin n → ℕ) (r : ℕ) : List (Form (Slots e) × Option ℤ) :=
  [(dot (fun _ => 1),some r),
   (dot (level p) - (24:ℤ) • LinearMap.proj none,some 0),
   (dot (colevel p) - (24:ℤ) • LinearMap.proj (some none),some 0)]

def cusp (p : Fin n → ℕ) (i : Box e) : Form (Slots e) :=
  factor p i • dot (entry p i)

def rows (p : Fin n → ℕ) (r : ℕ) (L : List (Box e)) :=
  eqs p e r ++ L.map fun i => (cusp p i,none)

def answer (p : Fin n → ℕ) (r : ℕ) (L : List (Box e)) (J : List (Slots e)) :=
  (walk 0 (budget p e r) (prepare J (fun j => Pi.single j 1) (rows p r L))).image
    (fun x j => x (slot j))

theorem main :
    (∀ (n : ℕ) (p e : Fin n → ℕ), (∀ i, 1 < p i) → (∀ i, 0 < e i) →
      ∀ (r : ℕ) (L : List (Box e)) (J : List (Slots e)),
      L.Nodup → (∀ i, i ∈ L) → (∀ j, j ∈ J) →
      ∀ z, z ∈ answer p r L J ↔ admissible p r z) ∧
    (∀ s g lo hi : ℤ, 0 ≤ g →
      (choices s g lo hi).card ≤ ((hi-lo)/g).toNat + 1) := by
  sorry

end OMA.S_mo_356070
