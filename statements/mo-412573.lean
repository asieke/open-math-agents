import Mathlib

/-!
# Two Schröder path refinements of free cumulants

Source https://mathoverflow.net/questions/412573 (Tom Copeland)
Credit: @asieke

The question singles out the up-step and peak distributions, OEIS A088617 and
A060693. We give a local rule for the whole moment monomial on each path in
both models, including the sign. In particular the six ambiguous paths in the
question split into the stated two classes in each model.

Represent a large Schröder path by its unique first-return decomposition.
Each matched pair of steps encloses a region. Include also the outside region.
For each region count the horizontal steps directly in that region, ignoring
steps in deeper regions. Add one to each of these counts to obtain the parts.
The other model first exchanges horizontal steps and peaks simultaneously.
This refines both statistics by the full list of parts.

We use arbitrary moments m₁, m₂, … over a commutative ring. M below has
constant term one, so the question's shifted moment series is X M. The
equation K(X M) = M characterizes the free cumulant series, equivalently
O K = X where O is the compositional inverse of X M.

Other models mentioned on MathOverflow include noncrossing partitions
and rising-factorial interpretations. For the prime Schröder tree model
see Josuat-Vergès, Menous, Novelli and Thibon, Noncommutative free cumulants.
The aim here is specifically the two path refinements.
-/

namespace OMA.S_mo_412573

open Finset PowerSeries

/-- Empty, H followed by a path, or U p D followed by q. -/
inductive Walk
  | nil
  | flat (q : Walk)
  | arch (p q : Walk)
  deriving DecidableEq

open Walk

def len : Walk → ℕ
  | nil => 0
  | flat q => len q + 1
  | arch p q => len p + len q + 1

def ups : Walk → ℕ
  | nil => 0
  | flat q => ups q
  | arch p q => ups p + ups q + 1

def peaks : Walk → ℕ
  | nil => 0
  | flat q => peaks q
  | arch p q => peaks p + peaks q + if p = nil then 1 else 0

/-- Exchange H and UD, without disturbing the nesting of non-peak arches. -/
def swap : Walk → Walk
  | nil => nil
  | flat q => arch nil (swap q)
  | arch p q => if p = nil then flat (swap q) else arch (swap p) (swap q)

/-- k is the number of horizontal steps already read at the outer level. -/
def parts (k : ℕ) : Walk → List ℕ
  | nil => [k + 1]
  | flat q => parts (k + 1) q
  | arch p q => parts 0 p ++ parts k q

def bounded : ℕ → Finset Walk
  | 0 => {nil}
  | n + 1 =>
    let s := bounded n
    insert nil (s.image flat ∪ (s ×ˢ s).image (fun a => arch a.1 a.2))

def paths (n : ℕ) : Finset Walk :=
  (bounded n).filter fun p => len p = n

variable {R : Type} [CommRing R]

def weight (m : ℕ → R) (p : Walk) : R :=
  (-1) ^ ups p * ((parts 0 p).map m).prod

noncomputable def K (m : ℕ → R) (reindex : Walk → Walk) : PowerSeries R :=
  1 + X * PowerSeries.mk fun n => ∑ p ∈ paths n, weight m (reindex p)

noncomputable def M (m : ℕ → R) : PowerSeries R :=
  1 + X * PowerSeries.mk fun n => m (n + 1)

theorem main :
    (∀ n p, p ∈ paths n ↔ len p = n) ∧
    (∀ p, swap (swap p) = p ∧ len (swap p) = len p ∧
      (∀ j ∈ parts 0 p, 0 < j) ∧ (parts 0 p).sum = len p + 1 ∧
      (parts 0 p).length = ups p + 1 ∧
      (parts 0 (swap p)).length + peaks p = len p + 1) ∧
    (∀ f : Walk → Walk, f = id ∨ f = swap →
      ((paths 3).filter fun p => parts 0 (f p) = [2, 2]).card = 2 ∧
      ((paths 3).filter fun p => parts 0 (f p) = [1, 3] ∨
        parts 0 (f p) = [3, 1]).card = 4) ∧
    ∀ (A : Type) [CommRing A] (m : ℕ → A),
      K m id = K m swap ∧ (K m id).subst ((X : PowerSeries A) * M m) = M m ∧
      ∃ O : PowerSeries A, constantCoeff O = 0 ∧
        ((X : PowerSeries A) * M m).subst O = X ∧
        O.subst ((X : PowerSeries A) * M m) = X ∧ O * K m id = X := by
  sorry

end OMA.S_mo_412573
