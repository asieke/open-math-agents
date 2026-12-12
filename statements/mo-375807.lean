import Mathlib

/-!
# A local turn rule for the nonreduced plabic permutation

Source: https://mathoverflow.net/questions/375807
Background: A. Postnikov, Total positivity, Grassmannians, and networks,
arXiv:math/0609764, on Grassmann necklaces. For dimer heights see
C. Boutillier, thesis, §1.4.2.
Credit: @asieke

Cap the disk by joining each boundary black vertex to one outside
white hub. A spoke is used exactly when its black boundary point was
unmatched inside. Orient each edge from black to white. The two
opposite cyclic turns of the alternating strands are permutations of
the edge set, one preserving each endpoint. The region on the plus
side of a crossing is the minus region of either next crossing under
these two turns. The outside sectors are indexed so that a spoke at
i separates plus sector i from minus sector i+1.

Use the sphere Euler count with one root in each component, including
possible interior components, and connectedness of the dual. These
and the local turn identities suffice. The signed degree demand is
one on each black vertex, minus one on each interior white vertex,
and minus the number of unused boundary points on the hub. The
result allows general demands. Take any integral reference r with
the right degrees, for instance a signed tree flow in each component
or a single matching. The reference need not respect capacities.

Start at each sector and propagate integer labels across crossings,
paying 1-r in one direction and r in the other. Keep the minimum
including the old label. One round per region suffices. The resulting
crossing loads are a matching, attaining the maximum occupancy of
every cyclic prefix at once. This gives the lexicographically first
basis for that cyclic order. The change on moving the starting sector
then reads off the decorated permutation by the Grassmann necklace
rule. For a fixed point, a bit of 1 means a coloop and 0 means a loop.
All Plücker weights are positive on supported matchings, so the
support determines the cell. No matching support list is an input.
-/

namespace OMA.S_mo_375807
open Finset
open scoped Classical
noncomputable section

structure Roads (E V F : Type) (n : ℕ) where
  black : E → V
  white : E → V
  turnB : Equiv.Perm E
  turnW : Equiv.Perm E
  minus : E → F
  plus : E → F
  roots : Finset V
  hub : V
  spoke : ZMod n ↪ E
  sector : ZMod n → F

variable {E V F : Type} [Fintype E] [Fintype V] [Fintype F]
variable {n : ℕ} [NeZero n] (G : Roads E V F n)

structure Sphere : Prop where
  turnsB : ∀ e, G.black (G.turnB e) = G.black e ∧ G.minus (G.turnB e) = G.plus e
  turnsW : ∀ e, G.white (G.turnW e) = G.white e ∧ G.minus (G.turnW e) = G.plus e
  separate : ∀ e, G.black e ≠ G.hub
  spokes : ∀ e, G.white e = G.hub ↔ ∃ i, G.spoke i = e
  rim : ∀ i, G.plus (G.spoke i) = G.sector i ∧ G.minus (G.spoke i) = G.sector (i+1)
  components : ∀ S : Finset V, S.Nonempty →
    (∀ e, G.black e ∈ S ↔ G.white e ∈ S) → ∃ v ∈ S, v ∈ G.roots
  dual : ∀ S : Finset F, S.Nonempty → S ≠ univ →
    ∃ e, (G.minus e ∈ S ∧ G.plus e ∉ S) ∨ (G.plus e ∈ S ∧ G.minus e ∉ S)
  euler : Fintype.card V + Fintype.card F = Fintype.card E + 1 + G.roots.card

def degree (r : E → ℤ) (v : V) :=
  ∑ e, r e * ((if G.black e = v then 1 else 0) - if G.white e = v then 1 else 0)

def Matching (a : V → ℤ) (x : E → ℤ) :=
  degree G x = a ∧ ∀ e, x e = 0 ∨ x e = 1

def useAt (x : E → ℤ) (j : ZMod n) := 1 - x (G.spoke j)

def prefixCount (x : E → ℤ) (i : ZMod n) (k : ℕ) :=
  ∑ t ∈ range k, useAt G x (i + (t : ZMod n))

def Leading (a : V → ℤ) (i : ZMod n) (x : E → ℤ) :=
  Matching G a x ∧ ∀ y, Matching G a y → ∀ k, prefixCount G y i k ≤ prefixCount G x i k

def source (e : E × Bool) := if e.2 then G.minus e.1 else G.plus e.1
def target (e : E × Bool) := if e.2 then G.plus e.1 else G.minus e.1

def toll (r : E → ℤ) (e : E × Bool) := if e.2 then 1-r e.1 else r e.1

def offer (r : E → ℤ) (d : F → ℤ) (v : F) (e : E × Bool) :=
  if target G e = v then d (source G e) + toll r e else d v

def pass (r : E → ℤ) (d : F → ℤ) (v : F) :=
  (insert (d v) (univ.image (offer G r d v))).min' (insert_nonempty _ _)

def labels (r : E → ℤ) (i : ZMod n) : ℕ → F → ℤ
  | 0 => fun v => if v = G.sector i then 0 else
      (Fintype.card F : ℤ) * (1 + ∑ e, |r e|)
  | k+1 => pass G r (labels r i k)

def probe (r : E → ℤ) (i : ZMod n) (e : E) :=
  let d := labels G r i (Fintype.card F)
  r e + d (G.plus e) - d (G.minus e)

def readout (r : E → ℤ) (i : ZMod n) : ZMod n :=
  i + ∑ j, (useAt G (probe G r (i+1)) j - useAt G (probe G r i) j) • j

def mark (r : E → ℤ) (i : ZMod n) : ℤ := useAt G (probe G r i) i

theorem main : ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F]
    {n : ℕ} [NeZero n] (G : Roads E V F n), Sphere G →
    ∀ (a : V → ℤ) (r : E → ℤ), degree G r = a → (∃ x, Matching G a x) →
      (∀ i, pass G r (labels G r i (Fintype.card F)) = labels G r i (Fintype.card F)) ∧
      (∀ i, Leading G a i (probe G r i)) ∧
      Function.Bijective (readout G r) ∧
      (∀ i x y, Leading G a i x → Leading G a (i+1) y →
        ∀ j, useAt G y j + (if i = j then 1 else 0) =
          useAt G x j + (if readout G r i = j then 1 else 0)) ∧
      ∀ i, readout G r i = i → ∀ x, Matching G a x → useAt G x i = mark G r i := by
  sorry

end
end OMA.S_mo_375807
