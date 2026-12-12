import Mathlib

/-!
# Directed cage graphs

Source https://mathoverflow.net/questions/248003 (Erel Segal-Halevi)

We use the oriented-graph convention discussed in the comments on the
question. There are no loops, repeated edges or pairs of opposite arcs.
Each edge has one tail, with exactly two outgoing edges per vertex. The
cycle condition uses the underlying undirected graph. A cycle is a connected
2-regular subgraph, with connectedness expressed by crossing every nontrivial
cut of its vertices.

The answer is a threshold in the ordinary undirected extremal numbers
ex(n, {C₃, …, C_{g-1}}). We compute these by the local edge counts below.
The theorem includes the equivalence with forbidding short cycles, proves
the threshold lies within a finite bound, and shows that every qualifying
2n-edge graph at the first crossing has girth exactly g and admits the
required orientation. No in-degree constraint is imposed.
-/

namespace OMA.S_mo_248003

open Finset

abbrev Family := Finset (Finset ℕ)

/-- All graph edges are unordered pairs of distinct vertices of V. -/
def GraphOn (V : Finset ℕ) (E : Family) : Prop := E ⊆ V.powersetCard 2

def inside (E : Family) (S : Finset ℕ) : Family := E.filter fun e => e ⊆ S

def starAt (E : Family) (x : ℕ) : Family := E.filter fun e => x ∈ e

def Crosses (F : Family) (S : Finset ℕ) : Prop :=
  ∀ A ⊆ S, A.Nonempty → (S \ A).Nonempty → ∃ e ∈ F, ¬e ⊆ A ∧ ¬e ⊆ S \ A

def Cycle (E : Family) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ ∃ F ⊆ inside E S, (∀ x ∈ S, (starAt F x).card = 2) ∧ Crosses F S

def NoShort (g : ℕ) (V : Finset ℕ) (E : Family) : Prop :=
  ∀ S ⊆ V, Cycle E S → g ≤ S.card

def ExactGirth (g : ℕ) (V : Finset ℕ) (E : Family) : Prop :=
  NoShort g V E ∧ ∃ S ⊆ V, Cycle E S ∧ S.card = g

/-- Match each edge to one of the two outgoing slots at its tail. -/
def TwoOut (V : Finset ℕ) (E : Family) : Prop :=
  ∃ f : E ≃ (V × Fin 2), ∀ e : E, (f e).1.val ∈ e.val

def Directed (g n : ℕ) : Prop :=
  ∃ E, GraphOn (range n) E ∧ ExactGirth g (range n) E ∧ TwoOut (range n) E

/-- An entirely undirected test on small subsets. -/
def Sparse (g : ℕ) (V : Finset ℕ) (E : Family) : Prop :=
  ∀ S ∈ V.powerset, S.Nonempty → S.card < g → (inside E S).card < S.card

/-- The ordinary girth extremal number, by finite maximization. -/
def extremal (g n : ℕ) : ℕ :=
  (((range n).powersetCard 2).powerset.filter fun E =>
    ∀ S ∈ (range n).powerset, S.Nonempty → S.card < g →
      (inside E S).card < S.card).sup Finset.card

def bound (g : ℕ) : ℕ := 5 * 6 ^ g

def threshold (g : ℕ) : ℕ :=
  let s := (Icc 1 (bound g)).filter fun n => 2 * n ≤ extremal g n
  if h : s.Nonempty then s.min' h else 0

theorem main :
    ∀ g : ℕ, 3 ≤ g →
      (∀ V E, GraphOn V E → (Sparse g V E ↔ NoShort g V E)) ∧
      threshold g ∈ Icc 1 (bound g) ∧
      IsLeast {n | Directed g n} (threshold g) ∧
      ∀ E : Family, GraphOn (range (threshold g)) E → Sparse g (range (threshold g)) E →
        E.card = 2 * threshold g →
          ExactGirth g (range (threshold g)) E ∧ TwoOut (range (threshold g)) E := by
  sorry

end OMA.S_mo_248003
