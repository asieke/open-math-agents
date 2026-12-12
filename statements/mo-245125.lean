import Mathlib

/-!
# Biased angel games on the three-dimensional grid

Source https://mathoverflow.net/questions/245125

Use the questioner's discrete convention. One turn consists of an angel
jump of positive sup distance at most k, followed by deletion of up to b
points other than the current location. The deleted points never return.
Changing up to three coordinates by one gives the unit step in this metric.
A winning strategy is expressed by an invariant set of positions. At every
such position the angel can make a legal move that preserves the invariant
against every allowed reply, permitting play forever.

We give a cubic sufficient bound on tolerable bias in dimension three and
answer the equivalence question negatively. For every b at least 26, power
one against b loses, whereas multiplying both parameters by 256b wins.
These games have exactly the same fractional power.
-/

namespace OMA.S_mo_245125

abbrev Axis := Fin 3
abbrev Site := Axis → ℤ
abbrev Board := Finset Site

def jump (k : ℕ) (x y : Site) : Prop :=
  y ≠ x ∧ ∀ d, |y d - x d| ≤ (k : ℤ)

def wins (k b : ℕ) : Prop :=
  ∃ W : Site → Board → Prop, W 0 ∅ ∧
    ∀ x B, W x B → ∃ y, jump k x y ∧ y ∉ B ∧
      ∀ D : Board, D.card ≤ b → y ∉ D → W y (B ∪ D)

theorem main :
    (∀ k b s : ℕ, 0 < b → 0 < s → 2*s ≤ k → 4608*b + 1 < s^3 → wins k b) ∧
    (∀ b : ℕ, 26 ≤ b → ¬ wins 1 b ∧ wins (256*b) ((256*b)*b)) := by
  sorry

end OMA.S_mo_245125
