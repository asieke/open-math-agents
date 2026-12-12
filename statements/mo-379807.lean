import Mathlib

/-!
# Values and exact forms of three-color Hackenbush stalks

Source: https://mathoverflow.net/questions/379807
Related: https://mathoverflow.net/questions/267112
Credit: @asieke

We use finite positions and normal play as in the discussion. A game form
is a pair of finite sets of earlier forms. Encode it by pairing the two
binary masks. This retains dominated and reversible moves and identifies
duplicates, as for Conway games before canonicalization. Numeric order
of codes plays no role in game comparison. False denotes Left.

The stalk answer is lexicographic. Read upward from the ground, with
red < green < blue. End lies strictly between red and blue but is
incomparable with green. No two different strings have the same
value. To test a given game for a stalk value it suffices to compare
only words no longer than its birthday, even for a highly noncanonical
input. For the exact game form a local chain test deletes the last cut.

For the broader meaning of tree in the question, allow any graph with
just one edge incident with the ground. Removing that stem leaves an
arbitrary graph rooted at its top. Multiple edges and loops are fine.
Number the n remaining edges and use 2n vertex slots besides the root,
which suffices by counting endpoints. A path-connected vertex is one
belonging to every set containing the root and closed under traversing
each retained edge. Dead components can be left in place as no further
deletion can restore a path. Cutting the stem gives zero. Every other
cut retains the stem.

We give an algebraic parametrization of all values in this larger case
and a finite inverse test for exact forms. Use pairs of zero or unit
vectors as columns. At each subset of indices, test membership in the
span of the retained differences, then form the two masks from smaller
subsets. The three colors give disjoint copies of the resulting value
order. The form test strips the zero cuts and fixes the matrix size by
the longest play.

For arbitrary input values we can remove the root without knowing a
graph. Pass to the least equivalent mask code, found in a finite
interval bounded by the input. All nonzero positions accessible from
it, including itself, must have the same comparison with zero. This
determines the color uniquely. Removing the zero cuts then recovers
the value above the stem. In particular the test for that value in
the matrix spectrum is independent of the input presentation and of
the color. The value parametrization for general graphs does
not assert a decision bound on their size.
-/

namespace OMA.S_mo_379807
open Finset
open scoped Classical

inductive Hue where
  | red | green | blue
  deriving DecidableEq

open Hue

def permits (c : Hue) (s : Bool) : Prop :=
  if s then c ≠ blue else c ≠ red

def make (f : Bool → Finset ℕ) : ℕ :=
  Nat.pair (equivBitIndices.symm (f false)) (equivBitIndices.symm (f true))

def mask (g : ℕ) (s : Bool) : {t : Finset ℕ // ∀ x ∈ t, x < g} :=
  ⟨equivBitIndices (if s then (Nat.unpair g).2 else (Nat.unpair g).1), by
    intro x h
    rw [equivBitIndices_apply,List.mem_toFinset] at h
    refine (Nat.lt_two_pow_self.trans_le (Nat.two_pow_le_of_mem_bitIndices h)).trans_le ?_
    split
    · exact Nat.unpair_right_le _
    · exact Nat.unpair_left_le _⟩

def opts (g : ℕ) (s : Bool) := (mask g s).val

def Below (a b : ℕ) : Prop :=
  (∀ u ∈ opts a false, ¬ Below b u) ∧ (∀ v ∈ opts b true, ¬ Below v a)
termination_by a+b
decreasing_by
  · have := (mask a false).property u (by assumption)
    omega
  · have := (mask b true).property v (by assumption)
    omega

def EqualValue (g h : ℕ) := Below g h ∧ Below h g

def birth (g : ℕ) : ℕ :=
  univ.sup fun s : Bool => (opts g s).attach.sup fun x => birth x.val + 1
termination_by g
decreasing_by exact (mask g s).property _ x.property

noncomputable def stem (c : Hue) (g : ℕ) : ℕ :=
  make fun s => (if permits c s then {0} else ∅) ∪
    (opts g s).attach.image (fun x => stem c x.val)
termination_by g
decreasing_by exact (mask g s).property _ x.property

noncomputable def stalk : List Hue → ℕ
  | [] => 0
  | c::w => stem c (stalk w)

def level : Hue → ℕ
  | red => 0
  | green => 1
  | blue => 2

def lex : List Hue → List Hue → Prop
  | [], [] => True
  | [], d::_ => d = blue
  | c::_, [] => c = red
  | c::u, d::v => if c=d then lex u v else level c < level d

def ChainForm (g : ℕ) : Prop :=
  g = 0 ∨ ∃ u : Fin g, (∃ s, u.val ∈ opts g s) ∧
    (∀ s, (opts g s).erase u.val = opts u.val s) ∧ ChainForm u.val
termination_by g
decreasing_by exact u.isLt

def strip (g : ℕ) : ℕ :=
  make fun s => ((opts g s).erase 0).attach.image (fun x => strip x.val)
termination_by g
decreasing_by exact (mask g s).property _ (mem_of_mem_erase x.property)

def RootPattern (c : Hue) (g : ℕ) : Prop :=
  (∀ s, 0 ∈ opts g s ↔ permits c s) ∧
    ∀ s, ∀ u ∈ opts g s, u ≠ 0 → RootPattern c u
termination_by g
decreasing_by exact (mask g s).property u (by assumption)

noncomputable def least (g : ℕ) :=
  Nat.find (show ∃ x, x = g ∨ EqualValue x g from ⟨g, Or.inl rfl⟩)

def Profile (c : Hue) (g : ℕ) : Prop :=
  (Below g 0 ↔ c = red) ∧ (Below 0 g ↔ c = blue) ∧
    ∀ s, ∀ u ∈ opts g s, u ≠ 0 → Profile c u
termination_by g
decreasing_by exact (mask g s).property u (by assumption)

abbrev Vertex (n : ℕ) := Option (Fin (2*n))
abbrev Vec (n : ℕ) := Fin (2*n) → ℚ

variable {n : ℕ}

def connected (u v : Fin n → Vertex n) (A : Finset (Fin n)) (x : Vertex n) : Prop :=
  ∀ P : Vertex n → Prop, P none → (∀ i ∈ A, P (u i) ↔ P (v i)) → P x

def active (u v : Fin n → Vertex n) (A : Finset (Fin n)) (i : Fin n) :=
  connected u v A (u i)

noncomputable def play (c : Fin n → Hue) (live : Finset (Fin n) → Fin n → Prop)
    (A : Finset (Fin n)) : ℕ :=
  make fun s => (A.filter (fun i => live A i ∧ permits (c i) s)).attach.image
    (fun i => play c live (A.erase i.val))
termination_by A.card
decreasing_by exact card_erase_lt_of_mem (mem_filter.mp i.property).1

def Rooted (g : ℕ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → Hue) (u v : Fin n → Vertex n) (a : Hue),
    (∀ i, active u v univ i) ∧ g = stem a (play c (active u v) univ)

def channel (x : Vec n) := x = 0 ∨ ∃ i, x = Pi.single i 1

def enabled (a b : Fin n → Vec n) (A : Finset (Fin n)) (i : Fin n) :=
  a i ∈ Submodule.span ℚ ((fun j => a j - b j) '' (↑A : Set (Fin n)))

def Spectrum (n g : ℕ) :=
  ∃ (c : Fin n → Hue) (a b : Fin n → Vec n),
    (∀ i, channel (a i) ∧ channel (b i)) ∧ (∀ i, enabled a b univ i) ∧
    play c (enabled a b) univ = g

theorem main :
    (∀ a b g h, Below (stem a g) (stem b h) ↔
      if a=b then Below g h else level a < level b) ∧
    (∀ u v, (Below (stalk u) (stalk v) ↔ lex u v) ∧
      (EqualValue (stalk u) (stalk v) ↔ u=v)) ∧
    (∀ g, (∃ w, stalk w = g) ↔ ChainForm g) ∧
    (∀ w g, EqualValue g (stalk w) → w.length ≤ birth g) ∧
    (∀ g, (∃ w, EqualValue g (stalk w)) ↔
      ∃ w, w.length ≤ birth g ∧ EqualValue g (stalk w)) ∧
    (∀ n t, Spectrum n t → birth t = n) ∧
    (∀ g, Rooted g ↔ (∃ a, RootPattern a g) ∧ Spectrum (birth (strip g)) (strip g)) ∧
    (∀ g a, (∃ t, EqualValue g (stem a t)) ↔ Profile a (least g)) ∧
    (∀ g, (∃ x, Rooted x ∧ EqualValue g x) ↔
      (∃ a, Profile a (least g)) ∧
        ∃ n t, Spectrum n t ∧ EqualValue (strip (least g)) t) := by
  sorry

end OMA.S_mo_379807
