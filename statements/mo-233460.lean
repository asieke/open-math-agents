import Mathlib

/-!
# A finite integer graph test for regular triangulations of Δⁿ × Δᵏ

Source https://mathoverflow.net/questions/233460 (Fedor Petrov)

Identify a vertex with the pair (i,j) of its simplex vertices, or equivalently
an edge of the complete bipartite graph. A triangulation is specified by its
maximal cells. The geometric definition is via lower faces under real heights.
On the product vertices an affine function has values uᵢ + vⱼ. A cell is
full dimensional when it determines every such function, and a full simplex
is a minimal such cell.

Here is the combinatorial description. Enumerate the spanning trees. For
each missing edge record its unit entry minus its interpolation on the
tree, computed by binary cuts. Retain just the n by k rectangle omitting
row and column zero. Remove duplicates. Orient each resulting vector by
choosing a sign. Draw the directed additions of these signed vectors
inside an integer box of radius floor((nk + 1)/2).

Keep precisely the orientations for which that finite graph is acyclic.
Each yields the family of trees all of whose missing edges were assigned
positive sign. Taking the distinct families gives all regular triangulations
exactly once. No test with real inputs is needed on this side. We also bound
the number of families using the number of distinct cut vectors.
-/

namespace OMA.S_mo_233460

abbrev Edge (n k : ℕ) := Fin (n+1) × Fin (k+1)
abbrev Rect (n k : ℕ) := Fin n × Fin k
abbrev Cell (n k : ℕ) := Finset (Edge n k)
abbrev Family (n k : ℕ) := Finset (Cell n k)

variable {n k : ℕ}

def affineValues (f : Edge n k → ℝ) : Prop :=
  ∃ (u : Fin (n+1) → ℝ) (v : Fin (k+1) → ℝ), ∀ e, f e = u e.1 + v e.2

def full (T : Cell n k) : Prop :=
  ∀ f : Edge n k → ℝ, affineValues f → (∀ e ∈ T, f e = 0) → ∀ e, f e = 0

def lowerCell (w : Edge n k → ℝ) (T : Cell n k) : Prop :=
  ∃ f, affineValues f ∧ (∀ e, f e ≤ w e) ∧ ∀ e, e ∈ T ↔ f e = w e

def regular (F : Family n k) : Prop :=
  ∃ w : Edge n k → ℝ,
    (∀ T, T ∈ F ↔ full T ∧ lowerCell w T) ∧
    ∀ T ∈ F, ∀ e ∈ T, ¬ full (T.erase e)

def linked (T : Cell n k) : Prop :=
  ∀ (u : Fin (n+1) → Bool) (v : Fin (k+1) → Bool),
    (∀ e ∈ T, u e.1 = v e.2) → ∀ i j, u i = v j

instance (T : Cell n k) : Decidable (linked T) := by unfold linked; infer_instance

def tree (T : Cell n k) : Prop := linked T ∧ ∀ e ∈ T, ¬ linked (T.erase e)

instance (T : Cell n k) : Decidable (tree T) := by unfold tree; infer_instance

/-- The two indicators test membership in the component of f's left end. -/
def cut (T : Cell n k) (f e : Edge n k) : ℤ :=
  (if ∀ (u : Fin (n+1) → Bool) (v : Fin (k+1) → Bool),
    (∀ a ∈ T.erase f, u a.1 = v a.2) → u e.1 = u f.1 then 1 else 0) -
  (if ∀ (u : Fin (n+1) → Bool) (v : Fin (k+1) → Bool),
    (∀ a ∈ T.erase f, u a.1 = v a.2) → v e.2 = u f.1 then 1 else 0)

def corner (q : Rect n k) : Edge n k := (q.1.succ, q.2.succ)

def move (T : Cell n k) (e : Edge n k) (q : Rect n k) : ℤ :=
  (if corner q = e then 1 else 0) -
  (if corner q ∈ T then cut T (corner q) e else 0)

def tests (n k : ℕ) : Finset (Rect n k → ℤ) :=
  ((Finset.univ : Finset (Cell n k)).filter tree).biUnion fun T =>
    (Tᶜ : Cell n k).image (move T)

abbrev Test (n k : ℕ) := ↥(tests n k)
abbrev Orientation (n k : ℕ) := Finset (Test n k)

def signed (b : Orientation n k) (r : Test n k) : Rect n k → ℤ :=
  if r ∈ b then r.val else -r.val

def generated (b : Orientation n k) : Family n k :=
  Finset.univ.filter fun T =>
    tree T ∧ ∀ e ∉ T, move T e ∈ b.image Subtype.val

def radius (D : ℕ) := (D + 1) / 2

abbrev Table (ι : Type) [Fintype ι] :=
  ι → Fin (2 * radius (Fintype.card ι) + 1)

def acyclic {ι α : Type} [Fintype ι] [Fintype α] (v : α → ι → ℤ) : Prop :=
  ∀ S : Finset (Table ι), S.Nonempty → ∃ a ∈ S, ∀ b ∈ S, ∀ i,
    ¬ ∀ j, ((b j).val : ℤ) = ((a j).val : ℤ) + v i j

instance {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (v : α → ι → ℤ) :
    Decidable (acyclic v) := by unfold acyclic; infer_instance

def enumeration (n k : ℕ) : Finset (Family n k) :=
  (Finset.univ.filter fun b : Orientation n k => acyclic (signed b)).image generated

theorem main :
    ∀ n k : ℕ, (∀ F : Family n k, regular F ↔ F ∈ enumeration n k) ∧
      (enumeration n k).card ≤
        ∑ i ∈ Finset.Iic (n * k), (tests n k).card.choose i := by
  sorry

end OMA.S_mo_233460
