import Mathlib

/-!
# Sampling copies of a small hypergraph, in one or two stages

Source: https://mathoverflow.net/questions/93135
Credit: @asieke. Question by Henry Towsner. See H. Towsner,
An Analytic Approach to Sparse Hypergraphs, Hypergraph Removal,
Discrete Analysis 2018:3, Definition 6.1 and Theorem 6.6, for
mean square consistency allowing exceptional backgrounds. See also
J. Spencer, Counting extensions (1990), for rooted graph counts.

Here every valid background is allowed, and every denominator must
be positive. We give an explicit sparsity condition sensitive to the
vertex ordering and a converse at the power boundary for stars.

A copy means a labelled, injective, not necessarily induced embedding.
Order the m vertices with the background first, then the first sample,
then the remaining vertices. At each stage all edges lying entirely
in the prefix must be present. The two-block question takes r = 0.
The three-block version fixes any valid r-tuple first.

There are n+1 host vertices. The independent coin space includes
dummy coins on sets of sizes other than k, which are never queried.
D bounds the number of edges with any given last vertex. In particular
one may take D to be the total edge bound d. For p of order n^(-1/c)
any c > D suffices. If all D edges end at the same vertex, convergence
to one requires (n+1)p^D to diverge, so the endpoint c = D fails.
-/

open Finset Filter Topology
noncomputable section
namespace OMA.S_mo_93135

abbrev Pattern (m : ℕ) := Finset (Finset (Fin m))
abbrev Host (n : ℕ) := Fin (n+1)
abbrev Draw (n : ℕ) := Finset (Host n) → Bool
abbrev Tuple (m n : ℕ) := Fin m → Host n

variable {m n : ℕ}

def prob (p : ℝ) (A : Draw n → Prop) : ℝ := by
  classical
  exact ∑ G : Draw n, (∏ e : Finset (Host n), if G e then p else 1-p) *
    (if A G then 1 else 0)

def ending (H : Pattern m) (i : Fin m) :=
  H.filter fun e => i ∈ e ∧ ∀ a ∈ e, a.val ≤ i.val

def valid (H : Pattern m) (G : Draw n) (r : ℕ) (x : Tuple m n) : Prop :=
  Set.InjOn x {i | i.val < r} ∧
    ∀ e ∈ H, (∀ a ∈ e, a.val < r) → G (e.image x) = true

/-- Padded tuples represent exactly the assignments up to level s.
The trailing zeroes do not enter the validity test. -/
def extensions (H : Pattern m) (G : Draw n) (r s : ℕ) (x : Tuple m n) := by
  classical
  exact univ.filter fun y : Tuple m n => valid H G s y ∧
    (∀ i, i.val < r → y i = x i) ∧ ∀ i, s ≤ i.val → y i = 0

def fraction (A S : Finset (Tuple m n)) : ℝ :=
  ((A ∩ S).card : ℝ) / S.card

def good (H : Pattern m) (δ : ℝ) (G : Draw n) : Prop :=
  (∀ x : Tuple m n, valid H G 0 x) ∧
  ∀ r s : ℕ, r ≤ s → s ≤ m → ∀ x : Tuple m n, valid H G r x →
    (extensions H G r s x).Nonempty ∧
    ∀ A : Finset (Tuple m n),
      |fraction A (extensions H G r m x) -
        (∑ y ∈ extensions H G r s x, fraction A (extensions H G s m y)) /
          (extensions H G r s x).card| < δ

theorem main :
    ∀ (m k : ℕ) (H : Pattern m), 0 < k → (∀ e ∈ H, e.card = k) →
    ∀ (δ : ℝ), 0 < δ → ∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Ioc (0:ℝ) 1) →
    let converges := Tendsto (fun n => prob (n := n) (p n) (good H δ)) atTop (𝓝 1)
    (∀ D : ℕ, (∀ i, (ending H i).card ≤ D) →
      Tendsto (fun n : ℕ => ((n:ℝ)+1) * p n ^ D / Real.log (n+2:ℝ)) atTop atTop →
      converges) ∧
    ((∃ i, ending H i = H) → converges →
      Tendsto (fun n : ℕ => ((n:ℝ)+1) * p n ^ H.card) atTop atTop) := by
  sorry

end OMA.S_mo_93135
end
