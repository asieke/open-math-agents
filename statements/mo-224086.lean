import Mathlib

/-!
# A probabilistic test for hypoabelian groups

Source https://mathoverflow.net/questions/224086 by user82740.

Use discrete probability laws on an arbitrary group. In each independent
trial draw a length k with law ν, then draw 2k independent letters with
law μ and multiply their k successive commutators. Compare all the trials
with one fresh independent letter of law μ. The test asks for a positive
lower bound on the probability of no matches, uniform in the number of
trials and even in the length law, for every nontrivial letter law.

The best bound is computed exactly and is approached using a single
geometric length law of mean one.

For the ordinal version retain an atom if, at every earlier stage, trials
with geometric lengths hit it with probability tending to one. Letters
no longer retained at a stage are replaced by the identity in the trials
at that stage. With full support on a subgroup, the surviving atoms give
its transfinite derived series exactly. Without any countability assumption
on the ambient group, taking all discrete laws recovers the full series at
every countable ordinal. In fact hypoabelianity is also equivalent to
every individual law losing all nonidentity atoms by a countable stage,
where the stage may depend on the law.

We use the equivalent definition of hypoabelianity by the absence of
nontrivial perfect subgroups. The derived series at α is the intersection
of the original subgroup with the derived subgroups of all earlier stages.
-/

namespace OMA.S_mo_224086
open Filter ProbabilityTheory
open scoped commutatorElement Topology
noncomputable section
universe u
variable {G : Type u} [Group G]

def Hypo (G : Type u) [Group G] := ∀ H : Subgroup G, H = ⁅H,H⁆ → H = ⊥

def blocks (μ : PMF G) : ℕ → PMF G
  | 0 => PMF.pure 1
  | k+1 => μ.bind fun x => μ.bind fun y => (blocks μ k).map fun z => ⁅x,y⁆ * z

def trial (μ : PMF G) (ν : PMF ℕ) : PMF G := ν.bind (blocks μ)

/-- Conditional independence given the one letter shared by all comparisons. -/
def miss (μ : PMF G) (ν : PMF ℕ) (n : ℕ) : ℝ :=
  ∑' g, (μ g).toReal * (1 - (trial μ ν g).toReal)^n

/-- The mass of letters outside the subgroup of basic commutator products. -/
def defect (μ : PMF G) :=
  let C := Subgroup.closure {g | ∃ x ∈ μ.support, ∃ y ∈ μ.support, ⁅x,y⁆ = g}
  ∑' g, (C : Set G)ᶜ.indicator (fun x => (μ x).toReal) g

def lengths : PMF ℕ := (geometricMeasure ⟨1/2,by constructor <;> norm_num⟩).toPMF

open scoped Classical in
def observed (μ : PMF G) (S : Set G) : Set G :=
  let law := μ.map (fun x => if x ∈ S then x else 1)
  {g | Tendsto (fun n : ℕ => (1 - (trial law lengths g).toReal)^n) atTop (𝓝 0)}

def survivors (μ : PMF G) (α : Ordinal.{u}) : Set G :=
  μ.support ∩ ⋂ β : Set.Iio α, observed μ (survivors μ β.val)
termination_by α
decreasing_by exact β.prop

def series (H : Subgroup G) (α : Ordinal.{u}) : Subgroup G :=
  H ⊓ ⨅ β : Set.Iio α, ⁅series H β.val,series H β.val⁆
termination_by α
decreasing_by all_goals exact β.prop

theorem main : ∀ (G : Type u) [Group G],
    (∀ μ : PMF G, (∀ ν n, defect μ ≤ miss μ ν n) ∧
      Tendsto (miss μ lengths) atTop (𝓝 (defect μ))) ∧
    (Hypo G ↔ ∃ α : Ordinal.{u}, series (⊤ : Subgroup G) α = ⊥) ∧
    (Hypo G ↔ ∀ μ : PMF G, ∃ α : Ordinal.{u}, Countable (Set.Iio α) ∧ survivors μ α ⊆ {1}) ∧
    (Hypo G ↔ ∀ μ : PMF G, (∃ g ∈ μ.support, g ≠ 1) →
      ∃ c : ℝ, 0 < c ∧ ∀ (ν : PMF ℕ) (n : ℕ), c ≤ miss μ ν n) ∧
    (∀ (μ : PMF G) (H : Subgroup G), μ.support = (H : Set G) →
      ∀ α : Ordinal.{u}, survivors μ α = (series H α : Set G)) ∧
    (∀ α : Ordinal.{u}, Countable (Set.Iio α) →
      (series (⊤ : Subgroup G) α : Set G) = ⋃ μ : PMF G, survivors μ α) := by
  sorry

end
end OMA.S_mo_224086
