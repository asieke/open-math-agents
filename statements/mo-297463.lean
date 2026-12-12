import Mathlib

/-!
# Maximal closed subgroups of infinite index and profinite completion

Source https://mathoverflow.net/questions/297463 by PHL.

We work inside the profinite completion P, with G carrying its
induced topology. The results hold for more general compact groups.

1. For every infinite finitely generated torsion group G the intersection
map already fails to be injective on finite closed subgroups. This
includes all the infinite p-groups of the question.

2. For just infinite G we give an exact test for the diagonal in its
direct square. The diagonal is MCI and its closure is MCI if and only
if P is topologically just infinite. This gives a negative answer using
the twisted twin of Grigorchuk's group and its nontrivial congruence
kernel (Bartholdi, Siegenthaler and Zalesskii, arXiv:0902.3220, §3.2).

3. In the reverse direction, the completion of a direct square can
have an MCI with trivial intersection, which is not MCI downstairs.
This applies to the direct square of the first Grigorchuk group. The
last assertion extends this obstruction to an open normal subgroup
with two compatible projections, allowing the first Grigorchuk group
itself. See the applications in the proof for the group-theoretic inputs.

As usual a p-group here means that each element has p-power order.
The completion of a direct product is the product of the completions,
since every finite index normal subgroup contains the product of its
intersections with the factors.
-/

namespace OMA.S_mo_297463
open Filter Topology

variable {H : Type*} [Group H] [TopologicalSpace H]

def MCI (M : Subgroup H) : Prop :=
  IsClosed (M : Set H) ∧ ¬M.FiniteIndex ∧
  ∀ L : Subgroup H, M < L → IsClosed (L : Set H) → L.FiniteIndex

def TrivialVirtualCenter (H : Type*) [Group H] [TopologicalSpace H] : Prop :=
  ∀ z : H, (∀ᶠ x in 𝓝 (1 : H), x*z = z*x) → z = 1

def JustInfinite (H : Type*) [Group H] [TopologicalSpace H] : Prop :=
  Infinite H ∧ ∀ L : Subgroup H, L.Normal → IsClosed (L : Set H) →
    L ≠ ⊥ → IsOpen (L : Set H)

def diagonal (H : Type) [Group H] : Subgroup (H × H) :=
  (MonoidHom.fst H H).eqLocus (MonoidHom.snd H H)

theorem main :
    (∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
      [CompactSpace P] [T2Space P] (G : Subgroup P),
      Countable G → Group.FG G → IsMulTorsion G → Infinite G →
      ∃ K L : Subgroup P, L < K ∧ Finite K ∧ IsCyclic K ∧ IsClosed (K : Set P) ∧
        IsClosed (L : Set P) ∧ K.subgroupOf G = L.subgroupOf G) ∧
    (∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
      [CompactSpace P] [T2Space P] (G : Subgroup P),
      Dense (G : Set P) → Infinite G →
      (∀ L : Subgroup G, L.Normal → L ≠ ⊥ → L.FiniteIndex) →
      MCI (diagonal G) ∧
        (MCI ((diagonal G).map (G.subtype.prodMap G.subtype)).topologicalClosure ↔
          JustInfinite P)) ∧
    (∀ (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
      [CompactSpace A] [T2Space A], TrivialVirtualCenter A → JustInfinite A →
      ∀ G : Subgroup A, Countable G → Dense (G : Set A) →
        ∃ M : Subgroup (A × A), MCI M ∧ M ≠ ⊥ ∧ M.subgroupOf (G.prod G) = ⊥ ∧
          ¬ MCI (M.subgroupOf (G.prod G))) ∧
    ∀ (P A : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
      [CompactSpace P] [T2Space P] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
      [CompactSpace A] [T2Space A], TrivialVirtualCenter P → TrivialVirtualCenter A →
      JustInfinite A →
    ∀ (U : Subgroup P) (_ : U.Normal) (_ : IsOpen (U : Set P)) (F : U →* A × A),
      Continuous F → Function.Injective F → IsOpenMap F → (∀ a, (a,a) ∈ F.range) →
    ∀ (G : Subgroup P), Countable G → Dense (G : Set P) →
      ∃ M : Subgroup P, MCI M ∧ M ≠ ⊥ ∧ M.subgroupOf G = ⊥ ∧ ¬ MCI (M.subgroupOf G) := by
  sorry

end OMA.S_mo_297463
