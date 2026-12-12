import Mathlib

/-!
# A Hilbert isometry action admitting no compatible infinite-dimensional Lie topology

Source: https://mathoverflow.net/questions/319683
Question by Sergio Zamora (CC BY-SA). Credit: @asieke

We require of a natural group topology only that the action has
continuous orbit maps, as is automatic for the pointwise topology
suggested by the author. We put no countability restriction on the
group topology. We do not consider unrelated Lie structures for which
the given action would be discontinuous.

On the real Hilbert sum H ⊕ ℂ (still separable, complete and infinite
dimensional) construct a faithful action by isometries with just one
orbit. Thus the orbit is closed and the metric quotient is the
zero-dimensional Riemannian manifold consisting of a point.

For every compatible group topology, if the unit has a path-connected
neighborhood, then it has a compact neighborhood. This rules out
infinite-dimensional Banach Lie groups and more generally Lie groups
modeled on Hausdorff locally convex spaces of infinite dimension,
since they are locally path connected and nowhere locally compact.
The point of the obstruction is to exclude all such topologies, not
just exhibit a bad choice such as a discrete topology.
-/

namespace OMA.S_mo_319683

open Set Topology

abbrev Space (H : Type) := WithLp 2 (H × ℂ)

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [SecondCountableTopology H], ¬ FiniteDimensional ℝ H →
      ∃ (G : Type) (_ : Group G) (ρ : G → Space H → Space H),
        (∀ p, ρ 1 p = p) ∧
        (∀ g h p, ρ (g*h) p = ρ g (ρ h p)) ∧
        Function.Injective ρ ∧ (∀ g, Isometry (ρ g)) ∧
        (∀ p q, ∃ g, ρ g p = q) ∧
        ∀ (_ : TopologicalSpace G) (_ : IsTopologicalGroup G),
          (∀ p, Continuous (fun g => ρ g p)) →
          ((∃ U ∈ 𝓝 (1:G), IsPathConnected U) →
            ∃ K ∈ 𝓝 (1:G), IsCompact K) ∧
          ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
            [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
            [T2Space V] (e : OpenPartialHomeomorph G V), (1:G) ∈ e.source →
              FiniteDimensional ℝ V := by
  sorry

end OMA.S_mo_319683
