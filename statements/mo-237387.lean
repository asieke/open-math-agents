import Mathlib

/-!
# Constructing a Cantor family of extreme points

Source: https://mathoverflow.net/questions/237387
Question by Kevin Beanland (CC BY-SA). Credit: @asieke

As in the Lindenstrauss–Phelps theorem referred to in the post, we take
the space to be infinite dimensional. We use the weak compactness of
the closed unit ball as the reflexivity condition and work over the
reals (one can also take the underlying real space). No supplied
collection of extreme dual vectors is needed.

The author clarifies in a comment that the aim is a direct construction.
We give a norm-continuous injection of the binary sequences and require
that *every* neighborhood of each point in its image captures extreme
maximizers of a nonmeagre set of functionals in the weak-star dual ball.
The core for the construction is obtained by discarding open pieces
supporting only meagre sets of functionals. The construction uses
classical choice, Baire category and binary splitting. It does not use
the conclusion of Lindenstrauss–Phelps or assume countability of the
extreme points to derive a contradiction. This is not an algorithm in
computable analysis.
-/

namespace OMA.S_mo_237387

open Set Metric Topology

abbrev DB (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1 : Set (WeakDual ℝ E))

def supporters {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E) :
    Set (DB E) :=
  {f | ∃ x ∈ A, ∀ z ∈ closedBall (0:E) 1, f.val z ≤ f.val x}

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [SecondCountableTopology E], ¬ FiniteDimensional ℝ E →
      IsCompact (toWeakSpace ℝ E '' closedBall (0:E) 1) →
      ∃ b : (ℕ → Bool) → E, Continuous b ∧ Function.Injective b ∧
        ∀ s, b s ∈ (closedBall (0:E) 1).extremePoints ℝ ∧
          ∀ U ∈ 𝓝 (b s), ¬ IsMeagre
            (supporters (U ∩ (closedBall (0:E) 1).extremePoints ℝ)) := by
  sorry

end OMA.S_mo_237387
