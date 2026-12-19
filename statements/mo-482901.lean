import Mathlib

/-!
# Is a pro-algebraic group over $\mathbb{Q}_p$ with Galois action the inverse limit of Galois-equivariant quotients?

Source: https://mathoverflow.net/questions/482901
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.

## Encoding

* A pro-algebraic group `𝒢` over `ℚ_p` is an affine group scheme over `ℚ_p` (over a field every
  affine group scheme is the inverse limit of its algebraic quotients), i.e. `𝒢 = Spec A` for a
  commutative Hopf algebra `A` over `ℚ_[p]`.
* `G_K = Gal(K^sep/K)` is the absolute Galois group of the (arbitrary) field `K`, with its Krull
  topology.
* An action of `G_K` on `𝒢` by automorphisms of group schemes is a group hom
  `ρ : G_K →* (A ≃ₐ[ℚ_[p]] A)` such that every `ρ σ` is a Hopf algebra automorphism
  (`IsHopfAlgAut`).
* Continuity (`IsContinuousAction`): for every `a ∈ A` and every `ℚ_p`-linear functional
  `φ : A → ℚ_p`, the map `σ ↦ φ (ρ σ a)` is continuous. Equivalently, the induced action on the
  pro-finite-dimensional dual `A^*` (with its inverse-limit topology) is continuous; for a vector
  group this is exactly a continuous `p`-adic representation on the pro-finite-dimensional space of
  points. It is the weakest of the usual notions (it is implied by `A` being a union of
  finite-dimensional continuous representations, or by continuity of orbit maps for the
  inductive-limit topology on `A`), so the theorem covers all of them.
* An algebraic quotient `𝒢 → H` with compatible `G_K`-action (`H` of finite type) is the same as a
  finitely generated Hopf subalgebra `B = O(H) ⊆ A` that is `G_K`-stable
  (`IsGaloisStableHopfSubalgebra`). `𝒢` is the `G_K`-equivariant inverse limit of such quotients iff
  `A` is the directed union of such `B`, i.e. iff every finite subset of `A` lies in one of them
  (directedness: apply this to generators of `B₁ ∪ B₂`). The action on each quotient is again
  continuous in the above sense, since functionals on `B` extend to `A`.

`main` asserts that the answer is yes.
-/

namespace OMA.S_mo_482901

open scoped TensorProduct

/-- The absolute Galois group `G_K = Gal(K^sep/K)` of a field `K`, with its Krull topology. -/
abbrev AbsGal (K : Type) [Field K] : Type := SeparableClosure K ≃ₐ[K] SeparableClosure K

/-- `σ` is an automorphism of the affine group scheme `Spec A`: an algebra automorphism of `A`
compatible with comultiplication, counit and antipode. -/
def IsHopfAlgAut {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [HopfAlgebra ℚ_[p] A]
    (σ : A ≃ₐ[ℚ_[p]] A) : Prop :=
  (∀ a : A, Coalgebra.comul (R := ℚ_[p]) (σ a) =
      TensorProduct.map σ.toLinearMap σ.toLinearMap (Coalgebra.comul (R := ℚ_[p]) a)) ∧
  (∀ a : A, Coalgebra.counit (R := ℚ_[p]) (σ a) = Coalgebra.counit (R := ℚ_[p]) a) ∧
  (∀ a : A, HopfAlgebra.antipode ℚ_[p] (σ a) = σ (HopfAlgebra.antipode ℚ_[p] a))

/-- Continuity of the action: every orbit map `σ ↦ ρ σ a` is continuous for the weak topology
of `A` (all `ℚ_p`-linear functionals), i.e. the induced action on the pro-finite-dimensional dual
of `A` is continuous. -/
def IsContinuousAction {p : ℕ} [Fact p.Prime] {Γ : Type} [TopologicalSpace Γ] [Group Γ]
    {A : Type} [CommRing A] [HopfAlgebra ℚ_[p] A] (ρ : Γ →* (A ≃ₐ[ℚ_[p]] A)) : Prop :=
  ∀ (a : A) (φ : Module.Dual ℚ_[p] A), Continuous (fun σ : Γ => φ (ρ σ a))

/-- `B ⊆ A` is a `Γ`-stable Hopf subalgebra: closed under comultiplication (`Δ B ⊆ B ⊗ B`),
under the antipode and under every `ρ σ`. When `B` is finitely generated, `Spec B` is an
algebraic group with `Γ`-action and `Spec A → Spec B` is a `Γ`-equivariant quotient map. -/
def IsGaloisStableHopfSubalgebra {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ]
    {A : Type} [CommRing A] [HopfAlgebra ℚ_[p] A] (ρ : Γ →* (A ≃ₐ[ℚ_[p]] A))
    (B : Subalgebra ℚ_[p] A) : Prop :=
  (∀ b ∈ B, Coalgebra.comul (R := ℚ_[p]) b ∈
      LinearMap.range (TensorProduct.map B.val.toLinearMap B.val.toLinearMap)) ∧
  (∀ b ∈ B, HopfAlgebra.antipode ℚ_[p] b ∈ B) ∧
  (∀ σ : Γ, ∀ b ∈ B, ρ σ b ∈ B)

/-- Every pro-algebraic group over `ℚ_p` with a continuous action of `G_K` is the
`G_K`-equivariant inverse limit of algebraic groups with `G_K`-action: every finite subset of its
coordinate ring lies in a finitely generated `G_K`-stable Hopf subalgebra. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (A : Type) [CommRing A] [HopfAlgebra ℚ_[p] A]
      (ρ : AbsGal K →* (A ≃ₐ[ℚ_[p]] A)),
      (∀ σ : AbsGal K, IsHopfAlgAut (ρ σ)) → IsContinuousAction ρ →
      ∀ s : Finset A, ∃ B : Subalgebra ℚ_[p] A,
        B.FG ∧ (↑s : Set A) ⊆ (B : Set A) ∧ IsGaloisStableHopfSubalgebra ρ B := by
  sorry

end OMA.S_mo_482901
