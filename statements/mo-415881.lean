import Mathlib

/-!
# Filtration of norm-one elements of quaternion algebra over local field with respect to an involution

Source: https://mathoverflow.net/questions/415881
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## The question

`K` is a non-archimedean local field with residue field `𝔽_q`, `p ≠ 2`. `L = K[u]` is the unramified
quadratic extension, `D = K ⊕ Ku ⊕ Kϖ_D ⊕ Kuϖ_D` the quaternion division algebra with
`uϖ_D = -ϖ_D u` and `ϖ_D^2 = ϖ_K` (a uniformizer of `K`), and
`σ(k₁ + k₂u + k₃ϖ_D + k₄uϖ_D) = k₁ - k₂u + k₃ϖ_D + k₄uϖ_D`.
`T = {d ∈ D^× : σ(d) d = 1}`, `val(D^×) = ½ℤ`, and for `r ≥ 0`
`T_r = {d ∈ T ∩ 𝒪_D^× : val(d - 1) ≥ r}`. The asker asks how to compute the quotients
`T_r / T_{r+1/2}` (with the guess `T_0/T_{1/2} ≅ {±1}` and `T_r/T_{r+1/2} ≅ 𝔽_q`).

## Encoding

* `K` is a field with Mathlib's `IsNonarchimedeanLocalField` structure; its valuation is
  `valuation K`, its ring of integers `𝒪[K]`, its residue field `𝓀[K]` (so `q = Nat.card 𝓀[K]`),
  and `p ≠ 2` is `ringChar 𝓀[K] ≠ 2`.
* `ϖ` is a uniformizer of `K`: `valuation K ϖ = uniformizer K` (the largest value `< 1`).
* `u^2 = a`. The relation `uϖ_D = -ϖ_D u` forces `u` to have trace `0`, so `a = u^2 ∈ K`, and
  (for `p ≠ 2`) `K(u)/K` is an unramified quadratic extension exactly when `a = c^2 ε` with `c ≠ 0`
  and `ε ∈ 𝒪[K]` whose residue class is not a square. Every such `a` is allowed.
* `D = QuaternionAlgebra K a 0 ϖ`: the basis `1, i, j, k` is `1, u, ϖ_D, uϖ_D`
  (`i^2 = a`, `j^2 = ϖ`, `k = ij = -ji`), and `⟨k₁, k₂, k₃, k₄⟩` is `k₁ + k₂u + k₃ϖ_D + k₄uϖ_D`.
* The valuation of `D` extending the normalized valuation `val_K` of `K` is
  `val(x) = ½ val_K(Nrd x)` with the reduced norm `Nrd x = x x̄`. Hence `val(x) ≥ m/2` iff
  `val_K(Nrd x) ≥ m` iff `valuation K (Nrd x) ≤ uniformizer K ^ m`, and `x ∈ 𝒪_D^×` iff
  `valuation K (Nrd x) = 1`.
* Since `val(D^×) = ½ℤ`, the indices are `r = m/2` with `m : ℕ`; `filtSet K a ϖ m` is `T_{m/2}`.
* `T_r / T_{r+1/2}` is the quotient group `Tf m ⧸ (Tf (m+1)).subgroupOf (Tf m)`, where `Tf m` is
  the subgroup of `D^×` whose carrier is exactly `T_{m/2}`.

## The answer stated in `main`

* `T_0 / T_{1/2}` is cyclic of order `q + 1` (it is the norm-one subgroup of `𝔽_{q^2}^×`);
  in particular it is not `{±1}`;
* `T_n / T_{n+1/2} ≅ (𝔽_q, +)` for every integer `n ≥ 1`;
* `T_{n+1/2} / T_{n+1}` is trivial, i.e. `T_{n+1} = T_{n+1/2}`, for every integer `n ≥ 0`.
-/

namespace OMA.S_mo_415881

open ValuativeRel

universe u

/-- The involution `σ(k₁ + k₂u + k₃ϖ_D + k₄uϖ_D) = k₁ - k₂u + k₃ϖ_D + k₄uϖ_D` of the question,
on `D = QuaternionAlgebra K a 0 ϖ` (`i = u`, `j = ϖ_D`, `k = uϖ_D`). -/
def sigma {K : Type u} [Field K] (a ϖ : K) (x : QuaternionAlgebra K a 0 ϖ) :
    QuaternionAlgebra K a 0 ϖ :=
  ⟨x.re, -x.imI, x.imJ, x.imK⟩

/-- The reduced norm `Nrd x = x x̄` of `D = QuaternionAlgebra K a 0 ϖ`
(it equals `k₁^2 - a k₂^2 - ϖ k₃^2 + a ϖ k₄^2`). -/
def nrd {K : Type u} [Field K] (a ϖ : K) (x : QuaternionAlgebra K a 0 ϖ) : K :=
  (x * star x).re

/-- The set `T_{m/2} = {d ∈ D^× : σ(d) d = 1, d ∈ 𝒪_D^×, val(d - 1) ≥ m/2}`, where
`val = ½ val_K ∘ Nrd` is the valuation of `D`: `d ∈ 𝒪_D^×` is `valuation K (Nrd d) = 1`, and
`val(d - 1) ≥ m/2` is `valuation K (Nrd (d - 1)) ≤ uniformizer K ^ m`. -/
def filtSet (K : Type u) [Field K] [ValuativeRel K] [ValuativeRel.IsDiscrete K] (a ϖ : K)
    (m : ℕ) : Set (QuaternionAlgebra K a 0 ϖ)ˣ :=
  {d | sigma a ϖ (d : QuaternionAlgebra K a 0 ϖ) * d = 1 ∧
    valuation K (nrd a ϖ (d : QuaternionAlgebra K a 0 ϖ)) = 1 ∧
    valuation K (nrd a ϖ ((d : QuaternionAlgebra K a 0 ϖ) - 1)) ≤ uniformizer K ^ m}

/-- The quotients `T_r / T_{r+1/2}`, `r = m/2 ≥ 0`: the sets `T_{m/2}` are subgroups `Tf m` of
`D^×`, `T_0 / T_{1/2}` is cyclic of order `q + 1`, `T_n / T_{n+1/2} ≅ (𝔽_q, +)` for integers
`n ≥ 1`, and `T_{n+1/2} / T_{n+1}` is trivial for integers `n ≥ 0`. -/
theorem main :
    ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K],
      ringChar 𝓀[K] ≠ 2 →
      ∀ (ϖ : K), valuation K ϖ = uniformizer K →
      ∀ (a c : K) (ε : 𝒪[K]), c ≠ 0 → a = c ^ 2 * ε →
        ¬ IsSquare (IsLocalRing.residue 𝒪[K] ε) →
      ∃ Tf : ℕ → Subgroup (QuaternionAlgebra K a 0 ϖ)ˣ,
        (∀ m, (Tf m : Set (QuaternionAlgebra K a 0 ϖ)ˣ) = filtSet K a ϖ m) ∧
        (∃ _ : ((Tf 1).subgroupOf (Tf 0)).Normal,
          Nonempty ((Tf 0 ⧸ (Tf 1).subgroupOf (Tf 0)) ≃*
            Multiplicative (ZMod (Nat.card 𝓀[K] + 1)))) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ _ : ((Tf (2 * n + 1)).subgroupOf (Tf (2 * n))).Normal,
          Nonempty ((Tf (2 * n) ⧸ (Tf (2 * n + 1)).subgroupOf (Tf (2 * n))) ≃*
            Multiplicative 𝓀[K])) ∧
        (∀ n : ℕ, Tf (2 * n + 2) = Tf (2 * n + 1)) := by
  sorry

end OMA.S_mo_415881
