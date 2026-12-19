import Mathlib

/-!
# Compactification of symmetric spaces

Source: https://mathoverflow.net/questions/288592
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.

The question, for `G = GL_n` over `ℚ` with `K_∞ = O(n) Z(ℝ)° = O(n) ℝ_{>0}`:
(1) why must `O(n)` be thickened by the identity component `ℝ_{>0}` of the centre?
(2) the components of the adelic locally symmetric space `S_{K_f}` are of the form
    `Γ \ G(ℝ) / K_∞` for arithmetic subgroups `Γ ⊆ G(ℚ)`; what conditions on `K_f` ensure
    that these components are compact?

Formal answer (`main`), for every `n ≥ 1`, all quotients carrying the quotient topology:
(1) Without the thickening, the central direction `ℝ_{>0}` survives as an extra direct factor.
    Take `Γ` trivial (the space `G(ℝ)/O(n)` itself) or any arithmetic subgroup `Γ` of
    `GL_n(ℚ)` (a subgroup commensurable with `GL_n(ℤ)`). Then the explicit map
    `[g] ↦ ([g], |det g|)` is a homeomorphism
        `Γ \ GL_n(ℝ) / O(n)  ≃  (Γ \ GL_n(ℝ) / K_∞) × ℝ_{>0}`.
    In particular `G(ℝ)/O(n)` is the symmetric space `G(ℝ)/K_∞` times a half-line. For
    arithmetic `Γ`, the quotient `Γ \ GL_n(ℝ) / O(n)` is never compact, not even for `n = 1`.
(2) For every arithmetic `Γ`, `Γ \ GL_n(ℝ) / K_∞` is compact if and only if `n = 1`. Every
    component of every `S_{K_f}` is such a quotient with `Γ` arithmetic. So when `n ≥ 2` no
    condition on `K_f` makes the components compact, and when `n = 1` every `K_f` does.
-/

namespace OMA.S_mo_288592

open Matrix

/-- `GL_n(ℤ)`, as a subgroup of `GL_n(ℚ)`. -/
def GLZ (n : ℕ) : Subgroup (GL (Fin n) ℚ) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)).range

/-- An arithmetic subgroup of `GL_n(ℚ)`: a subgroup commensurable with `GL_n(ℤ)`. -/
def IsArithmetic (n : ℕ) (Γ : Subgroup (GL (Fin n) ℚ)) : Prop :=
  Γ.Commensurable (GLZ n)

/-- The inclusion `GL_n(ℚ) → GL_n(ℝ)`. -/
noncomputable def toReal (n : ℕ) : GL (Fin n) ℚ →* GL (Fin n) ℝ :=
  Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)

/-- The maximal compact subgroup `O(n)` of `GL_n(ℝ)`. -/
def Ortho (n : ℕ) : Set (GL (Fin n) ℝ) :=
  {k | (k : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ}

/-- `K_∞ = O(n) · Z(ℝ)° = O(n) · ℝ_{>0}`: the matrices `c • O` with `c > 0` and `O` orthogonal. -/
def Kinf (n : ℕ) : Set (GL (Fin n) ℝ) :=
  {k | ∃ c : ℝ, 0 < c ∧ ∃ O ∈ Matrix.orthogonalGroup (Fin n) ℝ,
    (k : Matrix (Fin n) (Fin n) ℝ) = c • O}

/-- The double coset space `Γ \ GL_n(ℝ) / K`, with the quotient topology. -/
abbrev DoubleQuot (n : ℕ) (Γ : Subgroup (GL (Fin n) ℚ)) (K : Set (GL (Fin n) ℝ)) : Type :=
  Quotient (DoubleCoset.setoid ((Γ.map (toReal n) : Subgroup (GL (Fin n) ℝ)) : Set (GL (Fin n) ℝ)) K)

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ Γ : Subgroup (GL (Fin n) ℚ), (Γ = ⊥ ∨ IsArithmetic n Γ) →
      ∃ e : DoubleQuot n Γ (Ortho n) ≃ₜ DoubleQuot n Γ (Kinf n) × Set.Ioi (0 : ℝ),
        ∀ g : GL (Fin n) ℝ, (e (Quotient.mk _ g)).1 = Quotient.mk _ g ∧
          ((e (Quotient.mk _ g)).2 : ℝ) = |det (g : Matrix (Fin n) (Fin n) ℝ)|) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ Γ : Subgroup (GL (Fin n) ℚ), IsArithmetic n Γ →
      ¬ CompactSpace (DoubleQuot n Γ (Ortho n))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ Γ : Subgroup (GL (Fin n) ℚ), IsArithmetic n Γ →
      (CompactSpace (DoubleQuot n Γ (Kinf n)) ↔ n = 1)) := by
  sorry

end OMA.S_mo_288592
