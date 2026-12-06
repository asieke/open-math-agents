import OMAStatements.S_mo_211000
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic

theorem OMA.solution : type_of% @OMA.S_mo_211000.main := by
  intro G _ _
  constructor
  · intro h χ
    ext g
    have hg : g ∈ commutator G := by rw [h]; trivial
    have := Abelianization.commutator_subset_ker χ hg
    simpa using this
  · intro h
    rw [eq_top_iff]
    intro x _
    by_contra hx
    have hne : Abelianization.of x ≠ 1 := by
      intro h1
      exact hx ((QuotientGroup.eq_one_iff x).mp h1)
    have : Finite (Abelianization G) := Finite.of_surjective _ QuotientGroup.mk_surjective
    have hpos : 0 < Monoid.exponent (Abelianization G) :=
      Monoid.ExponentExists.of_finite.exponent_pos
    have : NeZero ((Monoid.exponent (Abelianization G) : ℕ) : ℂ) :=
      ⟨by exact_mod_cast hpos.ne'⟩
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
      (Abelianization G) ℂ hne
    have := h (φ.comp (Abelianization.of (G := G)))
    apply hφ
    simpa using congrArg (fun f => f x) this
