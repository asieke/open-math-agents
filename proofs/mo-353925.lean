import OMAStatements.S_mo_353925
import Mathlib

open MvPolynomial OMA.S_mo_353925

namespace OMA.P_mo_353925

lemma greedy {M : Type*} [AddCommGroup M] [Module ℂ M] {ι : Type*}
    (T : ι → Submodule ℂ M) (V : Submodule ℂ M) [Module.Finite ℂ V] :
    ∃ s : Finset ι, s.card ≤ Module.finrank ℂ V ∧
      ∀ p ∈ V, (∀ i ∈ s, p ∈ T i) → ∀ i, p ∈ T i := by
  classical
  let S : Finset ι → Submodule ℂ M := fun s => V ⊓ ⨅ i ∈ s, T i
  have hSV : ∀ s, S s ≤ V := fun s => inf_le_left
  have hfin : ∀ s, Module.Finite ℂ (S s) := fun s => Submodule.finiteDimensional_of_le (hSV s)
  have memS : ∀ s p, p ∈ S s ↔ p ∈ V ∧ ∀ i ∈ s, p ∈ T i := by
    intro s p
    simp only [S, Submodule.mem_inf, Submodule.mem_iInf]
  have key : ∀ k : ℕ, ∃ s : Finset ι, s.card ≤ k ∧
      (Module.finrank ℂ (S s) + k ≤ Module.finrank ℂ V ∨ ∀ p ∈ S s, ∀ i, p ∈ T i) := by
    intro k
    induction k with
    | zero =>
      refine ⟨∅, by simp, Or.inl ?_⟩
      simpa using Submodule.finrank_mono (hSV ∅)
    | succ k ih =>
      obtain ⟨s, hs, h⟩ := ih
      by_cases hall : ∀ p ∈ S s, ∀ i, p ∈ T i
      · exact ⟨s, hs.trans (Nat.le_succ k), Or.inr hall⟩
      rcases h with h | h
      · push Not at hall
        obtain ⟨p, hp, i, hpi⟩ := hall
        refine ⟨insert i s, (Finset.card_insert_le i s).trans (by omega), Or.inl ?_⟩
        have hlt : S (insert i s) < S s := by
          refine lt_of_le_of_ne ?_ ?_
          · intro x hx
            rw [memS] at hx ⊢
            exact ⟨hx.1, fun j hj => hx.2 j (Finset.mem_insert_of_mem hj)⟩
          · intro heq
            have : p ∈ S (insert i s) := heq ▸ hp
            rw [memS] at this
            exact hpi (this.2 i (Finset.mem_insert_self i s))
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      · exact absurd h hall
  obtain ⟨s, hs, h⟩ := key (Module.finrank ℂ V)
  refine ⟨s, hs, fun p hpV hps => ?_⟩
  have hp : p ∈ S s := (memS s p).mpr ⟨hpV, hps⟩
  rcases h with h | h
  · have h0 : Module.finrank ℂ (S s) = 0 := by omega
    have hbot : S s = ⊥ := Submodule.finrank_eq_zero.mp h0
    rw [hbot, Submodule.mem_bot] at hp
    intro i
    rw [hp]
    exact zero_mem _
  · exact h p hp

variable {n : ℕ}

lemma aeval_moment (A : Mat n) (z : Coord n → ℂ) :
    aeval z (moment A) = ∑ i, ∑ j, z (Sum.inr i) * A i j * z (Sum.inl j) := by
  simp [moment]

lemma J_le_ker {U : Type} (Y : U → Mat n) (z : ↥(conormal Y)) :
    J Y ≤ RingHom.ker (aeval (R := ℂ) z.val).toRingHom := by
  unfold J
  rw [Ideal.span_le]
  rintro _ ⟨u, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [aeval_moment]
  exact z.2 u

end OMA.P_mo_353925

open OMA.P_mo_353925

theorem OMA.solution : type_of% @OMA.S_mo_353925.main := by
  intro n G U _ R Y
  constructor
  · intro hred d
    obtain ⟨s, hs, h⟩ := greedy (test R Y) (restrictTotalDegree (Coord n) ℂ d)
    refine ⟨s, hs, fun p hp hps => ?_⟩
    have hall := h p ((mem_restrictTotalDegree _ _ _).mpr hp) hps
    -- p is fixed by every g
    have hfix : p ∈ ⨅ g, fixed R Y g := by
      rw [Algebra.mem_iInf]
      intro g
      exact hall (Sum.inl g)
    -- p vanishes on the zero locus of J
    have hrad : p ∈ (J Y).radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
      intro x hx
      have hxc : x ∈ conormal Y := by
        intro u
        have := hx (moment (Y u)) (Ideal.subset_span ⟨u, rfl⟩)
        rwa [aeval_moment] at this
      exact hall (Sum.inr ⟨x, hxc⟩)
    obtain ⟨k, hk⟩ := hrad
    let x : ↥(reduction R Y) := ⟨proj Y p, Subalgebra.mem_map.mpr ⟨p, hfix, rfl⟩⟩
    have hx : IsNilpotent x := by
      refine ⟨k, Subtype.ext ?_⟩
      show (proj Y p) ^ k = 0
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hk
    have h0 := IsReduced.eq_zero x hx
    have h1 : proj Y p = 0 := congrArg Subtype.val h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  · intro h
    refine ⟨fun x ⟨k, hk⟩ => ?_⟩
    obtain ⟨p, hpfix, hpx⟩ := Subalgebra.mem_map.mp x.2
    have hpk : p ^ k ∈ J Y := by
      have : (proj Y p) ^ k = 0 := by
        rw [hpx]
        exact congrArg Subtype.val hk
      rw [← map_pow] at this
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    obtain ⟨s, _, hs⟩ := h p.totalDegree
    have hpJ : p ∈ J Y := by
      refine hs p le_rfl fun i _ => ?_
      rcases i with g | z
      · exact (Algebra.mem_iInf.mp hpfix) g
      · show aeval z.val p = 0
        have h1 : aeval z.val (p ^ k) = 0 := J_le_ker Y z hpk
        rw [map_pow] at h1
        exact IsReduced.eq_zero _ ⟨k, h1⟩
    apply Subtype.ext
    rw [← hpx]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpJ
