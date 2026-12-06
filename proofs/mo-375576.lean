import OMAStatements.S_mo_375576
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.ZMod.Basic

namespace OMA.P_mo_375576
open OMA.S_mo_375576

theorem part1 (A : Type) [CommRing A] (h : ∃ u : Aˣ, IsUnit ((u : A) ^ 2 - 1)) : N A = ⊤ := by
  obtain ⟨u, v, hv⟩ := h
  rw [eq_top_iff]
  intro a _
  apply AddSubgroup.subset_closure
  refine ⟨u, ((v⁻¹ : Aˣ) : A) * a, ?_⟩
  have : (u : A) ^ 2 * (((v⁻¹ : Aˣ) : A) * a) - ((v⁻¹ : Aˣ) : A) * a
      = ((u : A) ^ 2 - 1) * ((v⁻¹ : Aˣ) : A) * a := by ring
  rw [this, ← hv, Units.mul_inv, one_mul]

theorem small (A : Type) [CommRing A] [Nontrivial A]
    (hA : ∀ x a : A, x ^ 2 * a - a = 0 ∨ x = 0) : N A = ⊥ := by
  rw [eq_bot_iff, N, AddSubgroup.closure_le]
  rintro x ⟨u, a, rfl⟩
  rcases hA u a with h | h
  · simp [h]
  · exact absurd h u.ne_zero

end OMA.P_mo_375576

open OMA.S_mo_375576 OMA.P_mo_375576

theorem OMA.solution : type_of% @OMA.S_mo_375576.main := by
  refine ⟨part1, ?_, small _ (by decide), small _ (by decide)⟩
  intro A _ _ ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
  apply part1
  have hx : ∃ x : IsLocalRing.ResidueField A, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 := by
    by_contra hne
    push Not at hne
    have key : ∀ y : IsLocalRing.ResidueField A, y = 0 ∨ y = 1 ∨ y = -1 := by
      intro y
      by_cases h0 : y = 0
      · exact Or.inl h0
      by_cases h1 : y = 1
      · exact Or.inr (Or.inl h1)
      exact Or.inr (Or.inr (hne y h0 h1))
    rcases key a with rfl | rfl | rfl <;> rcases key b with rfl | rfl | rfl <;>
      rcases key c with rfl | rfl | rfl <;> rcases key d with rfl | rfl | rfl <;> simp_all
  obtain ⟨x, hx0, hx1, hx2⟩ := hx
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
  have hy : IsUnit y := (IsLocalRing.residue_ne_zero_iff_isUnit y).mp hx0
  refine ⟨hy.unit, ?_⟩
  rw [IsUnit.unit_spec, ← IsLocalRing.residue_ne_zero_iff_isUnit]
  have e : IsLocalRing.residue A (y ^ 2 - 1)
      = (IsLocalRing.residue A y - 1) * (IsLocalRing.residue A y + 1) := by
    simp only [map_sub, map_pow, map_one]; ring
  rw [e]
  refine mul_ne_zero (sub_ne_zero.mpr hx1) ?_
  intro h
  exact hx2 (eq_neg_of_add_eq_zero_left h)
