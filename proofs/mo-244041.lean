import OMAStatements.S_mo_244041
import Mathlib

open OMA.S_mo_244041

theorem OMA.solution : type_of% @OMA.S_mo_244041.main := by
  have hsum : ∀ (k : ℤ) (m : L) (J : Fin 4 → ℤ), (∑ i, pair m (ray k i) * J i) =
      m.1 * J 0 + m.2 * J 1 + (-m.1 + k * m.2) * J 2 - m.2 * J 3 := by
    intro k m J
    simp [Fin.sum_univ_four, pair, ray]
    ring
  have hint : ∀ k J, intersects k J ↔ J = ![1, -k, 1, 0] := by
    intro k J
    constructor
    · rintro ⟨h0, h2, h3, hm⟩
      have := hm (0, 1)
      rw [hsum] at this
      simp [h0, h2, h3] at this
      funext i
      fin_cases i <;> simp [h0, h2, h3] <;> linarith
    · rintro rfl
      refine ⟨rfl, rfl, rfl, fun m => ?_⟩
      rw [hsum]
      simp
      ring
  have hwd : ∀ k, weakData k = ({(0, 0)}, 1) := by
    intro k
    simp only [weakData, Prod.mk.injEq, and_true]
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 := h 0 (by decide)
      have h3 := h 3 (by decide)
      simp [pair, ray] at h0 h3
      exact Prod.ext h0 (by linarith)
    · rintro rfl i -
      simp [pair]
  refine ⟨fun k => ⟨?_, ?_, ?_, hint k, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [det2, ray]
  · intro x y
    rcases le_or_gt 0 x with hx | hx
    · rcases le_or_gt 0 y with hy | hy
      · exact ⟨0, x, y, hx, hy, by simp [ray], by simp [ray]⟩
      · exact ⟨3, -y, x, by linarith, hx, by simp [ray], by simp [ray]⟩
    · rcases le_or_gt 0 (y + k * x) with hy | hy
      · refine ⟨1, y + k * x, -x, hy, by linarith, ?_, ?_⟩
        · simp [ray]
        · simp [ray]; ring
      · refine ⟨2, -x, -k * x - y, by linarith, by linarith, ?_, ?_⟩
        · simp [ray]
        · simp [ray]; ring
  · exact hwd k
  · intro J hJ hk n m
    rw [(hint k J).mp hJ]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
    intro h
    linarith
  · rintro ⟨rule, hrule⟩
    have h1 := hrule 1 one_pos _ ((hint 1 _).mpr rfl)
    have h2 := hrule 2 two_pos _ ((hint 2 _).mpr rfl)
    have hw : weakData 1 = weakData 2 := by rw [hwd, hwd]
    rw [hw, h2] at h1
    simp at h1
