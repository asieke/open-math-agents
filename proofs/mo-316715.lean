import OMAStatements.S_mo_316715

namespace OMA.P_mo_316715

open OMA.S_mo_316715
noncomputable section

theorem mem_fixed_inl (x y : ℂ) : (Sum.inl (x, y) : Plane) ∈ fixed ↔
    ∃ i : ℕ, i < 7 ∧ y = i * x + (i : ℂ) ^ 2 := Iff.rfl

theorem not_mem_inr (t : ℂ) (d : Option ℂ) : (Sum.inr d : Plane) ∉ fixed ∩ moving t := by
  rintro ⟨⟨i, -, hi⟩, hm⟩
  change d = some (i : ℂ) at hi
  change d = none at hm
  rw [hi] at hm
  exact Option.some_ne_none _ hm

def S1 : Finset Plane :=
  (Finset.range 7).map ⟨fun i : ℕ => (Sum.inl ((0 : ℂ), ((i ^ 2 : ℕ) : ℂ)) : Plane), by
    intro i j h
    simp only [Sum.inl.injEq, Prod.mk.injEq, true_and, Nat.cast_inj] at h
    exact Nat.pow_left_injective (by norm_num) h⟩

def S0 : Finset Plane :=
  (Finset.range 6).map ⟨fun i : ℕ => (Sum.inl ((-1 : ℂ), (((i + 1) * i : ℕ) : ℂ)) : Plane), by
    intro i j h
    simp only [Sum.inl.injEq, Prod.mk.injEq, true_and, Nat.cast_inj] at h
    rcases lt_trichotomy i j with hij | hij | hij
    · exfalso
      have : (i + 1) * i < (j + 1) * j := Nat.mul_lt_mul'' (by omega) hij
      omega
    · exact hij
    · exfalso
      have : (j + 1) * j < (i + 1) * i := Nat.mul_lt_mul'' (by omega) hij
      omega⟩

theorem eq1 : fixed ∩ moving (1 / 2) = (S1 : Set Plane) := by
  ext p
  rcases p with ⟨x, y⟩ | d
  · rw [Set.mem_inter_iff, mem_fixed_inl]
    change (_ ∧ x = 2 * (1 / 2) - 1) ↔ _
    simp only [S1, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    change _ ↔ ∃ i < 7, (Sum.inl ((0 : ℂ), ((i ^ 2 : ℕ) : ℂ)) : Plane) = Sum.inl (x, y)
    simp only [Sum.inl.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i, hi, hy⟩, hx⟩
      have hx0 : x = 0 := by rw [hx]; ring
      refine ⟨i, hi, hx0.symm, ?_⟩
      rw [hy, hx0]; push_cast; ring
    · rintro ⟨i, hi, hx, hy⟩
      refine ⟨⟨i, hi, ?_⟩, ?_⟩
      · rw [← hy, ← hx]; push_cast; ring
      · rw [← hx]; ring
  · constructor
    · intro h; exact absurd h (not_mem_inr _ _)
    · intro h
      simp [S1] at h

theorem eq0 : fixed ∩ moving 0 = (S0 : Set Plane) := by
  ext p
  rcases p with ⟨x, y⟩ | d
  · rw [Set.mem_inter_iff, mem_fixed_inl]
    change (_ ∧ x = 2 * 0 - 1) ↔ _
    simp only [S0, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    change _ ↔ ∃ i < 6, (Sum.inl ((-1 : ℂ), (((i + 1) * i : ℕ) : ℂ)) : Plane) = Sum.inl (x, y)
    simp only [Sum.inl.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i, hi, hy⟩, hx⟩
      have hx0 : x = -1 := by rw [hx]; ring
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · refine ⟨0, by norm_num, hx0.symm, ?_⟩
        rw [hy, h0]; push_cast; ring
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        refine ⟨k, by omega, hx0.symm, ?_⟩
        rw [hy, hx0]; push_cast; ring
    · rintro ⟨k, hk, hx, hy⟩
      refine ⟨⟨k + 1, by omega, ?_⟩, ?_⟩
      · rw [← hy, ← hx]; push_cast; ring
      · rw [← hx]; ring
  · constructor
    · intro h; exact absurd h (not_mem_inr _ _)
    · intro h
      simp [S0] at h


end
end OMA.P_mo_316715

open OMA.S_mo_316715 OMA.P_mo_316715 in
theorem OMA.solution : type_of% @OMA.S_mo_316715.main := by
  refine ⟨?_, by simp, by norm_num, ?_⟩
  · intro p i j k hi hj hk
    rcases p with ⟨x, y⟩ | d
    · change y = i * x + (i : ℂ) ^ 2 at hi
      change y = j * x + (j : ℂ) ^ 2 at hj
      change y = k * x + (k : ℂ) ^ 2 at hk
      by_contra hne
      push Not at hne
      obtain ⟨hij, hik, hjk⟩ := hne
      have e1 : ((i : ℂ) - j) * (x + i + j) = 0 := by linear_combination hj - hi
      have e2 : ((i : ℂ) - k) * (x + i + k) = 0 := by linear_combination hk - hi
      have n1 : (i : ℂ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
      have n2 : (i : ℂ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hik)
      have f1 := (mul_eq_zero.mp e1).resolve_left n1
      have f2 := (mul_eq_zero.mp e2).resolve_left n2
      have : (j : ℂ) = k := by linear_combination f1 - f2
      exact hjk (by exact_mod_cast this)
    · change d = some (i : ℂ) at hi
      change d = some (j : ℂ) at hj
      left
      rw [hi] at hj
      exact_mod_cast Option.some_injective _ hj
  · intro χ b hfin hmov hincl hcompl heul
    have c1 : χ (fixed ∩ moving (1 / 2)) = 7 := by
      rw [eq1, hfin]; simp [S1]
    have c0 : χ (fixed ∩ moving 0) = 6 := by
      rw [eq0, hfin]; simp [S0]
    have key : euler b (1 / 2) = euler b 0 + 1 := by
      have a1 := hincl (1 / 2); have a0 := hincl 0
      have m1 := hmov (1 / 2); have m0 := hmov 0
      have b1 := hcompl (1 / 2); have b0 := hcompl 0
      have e1 := heul (1 / 2); have e0 := heul 0
      omega
    refine ⟨key, fun h => ?_⟩
    have : euler b (1 / 2) = euler b 0 := by
      unfold euler; rw [h 0, h 1, h 2, h 3, h 4]
    omega
