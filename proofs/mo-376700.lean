import OMAStatements.S_mo_376700

namespace OMA.P_mo_376700

open OMA.S_mo_376700

theorem nt_iff (α : Type) : Nontrivial (α → ℂ) ↔ Nonempty α := by
  constructor
  · rintro ⟨f, g, hfg⟩
    by_contra hne
    exact hfg (funext fun a => (hne ⟨a⟩).elim)
  · intro h; infer_instance

theorem stalk_iff (r s : ℕ) (j : ℤ) : Nontrivial (stalk r s j) ↔
    ∃ i : ℕ, i ≤ r ∧ j = 2*(i : ℤ) - ((r : ℤ)+s+1) := by
  rw [stalk, nt_iff]
  constructor
  · rintro ⟨⟨i, hi⟩⟩
    exact ⟨i.val, by omega, by omega⟩
  · rintro ⟨i, hi, hj⟩
    exact ⟨⟨⟨i, by omega⟩, by simp only; omega⟩⟩

theorem costalk_iff (r s : ℕ) (j : ℤ) : Nontrivial (costalk r s j) ↔
    ∃ i : ℕ, i ≤ r ∧ j = (r : ℤ)+s+1 - 2*(i : ℤ) := by
  rw [costalk, Module.nontrivial_dual_iff, stalk_iff]
  constructor
  · rintro ⟨i, hi, hj⟩; exact ⟨i, hi, by omega⟩
  · rintro ⟨i, hi, hj⟩; exact ⟨i, hi, by omega⟩


end OMA.P_mo_376700

open OMA.S_mo_376700 OMA.P_mo_376700 in
theorem OMA.solution : type_of% @OMA.S_mo_376700.main := by
  intro r s hr hrs
  refine ⟨?_, ?_, by omega, stalk_iff r s, costalk_iff r s, ?_⟩
  · ext L
    exact ⟨fun h => h.1, fun h => ⟨h, fun i => by simp⟩⟩
  · intro A hA ⟨L, ⟨v, hv, hLv⟩, hAL⟩
    obtain ⟨i, hi⟩ : ∃ i, A i ≠ 0 := by
      by_contra h
      push Not at h
      exact hA (funext h)
    have key : ∀ L ∈ fibre A, L = Submodule.span ℂ {A i} := by
      rintro L ⟨⟨w, hw, rfl⟩, hL⟩
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hL i)
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [zero_smul] at ha
        exact hi ha.symm
      rw [← ha, Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha0)]
    have hLf : L ∈ fibre A := ⟨⟨v, hv, hLv⟩, hAL⟩
    exact ⟨L, hLf, fun L' hL' => (key L' hL').trans (key L hLf).symm⟩
  · intro k
    by_cases hk : (2 * ((0 : ℕ) : ℤ) - ((r : ℤ) + s + 1)) = k
    · refine ⟨⟨2 * ((1 : ℕ) : ℤ) - ((r : ℤ) + s + 1), by omega,
        (stalk_iff r s _).mpr ⟨1, hr, rfl⟩⟩, ⟨(r : ℤ) + s + 1 - 2 * ((1 : ℕ) : ℤ), by omega,
        (costalk_iff r s _).mpr ⟨1, hr, rfl⟩⟩⟩
    · refine ⟨⟨_, hk, (stalk_iff r s _).mpr ⟨0, by omega, rfl⟩⟩, ?_⟩
      by_cases hk' : ((r : ℤ) + s + 1 - 2 * ((0 : ℕ) : ℤ)) = k
      · exact ⟨(r : ℤ) + s + 1 - 2 * ((1 : ℕ) : ℤ), by omega,
          (costalk_iff r s _).mpr ⟨1, hr, rfl⟩⟩
      · exact ⟨_, hk', (costalk_iff r s _).mpr ⟨0, by omega, rfl⟩⟩
