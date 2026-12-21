import OMAStatements.S_mo_135849
import Mathlib

namespace OMA.P_mo_135849

lemma sq5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)

noncomputable def TS : Subring ℝ where
  carrier := {x | ∃ m n : ℤ, x = m + n * (1 + √5)}
  mul_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    refine ⟨m * m' + 4 * n * n', m * n' + m' * n + 2 * n * n', ?_⟩
    push_cast
    linear_combination ((n : ℝ) * n') * sq5
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨m + m', n + n', by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, -n, by push_cast; ring⟩

noncomputable def TR : Subring ℝ where
  carrier := {x | ∃ m n : ℤ, x = m + n * ((1 + √5) / 2)}
  mul_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    refine ⟨m * m' + n * n', m * n' + m' * n + n * n', ?_⟩
    push_cast
    linear_combination ((n : ℝ) * n' / 4) * sq5
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨m + m', n + n', by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, -n, by push_cast; ring⟩

lemma int_mul_phi {k j : ℤ} (h : (k : ℝ) * ((1 + √5) / 2) = j) : k = 0 := by
  by_contra hk
  exact ((Real.goldenRatio_irrational.intCast_mul hk).ne_int j) h

end OMA.P_mo_135849

open OMA.P_mo_135849 in
theorem OMA.solution : type_of% @OMA.S_mo_135849.main := by
  intro φ R S
  have hφ : φ = (1 + √5) / 2 := rfl
  have hφR : φ ∈ R := Subring.subset_closure rfl
  have hαS : (1 + √5) ∈ S := Subring.subset_closure rfl
  have hRle : R ≤ TR := Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨0, 1, by simp [hφ]⟩)
  have hSle : S ≤ TS := Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨0, 1, by simp⟩)
  have hαR : (1 + √5) ∈ R := by
    have : (1 + √5) = φ + φ := by rw [hφ]; ring
    rw [this]; exact R.add_mem hφR hφR
  have hSR : S ≤ R := Subring.closure_le.2 (Set.singleton_subset_iff.2 hαR)
  have key : ∀ m n : ℤ, ((m : ℝ) + n * φ ∈ S ↔ Even n) := by
    intro m n
    constructor
    · intro h
      obtain ⟨m', n', h'⟩ := hSle h
      have : ((n - 2 * n' : ℤ) : ℝ) * ((1 + √5) / 2) = ((m' - m : ℤ) : ℝ) := by
        push_cast; rw [hφ] at h'; linear_combination h'
      have := int_mul_phi this
      exact ⟨n', by omega⟩
    · rintro ⟨k, rfl⟩
      have : (m : ℝ) + ((k + k : ℤ) : ℝ) * φ = (m : ℝ) + (k : ℝ) * (1 + √5) := by
        rw [hφ]; push_cast; ring
      rw [this]
      exact S.add_mem (intCast_mem S m) (S.mul_mem (intCast_mem S k) hαS)
  refine ⟨hSR, ?_⟩
  rw [AddSubgroup.relIndex, AddSubgroup.index_eq_two_iff]
  refine ⟨⟨φ, hφR⟩, ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨m, n, hbmn⟩ := hRle hb
  rw [← hφ] at hbmn
  simp only [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add, Subring.mem_toAddSubgroup]
  have e1 : b + φ = (m : ℝ) + ((n + 1 : ℤ) : ℝ) * φ := by rw [hbmn]; push_cast; ring
  rw [e1, hbmn, key, key, Int.even_add_one]
  by_cases hn : Even n <;> simp [hn]
