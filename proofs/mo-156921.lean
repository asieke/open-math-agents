import OMAStatements.S_mo_156921
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

theorem OMA.solution : type_of% @OMA.S_mo_156921.main := by
  intro β _ p f hp hsum hdep hind b z
  by_cases h : f 0 = f 1
  · have hY : OMA.S_mo_156921.pY p 0 + OMA.S_mo_156921.pY p 1 = 1 := by
      have := hsum
      simp only [OMA.S_mo_156921.pY, Fin.sum_univ_two] at this ⊢
      linarith
    by_cases hz : f 0 = z
    · have hz1 : f 1 = z := h ▸ hz
      have hb : f b = z := by fin_cases b <;> simp [hz, hz1]
      rw [if_pos hb]
      have : ∑ b' ∈ Finset.univ.filter (fun b' => f b' = z), OMA.S_mo_156921.pY p b' = 1 := by
        rw [Finset.sum_filter, Fin.sum_univ_two]
        simp [hz, hz1, hY]
      rw [this, mul_one]
    · have hz1 : f 1 ≠ z := fun h' => hz (h.trans h')
      have hb : ¬ f b = z := by fin_cases b <;> simp [hz, hz1]
      rw [if_neg hb]
      have : ∑ b' ∈ Finset.univ.filter (fun b' => f b' = z), OMA.S_mo_156921.pY p b' = 0 := by
        rw [Finset.sum_filter, Fin.sum_univ_two]
        simp [hz, hz1]
      rw [this, mul_zero]
  · exfalso
    obtain ⟨a, b, hab⟩ := hdep
    have h0 := hind a (f 0)
    have h1 := hind a (f 1)
    have h10 : f 1 ≠ f 0 := fun e => h e.symm
    simp [Finset.sum_filter, Fin.sum_univ_two, h, h10] at h0 h1
    fin_cases b <;> simp_all
