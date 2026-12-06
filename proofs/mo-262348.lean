import OMAStatements.S_mo_262348
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.OrderOfElement

lemma OMA.aux_pow (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h : (M - 1) * (M - 1) = 0) (n : ℕ) :
    M ^ n = 1 + (n : ℂ) • (M - 1) := by
  obtain ⟨N, rfl⟩ : ∃ N, M = 1 + N := ⟨M - 1, by abel⟩
  rw [add_sub_cancel_left] at h ⊢
  induction n with
  | zero => simp
  | succ k ih =>
    have h2 : (k : ℂ) • N * N = 0 := by rw [smul_mul_assoc, h, smul_zero]
    rw [pow_succ, ih, add_mul, mul_add, mul_add, h2]
    simp only [mul_one, one_mul, add_smul, Nat.cast_add, Nat.cast_one, one_smul]
    abel

lemma OMA.aux_nil (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hd : M 1 1 = 2 - M 0 0) (hbc : M 0 1 * M 1 0 = -((M 0 0 - 1) * (M 0 0 - 1))) :
    (M - 1) * (M - 1) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
  · linear_combination hbc
  · linear_combination (M 0 1) * hd
  · linear_combination (M 1 0) * hd
  · linear_combination hbc + (M 1 1 - M 0 0) * hd

lemma OMA.aux_main (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hg : OMA.S_mo_262348.IsPseudoReflection g) (hfin : IsOfFinOrder g) : False := by
  obtain ⟨hne, v, hv, hfix⟩ := hg
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := g.2
  rw [Matrix.det_fin_two] at hdet
  have h0 := congrFun hfix 0
  have h1 := congrFun hfix 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  set a := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set b := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set c := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set d := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hD0 : v 0 * ((a - 1) * (d - 1) - b * c) = 0 := by
    linear_combination (d - 1) * h0 - b * h1
  have hD1 : v 1 * ((a - 1) * (d - 1) - b * c) = 0 := by
    linear_combination (-c) * h0 + (a - 1) * h1
  have hD : (a - 1) * (d - 1) - b * c = 0 := by
    by_contra hcon
    apply hv
    ext i
    fin_cases i
    · simpa [hcon] using hD0
    · simpa [hcon] using hD1
  have htr : a + d = 2 := by linear_combination -hD + hdet
  have hd : d = 2 - a := by linear_combination htr
  have hbc : b * c = -((a - 1) * (a - 1)) := by
    rw [hd] at hD; linear_combination -hD
  have hN := OMA.aux_nil (g : Matrix (Fin 2) (Fin 2) ℂ) hd hbc
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have h2 := OMA.aux_pow _ hN n
  have h3 : ((g ^ n : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [hpow]; rfl
  rw [Matrix.SpecialLinearGroup.coe_pow, h2] at h3
  have h4 : (n : ℂ) • ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1) = 0 := by
    simpa using h3
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h5 : (g : Matrix (Fin 2) (Fin 2) ℂ) - 1 = 0 := by
    rcases smul_eq_zero.mp h4 with h | h
    · exact absurd h hn0
    · exact h
  apply hne
  ext i j
  have := sub_eq_zero.mp h5
  rw [this]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_262348.main := by
  intro G hG hbot ⟨S, hS, hcl⟩
  apply hbot
  have hS' : S = ∅ := by
    by_contra hne
    obtain ⟨s, hs⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hsG : s ∈ G := hcl ▸ Subgroup.subset_closure hs
    have : IsOfFinOrder s := by
      have := hG
      have h2 : IsOfFinOrder (⟨s, hsG⟩ : G) := isOfFinOrder_of_finite _
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h2
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
      have := congrArg Subtype.val hpow
      simpa using this
    exact OMA.aux_main s (hS s hs) this
  rw [← hcl, hS', Subgroup.closure_empty]
