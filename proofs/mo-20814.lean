import OMAStatements.S_mo_20814
import Mathlib.Tactic

open Matrix

lemma aux_pos (a b c x y z : ℤ) (hb : 0 < b) (hc : 0 < c) (hy : 0 < y) (hz : 0 < z)
    (h1 : a^2 + 1 = b*c) (h2 : x^2 + 1 = y*z)
    (h3 : (2*a*x - b*z - c*y)^2 = 1) : False := by
  have k1 : (b*z + c*y)^2 ≥ 4*(a^2+1)*(x^2+1) := by
    rw [h1, h2]; nlinarith [sq_nonneg (b*z - c*y)]
  have k2 : (a^2+1)*(x^2+1) ≥ (a*x+1)^2 := by nlinarith [sq_nonneg (a-x)]
  have k3 : b*z + c*y > 0 := by positivity
  have k4 : b*z + c*y ≥ 2*(a*x+1) := by nlinarith [sq_nonneg (b*z+c*y - 2*(a*x+1))]
  nlinarith

lemma aux_ineq (a b c x y z : ℤ) (h1 : a^2 + b*c = -1) (h2 : x^2 + y*z = -1)
    (h3 : (2*a*x + b*z + c*y)^2 = 1) : False := by
  have hbc : b*c < 0 := by nlinarith
  have hyz : y*z < 0 := by nlinarith
  rcases lt_or_gt_of_ne (show b ≠ 0 by rintro rfl; simp at hbc) with hb | hb <;>
  rcases lt_or_gt_of_ne (show y ≠ 0 by rintro rfl; simp at hyz) with hy | hy
  · have hc : 0 < c := by nlinarith
    have hz : 0 < z := by nlinarith
    exact aux_pos a (-b) c x (-y) z (by linarith) hc (by linarith) hz (by linarith) (by linarith)
      (by linear_combination h3)
  · have hc : 0 < c := by nlinarith
    have hz : z < 0 := by nlinarith
    exact aux_pos (-a) (-b) c x y (-z) (by linarith) hc hy (by linarith) (by linarith) (by linarith)
      (by linear_combination h3)
  · have hc : c < 0 := by nlinarith
    have hz : 0 < z := by nlinarith
    exact aux_pos (-a) b (-c) x (-y) z hb (by linarith) (by linarith) hz (by linarith) (by linarith)
      (by linear_combination h3)
  · have hc : c < 0 := by nlinarith
    have hz : z < 0 := by nlinarith
    exact aux_pos a b (-c) x y (-z) hb (by linarith) hy (by linarith) (by linarith) (by linarith)
      (by linear_combination h3)

lemma central_of (A : SpecialLinearGroup (Fin 2) ℤ) (h01 : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0)
    (h10 : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0)
    (hd : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1) :
    A ∈ Subgroup.center (SpecialLinearGroup (Fin 2) ℤ) := by
  rw [SpecialLinearGroup.mem_center_iff]
  have hdet := A.det_coe
  rw [det_fin_two] at hdet
  refine ⟨(A : Matrix (Fin 2) (Fin 2) ℤ) 0 0, ?_, ?_⟩
  · simp only [Fintype.card_fin]
    rw [h01, h10, ← hd] at hdet
    linear_combination hdet
  · ext i j
    simp only [scalar_apply]
    fin_cases i <;> fin_cases j <;> simp [h01, h10, hd]

lemma central_entries (A : SpecialLinearGroup (Fin 2) ℤ)
    (h : A ∈ Subgroup.center (SpecialLinearGroup (Fin 2) ℤ)) :
    (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 ∧
    (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
  rw [SpecialLinearGroup.mem_center_iff] at h
  obtain ⟨r, -, hr⟩ := h
  rw [← hr]
  simp only [scalar_apply]
  simp

lemma trace_zero (A : SpecialLinearGroup (Fin 2) ℤ)
    (h2 : A ^ 2 ∈ Subgroup.center (SpecialLinearGroup (Fin 2) ℤ))
    (h1 : A ∉ Subgroup.center (SpecialLinearGroup (Fin 2) ℤ)) :
    (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := by
  obtain ⟨e1, e2, e3⟩ := central_entries _ h2
  simp [sq, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
  by_contra ht
  apply h1
  apply central_of
  · have : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = 0 := by linear_combination e1
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h ht
  · have : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = 0 := by linear_combination e2
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h ht
  · have : ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 - (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1) * ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = 0 := by linear_combination e3
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h ht

lemma trace_sq_one (A : SpecialLinearGroup (Fin 2) ℤ)
    (h3 : A ^ 3 ∈ Subgroup.center (SpecialLinearGroup (Fin 2) ℤ))
    (h1 : A ∉ Subgroup.center (SpecialLinearGroup (Fin 2) ℤ)) :
    ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1)^2 = 1 := by
  obtain ⟨e1, e2, e3⟩ := central_entries _ h3
  have hdet := A.det_coe
  rw [det_fin_two] at hdet
  simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
  set a := (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  by_contra ht
  have ht' : (a + d)^2 - 1 ≠ 0 := sub_ne_zero.mpr ht
  apply h1
  apply central_of
  · have : b * ((a+d)^2 - 1) = 0 := by linear_combination e1 + b * hdet
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h ht'
  · have : c * ((a+d)^2 - 1) = 0 := by linear_combination e2 + c * hdet
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h ht'
  · have : (a - d) * ((a+d)^2 - 1) = 0 := by linear_combination e3 + (a - d) * hdet
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h ht'

lemma lift_facts {G : Type*} [Group G] (f : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ)
    (hf : Function.Injective f) (g : G) (n : ℕ) (hg : g ^ n = 1) (hg1 : g ≠ 1)
    (A : SpecialLinearGroup (Fin 2) ℤ) (hA : (QuotientGroup.mk A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) = f g) :
    A ^ n ∈ Subgroup.center (SpecialLinearGroup (Fin 2) ℤ) ∧
      A ∉ Subgroup.center (SpecialLinearGroup (Fin 2) ℤ) := by
  constructor
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hA, ← map_pow, hg, map_one]
  · rw [← QuotientGroup.eq_one_iff, hA]
    intro h
    exact hg1 (hf (h.trans (map_one f).symm))

theorem OMA.solution : type_of% @OMA.S_mo_20814.main := by
  intro f hf
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (f (Equiv.swap 0 1))
  obtain ⟨C, hC⟩ := QuotientGroup.mk_surjective (f (Equiv.swap 1 2))
  have hAC : (QuotientGroup.mk (A * C) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) =
      f (Equiv.swap 0 1 * Equiv.swap 1 2) := by
    rw [QuotientGroup.mk_mul, hA, hC, map_mul]
  obtain ⟨a1, a2⟩ := lift_facts f hf _ 2 (by decide) (by decide) A hA
  obtain ⟨c1, c2⟩ := lift_facts f hf _ 2 (by decide) (by decide) C hC
  obtain ⟨d1, d2⟩ := lift_facts f hf _ 3 (by decide) (by decide) (A * C) hAC
  have tA := trace_zero A a1 a2
  have tC := trace_zero C c1 c2
  have tAC := trace_sq_one (A * C) d1 d2
  have detA := A.det_coe
  have detC := C.det_coe
  rw [det_fin_two] at detA detC
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at tAC
  have eA : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = - (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by linarith
  have eC : (C : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = - (C : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by linarith
  rw [eA] at detA tAC
  rw [eC] at detC tAC
  exact aux_ineq ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0) ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1)
    ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ((C : Matrix (Fin 2) (Fin 2) ℤ) 0 0)
    ((C : Matrix (Fin 2) (Fin 2) ℤ) 0 1) ((C : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
    (by linear_combination -detA) (by linear_combination -detC) (by linear_combination tAC)
