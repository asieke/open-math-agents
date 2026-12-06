import OMAStatements.S_mo_166228
import Mathlib

lemma sep_aux (S : Set (ℝ × ℝ)) (a b c : ℝ) (h : ∀ q ∈ S, a * q.1 + b * q.2 ≤ c)
    (p : ℝ × ℝ) (hp : c < a * p.1 + b * p.2) : p ∉ convexHull ℝ S := by
  intro hmem
  have hconv : Convex ℝ {q : ℝ × ℝ | a * q.1 + b * q.2 ≤ c} := by
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at *
    have hc : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]
  have this : a * p.1 + b * p.2 ≤ c := convexHull_min h hconv hmem
  linarith

lemma mid_aux (S : Set (ℝ × ℝ)) (u v p : ℝ × ℝ) (hu : u ∈ S) (hv : v ∈ S)
    (hp : p = (1/2 : ℝ) • u + (1/2 : ℝ) • v) : p ∈ convexHull ℝ S := by
  subst hp
  exact (convex_convexHull ℝ S) (subset_convexHull ℝ S hu) (subset_convexHull ℝ S hv)
    (by norm_num) (by norm_num) (by norm_num)

theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hp, ?_⟩
    simp only [OMA.S_mo_166228.G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine sep_aux _ (-1) (-1) (-1) ?_ _ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₁, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with ⟨h | h | h | h, hne⟩ <;> subst h <;> norm_num at *
    · refine sep_aux _ (1) (-1) (0) ?_ _ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₁, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with ⟨h | h | h | h, hne⟩ <;> subst h <;> norm_num at *
    · refine sep_aux _ (1) (1) (1) ?_ _ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₁, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with ⟨h | h | h | h, hne⟩ <;> subst h <;> norm_num at *
    · refine sep_aux _ (-1) (1) (0) ?_ _ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₁, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with ⟨h | h | h | h, hne⟩ <;> subst h <;> norm_num at *
  · intro p hp
    refine ⟨hp, ?_⟩
    simp only [OMA.S_mo_166228.G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine sep_aux _ (-1) (-1) (-3) ?_ _ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with ⟨h | h | h | h, hne⟩ <;> subst h <;> norm_num at *
    · refine sep_aux _ (1) (-1) (2) ?_ _ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with ⟨h | h | h | h, hne⟩ <;> subst h <;> norm_num at *
    · refine sep_aux _ (1) (1) (3) ?_ _ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with ⟨h | h | h | h, hne⟩ <;> subst h <;> norm_num at *
    · refine sep_aux _ (-1) (1) (-2) ?_ _ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with ⟨h | h | h | h, hne⟩ <;> subst h <;> norm_num at *
  · intro p hp hc
    have hmem := hc.2
    have hp' := hc.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine hmem (mid_aux _ (0,0) (2,0) _ ?_ ?_ ?_) <;>
        simp [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂, Prod.ext_iff] <;> norm_num
    · refine hmem (mid_aux _ (0,1) (2,1) _ ?_ ?_ ?_) <;>
        simp [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂, Prod.ext_iff] <;> norm_num
    · refine hmem (mid_aux _ (1,0) (3,0) _ ?_ ?_ ?_) <;>
        simp [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂, Prod.ext_iff] <;> norm_num
    · refine hmem (mid_aux _ (1,1) (3,1) _ ?_ ?_ ?_) <;>
        simp [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂, Prod.ext_iff] <;> norm_num
