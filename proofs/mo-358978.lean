import OMAStatements.S_mo_358978

namespace OMA.S_mo_358978

lemma oma_refl (M : Type) [MetricSpace M] : Rel M M := by
  refine ⟨id, 1, 0, 0, le_refl _, le_refl _, le_refl _, ?_, ?_⟩
  · intro x y; simp
  · intro z; exact ⟨z, by simp⟩

lemma oma_symm (M₁ M₂ : Type) [MetricSpace M₁] [MetricSpace M₂] (h : Rel M₁ M₂) :
    Rel M₂ M₁ := by
  obtain ⟨φ, A, B, C, hA, hB, hC, hφ, hs⟩ := h
  choose ψ hψ using hs
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA
  have hinv : 1 / A ≤ 1 := by rw [div_le_one hA0]; exact hA
  have hinv0 : 0 < 1 / A := by positivity
  have key_low : ∀ z w : M₂, dist z w ≤ 2 * C + (A * dist (ψ z) (ψ w) + B) := by
    intro z w
    have h1 := dist_triangle z (φ (ψ z)) w
    have h2 := dist_triangle (φ (ψ z)) (φ (ψ w)) w
    have h3 := (hφ (ψ z) (ψ w)).2
    have h4 := hψ w
    rw [dist_comm (φ (ψ w)) w] at h2
    have := hψ z
    linarith
  have key_up : ∀ z w : M₂, 1 / A * dist (ψ z) (ψ w) - B ≤ dist z w + 2 * C := by
    intro z w
    have h1 := dist_triangle (φ (ψ z)) z (φ (ψ w))
    have h2 := dist_triangle z w (φ (ψ w))
    have h3 := (hφ (ψ z) (ψ w)).1
    have h4 := hψ w
    have h5 := hψ z
    rw [dist_comm (φ (ψ z)) z] at h1
    rw [dist_comm w (φ (ψ w))] at h2
    rw [dist_comm w (φ (ψ w))] at h4
    linarith [dist_comm (φ (ψ z)) (φ (ψ w)), dist_comm z (φ (ψ z))]
  refine ⟨ψ, A, A * (2 * C + B), A * (C + B), hA, by positivity, by positivity, ?_, ?_⟩
  · intro z w
    constructor
    · have := key_low z w
      have h6 : 1 / A * dist z w ≤ 1 / A * (2 * C + (A * dist (ψ z) (ψ w) + B)) :=
        mul_le_mul_of_nonneg_left this hinv0.le
      have h7 : 1 / A * (2 * C + (A * dist (ψ z) (ψ w) + B)) =
          dist (ψ z) (ψ w) + 1 / A * (2 * C + B) := by
        field_simp
        ring
      have h8 : 1 / A * (2 * C + B) ≤ A * (2 * C + B) := by
        apply mul_le_mul_of_nonneg_right (hinv.trans hA) (by positivity)
      linarith
    · have := key_up z w
      have h6 : dist (ψ z) (ψ w) ≤ A * (dist z w + 2 * C + B) := by
        have h9 := mul_le_mul_of_nonneg_left (show 1 / A * dist (ψ z) (ψ w) ≤ dist z w + 2 * C + B by linarith) hA0.le
        have h10 : A * (1 / A * dist (ψ z) (ψ w)) = dist (ψ z) (ψ w) := by field_simp
        linarith
      nlinarith
  · intro x
    refine ⟨φ x, ?_⟩
    have h1 := (hφ x (ψ (φ x))).1
    have h2 := hψ (φ x)
    rw [dist_comm (φ x) (φ (ψ (φ x)))] at h1
    rw [dist_comm] at h2
    have h3 : 1 / A * dist x (ψ (φ x)) ≤ C + B := by linarith
    have h9 := mul_le_mul_of_nonneg_left h3 hA0.le
    have h10 : A * (1 / A * dist x (ψ (φ x))) = dist x (ψ (φ x)) := by field_simp
    linarith

lemma oma_trans (M₁ M₂ M₃ : Type) [MetricSpace M₁] [MetricSpace M₂] [MetricSpace M₃]
    (h : Rel M₁ M₂) (h' : Rel M₂ M₃) : Rel M₁ M₃ := by
  obtain ⟨φ, A, B, C, hA, hB, hC, hφ, hs⟩ := h
  obtain ⟨φ', A', B', C', hA', hB', hC', hφ', hs'⟩ := h'
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA
  have hA0' : 0 < A' := lt_of_lt_of_le one_pos hA'
  have hinv' : 1 / A' ≤ 1 := by rw [div_le_one hA0']; exact hA'
  have hinv0' : 0 < 1 / A' := by positivity
  refine ⟨φ' ∘ φ, A * A', A' * B + B', C' + A' * C + B', ?_, by positivity, by positivity, ?_, ?_⟩
  · nlinarith
  · intro x y
    simp only [Function.comp]
    have l1 := (hφ x y).1
    have u1 := (hφ x y).2
    have l2 := (hφ' (φ x) (φ y)).1
    have u2 := (hφ' (φ x) (φ y)).2
    constructor
    · have h6 := mul_le_mul_of_nonneg_left l1 hinv0'.le
      have h7 : 1 / (A * A') = 1 / A' * (1 / A) := by field_simp
      have h8 : 1 / A' * B ≤ A' * B := mul_le_mul_of_nonneg_right (hinv'.trans hA') hB
      rw [h7]
      nlinarith
    · nlinarith
  · intro z
    obtain ⟨y, hy⟩ := hs' z
    obtain ⟨x, hx⟩ := hs y
    refine ⟨x, ?_⟩
    have h1 := (hφ' y (φ x)).2
    have h2 := dist_triangle z (φ' y) (φ' (φ x))
    simp only [Function.comp]
    nlinarith

end OMA.S_mo_358978

theorem OMA.solution : type_of% @OMA.S_mo_358978.main := by
  exact ⟨OMA.S_mo_358978.oma_refl, OMA.S_mo_358978.oma_symm, OMA.S_mo_358978.oma_trans⟩
