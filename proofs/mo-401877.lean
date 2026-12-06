import OMAStatements.S_mo_401877

theorem OMA.solution : type_of% @OMA.S_mo_401877.main := by
  intro X R a h0 hR
  constructor
  · intro ha
    constructor
    · rintro ⟨K, hK⟩
      refine ⟨K * (1 - 2 * a), fun x => ?_⟩
      have h1 := hK x 1 zero_le_one
      rw [hR x 1 zero_le_one] at h1
      have hp : 0 < 1 - 2 * a * 1 := by linarith
      rw [one_mul, div_le_iff₀ hp] at h1
      linarith
    · rintro ⟨C, hC⟩
      have hb : 0 < -2 * a := by linarith
      refine ⟨max C 0 / (-2 * a), fun x t ht => ?_⟩
      rw [hR x t ht]
      have hp : 0 < 1 - 2 * a * t := by nlinarith
      rw [← mul_div_assoc, div_le_iff₀ hp]
      have hm : 0 ≤ max C 0 := le_max_right _ _
      have hk : max C 0 / (-2 * a) * (-2 * a) = max C 0 := div_mul_cancel₀ _ hb.ne'
      have hk0 : 0 ≤ max C 0 / (-2 * a) := div_nonneg hm hb.le
      have h1 : R x 0 ≤ max C 0 := le_trans (hC x) (le_max_left _ _)
      nlinarith [mul_le_mul_of_nonneg_left h1 ht]
  · intro ha
    subst ha
    have hR' : ∀ x t, 0 ≤ t → R x t = R x 0 := by
      intro x t ht
      rw [hR x t ht]; simp
    constructor
    · intro h
      obtain ⟨x, t, ht, hlt⟩ := h 0
      rw [hR' x t ht] at hlt
      refine ⟨x, ?_⟩
      rcases (h0 x).lt_or_eq with h | h
      · exact h
      · rw [← h] at hlt; simp at hlt
    · rintro ⟨x, hx⟩ K
      refine ⟨x, (|K| + 1) / R x 0, by positivity, ?_⟩
      have ht : 0 ≤ (|K| + 1) / R x 0 := by positivity
      rw [hR' x _ ht]
      have e : (|K| + 1) / R x 0 * R x 0 = |K| + 1 := div_mul_cancel₀ _ hx.ne'
      rw [e]
      have := le_abs_self K
      linarith
