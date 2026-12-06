import OMAStatements.S_mo_327608

theorem OMA.solution : type_of% @OMA.S_mo_327608.main := by
  intro E U _ _ _ _ a b hab A B x y u v L F D p q hD hF hx hy hi hp hadj hstat l k d r s gap hk hl hd
  have hder : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun t => p t (y t - x t)) (-(d t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have h1 := (hp t ht).clm_apply ((hy t ht).sub (hx t ht))
    refine h1.congr_deriv ?_
    have e1 := hadj t ht (y t - x t)
    have e2 := hstat t ht (v t - u t)
    have e3 : D t (y t - x t, v t - u t) = D t (y t - x t, 0) + D t (0, v t - u t) := by
      rw [← map_add]; simp
    have hdt : d t = D t (y t - x t, v t - u t) := rfl
    rw [hdt]
    show _ = _
    have e4 : (A t (y t) + B t (v t) - (A t (x t) + B t (u t))) = A t (y t - x t) + B t (v t - u t) := by
      simp [map_sub]; abel
    rw [e4, map_add, e3, Pi.sub_apply]
    linarith
  have hftc : ∫ t in a..b, -(d t) = p b (y b - x b) - p a (y a - x a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hd.neg
  rw [intervalIntegral.integral_neg, hi, sub_self, map_zero, sub_zero] at hftc
  have hr : IntervalIntegrable r MeasureTheory.volume a b := (hk.sub hl).sub hd
  have hgap : gap = (∫ t in a..b, r t) + s := by
    have : (∫ t in a..b, r t) = (∫ t in a..b, k t) - (∫ t in a..b, l t) - ∫ t in a..b, d t :=
      by
        simp only [r]
        rw [intervalIntegral.integral_sub (hk.sub hl) hd, intervalIntegral.integral_sub hk hl]
    simp only [gap, s]
    rw [this]
    have : ∫ t in a..b, d t = - p b (y b - x b) := by linarith
    rw [this]; ring
  refine ⟨hgap, ?_⟩
  intro lo up hlo hup h
  constructor
  · rw [hgap]
    have := intervalIntegral.integral_mono_on hab hlo hr (fun t ht => (h t ht).1)
    linarith
  · rw [hgap]
    have := intervalIntegral.integral_mono_on hab hr hup (fun t ht => (h t ht).2)
    linarith
