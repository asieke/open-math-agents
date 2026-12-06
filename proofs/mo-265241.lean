import OMAStatements.S_mo_265241

namespace OMA.S_mo_265241

open Set Metric

/-- Every circle rotation about `z` is a biholomorphism of `G` (inverse: rotation by `a⁻¹`). -/
lemma rotation_isBiholomorphism {n : ℕ} (G : Set (Space n)) (z : Space n)
    (hrot : ∀ a : ℂ, ‖a‖ = 1 → MapsTo (rotation z a) G G) (a : ℂ) (ha : ‖a‖ = 1) :
    IsBiholomorphism G (rotation z a) := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hdiff : ∀ b : ℂ, DifferentiableOn ℂ (rotation z b) G := by
    intro b
    unfold rotation
    fun_prop
  refine ⟨hrot a ha, hdiff a, rotation z a⁻¹, hrot a⁻¹ (by simp [ha]), hdiff a⁻¹, ?_, ?_⟩
  · intro x _
    simp [rotation, smul_smul, ha0]
  · intro x _
    simp [rotation, smul_smul, ha0]

lemma rotation_fix {n : ℕ} (z : Space n) (a : ℂ) : rotation z a z = z := by
  simp [rotation]

/-- On a complex line through `z` whose closed unit disc lies in `G`, a rotation-invariant
holomorphic function takes the same value at the centre and at the boundary point `z + w`:
the slice `c ↦ f (z + c • w)` is constant on the unit circle, so the mean value property
identifies its value at `0` with its value at `1`. -/
lemma slice_const {n : ℕ} (G : Set (Space n)) (z : Space n) (f : Space n → ℂ)
    (hf : AnalyticOnNhd ℂ f G)
    (hinv : ∀ a : ℂ, ‖a‖ = 1 → ∀ x ∈ G, f (rotation z a x) = f x)
    (w : Space n) (hw : ∀ c : ℂ, ‖c‖ ≤ 1 → z + c • w ∈ G) : f (z + w) = f z := by
  set g : ℂ → ℂ := fun c => f (z + c • w) with hg
  have hd : DifferentiableOn ℂ g (closure (ball (0 : ℂ) |(1 : ℝ)|)) := by
    intro c hc
    have hc1 : ‖c‖ ≤ 1 := by
      have : c ∈ closedBall (0 : ℂ) 1 := by
        simpa [closure_ball] using hc
      simpa using this
    have h1 : DifferentiableAt ℂ f (z + c • w) := (hf _ (hw c hc1)).differentiableAt
    have h2 : DifferentiableAt ℂ (fun c : ℂ => z + c • w) c := by fun_prop
    exact (h1.comp c h2).differentiableWithinAt
  have h1 : Real.circleAverage g 0 1 = g 0 := (hd.diffContOnCl).circleAverage
  have h2 : Real.circleAverage g 0 1 = g 1 := by
    apply Real.circleAverage_const_on_circle
    intro c hc
    have hc1 : ‖c‖ = 1 := by simpa using hc
    have h3 := hinv c hc1 (z + w) (by simpa using hw 1 (by simp))
    simpa [g, rotation] using h3
  have h3 : g 1 = g 0 := h2.symm.trans h1
  simpa [g] using h3

end OMA.S_mo_265241

theorem OMA.solution : type_of% @OMA.S_mo_265241.main := by
  intro n G z hG hconn _ hz _ hrot f hf hinv x hx
  have hinv' : ∀ a : ℂ, ‖a‖ = 1 → ∀ x ∈ G, f (OMA.S_mo_265241.rotation z a x) = f x :=
    fun a ha => hinv _ (OMA.S_mo_265241.rotation_isBiholomorphism G z hrot a ha)
      (OMA.S_mo_265241.rotation_fix z a)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG z hz
  have hev : f =ᶠ[nhds z] fun _ => f z := by
    filter_upwards [Metric.ball_mem_nhds z hr] with y hy
    have h1 : f (z + (y - z)) = f z := by
      apply OMA.S_mo_265241.slice_const G z f hf hinv' (y - z)
      intro c hc
      apply hball
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      have h2 : z + c • (y - z) - z = c • (y - z) := by abel
      rw [h2, norm_smul]
      calc ‖c‖ * ‖y - z‖ ≤ 1 * ‖y - z‖ := by gcongr
        _ = ‖y - z‖ := one_mul _
        _ < r := hy
    simpa using h1
  exact hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn hz hev hx
