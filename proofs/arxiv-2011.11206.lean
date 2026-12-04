import OMAStatements.S_arxiv_2011_11206

open Filter
open scoped Topology

namespace OMA.S_arxiv_2011_11206

theorem critical_dilate_of_radial {f : ℂ × ℂ → ℂ} {p : ℕ × ℕ} {d : ℕ}
    (hscale : ∀ t : ℝ, 0 < t → ∀ z, f (dilate p t z) = t ^ d • f z)
    {t : ℝ} (ht : 0 < t) {z : ℂ × ℂ} (hz : Critical f z) :
    Critical f (dilate p t z) := by
  let scale (n : ℕ) : ℂ ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (t ^ n) (pow_ne_zero n ht.ne'))
  let e := (scale p.1).prodCongr (scale p.2)
  have he (w : ℂ × ℂ) : e w = dilate p t w := rfl
  have hcomp : f ∘ e = scale d ∘ f := funext fun w => by
    change f (e w) = t ^ d • f w
    exact (he w).symm ▸ hscale t ht w
  have hderiv := congrArg (fun g => fderiv ℝ g z) hcomp
  rw [e.comp_right_fderiv, (scale d).comp_fderiv] at hderiv
  rw [← he z]
  intro hsurj
  apply hz
  have hsurj' : Function.Surjective (scale d ∘ fderiv ℝ f z) := by
    change Function.Surjective ((scale d : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z))
    rw [← hderiv]
    exact hsurj.comp e.surjective
  exact hsurj'.of_comp_left (scale d).injective

theorem analyticAt_dilate (p : ℕ × ℕ) (z : ℂ × ℂ) :
    AnalyticAt ℝ (fun t => dilate p t z) 0 := by
  have hid : AnalyticAt ℝ (id : ℝ → ℝ) 0 := analyticAt_id
  exact ((hid.pow p.1).smul (analyticAt_const (v := z.1))).prod
    ((hid.pow p.2).smul (analyticAt_const (v := z.2)))

theorem eventually_pos_right_zero : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t :=
  self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))

theorem tendsto_scaled_power (n : ℕ) (w : ℂ) :
    Tendsto (fun t : ℝ => (t ^ n)⁻¹ • (t ^ n • w)) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_pos_right_zero] with t ht
  exact (inv_smul_smul₀ (pow_ne_zero n ht.ne') w).symm

end OMA.S_arxiv_2011_11206

open OMA.S_arxiv_2011_11206

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11206.main := by
  intro f p d _ hp₁ hp₂ hscale
  refine ⟨?_, fun h => h p hp₁ hp₂⟩
  intro hp q _ _ γ a b _ _ hcrit ha hb
  by_contra hab
  have ha₀ : a ≠ 0 := fun h => hab (Or.inl h)
  have hb₀ : b ≠ 0 := fun h => hab (Or.inr h)
  obtain ⟨t, hct, hta, htb⟩ :=
    (hcrit.and ((ha.eventually_ne ha₀).and (hb.eventually_ne hb₀))).exists
  let z := γ t
  have hz₁ : z.1 ≠ 0 := by
    intro h
    apply hta
    change (t ^ q.1)⁻¹ • z.1 = 0
    rw [h, smul_zero]
  have hz₂ : z.2 ≠ 0 := by
    intro h
    apply htb
    change (t ^ q.2)⁻¹ • z.2 = 0
    rw [h, smul_zero]
  have hz0 : dilate p 0 z = 0 := by
    simp [dilate, zero_pow hp₁.ne', zero_pow hp₂.ne']
  have hcritical : ∀ᶠ s in 𝓝[>] (0 : ℝ), Critical f (dilate p s z) :=
    eventually_pos_right_zero.mono fun s hs => critical_dilate_of_radial hscale hs hct
  exact (hp (fun s => dilate p s z) z.1 z.2 (analyticAt_dilate p z) hz0 hcritical
    (tendsto_scaled_power p.1 z.1) (tendsto_scaled_power p.2 z.2)).elim hz₁ hz₂
