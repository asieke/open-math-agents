import OMAStatements.S_mo_202357

open MeasureTheory Set

namespace OMA.S_mo_202357

lemma hasDerivAt_slice {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2))
    (x t : ℝ) :
    HasDerivAt (fun z => F z t) (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (x, t) (1, 0)) x := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => F p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (x, t)) (x, t) :=
    ((hF.differentiable one_ne_zero) (x, t)).hasFDerivAt
  have h2 : HasDerivAt (fun z : ℝ => (z, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact h1.comp_hasDerivAt x h2

lemma deriv_integral {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2))
    (x₀ : ℝ) :
    IntervalIntegrable (fun t => deriv (fun z => F z t) x₀) volume 0 1 ∧
    deriv (fun z => ∫ t in (0:ℝ)..1, F z t) x₀
      = ∫ t in (0:ℝ)..1, deriv (fun z => F z t) x₀ := by
  have hd : ∀ x t, HasDerivAt (fun z => F z t)
      (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (x, t) (1, 0)) x :=
    fun x t => hasDerivAt_slice hF x t
  have hF'c : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) p (1, 0)) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := hF.continuous
  have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'c.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (F := F)
    (F' := fun x t => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (x, t) (1, 0))
    (x₀ := x₀) (s := Metric.closedBall x₀ 1) (bound := fun _ => M)
    (Metric.closedBall_mem_nhds x₀ one_pos)
    (Filter.Eventually.of_forall fun x =>
      (hFc.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    ((hFc.comp (Continuous.prodMk_right x₀)).intervalIntegrable 0 1)
    ((hF'c.comp (Continuous.prodMk_right x₀)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht x hx => hM (x, t)
      ⟨hx, by rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ x _ => hd x t)
  have heq : (fun t => deriv (fun z => F z t) x₀)
      = fun t => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (x₀, t) (1, 0) := by
    funext t
    exact (hd x₀ t).deriv
  rw [heq]
  exact ⟨key.1, key.2.deriv⟩

end OMA.S_mo_202357

open OMA.S_mo_202357

theorem OMA.solution : type_of% @OMA.S_mo_202357.main := by
  intro A B C P Q hA hB hC hP hQ h1 h2 h3 s r
  have cs : ∀ f : Coeff, Reg f → ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 r p.2) := fun f hf =>
    ContDiff.comp (g := fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
      (f := fun p : ℝ × ℝ => (p.1, r, p.2))
      hf (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have cr : ∀ f : Coeff, Reg f → ContDiff ℝ 1 (fun p : ℝ × ℝ => f s p.1 p.2) := fun f hf =>
    ContDiff.comp (g := fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
      (f := fun p : ℝ × ℝ => (s, p.1, p.2))
      hf (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  have ct : ContDiff ℝ 1 (fun t : ℝ => C s r t) :=
    ContDiff.comp (g := fun p : ℝ × ℝ × ℝ => C p.1 p.2.1 p.2.2) (f := fun t : ℝ => (s, r, t))
      hC (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have e1 := deriv_integral (F := fun z t => B z r t - Q z r t) ((cs B hB).sub (cs Q hQ)) s
  have e2 := deriv_integral (F := fun z t => A s z t - P s z t) ((cr A hA).sub (cr P hP)) r
  rw [e1.2, e2.2, ← intervalIntegral.integral_sub e1.1 e2.1]
  have hpt : ∀ t : ℝ, deriv (fun z => B z r t - Q z r t) s - deriv (fun z => A s z t - P s z t) r
      = deriv (C s r) t := by
    intro t
    have dB := (hasDerivAt_slice (F := fun z t => B z r t) (cs B hB) s t).differentiableAt
    have dQ := (hasDerivAt_slice (F := fun z t => Q z r t) (cs Q hQ) s t).differentiableAt
    have dA := (hasDerivAt_slice (F := fun z t => A s z t) (cr A hA) r t).differentiableAt
    have dP := (hasDerivAt_slice (F := fun z t => P s z t) (cr P hP) r t).differentiableAt
    have u1 : deriv (fun z => B z r t - Q z r t) s = ds B s r t - ds Q s r t := deriv_sub dB dQ
    have u2 : deriv (fun z => A s z t - P s z t) r = dr A s r t - dr P s r t := deriv_sub dA dP
    have a1 := h1 s r t
    have a2 := h2 s r t
    rw [u1, u2]
    unfold dt at a1
    linarith
  simp only [hpt]
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => (ct.differentiable one_ne_zero) x)
    ((ct.continuous_deriv le_rfl).intervalIntegrable 0 1)]
  rw [h3 s r]; ring
