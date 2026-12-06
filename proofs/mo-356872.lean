import OMAStatements.S_mo_356872

namespace OMA.S_mo_356872
open MeasureTheory FourierTransform
open scoped ContDiff

def bmp : ContDiffBump (0:ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def U (k : ℕ) (c : ℝ) : ℝ → ℝ := fun s => (s - c) ^ k * bmp (s - c)

lemma U_contDiff (k : ℕ) (c : ℝ) : ContDiff ℝ ∞ (U k c) := by
  unfold U
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => s - c) := by fun_prop
  exact (h1.pow k).mul (bmp.contDiff.comp h1)

lemma U_zero_of (k : ℕ) (c s : ℝ) (hs : 2 ≤ |s - c|) : U k c s = 0 := by
  unfold U
  rw [bmp.zero_of_le_dist, mul_zero]
  show (2:ℝ) ≤ dist (s - c) 0
  simpa [Real.dist_eq] using hs

lemma iter_U (k a : ℕ) (c : ℝ) :
    deriv^[a] (U k c) c = (∏ i ∈ Finset.range a, ((k : ℝ) - i)) * (0:ℝ) ^ (k - a) := by
  have e : U k c = fun s => (fun y => y ^ k * bmp y) (s - c) := rfl
  rw [← iteratedDeriv_eq_iterate, e,
    iteratedDeriv_comp_sub_const (f := fun y : ℝ => y ^ k * bmp y)]
  simp only [sub_self]
  have h : (fun y : ℝ => y ^ k * bmp y) =ᶠ[nhds 0] fun y => y ^ k := by
    filter_upwards [bmp.eventuallyEq_one] with y hy
    simp [hy]
  rw [h.iteratedDeriv_eq, iteratedDeriv_eq_iterate, iter_deriv_pow]

lemma iter_U_ne (k a : ℕ) (c : ℝ) (h : a ≠ k) : deriv^[a] (U k c) c = 0 := by
  rw [iter_U]
  rcases lt_or_gt_of_ne h with h | h
  · rw [zero_pow (by omega), mul_zero]
  · rw [Finset.prod_eq_zero (Finset.mem_range.2 h) (by simp), zero_mul]

lemma iter_U_self (k : ℕ) (c : ℝ) : deriv^[k] (U k c) c ≠ 0 := by
  rw [iter_U, Nat.sub_self, pow_zero, mul_one, Finset.prod_ne_zero_iff]
  intro i hi
  have : (i:ℝ) < k := by exact_mod_cast Finset.mem_range.1 hi
  exact sub_ne_zero.2 (ne_of_gt this)

noncomputable def T (p q : ℝ → ℝ) : R2 → ℂ := fun x => ((p (x 0) * q (x 1) : ℝ) : ℂ)

lemma T_hasFDerivAt (p q : ℝ → ℝ) (hp : Differentiable ℝ p) (hq : Differentiable ℝ q) (x : R2) :
    HasFDerivAt (T p q) (Complex.ofRealCLM.comp
      (p (x 0) • (deriv q (x 1) • EuclideanSpace.proj (1 : Fin 2)) +
        q (x 1) • (deriv p (x 0) • EuclideanSpace.proj (0 : Fin 2)))) x := by
  have h0 : HasFDerivAt (fun y : R2 => p (y 0)) (deriv p (x 0) • EuclideanSpace.proj (0 : Fin 2)) x :=
    (hp (x 0)).hasDerivAt.comp_hasFDerivAt x
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x))
  have h1 : HasFDerivAt (fun y : R2 => q (y 1)) (deriv q (x 1) • EuclideanSpace.proj (1 : Fin 2)) x :=
    (hq (x 1)).hasDerivAt.comp_hasFDerivAt x
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := x))
  exact Complex.ofRealCLM.hasFDerivAt.comp x (h0.mul h1)

lemma pd0_T (p q : ℝ → ℝ) (hp : Differentiable ℝ p) (hq : Differentiable ℝ q) :
    iterPartialDeriv 1 0 (T p q) = T (deriv p) q := by
  ext x
  show fderiv ℝ (T p q) x (EuclideanSpace.single 0 1) = _
  rw [(T_hasFDerivAt p q hp hq x).fderiv]
  simp [T, mul_comm]

lemma pd1_T (p q : ℝ → ℝ) (hp : Differentiable ℝ p) (hq : Differentiable ℝ q) :
    iterPartialDeriv 0 1 (T p q) = T p (deriv q) := by
  ext x
  show fderiv ℝ (T p q) x (EuclideanSpace.single 1 1) = _
  rw [(T_hasFDerivAt p q hp hq x).fderiv]
  simp [T]

lemma iter_T (p q : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (a b : ℕ) :
    iterPartialDeriv a b (T p q) = T (deriv^[a] p) (deriv^[b] q) := by
  have h1 : ∀ b : ℕ, (fun f => iterPartialDeriv 0 1 f)^[b] (T p q) = T p (deriv^[b] q) := by
    intro b
    induction b with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        pd1_T _ _ (hp.differentiable (by simp)) ((hq.iterate_deriv n).differentiable (by simp))]
  have h0 : ∀ a : ℕ, (fun f => iterPartialDeriv 1 0 f)^[a] (T p (deriv^[b] q)) =
      T (deriv^[a] p) (deriv^[b] q) := by
    intro a
    induction a with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        pd0_T _ _ ((hp.iterate_deriv n).differentiable (by simp))
          ((hq.iterate_deriv b).differentiable (by simp))]
  show (fun f => iterPartialDeriv 1 0 f)^[a] ((fun f => iterPartialDeriv 0 1 f)^[b] (T p q)) = _
  rw [h1, h0]

lemma T_contDiff (p q : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (T p q) := by
  unfold T
  exact Complex.ofRealCLM.contDiff.comp
    ((hp.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff).mul
      (hq.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff))

lemma norm_le_R2 (x : R2) : ‖x‖ ≤ |x 0| + |x 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [Real.sqrt_le_left (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]

noncomputable def G (k0 : ℕ) (c0 : ℝ) (k1 : ℕ) (c1 : ℝ) : R2 → ℂ := T (U k0 c0) (U k1 c1)

lemma G_hcs (k0 : ℕ) (c0 : ℝ) (k1 : ℕ) (c1 : ℝ) : HasCompactSupport (G k0 c0 k1 c1) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : R2) (|c0| + |c1| + 4))
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hx' := norm_le_R2 x
  unfold G T
  by_cases h0 : 2 ≤ |x 0 - c0|
  · rw [U_zero_of _ _ _ h0]; simp
  by_cases h1 : 2 ≤ |x 1 - c1|
  · rw [U_zero_of _ _ _ h1]; simp
  exfalso
  rw [not_le] at h0 h1
  have a0 := abs_sub_abs_le_abs_sub (x 0) c0
  have a1 := abs_sub_abs_le_abs_sub (x 1) c1
  linarith

noncomputable def GS (k0 : ℕ) (c0 : ℝ) (k1 : ℕ) (c1 : ℝ) : SchwartzMap R2 ℂ :=
  (G_hcs k0 c0 k1 c1).toSchwartzMap (T_contDiff _ _ (U_contDiff _ _) (U_contDiff _ _))

lemma GS_coe (k0 : ℕ) (c0 : ℝ) (k1 : ℕ) (c1 : ℝ) : (GS k0 c0 k1 c1 : R2 → ℂ) = G k0 c0 k1 c1 := rfl

lemma iter_G (k0 : ℕ) (c0 : ℝ) (k1 : ℕ) (c1 : ℝ) (a b : ℕ) (x : R2) :
    iterPartialDeriv a b (G k0 c0 k1 c1) x =
      ((deriv^[a] (U k0 c0) (x 0) * deriv^[b] (U k1 c1) (x 1) : ℝ) : ℂ) := by
  unfold G
  rw [iter_T _ _ (U_contDiff _ _) (U_contDiff _ _)]
  rfl

lemma diffOp_G_zero (m : ℕ) (a : ℕ × ℕ → R2 → ℂ) (k0 : ℕ) (c0 : ℝ) (k1 : ℕ) (c1 : ℝ)
    (h : m < k0 + k1) (x : R2) (hx0 : x 0 = c0) (hx1 : x 1 = c1) :
    diffOp m a (G k0 c0 k1 c1) x = 0 := by
  unfold diffOp
  apply Finset.sum_eq_zero
  intro α hα
  simp only [multiIndicesLe, Finset.mem_filter] at hα
  rw [iter_G, hx0, hx1]
  by_cases e0 : α.1 = k0
  · rw [iter_U_ne k1 α.2 c1 (by omega)]; simp
  · rw [iter_U_ne k0 α.1 c0 e0]; simp

lemma diffOp_G_val (m : ℕ) (a : ℕ × ℕ → R2 → ℂ) :
    diffOp m a (G m 0 0 0) 0 =
      a (m, 0) 0 * ((deriv^[m] (U m 0) 0 * deriv^[0] (U 0 0) 0 : ℝ) : ℂ) := by
  unfold diffOp
  rw [Finset.sum_eq_single (m, 0)]
  · rw [iter_G]; rfl
  · intro α hα hne
    simp only [multiIndicesLe, Finset.mem_filter] at hα
    rw [iter_G]
    have : (0 : R2) 0 = 0 := rfl
    have : (0 : R2) 1 = 0 := rfl
    simp only [PiLp.zero_apply]
    by_cases e0 : α.1 = m
    · rw [iter_U_ne 0 α.2 0 (by intro h; apply hne; ext <;> simp [e0, h])]; simp
    · rw [iter_U_ne m α.1 0 e0]; simp
  · intro h
    exfalso; apply h
    simp [multiIndicesLe]

lemma PS_val (m : ℕ) (a : ℕ × ℕ → R2 → ℂ) :
    principalSymbol m a 0 (EuclideanSpace.single 0 1) = a (m, 0) 0 := by
  unfold principalSymbol
  rw [Finset.sum_eq_single (m, 0)]
  · simp
  · intro α hα hne
    simp only [multiIndicesEq, Finset.mem_filter] at hα
    have : α.2 ≠ 0 := by
      intro h; apply hne; ext <;> simp <;> omega
    simp [zero_pow this]
  · intro h
    exfalso; apply h
    simp [multiIndicesEq]

lemma fderiv_phase (t : R2) (H : R2 → ℂ) (hH : Differentiable ℝ H) (η v : R2) :
    fderiv ℝ (fun w => (Real.fourierChar (-(inner ℝ t w)) : ℂ) • H w) η v =
      (Real.fourierChar (-(inner ℝ t η)) : ℂ) *
        (fderiv ℝ H η v - 2 * Real.pi * Complex.I * (inner ℝ t v : ℂ) * H η) := by
  have h1 := Real.hasFDerivAt_fourierChar_neg_bilinear_right (innerSL ℝ) t η
  have e : (fun w => (Real.fourierChar (-(inner ℝ t w)) : ℂ) • H w) =
      fun w => (Real.fourierChar (-(innerSL ℝ t w)) : ℂ) • H w := rfl
  have e2 : inner ℝ t η = innerSL ℝ t η := rfl
  have e3 : inner ℝ t v = innerSL ℝ t v := rfl
  rw [e, e2, e3, (show HasFDerivAt (fun w => (Real.fourierChar (-(innerSL ℝ t w)) : ℂ) • H w) _ η
    from h1.smul (hH η).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  generalize (Real.fourierChar (-(innerSL ℝ t η)) : ℂ) = E
  generalize innerSL ℝ t v = r
  simp
  ring

lemma G_shift (k0 k1 : ℕ) (t : R2) :
    G k0 (t 0) k1 (t 1) = (G k0 0 k1 0) ∘ fun v => v + -t := by
  funext v
  simp only [G, T, U, Function.comp_apply, PiLp.add_apply, PiLp.neg_apply, sub_zero]
  congr 3

lemma fourier_G_shift (k0 k1 : ℕ) (t : R2) :
    𝓕 (G k0 (t 0) k1 (t 1)) =
      fun w => (Real.fourierChar (-(inner ℝ t w)) : ℂ) • 𝓕 (G k0 0 k1 0) w := by
  rw [G_shift]
  have := VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ R2) (G k0 0 k1 0) (-t)
  refine this.trans ?_
  funext w
  simp only [map_neg, LinearMap.neg_apply, innerₗ_apply_apply]
  rw [Circle.smul_def]
  rfl

lemma key (X : R2 → R2)
    (hS : ∀ f : SchwartzMap R2 ℂ, ∃ Df : SchwartzMap R2 ℂ, ∀ x : R2, Df x = dirDeriv X f x)
    (m : ℕ) (a : ℕ × ℕ → R2 → ℂ)
    (hT : ∀ g : SchwartzMap R2 ℂ, ∀ ξ : R2,
      𝓕⁻ (dirDeriv X (𝓕 (g : R2 → ℂ))) ξ = diffOp m a g ξ)
    (k0 k1 : ℕ) (hk : m < k0 + k1) (t : R2) :
    Integrable (fun η => (inner ℝ t (X η) : ℂ) * 𝓕 (G k0 0 k1 0) η) ∧
      ∫ η, (inner ℝ t (X η) : ℂ) * 𝓕 (G k0 0 k1 0) η = 0 := by
  set H := 𝓕 (G k0 0 k1 0) with hHdef
  have hHd : Differentiable ℝ H := (𝓕 (GS k0 0 k1 0)).differentiable
  obtain ⟨D1, hD1⟩ := hS (𝓕 (GS k0 0 k1 0))
  have hD1' : (D1 : R2 → ℂ) = dirDeriv X H := funext hD1
  have iD1 : Integrable (dirDeriv X H) := hD1' ▸ D1.integrable
  obtain ⟨D2, hD2⟩ := hS (𝓕 (GS k0 (t 0) k1 (t 1)))
  have hD2' : (D2 : R2 → ℂ) = dirDeriv X (𝓕 (G k0 (t 0) k1 (t 1))) := funext hD2
  have iD2 : Integrable (dirDeriv X (𝓕 (G k0 (t 0) k1 (t 1)))) := hD2' ▸ D2.integrable
  have eq1 : ∫ η, dirDeriv X H η = 0 := by
    have := hT (GS k0 0 k1 0) 0
    rw [GS_coe, diffOp_G_zero m a k0 0 k1 0 hk 0 rfl rfl, Real.fourierInv_eq] at this
    simpa using this
  have pw : ∀ η, (Real.fourierChar (inner ℝ η t) : ℂ) • dirDeriv X (𝓕 (G k0 (t 0) k1 (t 1))) η
      = dirDeriv X H η - 2 * Real.pi * Complex.I * ((inner ℝ t (X η) : ℂ) * H η) := by
    intro η
    rw [fourier_G_shift]
    unfold dirDeriv
    rw [fderiv_phase t H hHd η (X η), smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, real_inner_comm, add_neg_cancel, AddChar.map_zero_eq_one,
      Circle.coe_one, one_mul]
    ring
  have eq2int : Integrable (fun η =>
      (Real.fourierChar (inner ℝ η t) : ℂ) • dirDeriv X (𝓕 (G k0 (t 0) k1 (t 1))) η) := by
    have := (Real.fourierIntegral_convergent_iff (μ := volume) (-t)).2 iD2
    simpa [inner_neg_right, Circle.smul_def] using this
  have eq2 : ∫ η, (Real.fourierChar (inner ℝ η t) : ℂ) •
      dirDeriv X (𝓕 (G k0 (t 0) k1 (t 1))) η = 0 := by
    have := hT (GS k0 (t 0) k1 (t 1)) t
    rw [GS_coe, diffOp_G_zero m a k0 (t 0) k1 (t 1) hk t rfl rfl, Real.fourierInv_eq] at this
    simpa [Circle.smul_def] using this
  simp_rw [pw] at eq2int eq2
  set c : ℂ := 2 * Real.pi * Complex.I with hc_def
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero]
  have hfun : (fun η => (inner ℝ t (X η) : ℂ) * H η) = fun η =>
      c⁻¹ * (dirDeriv X H η - (dirDeriv X H η - c * ((inner ℝ t (X η) : ℂ) * H η))) := by
    funext η; field_simp; ring
  rw [hfun]
  refine ⟨(iD1.sub eq2int).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub iD1 eq2int, eq1, eq2, sub_zero, mul_zero]

lemma grad_id (X : R2 → R2) (m : ℕ) (η : R2) :
    dirDeriv X (𝓕 (G m 0 0 0)) η = -(2 * Real.pi * Complex.I) *
      ((X η 0 : ℂ) * 𝓕 (G (m + 1) 0 0 0) η + (X η 1 : ℂ) * 𝓕 (G m 0 1 0) η) := by
  have h := congrArg (fun F : SchwartzMap R2 ℂ => F η)
    (SchwartzMap.lineDerivOp_fourier_eq (GS m 0 0 0) (X η))
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv] at h
  have hs : SchwartzMap.smulLeftCLM ℂ (inner ℝ · (X η)) (GS m 0 0 0) =
      (X η 0 : ℂ) • GS (m + 1) 0 0 0 + (X η 1 : ℂ) • GS m 0 1 0 := by
    have htg : (inner ℝ · (X η)).HasTemperateGrowth := ((innerSL ℝ).flip (X η)).hasTemperateGrowth
    ext v
    rw [SchwartzMap.smulLeftCLM_apply_apply htg]
    simp only [GS_coe, G, T, U, add_apply, smul_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  unfold dirDeriv
  rw [← GS_coe, ← SchwartzMap.fourier_coe, h, hs]
  simp [GS_coe, SchwartzMap.fourier_coe]
  ring

end OMA.S_mo_356872

open OMA.S_mo_356872

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356872.main) := by
  rintro ⟨X, -, -, hS, m, a, -, hell, hT⟩
  obtain ⟨i0, z0⟩ := key X hS m a hT (m + 1) 0 (by omega) (EuclideanSpace.single 0 1)
  obtain ⟨i1, z1⟩ := key X hS m a hT m 1 (by omega) (EuclideanSpace.single 1 1)
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul] at i0 z0 i1 z1
  have h := hT (GS m 0 0 0) 0
  rw [GS_coe, diffOp_G_val, Real.fourierInv_eq] at h
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at h
  simp_rw [grad_id] at h
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add i0 i1, z0, z1, add_zero, mul_zero] at h
  have hne := hell 0 (EuclideanSpace.single 0 1) (by simp)
  rw [PS_val] at hne
  have hr : ((deriv^[m] (U m 0) 0 * deriv^[0] (U 0 0) 0 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (iter_U_self m 0) (iter_U_self 0 0)
  exact mul_ne_zero hne hr h.symm
