import OMAStatements.S_mo_102857

open MeasureTheory Set Real
open scoped MatrixOrder ENNReal

namespace OMA.S_mo_102857

lemma quad_star_mul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (star B * B) x = ‖Matrix.toEuclideanLin B x‖ ^ 2 := by
  rw [quadForm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_eq_conjTranspose,
    Matrix.vecMul_conjTranspose, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Matrix.toLpLin_apply, sq]

lemma gauss_quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-quadForm A x) =
      π ^ ((n : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2) := by
  have hdpos := hA.det_pos
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  have hdet : (star B * B).det = B.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]; simp [sq]
  have hBdet : B.det ≠ 0 := by
    intro h; rw [hdet, h] at hdpos; simp at hdpos
  set L := Matrix.toEuclideanLin B with hLdef
  have hL : LinearMap.det L = B.det := LinearMap.det_toLpLin 2 B
  simp_rw [quad_star_mul]
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (f := L) (by rw [hL]; exact hBdet)
  have hLc : Continuous L := LinearMap.continuous_of_finiteDimensional L
  calc ∫ x, rexp (-‖L x‖ ^ 2) = ∫ y, rexp (-‖y‖ ^ 2) ∂(Measure.map L volume) := by
        rw [integral_map hLc.aemeasurable (by fun_prop)]
    _ = |B.det|⁻¹ * ∫ y : EuclideanSpace ℝ (Fin n), rexp (-1 * ‖y‖ ^ 2) := by
        rw [hmap, integral_smul_measure, hL, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]
        simp
    _ = π ^ ((n : ℝ) / 2) * (star B * B).det ^ (-(1 : ℝ) / 2) := by
        rw [GaussianFourier.integral_rexp_neg_mul_sq_norm one_pos, finrank_euclideanSpace_fin, div_one, hdet]
        rw [show (B.det ^ 2) ^ (-(1 : ℝ) / 2) = |B.det|⁻¹ by
          rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
          norm_num [Real.rpow_neg_one]]
        ring

lemma inner_gamma {s : ℝ} (hs : 0 < s) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (-(1:ℝ)/2) * rexp (-(s * t))) =
      ENNReal.ofReal (s ^ (-(1:ℝ)/2) * √π) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1/2) (r := s) (by norm_num) hs
  have he : (1/2 : ℝ) - 1 = -(1:ℝ)/2 := by norm_num
  rw [he, Real.Gamma_one_half_eq] at h
  have hval : (1 / s) ^ (1/2 : ℝ) * √π = s ^ (-(1:ℝ)/2) * √π := by
    rw [one_div, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]; norm_num
  rw [hval] at h
  have hint : IntegrableOn (fun t : ℝ => t ^ (-(1:ℝ)/2) * rexp (-(s * t))) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [h]; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint, h]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le

lemma sqrt_repr {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (-(3:ℝ)/2) * (1 - rexp (-(t * a)))) =
      ENNReal.ofReal (2 * √π * √a) := by
  have h1 : ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal (t ^ (-(3:ℝ)/2) * (1 - rexp (-(t * a)))) =
      ∫⁻ s in Ioc 0 a, ENNReal.ofReal (t ^ (-(1:ℝ)/2) * rexp (-(s * t))) := by
    intro t ht
    have ht : 0 < t := ht
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [← intervalIntegral.integral_of_le ha]
      have hpow : t ^ (-(1:ℝ)/2) = t ^ (-(3:ℝ)/2) * t := by
        rw [← Real.rpow_add_one ht.ne']; norm_num
      have hderiv : ∀ s ∈ uIcc 0 a, HasDerivAt (fun s => -(t ^ (-(3:ℝ)/2)) * rexp (-(s * t)))
          (t ^ (-(1:ℝ)/2) * rexp (-(s * t))) s := by
        intro s _
        have h2 : HasDerivAt (fun y : ℝ => -(y * t)) (-t) s := by
          simpa [mul_neg] using (hasDerivAt_id' s).mul_const (-t)
        have h3 := h2.exp.const_mul (-(t ^ (-(3:ℝ)/2)))
        exact h3.congr_deriv (by rw [hpow]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
        apply Continuous.intervalIntegrable; fun_prop)]
      simp [mul_comm t a]; ring
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    · filter_upwards with s
      positivity
  rw [setLIntegral_congr_fun measurableSet_Ioi h1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  rw [setLIntegral_congr_fun measurableSet_Ioc (fun s hs => inner_gamma hs.1)]
  have hint : IntegrableOn (fun s : ℝ => s ^ (-(1:ℝ)/2) * √π) (Ioc 0 a) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (r := -(1:ℝ)/2)
      (by norm_num)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp this).mul_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_mul_const, ← intervalIntegral.integral_of_le ha, integral_rpow (by norm_num)]
    rw [Real.sqrt_eq_rpow a]
    norm_num
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.sqrt_nonneg _)

lemma continuous_quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Continuous (quadForm M) := by
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

lemma quadForm_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm M (r • x) = r ^ 2 * quadForm M x := by
  simp [quadForm, Matrix.mulVec_smul, sq, mul_assoc]

lemma radial_gamma {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ r, ENNReal.ofReal (r.1 * rexp (-r.1 ^ 2)) ∂(Measure.volumeIoiPow (n - 1)) =
      ENNReal.ofReal (Real.Gamma (((n:ℝ) + 1) / 2) / 2) := by
  unfold Measure.volumeIoiPow
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have h1 := lintegral_subtype_comap (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ)))
    (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (r * rexp (-r ^ 2)))
  simp only [Pi.mul_apply]
  rw [h1]
  have h2 : EqOn (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (r * rexp (-r ^ 2)))
      (fun r : ℝ => ENNReal.ofReal (r ^ (n : ℝ) * rexp (-r ^ (2 : ℝ)))) (Ioi 0) := by
    intro r hr
    have hr : 0 < r := hr
    simp only
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _), Real.rpow_natCast, Real.rpow_two, ← mul_assoc,
      ← pow_succ, Nat.sub_add_cancel hn]
  rw [setLIntegral_congr_fun measurableSet_Ioi h2]
  have h3 := integral_rpow_mul_exp_neg_rpow (p := 2) (q := n) (by norm_num)
    (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hint : IntegrableOn (fun r : ℝ => r ^ (n : ℝ) * rexp (-r ^ (2 : ℝ))) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [h3]
    have : 0 < Real.Gamma (((n:ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint, h3]
  · congr 1; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le

lemma polar {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (rexp (-‖x‖ ^ 2) * √(quadForm M x)) =
      ENNReal.ofReal (Real.Gamma (((n:ℝ) + 1) / 2) / 2) *
        ∫⁻ u, ENNReal.ofReal (√(quadForm M u.1)) ∂(sphereMeasure n) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  set F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (rexp (-‖x‖ ^ 2) * √(quadForm M x)) with hFdef
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hq := continuous_quadForm M
  calc ∫⁻ x, F x = ∫⁻ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), F x := by
        rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), F x ∂(volume.comap Subtype.val) :=
        (lintegral_subtype_comap (measurableSet_singleton _).compl F).symm
    _ = ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0:ℝ) => F (p.2.1 • p.1.1))
            (homeomorphUnitSphereProd _ x) ∂(volume.comap Subtype.val) := by
        congr 1; funext x
        have hx : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
        simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
          smul_smul, mul_inv_cancel₀ hx, one_smul]
    _ = ∫⁻ p, F (p.2.1 • p.1.1) ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1))) :=
        (Measure.measurePreserving_homeomorphUnitSphereProd
          (volume : Measure (EuclideanSpace ℝ (Fin n)))).lintegral_comp_emb
          (Homeomorph.measurableEmbedding _) (fun p => F (p.2.1 • p.1.1))
    _ = ∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0:ℝ),
          ENNReal.ofReal (√(quadForm M p.1.1)) * ENNReal.ofReal (p.2.1 * rexp (-p.2.1 ^ 2))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
          (Measure.volumeIoiPow (n - 1))) := by
        rw [hdim]
        congr 1; funext p
        have hr : 0 < p.2.1 := p.2.2
        have hu : ‖p.1.1‖ = 1 := by simp
        simp only [hFdef, quadForm_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        congr 1; ring
    _ = (∫⁻ u, ENNReal.ofReal (√(quadForm M u.1)) ∂(sphereMeasure n)) *
          ∫⁻ r, ENNReal.ofReal (r.1 * rexp (-r.1 ^ 2)) ∂(Measure.volumeIoiPow (n - 1)) := by
        exact lintegral_prod_mul
          (f := fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
            ENNReal.ofReal (√(quadForm M u.1)))
          (g := fun r : Ioi (0:ℝ) => ENNReal.ofReal (r.1 * rexp (-r.1 ^ 2)))
          (by fun_prop) (by fun_prop)
    _ = _ := by rw [radial_gamma hn, mul_comm]

lemma quadForm_one_add {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (1 + t • M) x = ‖x‖ ^ 2 + t * quadForm M x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [quadForm, Matrix.add_mulVec, dotProduct, sq, Matrix.smul_mulVec, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib, mul_left_comm]

lemma quadForm_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ quadForm M x := by
  have := hM.dotProduct_mulVec_nonneg (WithLp.ofLp x)
  simpa [quadForm] using this

/-- The Gaussian average of `1 - exp(-t q)`. -/
lemma gauss_diff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => rexp (-‖x‖ ^ 2) * (1 - rexp (-(t * quadForm M x)))) ∧
    ∫ x : EuclideanSpace ℝ (Fin n), rexp (-‖x‖ ^ 2) * (1 - rexp (-(t * quadForm M x))) =
      π ^ ((n : ℝ) / 2) * (1 - (1 + t • M).det ^ (-(1 : ℝ) / 2)) := by
  have hA : (1 + t • M).PosDef := Matrix.PosDef.one.add_posSemidef (hM.smul ht.le)
  have h1 := gauss_quad (1 : Matrix (Fin n) (Fin n) ℝ) Matrix.PosDef.one
  have h2 := gauss_quad _ hA
  have hd := hA.det_pos
  have i1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) => rexp (-quadForm 1 x)) := by
    apply Integrable.of_integral_ne_zero; rw [h1]; simp; positivity
  have i2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) => rexp (-quadForm (1 + t • M) x)) := by
    apply Integrable.of_integral_ne_zero; rw [h2]; positivity
  have heq : (fun x : EuclideanSpace ℝ (Fin n) => rexp (-‖x‖ ^ 2) * (1 - rexp (-(t * quadForm M x))))
      = fun x => rexp (-quadForm 1 x) - rexp (-quadForm (1 + t • M) x) := by
    funext x
    have e1 : quadForm 1 x = ‖x‖ ^ 2 := by simpa using quadForm_one_add (0 : Matrix (Fin n) (Fin n) ℝ) 0 x
    rw [e1, quadForm_one_add, mul_sub, mul_one, ← Real.exp_add]
    ring_nf
  rw [heq]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, h1, h2]
  simp only [Matrix.det_one, Real.one_rpow]
  ring

end OMA.S_mo_102857

open OMA.S_mo_102857 in
theorem OMA.solution : type_of% @OMA.S_mo_102857.main := by
  intro n M hM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hR : radialIntegrand M = fun _ => 0 := by
      funext t; simp [radialIntegrand]
    have hS : sphereMeasure 0 = 0 := by
      rw [sphereMeasure, Measure.toSphere_eq_zero_iff_finrank, finrank_euclideanSpace_fin]
    refine ⟨by rw [hR]; exact integrableOn_zero, ?_⟩
    rw [sphereIntegral, hS, hR]
    simp
  have hq := continuous_quadForm M
  have hqm := hq.measurable
  have hq0 := quadForm_nonneg hM
  -- the sphere integral as a lintegral
  have hcont : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      √(quadForm M u.1) := by fun_prop
  have : IsFiniteMeasure (sphereMeasure n) := by unfold sphereMeasure; infer_instance
  have hSint : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      √(quadForm M u.1)) (sphereMeasure n) := by
    have := BoundedContinuousFunction.integrable (sphereMeasure n)
      (BoundedContinuousFunction.mkOfCompact ⟨_, hcont⟩)
    exact this
  have hS : ∫⁻ u, ENNReal.ofReal (√(quadForm M u.1)) ∂(sphereMeasure n) =
      ENNReal.ofReal (sphereIntegral n M) := by
    rw [sphereIntegral, ofReal_integral_eq_lintegral_ofReal hSint]
    exact Filter.Eventually.of_forall fun u => Real.sqrt_nonneg _
  -- nonnegativity of the radial integrand
  have hRnn : ∀ t ∈ Ioi (0:ℝ), 0 ≤ radialIntegrand M t := by
    intro t ht
    have ht : 0 < t := ht
    obtain ⟨_, hval⟩ := gauss_diff hM ht
    have hnn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin n), rexp (-‖x‖ ^ 2) * (1 - rexp (-(t * quadForm M x))) := by
      apply integral_nonneg; intro x
      apply mul_nonneg (Real.exp_pos _).le
      have : 0 ≤ t * quadForm M x := mul_nonneg ht.le (hq0 x)
      have : rexp (-(t * quadForm M x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    rw [hval] at hnn
    have hpi : 0 < π ^ ((n : ℝ) / 2) := by positivity
    exact mul_nonneg (Real.rpow_nonneg ht.le _) ((mul_nonneg_iff_of_pos_left hpi).mp hnn)
  set c : ℝ := π ^ ((n : ℝ) / 2) with hc
  have hcpos : 0 < c := by positivity
  set G : ℝ := Real.Gamma (((n:ℝ) + 1) / 2) with hG
  have hGpos : 0 < G := Real.Gamma_pos_of_pos (by positivity)
  set Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun t x =>
    ENNReal.ofReal (t ^ (-(3:ℝ)/2) * (rexp (-‖x‖ ^ 2) * (1 - rexp (-(t * quadForm M x)))))
    with hΦ
  have hinner_nn : ∀ t : ℝ, 0 < t → ∀ x : EuclideanSpace ℝ (Fin n),
      0 ≤ rexp (-‖x‖ ^ 2) * (1 - rexp (-(t * quadForm M x))) := by
    intro t ht x
    apply mul_nonneg (Real.exp_pos _).le
    have : 0 ≤ t * quadForm M x := mul_nonneg ht.le (hq0 x)
    have : rexp (-(t * quadForm M x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hmain : ENNReal.ofReal c * ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (radialIntegrand M t) =
      ENNReal.ofReal (2 * √π) * (ENNReal.ofReal (G / 2) * ENNReal.ofReal (sphereIntegral n M)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have step1 : EqOn (fun t => ENNReal.ofReal c * ENNReal.ofReal (radialIntegrand M t))
        (fun t => ∫⁻ x, Φ t x) (Ioi 0) := by
      intro t ht
      have ht : 0 < t := ht
      obtain ⟨hi, hval⟩ := gauss_diff hM ht
      simp only [hΦ]
      rw [← ENNReal.ofReal_mul hcpos.le, radialIntegrand]
      have : c * (t ^ (-(3:ℝ)/2) * (1 - (1 + t • M).det ^ (-(1:ℝ)/2))) =
          ∫ x : EuclideanSpace ℝ (Fin n),
            t ^ (-(3:ℝ)/2) * (rexp (-‖x‖ ^ 2) * (1 - rexp (-(t * quadForm M x)))) := by
        rw [integral_const_mul, hval]; ring
      rw [this, ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)]
      filter_upwards with x
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (hinner_nn t ht x)
    rw [setLIntegral_congr_fun measurableSet_Ioi step1]
    rw [lintegral_lintegral_swap (by fun_prop)]
    have step2 : ∀ x : EuclideanSpace ℝ (Fin n), ∫⁻ t in Ioi (0:ℝ), Φ t x =
        ENNReal.ofReal (2 * √π) * ENNReal.ofReal (rexp (-‖x‖ ^ 2) * √(quadForm M x)) := by
      intro x
      have e : EqOn (fun t => Φ t x) (fun t => ENNReal.ofReal (rexp (-‖x‖ ^ 2)) *
          ENNReal.ofReal (t ^ (-(3:ℝ)/2) * (1 - rexp (-(t * quadForm M x))))) (Ioi 0) := by
        intro t ht
        simp only [hΦ]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        sqrt_repr (hq0 x), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp_rw [step2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, polar hn M, hS]
  set T := ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (radialIntegrand M t) with hTdef
  have hT : T ≠ ∞ := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcpos).ne'] at hmain
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) hmain.symm
  have hdetc : Continuous fun t : ℝ => (1 + t • M).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have hdetm := hdetc.measurable
  have hRm : Measurable (radialIntegrand M) := by
    unfold radialIntegrand; fun_prop
  have hint : IntegrableOn (radialIntegrand M) (Ioi 0) := by
    have := integrable_toReal_of_lintegral_ne_top (μ := volume.restrict (Ioi (0:ℝ)))
      (f := fun t => ENNReal.ofReal (radialIntegrand M t)) hRm.ennreal_ofReal.aemeasurable hT
    refine this.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ENNReal.toReal_ofReal (hRnn t ht)
  refine ⟨hint, ?_⟩
  have hTreal : ∫ t in Ioi (0:ℝ), radialIntegrand M t = T.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae _ hRm.aestronglyMeasurable]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hRnn t ht
  have hI : 0 ≤ sphereIntegral n M := integral_nonneg fun u => Real.sqrt_nonneg _
  have hreal := congrArg ENNReal.toReal hmain
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hcpos.le,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hI] at hreal
  rw [hTreal]
  have hpow : π ^ (((n : ℝ) - 1) / 2) = c / √π := by
    rw [hc, Real.sqrt_eq_rpow, ← Real.rpow_sub Real.pi_pos]; congr 1; ring
  rw [hpow]
  have hsq : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  linarith
