import OMAStatements.S_mo_297180

/-!
# MO 297180: proof

1. Holomorphic maps are analytic, hence harmonic; the Cauchy–Riemann equation gives conformality.
2. Wirtinger: expand `‖J φ_x ∓ φ_y‖² ≥ 0`.
3. For harmonic `φ`, `ψ = φ_x + I φ_y` (a multiple of `∂̄φ`) is antiholomorphic, so `ψ ∘ conj`
   is holomorphic. Mapped into the completion of `E` it is analytic, so by the identity theorem
   it vanishes on the whole connected set once its zeros (the complex points) accumulate.
4. At each point, `φ_y = ± I φ_x`; the sign is locally constant on the connected set.
5. `z ↦ (z, z̄)` is real-linear: compute directly.
-/

open Complex OMA.S_mo_297180

namespace OMA.P_mo_297180

lemma wirt_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a b : E) :
    ‖(I • a) - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (inner ℂ (I • a) b).re := by
  rw [@norm_sub_sq ℂ, norm_smul, norm_I, one_mul]; simp only [RCLike.re_to_complex]; ring

lemma wirt_ge {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a b : E) :
    ‖(I • a) + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (inner ℂ (I • a) b).re := by
  rw [@norm_add_sq ℂ, norm_smul, norm_I, one_mul]; simp only [RCLike.re_to_complex]; ring

lemma part2 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (φ : ℂ → E) (z : ℂ) :
    kahlerForm (dX φ z) (dY φ z) ≤ energy φ z ∧
        (kahlerForm (dX φ z) (dY φ z) = energy φ z ↔ IsComplexPoint φ z) ∧
        -energy φ z ≤ kahlerForm (dX φ z) (dY φ z) ∧
        (kahlerForm (dX φ z) (dY φ z) = -energy φ z ↔ IsAntiComplexPoint φ z) := by
  set a := dX φ z
  set b := dY φ z
  have h1 := wirt_le a b
  have h2 := wirt_ge a b
  have p1 := sq_nonneg ‖(I • a) - b‖
  have p2 := sq_nonneg ‖(I • a) + b‖
  simp only [kahlerForm, metric, energy, IsComplexPoint, IsAntiComplexPoint]
  refine ⟨by nlinarith, ?_, by nlinarith, ?_⟩
  · constructor
    · intro h
      have : ‖(I • a) - b‖ ^ 2 = 0 := by rw [h1]; linarith
      have := sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp this))
      exact this.symm
    · intro h
      have : ‖(I • a) - b‖ = 0 := by rw [show b = I • a from h]; simp
      nlinarith
  · constructor
    · intro h
      have : ‖(I • a) + b‖ ^ 2 = 0 := by rw [h2]; linarith
      have := norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp this)
      show b = -(I • a)
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact this
    · intro h
      have : ‖(I • a) + b‖ = 0 := by rw [show b = -(I • a) from h]; simp
      nlinarith

lemma conf_of_cr {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (φ : ℂ → E) (z : ℂ)
    (h : IsComplexPoint φ z) : IsConformalAt φ z := by
  unfold IsConformalAt IsComplexPoint at *
  rw [h]
  refine ⟨by rw [norm_smul, norm_I, one_mul], ?_⟩
  simp only [metric, inner_smul_right]
  rw [inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

lemma part1 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (φ : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hd : DifferentiableOn ℂ φ U) :
    InnerProductSpace.HarmonicOnNhd φ U ∧ ∀ z ∈ U, IsConformalAt φ z := by
  refine ⟨fun z hz => (hd.analyticAt (hU.mem_nhds hz)).harmonicAt, fun z hz => ?_⟩
  apply conf_of_cr
  have hz := (hd.differentiableAt (hU.mem_nhds hz))
  exact (differentiableAt_complex_iff_differentiableAt_real.mp hz).2


noncomputable def zzL : ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := zzbar
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [zzbar]
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp [zzbar] }

lemma zz_eq : (zzbar : ℂ → EuclideanSpace ℂ (Fin 2)) = zzL := rfl

lemma zz_fd (z : ℂ) : fderiv ℝ zzbar z = zzL := by rw [zz_eq]; exact zzL.fderiv

example : zzL 1 = zzbar 1 := rfl

lemma part5 : InnerProductSpace.HarmonicOnNhd zzbar Set.univ ∧
      ∀ z : ℂ, IsConformalAt zzbar z ∧ dX zzbar z ≠ 0 ∧
        ¬ IsComplexPoint zzbar z ∧ ¬ IsAntiComplexPoint zzbar z := by
  have hX : ∀ z, dX zzbar z = zzbar 1 := fun z => by simp [dX, zz_fd]; rfl
  have hY : ∀ z, dY zzbar z = zzbar I := fun z => by simp [dY, zz_fd]; rfl
  refine ⟨fun z _ => ⟨?_, ?_⟩, fun z => ?_⟩
  · rw [zz_eq]; exact zzL.contDiff.contDiffAt
  · refine Filter.Eventually.of_forall (fun w => ?_)
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    have hf : fderiv ℝ zzbar = fun _ => zzL := funext zz_fd
    simp [iteratedFDeriv_two_apply, hf]
  · simp only [IsConformalAt, IsComplexPoint, IsAntiComplexPoint, metric, hX, hY]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [EuclideanSpace.norm_eq, zzbar, Fin.sum_univ_two]
    · simp [zzbar, Fin.sum_univ_two, PiLp.inner_apply]
    · intro h
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
      simp [zzbar] at this
    · intro h
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h
      simp [zzbar] at this
      have := congrArg Complex.im this
      simp at this
      norm_num at this
    · intro h
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
      simp [zzbar] at this
      have := congrArg Complex.im this
      simp at this
      norm_num at this


section P3
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def psi (φ : ℂ → E) (z : ℂ) : E := fderiv ℝ φ z 1 + I • fderiv ℝ φ z I

lemma psi_fderiv (φ : ℂ → E) (z : ℂ) (hd : DifferentiableAt ℝ (fderiv ℝ φ) z) (v : ℂ) :
    fderiv ℝ (psi φ) z v =
      fderiv ℝ (fderiv ℝ φ) z v 1 + I • fderiv ℝ (fderiv ℝ φ) z v I := by
  have h1 : DifferentiableAt ℝ (fun w => fderiv ℝ φ w 1) z := hd.clm_apply (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ (fun w => fderiv ℝ φ w I) z := hd.clm_apply (differentiableAt_const _)
  have h3 : DifferentiableAt ℝ (fun w => I • fderiv ℝ φ w I) z := h2.const_smul I
  have : psi φ = fun w => fderiv ℝ φ w 1 + I • fderiv ℝ φ w I := rfl
  rw [this, fderiv_fun_add h1 h3, fderiv_fun_const_smul h2 I,
    fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simp

lemma chi_diff (φ : ℂ → E) (z : ℂ) (hφ : InnerProductSpace.HarmonicAt φ z) :
    DifferentiableAt ℂ (fun w => psi φ (conjCLE w)) (conjCLE z) := by
  have hd2 : ContDiffAt ℝ 1 (fderiv ℝ φ) z := hφ.1.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) z := hd2.differentiableAt (by norm_num)
  have hψ : DifferentiableAt ℝ (psi φ) z :=
    (hd.clm_apply (differentiableAt_const _)).add ((hd.clm_apply (differentiableAt_const _)).const_smul I)
  have hψ' : DifferentiableAt ℝ (psi φ) (conjCLE (conjCLE z)) := by simpa using hψ
  have hc : DifferentiableAt ℝ (fun w => psi φ (conjCLE w)) (conjCLE z) :=
    hψ'.comp _ conjCLE.differentiableAt
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨hc, ?_⟩
  have hf : fderiv ℝ (fun w => psi φ (conjCLE w)) (conjCLE z) =
      (fderiv ℝ (psi φ) z).comp (conjCLE : ℂ →L[ℝ] ℂ) := by
    rw [show (fun w => psi φ (conjCLE w)) = psi φ ∘ conjCLE from rfl,
      fderiv_comp _ hψ' conjCLE.differentiableAt, conjCLE.fderiv]
    simp
  rw [hf]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    conj_I, map_one, psi_fderiv φ z hd]
  have hs := hφ.1.isSymmSndFDerivAt (by simp) 1 I
  have hl := hφ.2.self_of_nhds
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at hl
  simp only [iteratedFDeriv_two_apply, Pi.zero_apply] at hl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hl
  have hl' : fderiv ℝ (fderiv ℝ φ) z I I = -fderiv ℝ (fderiv ℝ φ) z 1 1 :=
    eq_neg_of_add_eq_zero_right hl
  rw [map_neg, neg_apply, neg_apply, hl', ← hs]
  simp only [smul_add, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
  abel

lemma psi_zero_iff (φ : ℂ → E) (z : ℂ) : psi φ z = 0 ↔ IsComplexPoint φ z := by
  unfold psi IsComplexPoint dY dX
  constructor
  · intro h
    have := congrArg (I • ·) h
    simp only [smul_add, smul_smul, I_mul_I, neg_smul, one_smul, smul_zero] at this
    exact (add_neg_eq_zero.mp this).symm
  · intro h
    rw [h, smul_smul, I_mul_I, neg_smul, one_smul, add_neg_cancel]

lemma diff_of_cp (φ : ℂ → E) (z : ℂ) (hφ : InnerProductSpace.HarmonicAt φ z)
    (h : IsComplexPoint φ z) : DifferentiableAt ℂ φ z :=
  differentiableAt_complex_iff_differentiableAt_real.mpr
    ⟨hφ.1.differentiableAt (by norm_num), h⟩

lemma part3a (φ : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hc : IsPreconnected U)
    (hh : InnerProductSpace.HarmonicOnNhd φ U)
    (hz : ∃ z₀ ∈ U, ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, IsComplexPoint φ z) :
    DifferentiableOn ℂ φ U := by
  obtain ⟨z₀, hz₀, hfr⟩ := hz
  set V : Set ℂ := conjCLE '' U
  let G : ℂ → UniformSpace.Completion E := fun w =>
    (UniformSpace.Completion.toComplL : E →L[ℂ] UniformSpace.Completion E) (psi φ (conjCLE w))
  have hVo : IsOpen V := conjCLE.toHomeomorph.isOpenMap U hU
  have hVc : IsPreconnected V := hc.image _ conjCLE.continuous.continuousOn
  have hGd : DifferentiableOn ℂ G V := by
    rintro w ⟨z, hz, rfl⟩
    exact ((UniformSpace.Completion.toComplL).differentiableAt.comp _
      (chi_diff φ z (hh z hz))).differentiableWithinAt
  have hGa := hGd.analyticOnNhd hVo
  have hmap : Filter.map conjCLE (nhdsWithin (conjCLE z₀) {conjCLE z₀}ᶜ) =
      nhdsWithin z₀ {z₀}ᶜ := by
    have := conjCLE.toHomeomorph.map_punctured_nhds_eq (conjCLE z₀)
    simpa using this
  have hfr' : ∃ᶠ w in nhdsWithin (conjCLE z₀) {conjCLE z₀}ᶜ, G w = 0 := by
    rw [← hmap, Filter.frequently_map] at hfr
    refine hfr.mono fun w hw => ?_
    simp only [G, (psi_zero_iff φ _).mpr hw, map_zero]
  have hEq := hGa.eqOn_zero_of_preconnected_of_frequently_eq_zero hVc ⟨z₀, hz₀, rfl⟩ hfr'
  intro z hz
  have h0 := hEq ⟨z, hz, rfl⟩
  simp only [G, Pi.zero_apply, UniformSpace.Completion.coe_toComplL] at h0
  have h1 : psi φ z = 0 := by
    have h2 : psi φ (conjCLE (conjCLE z)) = 0 := by
      have := congrArg norm h0
      rw [UniformSpace.Completion.norm_coe, norm_zero] at this
      exact norm_eq_zero.mp this
    simpa using h2
  exact (diff_of_cp φ z (hh z hz) ((psi_zero_iff φ z).mp h1)).differentiableWithinAt

lemma part3 (φ : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hc : IsPreconnected U)
    (hh : InnerProductSpace.HarmonicOnNhd φ U) :
    ((∃ z₀ ∈ U, ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, IsComplexPoint φ z) →
          DifferentiableOn ℂ φ U) ∧
        ((∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ DifferentiableOn ℂ φ V) →
          DifferentiableOn ℂ φ U) := by
  refine ⟨part3a φ U hU hc hh, ?_⟩
  rintro ⟨V, hVo, ⟨z₀, hz₀⟩, hVU, hVd⟩
  refine part3a φ U hU hc hh ⟨z₀, hVU hz₀, ?_⟩
  have hev : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, IsComplexPoint φ z := by
    have : ∀ᶠ z in nhds z₀, z ∈ V := hVo.mem_nhds hz₀
    refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds this).mono fun z hz => ?_
    exact (differentiableAt_complex_iff_differentiableAt_real.mp
      (hVd.differentiableAt (hVo.mem_nhds hz))).2
  exact hev.frequently

end P3


lemma conf_cases (a b : ℂ) (hn : ‖a‖ = ‖b‖) (hm : (inner ℂ a b).re = 0) (ha : a ≠ 0) :
    ((starRingEnd ℂ) a * b).im ≠ 0 ∧ (0 < ((starRingEnd ℂ) a * b).im → b = I * a) ∧
      (((starRingEnd ℂ) a * b).im < 0 → b = -(I * a)) := by
  have hn2 : a.re ^ 2 + a.im ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    have := congrArg (· ^ 2) hn
    simp only [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  have hm2 : a.re * b.re + a.im * b.im = 0 := by
    have : (inner ℂ a b).re = a.re * b.re + a.im * b.im := by
      simp; ring
    linarith
  have hpos : 0 < a.re ^ 2 + a.im ^ 2 := by
    rcases ne_or_eq a.re 0 with h | h
    · positivity
    · have : a.im ≠ 0 := fun h' => ha (Complex.ext h h')
      positivity
  have hq' : ((starRingEnd ℂ) a * b).im = a.re * b.im - a.im * b.re := by
    simp; ring
  rw [hq']
  have hsq : (a.re * b.im - a.im * b.re) ^ 2 = (a.re ^ 2 + a.im ^ 2) ^ 2 := by
    linear_combination (-(a.re ^ 2 + a.im ^ 2)) * hn2 - (a.re * b.re + a.im * b.im) * hm2
  refine ⟨fun h => by rw [h] at hsq; nlinarith, fun h => ?_, fun h => ?_⟩
  · have hq : a.re * b.im - a.im * b.re = a.re ^ 2 + a.im ^ 2 := by
      nlinarith [sq_nonneg (a.re * b.im - a.im * b.re - (a.re ^ 2 + a.im ^ 2)),
        sq_nonneg (a.re * b.im - a.im * b.re + (a.re ^ 2 + a.im ^ 2))]
    have h0 : (b.re + a.im) ^ 2 + (b.im - a.re) ^ 2 = 0 := by nlinarith
    have e1 : b.re + a.im = 0 := by nlinarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
    have e2 : b.im - a.re = 0 := by nlinarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
    apply Complex.ext <;> simp <;> linarith
  · have hq : a.re * b.im - a.im * b.re = -(a.re ^ 2 + a.im ^ 2) := by
      nlinarith [sq_nonneg (a.re * b.im - a.im * b.re - (a.re ^ 2 + a.im ^ 2)),
        sq_nonneg (a.re * b.im - a.im * b.re + (a.re ^ 2 + a.im ^ 2))]
    have h0 : (b.re - a.im) ^ 2 + (b.im + a.re) ^ 2 = 0 := by nlinarith
    have e1 : b.re - a.im = 0 := by nlinarith [sq_nonneg (b.re - a.im), sq_nonneg (b.im + a.re)]
    have e2 : b.im + a.re = 0 := by nlinarith [sq_nonneg (b.re - a.im), sq_nonneg (b.im + a.re)]
    apply Complex.ext <;> simp <;> linarith

lemma part4 (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : ContDiffOn ℝ 1 f U) (hconf : ∀ z ∈ U, IsConformalAt f z ∧ dX f z ≠ 0) :
    DifferentiableOn ℂ f U ∨ DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (f z)) U := by
  have hfd : ContinuousOn (fun z => fderiv ℝ f z) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ f z := fun z hz =>
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  set q : ℂ → ℝ := fun z => ((starRingEnd ℂ) (dX f z) * dY f z).im with hqdef
  have hq : ContinuousOn q U := by
    have h1 : ContinuousOn (fun z => dX f z) U := hfd.clm_apply continuousOn_const
    have h2 : ContinuousOn (fun z => dY f z) U := hfd.clm_apply continuousOn_const
    exact continuous_im.comp_continuousOn ((continuous_conj.comp_continuousOn h1).mul h2)
  have key : ∀ z ∈ U, q z ≠ 0 ∧ (0 < q z → dY f z = I * dX f z) ∧
      (q z < 0 → dY f z = -(I * dX f z)) := fun z hz =>
    conf_cases _ _ (hconf z hz).1.1 (hconf z hz).1.2 (hconf z hz).2
  have hu := hq.isOpen_inter_preimage hU (isOpen_Ioi (a := (0 : ℝ)))
  have hv := hq.isOpen_inter_preimage hU (isOpen_Iio (a := (0 : ℝ)))
  have hdisj : Disjoint (U ∩ q ⁻¹' Set.Ioi 0) (U ∩ q ⁻¹' Set.Iio 0) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, h1⟩ ⟨_, h2⟩
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio] at h1 h2
    linarith
  have hcov : U ⊆ (U ∩ q ⁻¹' Set.Ioi 0) ∪ (U ∩ q ⁻¹' Set.Iio 0) := by
    intro z hz
    rcases lt_or_gt_of_ne (key z hz).1 with h | h
    · exact Or.inr ⟨hz, h⟩
    · exact Or.inl ⟨hz, h⟩
  rcases hc.subset_or_subset hu hv hdisj hcov with h | h
  · left
    intro z hz
    have hb := (key z hz).2.1 (h hz).2
    exact (differentiableAt_complex_iff_differentiableAt_real.mpr
      ⟨hdiff z hz, by simpa [dX, dY, smul_eq_mul] using hb⟩).differentiableWithinAt
  · right
    intro z hz
    have hb := (key z hz).2.2 (h hz).2
    have hF : HasFDerivAt (fun w => (starRingEnd ℂ) (f w))
        ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z)) z :=
      (conjCLE.hasFDerivAt).comp z (hdiff z hz).hasFDerivAt
    refine (differentiableAt_complex_iff_differentiableAt_real.mpr
      ⟨hF.differentiableAt, ?_⟩).differentiableWithinAt
    rw [hF.fderiv]
    simp only [dX, dY] at hb
    simp [hb, smul_eq_mul]

end OMA.P_mo_297180

open OMA.P_mo_297180 in
theorem OMA.solution : type_of% @OMA.S_mo_297180.main := by
  refine ⟨fun φ U hU hd => part1 φ U hU hd, fun φ z => part2 φ z,
    fun φ U hU hc hh => part3 φ U hU hc hh,
    fun f U hU hc hf hconf => part4 f U hU hc hf hconf, part5⟩

