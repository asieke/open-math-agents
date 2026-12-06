import OMAStatements.S_mo_381292
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open OMA.S_mo_381292


lemma mo381292_gamma_laplace {α β k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : 0 ≤ k) :
    ∫ x, Real.exp (-(k * x)) ∂(gammaMeasure α β⁻¹) = (1 + β * k) ^ (-α) := by
  have hr : 0 < β⁻¹ := inv_pos.mpr hβ
  unfold gammaMeasure
  have hm : Measurable (gammaPDF α β⁻¹) := by unfold gammaPDF; fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul (f := gammaPDF α β⁻¹) hm
    (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  have h1 : ∀ x, (gammaPDF α β⁻¹ x).toReal • Real.exp (-(k * x)) =
      if 0 ≤ x then β⁻¹ ^ α / Gamma α * (x ^ (α - 1) * Real.exp (-((β⁻¹ + k) * x))) else 0 := by
    intro x
    unfold gammaPDF gammaPDFReal
    split_ifs with h
    · rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc, mul_assoc]
      congr 2
      rw [← Real.exp_add]; congr 1; ring
    · simp
  simp_rw [h1]
  have h2 : ∫ x, (if 0 ≤ x then β⁻¹ ^ α / Gamma α * (x ^ (α - 1) * Real.exp (-((β⁻¹ + k) * x))) else 0)
      = ∫ x in Ici (0:ℝ), β⁻¹ ^ α / Gamma α * (x ^ (α - 1) * Real.exp (-((β⁻¹ + k) * x))) := by
    rw [← integral_indicator measurableSet_Ici]
    congr 1
  rw [h2, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi hα (by positivity)]
  have hG := Gamma_pos_of_pos hα
  have : β⁻¹ ^ α / Gamma α * ((1 / (β⁻¹ + k)) ^ α * Gamma α) = (β⁻¹ * (1 / (β⁻¹ + k))) ^ α := by
    rw [Real.mul_rpow hr.le (by positivity)]; field_simp
  rw [this]
  have : β⁻¹ * (1 / (β⁻¹ + k)) = (1 + β * k)⁻¹ := by
    field_simp
  rw [this, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]

lemma mo381292_pi_laplace {n : ℕ} (α β : Fin n → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (k : ℕ) :
    ∫ x : Fin n → ℝ, Real.exp (-((k:ℝ) * ∑ i, x i))
      ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹) = ∏ i, (1 + β i * (k:ℝ)) ^ (-α i) := by
  have h : ∀ x : Fin n → ℝ, Real.exp (-((k:ℝ) * ∑ i, x i)) = ∏ i, Real.exp (-((k:ℝ) * x i)) := by
    intro x
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp_rw [h]
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  rw [integral_fintype_prod_eq_prod (fun i (y : ℝ) => Real.exp (-((k:ℝ) * y)))]
  exact Finset.prod_congr rfl (fun i _ => mo381292_gamma_laplace (hα i) (hβ i) (Nat.cast_nonneg k))

lemma mo381292_ae_nonneg {n : ℕ} (α β : Fin n → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    ∀ᵐ x ∂(Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)), ∀ i, 0 ≤ x i := by
  rw [ae_all_iff]
  intro i
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  have h1 : ∀ᵐ y ∂(gammaMeasure (α i) (β i)⁻¹), 0 ≤ y := by
    unfold gammaMeasure
    rw [ae_withDensity_iff (by unfold gammaPDF; fun_prop)]
    refine Filter.Eventually.of_forall (fun y hy => ?_)
    by_contra h
    push Not at h
    rw [gammaPDF_of_neg h] at hy
    exact hy rfl
  exact (Measure.tendsto_eval_ae_ae (μ := fun i => gammaMeasure (α i) (β i)⁻¹) (i := i)) h1

lemma mo381292_poly_integral {n : ℕ} (α β : Fin n → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (p : Polynomial ℝ) :
    (p.sum fun k c => c * ∏ i, (1 + β i * (k : ℝ)) ^ (-α i)) =
    ∫ x : Fin n → ℝ, p.eval (Real.exp (-∑ i, x i))
      ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹) := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  have hae := mo381292_ae_nonneg α β hα hβ
  have h : ∀ x : Fin n → ℝ, p.eval (Real.exp (-∑ i, x i)) =
      ∑ k ∈ p.support, p.coeff k * Real.exp (-((k:ℝ) * ∑ i, x i)) := by
    intro x
    rw [Polynomial.eval_eq_sum]
    unfold Polynomial.sum
    refine Finset.sum_congr rfl (fun k _ => ?_)
    beta_reduce
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  simp_rw [h]
  rw [integral_finsetSum]
  · unfold Polynomial.sum
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_const_mul, mo381292_pi_laplace α β hα hβ k]
  · intro k _
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound (C := 1) ?_ ?_
    · fun_prop
    · filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have : 0 ≤ (k:ℝ) * ∑ i, x i := mul_nonneg (Nat.cast_nonneg k) (Finset.sum_nonneg (fun i _ => hx i))
      linarith

lemma mo381292_factor_cont {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun z : ℝ => if z = 0 then (0:ℝ) else (b - Real.log z) ^ (-a)) (Icc 0 1) := by
  intro z hz
  by_cases h0 : z = 0
  · subst h0
    apply ContinuousAt.continuousWithinAt
    have h1 : Tendsto (fun z : ℝ => (b - Real.log z) ^ (-a)) (𝓝[≠] 0) (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop ha).comp
        (tendsto_atTop_add_const_left _ b (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero))
      refine this.congr (fun z => ?_)
      simp [sub_eq_add_neg, add_comm]
    have h2 : Tendsto (fun z : ℝ => if z = 0 then (0:ℝ) else (b - Real.log z) ^ (-a)) (𝓝[≠] 0) (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp [show z ≠ 0 from hz]
    rw [ContinuousAt, ← nhdsNE_sup_pure, tendsto_sup]
    refine ⟨by simpa using h2, ?_⟩
    rw [tendsto_pure_left]
    intro s hs
    simpa using mem_of_mem_nhds hs
  · have hz1 : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm h0)
    have hl : Real.log z ≤ 0 := Real.log_nonpos hz.1 hz.2
    have : ContinuousAt (fun z : ℝ => (b - Real.log z) ^ (-a)) z :=
      (continuousAt_const.sub (Real.continuousAt_log h0)).rpow_const (Or.inl (ne_of_gt (by show 0 < b - Real.log z; linarith)))
    refine ContinuousAt.continuousWithinAt (this.congr ?_)
    filter_upwards [isOpen_ne.mem_nhds h0] with w hw
    simp [hw]

lemma mo381292_cont {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    ContinuousOn (transformed a b) (Icc 0 1) := by
  unfold transformed
  exact continuousOn_finsetProd _ (fun j _ => mo381292_factor_cont (ha j) (hb j))

lemma mo381292_factor_nonneg {a b z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hb : 0 < b) :
    0 ≤ (if z = 0 then (0:ℝ) else (b - Real.log z) ^ (-a)) := by
  split_ifs with h
  · exact le_rfl
  · have hz0 : 0 < z := lt_of_le_of_ne hz (Ne.symm h)
    have hl : Real.log z ≤ 0 := Real.log_nonpos hz hz1
    exact Real.rpow_nonneg (by linarith) _

lemma mo381292_factor_mono {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) :
    (if u = 0 then (0:ℝ) else (b - Real.log u) ^ (-a)) ≤ (if v = 0 then (0:ℝ) else (b - Real.log v) ^ (-a)) := by
  by_cases h0 : u = 0
  · rw [if_pos h0]
    exact mo381292_factor_nonneg (a := a) (hu.trans huv) hv hb
  · have hu0 : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
    have hv0 : 0 < v := hu0.trans_le huv
    rw [if_neg h0, if_neg hv0.ne']
    have hl : Real.log v ≤ 0 := Real.log_nonpos hv0.le hv
    have := Real.log_le_log hu0 huv
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

lemma mo381292_nonneg {m : ℕ} (a b : Fin m → ℝ) (hb : ∀ j, 0 < b j) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : z ≤ 1) : 0 ≤ transformed a b z :=
  Finset.prod_nonneg (fun j _ => mo381292_factor_nonneg hz hz1 (hb j))

lemma mo381292_mono {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    transformed a b u ≤ transformed a b v := by
  unfold transformed
  exact Finset.prod_le_prod (fun j _ => mo381292_factor_nonneg hu (huv.trans hv) (hb j))
    (fun j _ => mo381292_factor_mono (ha j) (hb j) hu huv hv)

lemma mo381292_meas {m : ℕ} (a b : Fin m → ℝ) : Measurable (transformed a b) := by
  unfold transformed
  refine Finset.measurable_prod _ (fun j _ => ?_)
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_const.sub Real.measurable_log).pow_const _)

lemma mo381292_comp {m : ℕ} (a b : Fin m → ℝ) (s : ℝ) :
    transformed a b (Real.exp (-s)) = ∏ j, (b j + s) ^ (-a j) := by
  unfold transformed
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [if_neg (Real.exp_pos _).ne', Real.log_exp]
  congr 1; ring

lemma mo381292_integrable {n : ℕ} (α β : Fin n → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ z ∈ Icc (0:ℝ) 1, |g z| ≤ C) :
    Integrable (fun x : Fin n → ℝ => g (Real.exp (-∑ i, x i)))
      (Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)) := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  have hae := mo381292_ae_nonneg α β hα hβ
  refine Integrable.of_bound (C := C) (hg.comp (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs]
  apply hC
  have : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx i)
  exact ⟨(Real.exp_pos _).le, by rw [Real.exp_le_one_iff]; linarith⟩

lemma mo381292_key {m n : ℕ} (a b : Fin m → ℝ) (α β : Fin n → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (p : Polynomial ℝ) (δ : ℝ) (h : ∀ z ∈ Icc (0:ℝ) 1, |p.eval z - transformed a b z| ≤ δ) :
    |(p.sum fun k c => c * ∏ i, (1 + β i * (k : ℝ)) ^ (-α i)) -
      ∫ x : Fin n → ℝ, ∏ j, (b j + ∑ i, x i) ^ (-a j)
        ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)| ≤ δ := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  have hae := mo381292_ae_nonneg α β hα hβ
  rw [mo381292_poly_integral α β hα hβ p]
  have h2 : (fun x : Fin n → ℝ => ∏ j, (b j + ∑ i, x i) ^ (-a j)) =
      fun x => transformed a b (Real.exp (-∑ i, x i)) := by
    funext x; rw [mo381292_comp]
  rw [h2]
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Polynomial.continuousOn p : ContinuousOn (fun z => p.eval z) (Icc (0:ℝ) 1))
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn (mo381292_cont a b ha hb)
  have i1 := mo381292_integrable α β hα hβ (fun z => p.eval z) (Polynomial.continuous p).measurable C1
    (fun z hz => by simpa using hC1 z hz)
  have i2 := mo381292_integrable α β hα hβ (transformed a b) (mo381292_meas a b) C2
    (fun z hz => by simpa using hC2 z hz)
  rw [← integral_sub i1 i2]
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹))
    (f := fun x : Fin n → ℝ => p.eval (Real.exp (-∑ i, x i)) - transformed a b (Real.exp (-∑ i, x i)))
    (C := δ) ?_
  · simpa [Real.norm_eq_abs] using this
  · filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs]
    apply h
    have : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx i)
    exact ⟨(Real.exp_pos _).le, by rw [Real.exp_le_one_iff]; linarith⟩

lemma mo381292_bern {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (N : ℕ)
    (F : C(unitInterval, ℝ)) (hF : ∀ x : unitInterval, F x = transformed a b x) (x : unitInterval) :
    (approximationPoly a b N).eval (x : ℝ) = bernsteinApproximation N F x := by
  rw [bernsteinApproximation.apply]
  unfold approximationPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_C, hF, bernstein_apply, smul_eq_mul]
  simp [bernstein.z, bernsteinPolynomial, mul_comm]

lemma mo381292_poly_bounds (p : Polynomial ℝ) {u v z : ℝ} (hu : 0 ≤ u) (huz : u ≤ z) (hzv : z ≤ v) :
    polyLo p u v ≤ p.eval z ∧ p.eval z ≤ polyHi p u v := by
  rw [Polynomial.eval_eq_sum]
  unfold polyLo polyHi Polynomial.sum
  constructor <;> refine Finset.sum_le_sum (fun k _ => ?_)
  all_goals
    have h1 : u ^ k ≤ z ^ k := pow_le_pow_left₀ hu huz k
    have h2 : z ^ k ≤ v ^ k := pow_le_pow_left₀ (hu.trans huz) hzv k
    rcases le_total 0 (p.coeff k) with hc | hc
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hc)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hc)
  · exact (mul_le_mul_of_nonneg_left h2 hc).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left h1 hc).trans (le_max_left _ _)

theorem mo381292_main : ∀ {m n : ℕ} (a b : Fin m → ℝ) (α β : Fin n → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i),
    let E := ∫ x : Fin n → ℝ, ∏ j, (b j + ∑ i, x i) ^ (-a j)
      ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)
    Tendsto (approximation a b α β) atTop (𝓝 E) ∧
      ∀ (N K : ℕ) (e : ℝ), certified a b N K e → |approximation a b α β N - E| ≤ e := by
  intro m n a b α β ha hb hα hβ E
  constructor
  · let F : C(unitInterval, ℝ) := ⟨fun x => transformed a b x, (mo381292_cont a b ha hb).domRestrict⟩
    have hF : ∀ x : unitInterval, F x = transformed a b x := fun x => rfl
    have hT := bernsteinApproximation_uniform F
    rw [Metric.tendsto_nhds]
    intro ε hε
    have := (Metric.tendsto_nhds.mp hT) (ε / 2) (by linarith)
    filter_upwards [this] with N hN
    have key := mo381292_key a b α β ha hb hα hβ (approximationPoly a b N) (ε / 2) (fun z hz => by
      have := mo381292_bern a b ha hb N F hF ⟨z, hz⟩
      rw [show z = ((⟨z, hz⟩ : unitInterval) : ℝ) from rfl, this, ← hF]
      have h3 := ContinuousMap.dist_apply_le_dist (f := bernsteinApproximation N F) (g := F) ⟨z, hz⟩
      rw [Real.dist_eq] at h3
      linarith)
    rw [Real.dist_eq]
    show |approximation a b α β N - E| < ε
    unfold approximation
    linarith [key]
  · intro N K e hc
    obtain ⟨hK, hj⟩ := hc
    refine mo381292_key a b α β ha hb hα hβ (approximationPoly a b N) e (fun z hz => ?_)
    have hKr : (0:ℝ) < K := Nat.cast_pos.mpr hK
    have hz0 : 0 ≤ z * K := mul_nonneg hz.1 hKr.le
    obtain ⟨j, hjK, hlo, hhi⟩ : ∃ j : ℕ, j < K ∧ (j:ℝ) ≤ z * K ∧ z * K ≤ j + 1 := by
      by_cases hq : ⌊z * K⌋₊ < K
      · exact ⟨⌊z * K⌋₊, hq, Nat.floor_le hz0, (Nat.lt_floor_add_one _).le⟩
      · push Not at hq
        refine ⟨K - 1, Nat.sub_lt hK one_pos, ?_, ?_⟩
        · have h1 : ((K:ℕ):ℝ) ≤ ((⌊z * K⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hq
          have h2 := Nat.floor_le hz0
          have : ((K - 1 : ℕ) : ℝ) = (K:ℝ) - 1 := by rw [Nat.cast_sub hK]; simp
          linarith
        · have : ((K - 1 : ℕ) : ℝ) = (K:ℝ) - 1 := by rw [Nat.cast_sub hK]; simp
          rw [this]
          nlinarith [hz.2]
    have hu : (j:ℝ) / K ≤ z := by rw [div_le_iff₀ hKr]; exact hlo
    have hv : z ≤ ((j:ℝ) + 1) / K := by rw [le_div_iff₀ hKr]; exact hhi
    have hu0 : 0 ≤ (j:ℝ) / K := by positivity
    have hv1 : ((j:ℝ) + 1) / K ≤ 1 := by
      rw [div_le_one hKr]
      have : j + 1 ≤ K := hjK
      exact_mod_cast this
    obtain ⟨h1, h2⟩ := hj ⟨j, hjK⟩
    simp only [Fin.val_mk] at h1 h2
    obtain ⟨hb1, hb2⟩ := mo381292_poly_bounds (approximationPoly a b N) hu0 hu hv
    have m1 := mo381292_mono a b ha hb hu0 hu (hv.trans hv1 |> fun _ => hz.2)
    have m2 := mo381292_mono a b ha hb hz.1 hv hv1
    rw [abs_le]
    constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_381292.main := by
  exact mo381292_main
