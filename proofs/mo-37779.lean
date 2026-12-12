import OMAStatements.S_mo_37779

/-!
Write N = dimension + total degree. For a nonvanishing weight u
the radial map x ↦ v(x)x works when v^N is N times the weighted
integral of u(tx) against t^(N-1) dt. Differentiate under the integral
and use the fundamental theorem of calculus for t^N u(tx). The
determinant is a scalar times the determinant of a rank-one update.
-/

open Filter MeasureTheory Set OMA.S_mo_37779
open scoped Topology ContDiff

namespace RadialChart
noncomputable section

variable {n : ℕ}

private def average (k : ℕ) (u : Space n → ℂ) (x : Space n) :=
  ∫ t in Ioc (0:ℝ) 1, (t:ℂ)^k * u ((t:ℂ) • x)

private lemma average_eqn (k : ℕ) {u : Space n → ℂ} (hu : ContDiffAt ℂ 1 u 0) :
    ContDiffAt ℂ 1 (average k u) 0 ∧
    ∀ᶠ x in 𝓝 0, ((k+1:ℕ):ℂ) * average k u x + (fderiv ℂ (average k u) x) x = u x := by
  let D := fderiv ℂ u
  let B := ‖D 0‖ + 1
  have hu' := hu.eventually (by simp)
  have hb : ∀ᶠ x in 𝓝 0, ‖D x‖ < B :=
    (hu.continuousAt_fderiv one_ne_zero).norm.eventually
      (gt_mem_nhds (show ‖D 0‖ < B by unfold B; linarith))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hu'.and hb)
  let U := Metric.ball (0 : Space n) r
  have hu0 : U ∈ 𝓝 (0 : Space n) := Metric.ball_mem_nhds 0 hr
  have hu1 (x) (hx : x ∈ U) : ContDiffAt ℂ 1 u x := (hs hx).1
  have hm (x) (hx : x ∈ U) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (t:ℂ) • x ∈ U := by
    change dist x 0 < r at hx
    rw [dist_zero_right] at hx
    change dist _ 0 < r
    rw [dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hx
  let F (x : Space n) (t : ℝ) := (t:ℂ)^k * u ((t:ℂ) • x)
  let G (x : Space n) (t : ℝ) := (t:ℂ)^(k+1) • D ((t:ℂ) • x)
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hf (x) (hx : x ∈ U) : ContinuousOn (F x) (Icc (0:ℝ) 1) := by
    intro t ht
    have h := (hu1 _ (hm x hx t ht)).continuousAt
    exact ((show ContinuousAt (fun s : ℝ => (s:ℂ)^k) t by fun_prop).mul
      (h.comp (f := fun s : ℝ => (s:ℂ) • x) (by fun_prop))).continuousWithinAt
  have hg (x) (hx : x ∈ U) : ContinuousOn (G x) (Icc (0:ℝ) 1) := by
    intro t ht
    have h := (hu1 _ (hm x hx t ht)).continuousAt_fderiv one_ne_zero
    exact ((show ContinuousAt (fun s : ℝ => (s:ℂ)^(k+1)) t by fun_prop).smul
      (h.comp (f := fun s : ℝ => (s:ℂ) • x) (by fun_prop))).continuousWithinAt
  have hfi (x) (hx : x ∈ U) : Integrable (F x) μ :=
    (hf x hx).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hgi (x) (hx : x ∈ U) : Integrable (G x) μ :=
    (hg x hx).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hbd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ U) : ‖G x t‖ ≤ B := by
    unfold G
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans
      (hs (hm x hx t ht)).2.le
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ U) :
      HasFDerivAt (fun x => F x t) (G x t) x := by
    have ht' := (hu1 _ (hm x hx t ht)).differentiableAt one_ne_zero
    have hd' := (ht'.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℂ) x).const_smul
      (t:ℂ))).const_smul ((t:ℂ)^k)
    convert! hd' using 1
    ext y
    simp [G,D, pow_succ, mul_assoc]
  have hμ : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hbi : Integrable (fun _ => B) μ := by unfold μ; exact integrable_const _
  have hnh (x) (hx : x ∈ U) : U ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
  have had (x) (hx : x ∈ U) :
      HasFDerivAt (average k u) (∫ t, G x t ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := G) (hnh x hx)
      (Filter.eventually_of_mem (hnh _ hx) fun y hy => (hfi y hy).aestronglyMeasurable)
      (hfi _ hx) (hgi _ hx).aestronglyMeasurable (hμ.mono hbd) hbi (hμ.mono hd)
  constructor
  · refine contDiffAt_one_iff.mpr ⟨fun x => ∫ t, G x t ∂μ, U, hu0, ?_, had⟩
    intro x hx
    apply ContinuousAt.continuousWithinAt
    refine continuousAt_of_dominated (F := G)
      (Filter.eventually_of_mem (hnh _ hx) fun y hy => (hgi y hy).aestronglyMeasurable)
      (Filter.eventually_of_mem (hnh _ hx) fun y hy => hμ.mono fun t ht => hbd t ht y hy)
      hbi (hμ.mono ?_)
    intro t ht
    have h := (hu1 _ (hm x hx t ht)).continuousAt_fderiv one_ne_zero
    exact (continuousAt_const (y := (t:ℂ)^(k+1))).smul (h.comp (f := fun y : Space n => (t:ℂ) • y) (by fun_prop))
  · filter_upwards [hu0] with x hx
    let H (t : ℝ) := (t:ℂ)^(k+1) * u ((t:ℂ) • x)
    let L (t : ℝ) := ((k+1:ℕ):ℂ) * F x t + G x t x
    have hL (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt H (L t) t := by
      rw [uIcc_of_le zero_le_one] at ht
      have ht' : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hy : HasDerivAt (fun s : ℝ => (s:ℂ) • x) x t := by
        simpa using ht'.smul_const x
      have hcomp := (((hu1 _ (hm x hx t ht)).differentiableAt one_ne_zero).hasFDerivAt
        |>.restrictScalars ℝ).comp_hasDerivAt t hy
      convert! (ht'.pow (k+1)).mul hcomp using 1
      simp [L, G, F, D, mul_assoc]
    have hlc : ContinuousOn L (uIcc (0:ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (continuousOn_const.mul (hf _ hx)).add ((hg _ hx).clm_apply continuousOn_const)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hL hlc.intervalIntegrable
    rw [intervalIntegral.integral_of_le zero_le_one] at he
    have hla : Integrable (fun t => G x t x) μ :=
      ((hg _ hx).clm_apply continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [(had x hx).fderiv, ContinuousLinearMap.integral_apply (hgi x hx)]
    unfold L at he
    rw [integral_add ((hfi x hx).const_mul _) hla, integral_const_mul] at he
    simpa [H, F, average, μ] using he


private lemma radial_det {v : Space n → ℂ} {x : Space n} (hd : DifferentiableAt ℂ v x)
    (hv : v x ≠ 0) :
    jac (fun y => v y • y) x = v x ^ n * (1 + (fderiv ℂ v x x) / v x) := by
  let L := fderiv ℂ v x
  let r := v x
  let d := fun i => L (Pi.single i 1) / r
  let A := r • ContinuousLinearMap.id ℂ (Space n) + L.smulRight x
  have he : LinearMap.toMatrix' A.toLinearMap =
      r • (1 + Matrix.replicateCol Unit x * Matrix.replicateRow Unit d) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    have hr : r ≠ 0 := hv
    simp [A,d, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply]
    split <;> field_simp
    ring
  have hsum : d ⬝ᵥ x = L x / r := by
    have e := congrArg L ((Pi.basisFun ℂ (Fin n)).sum_repr x)
    simp only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul] at e
    rw [dotProduct, ← e, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by unfold d; ring
  have hd' : fderiv ℂ (fun y => v y • y) x = A :=
    (hd.hasFDerivAt.smul (hasFDerivAt_id x)).fderiv
  rw [jac, hd']
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix', he, Matrix.det_smul,
    Matrix.det_one_add_replicateCol_mul_replicateRow, hsum, Fintype.card_fin]

private lemma root {w : Space n → ℂ} (hw : ContDiffAt ℂ 1 w 0) (hw0 : w 0 ≠ 0)
    {p : ℕ} (hp : p ≠ 0) :
    ∃ v : Space n → ℂ, ContDiffAt ℂ 1 v 0 ∧ v 0 ≠ 0 ∧
      (fun x => v x ^ p) =ᶠ[𝓝 0] w := by
  let a := w 0
  let b := fun x => w x / a
  have ha : a ≠ 0 := hw0
  have hb : b 0 = 1 := div_self ha
  have h : ContDiffAt ℂ 1 b 0 := hw.div_const _
  have hL : ContDiffAt ℂ 1 (fun x => Complex.log (b x)) 0 :=
    (Complex.contDiffAt_log (by rw [hb]; exact Complex.one_mem_slitPlane)).comp _ h
  refine ⟨fun x => Complex.exp ((Complex.log a + Complex.log (b x)) / p),
    ((contDiffAt_const.add hL).div_const _).cexp, Complex.exp_ne_zero _, ?_⟩
  filter_upwards [h.continuousAt.eventually_ne (hb.trans_ne one_ne_zero)] with x hx
  have hp' : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hp', Complex.exp_add,
    Complex.exp_log ha, Complex.exp_log hx, show b x = w x / a by rfl, mul_div_cancel₀ _ ha]

private lemma chart_inverse (g : Space n → Space n) (hg : Chart g) :
    ∃ h : Space n → Space n, ContDiffAt ℂ 1 h 0 ∧
      (∀ᶠ x in 𝓝 0, h (g x) = x) ∧ (∀ᶠ x in 𝓝 0, g (h x) = x) := by
  let L := ((fderiv ℂ g 0).toLinearMap.equivOfDetNeZero hg.2.2.1).toContinuousLinearEquiv
  have hd : HasFDerivAt g (L : Space n →L[ℂ] Space n) 0 :=
    (hg.2.1.differentiableAt one_ne_zero).hasFDerivAt
  have hs : HasStrictFDerivAt g (L : Space n →L[ℂ] Space n) 0 :=
    hg.2.1.hasStrictFDerivAt one_ne_zero
  have hc := hg.2.1
  have hi := hc.to_localInverse hd one_ne_zero
  have hr := hs.eventually_right_inverse
  rw [hg.1] at hi hr
  exact ⟨_, hi, hs.eventually_left_inverse, hr⟩

private lemma jac_comp {f g : Space n → Space n} (hf : Chart f) (hg : Chart g) :
    jac (f ∘ g) =ᶠ[𝓝 0] fun x => jac f (g x) * jac g x := by
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa [hg.1] using hg.2.1.continuousAt.tendsto
  filter_upwards [ht.eventually (hf.2.1.eventually (by simp)),
    hg.2.1.eventually (by simp)] with x hx hy
  unfold jac
  rw [fderiv_comp _ (hx.differentiableAt one_ne_zero) (hy.differentiableAt one_ne_zero)]
  exact LinearMap.det_comp _ _

private lemma chart_comp {f g : Space n → Space n} (hf : Chart f) (hg : Chart g) :
    Chart (f ∘ g) := by
  have hj := jac_comp hf hg
  refine ⟨by simp [hg.1,hf.1], ContDiffAt.comp _ ?_ hg.2.1, ?_, ?_⟩
  · rw [hg.1]
    exact hf.2.1
  · rw [hj.eq_of_nhds, hg.1]
    exact mul_ne_zero hf.2.2.1 hg.2.2.1
  · have hh : ContDiffAt ℂ 1 (jac f ∘ g) 0 :=
      ContDiffAt.comp _ (by rw [hg.1]; exact hf.2.2.2) hg.2.1
    exact (hh.mul hg.2.2.2).congr_of_eventuallyEq hj

private lemma radial (hn : 0 < n) (m : Fin n → ℕ) (u : Space n → ℂ)
    (hu : ContDiffAt ℂ 1 u 0) (hu0 : u 0 ≠ 0) :
    ∃ v : Space n → ℂ, Chart (fun x => v x • x) ∧
      ∀ᶠ x in 𝓝 0, jac (fun y => v y • y) x * v x ^ (∑ i, m i) = u x := by
  let p := n + ∑ i, m i
  have hp : p ≠ 0 := by unfold p; omega
  have hp' : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  let w := average (p-1) u
  obtain ⟨hw, he⟩ := average_eqn (p-1) hu
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at he
  have h0 : (p:ℂ) * w 0 = u 0 := by
    simpa [w] using he.self_of_nhds
  have hc : ContDiffAt ℂ 1 (fun x => (p:ℂ) * w x) 0 := contDiffAt_const.mul hw
  obtain ⟨v,hv,hv0,hr⟩ := root hc (h0.trans_ne hu0) hp
  let f := fun x => v x • x
  have hv' := hv.continuousAt.eventually_ne hv0
  have he' : ∀ᶠ x in 𝓝 0, jac f x * v x ^ (∑ i, m i) = u x := by
    filter_upwards [he, hv', hr, hr.fderiv (𝕜 := ℂ), hv.eventually (by simp),
      hw.eventually (by simp)] with x hx hx' hrx hdx hdv hdw
    have hd := (hdv.differentiableAt one_ne_zero).hasFDerivAt.pow p
    have hd' := (hdw.differentiableAt one_ne_zero).hasFDerivAt.const_smul (p:ℂ)
    have hf : (((p:ℂ) * v x ^ (p-1)) • fderiv ℂ v x) =
        (p:ℂ) • fderiv ℂ w x := by
      rw [← nsmul_eq_mul, ← hd.fderiv, hdx]
      exact hd'.fderiv
    have hfx := DFunLike.congr_fun hf x
    rw [smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, mul_assoc] at hfx
    have hfx' := mul_left_cancel₀ hp' hfx
    unfold f
    rw [radial_det (hdv.differentiableAt one_ne_zero) hx', mul_right_comm,
      ← pow_add, ← hx]
    change v x ^ p * (1 + fderiv ℂ v x x / v x) = (p:ℂ) * w x + fderiv ℂ w x x
    rw [mul_add, mul_one, ← hrx, ← hfx']
    congr 1
    rw [show v x ^ p = v x ^ (p-1)*v x by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]]
    field_simp
  refine ⟨v, ⟨by simp, hv.smul contDiffAt_id, ?_, ?_⟩, he'⟩
  · intro hz
    have h := he'.self_of_nhds
    exact hu0 (h.symm.trans (by rw [show jac f 0 = 0 from hz, zero_mul]))
  · apply (hu.div (hv.pow (∑ i, m i)) (pow_ne_zero _ hv0)).congr_of_eventuallyEq
    filter_upwards [he', hv'] with x hx hx'
    exact (eq_div_iff (pow_ne_zero _ hx')).mpr hx

private lemma monomial (hn : 0 < n) {F : Space n → ℂ} (hF : NormalCrossings F) :
    ∃ (g : Space n → Space n) (m : Fin n → ℕ),
      Chart g ∧ ∀ᶠ x in 𝓝 0, F x = jac g x * monoTerm m (g x) := by
  obtain ⟨g,hg,m,u,hu,hu0,he⟩ := hF
  obtain ⟨h,hh,hl,_⟩ := chart_inverse g hg
  have hh0 := hl.self_of_nhds
  rw [hg.1] at hh0
  let w := (u / jac g) ∘ h
  have hw : ContDiffAt ℂ 1 w 0 :=
    ContDiffAt.comp _ (by rw [hh0]; exact hu.div hg.2.2.2 hg.2.2.1) hh
  have hw0 : w 0 ≠ 0 := by
    rw [show w 0 = u (h 0) / jac g (h 0) by rfl, hh0]
    exact div_ne_zero hu0 hg.2.2.1
  obtain ⟨v,hv,hr⟩ := radial hn m w hw hw0
  let f := fun x => v x • x
  refine ⟨f ∘ g, m, chart_comp hv hg, ?_⟩
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa [hg.1] using hg.2.1.continuousAt.tendsto
  filter_upwards [he,hl,ht.eventually hr,jac_comp hv hg,
    hg.2.2.2.continuousAt.eventually_ne hg.2.2.1] with x hx hhx hrx hjx hnz
  have hprod : monoTerm m (f (g x)) = v (g x) ^ (∑ i, m i) * monoTerm m (g x) := by
    simp [monoTerm, f, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hwe : w (g x) = u x / jac g x := by simp [w,hhx]
  rw [hx, Function.comp_apply, hprod, hjx]
  have hu' := (eq_div_iff hnz).mp (hrx.trans hwe)
  rw [← hu']
  ring

private lemma necessary {F : Space n → ℂ} (hF : SeparableForm F) :
    (∀ᶠ x in 𝓝 0, F x = 0) ∨ NormalCrossings F := by
  obtain ⟨g,hg,p,hp,he⟩ := hF
  have hg' (i : Fin n) : ContDiffAt ℂ 1 (fun x => g x i) 0 := contDiffAt_pi.mp hg.2.1 i
  have ht (i : Fin n) : Tendsto (fun x => g x i) (𝓝 0) (𝓝 0) := by
    simpa [hg.1] using (hg' i).continuousAt.tendsto
  by_cases hz : ∃ i, ∀ᶠ z in 𝓝 0, p i z = 0
  · left
    obtain ⟨i,hi⟩ := hz
    filter_upwards [he,(ht i).eventually hi] with x hx hix
    rw [hx, Finset.prod_eq_zero (Finset.mem_univ i) hix, mul_zero]
  right
  have h (i : Fin n) := (hp i).exists_eventuallyEq_pow_smul_nonzero_iff.mpr (not_exists.mp hz i)
  choose m q hq hq0 heq using h
  let U (x : Space n) := ∏ i, q i (g x i)
  have hc (s : Finset (Fin n)) : ContDiffAt ℂ 1 (fun x => ∏ i ∈ s, q i (g x i)) 0 := by
    induction s using Finset.induction_on with
    | empty => simp [contDiffAt_const]
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      have hi' : ContDiffAt ℂ 1 (fun x => q i (g x i)) 0 :=
        ContDiffAt.comp _ (g := q i) (by rw [hg.1]; exact (hq i).contDiffAt) (hg' i)
      exact hi'.mul ih
  have hu0 : U 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
    rw [hg.1]
    exact hq0 i
  refine ⟨g,hg,m,fun x => jac g x * U x,hg.2.2.2.mul (hc _),
    mul_ne_zero hg.2.2.1 hu0, ?_⟩
  have he' : ∀ᶠ x in 𝓝 0, ∀ i, p i (g x i) = g x i ^ m i * q i (g x i) := by
    apply eventually_all.mpr
    intro i
    simpa only [sub_zero, smul_eq_mul] using (ht i).eventually (heq i)
  filter_upwards [he,he'] with x hx hx'
  rw [hx]
  simp_rw [hx']
  rw [Finset.prod_mul_distrib]
  unfold U monoTerm
  ring

private lemma zero_form (hn : 0 < n) {F : Space n → ℂ} (h : ∀ᶠ x in 𝓝 0, F x = 0) :
    SeparableForm F := by
  have hj : jac (id : Space n → Space n) = fun _ => 1 := by
    ext x
    rw [jac, (hasFDerivAt_id x).fderiv]
    exact LinearMap.det_id
  have hc : Chart (id : Space n → Space n) :=
    ⟨rfl, contDiffAt_id, by rw [hj]; exact one_ne_zero, by rw [hj]; exact contDiffAt_const⟩
  refine ⟨id, hc, fun _ _ => 0, fun _ => analyticAt_const, ?_⟩
  filter_upwards [h] with x hx
  rw [hx, Finset.prod_eq_zero (Finset.mem_univ (⟨0,hn⟩ : Fin n)) rfl, mul_zero]

end
end RadialChart

open RadialChart

theorem OMA.solution : type_of% @OMA.S_mo_37779.main := by
  intro n hn
  refine ⟨chart_inverse, radial hn, ?_⟩
  intro F
  refine ⟨⟨necessary, ?_⟩, monomial hn⟩
  rintro (hz|hf)
  · exact zero_form hn hz
  · obtain ⟨g,m,hg,he⟩ := monomial hn hf
    exact ⟨g,hg,fun i z => z^m i,fun i => analyticAt_id.pow _,he⟩
