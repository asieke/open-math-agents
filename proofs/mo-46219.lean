import OMAStatements.S_mo_46219

/-!
# A continuous wavelet spike interpolation bound

Source: https://mathoverflow.net/questions/46219
Credit: @asieke. See the statement for conventions and background.
The two oscillatory integrals control the off-diagonal influence
of each spike. We solve the interpolation system on a fine band by
finite-dimensional injectivity. The output estimate separates the
interpolation, coefficient-edit and truncation errors.
-/

open MeasureTheory Filter Topology
open scoped Real ENNReal ComplexConjugate
open OMA.S_mo_46219
noncomputable section
namespace ShannonFit

variable {n : ℕ} {z : Fin n → ℝ} {a c y : Fin n → ℂ}
  {F P G : ℝ → ℂ} {D : ℝ → ℝ → ℂ} {H B ρ E η δ κ r x ξ : ℝ}

lemma phase_cont : Continuous (fun q : ℝ × ℝ => phase q.1 q.2) := by
  unfold phase
  fun_prop

lemma phase_norm (x ξ : ℝ) : ‖phase x ξ‖ = 1 := by
  simp [phase, Complex.norm_exp]

lemma phase_pair (x y ξ : ℝ) : phase x ξ * phase (-y) ξ = phase (x-y) ξ := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma band_compact (H : ℝ) : IsCompact (band H) :=
  isCompact_Icc.union isCompact_Icc

lemma band_meas (H : ℝ) : MeasurableSet (band H) := (band_compact H).measurableSet

lemma apart (hH : 0 < H) :
    Disjoint (Set.Icc H (2*H)) (Set.Icc (-(2*H)) (-H)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  linarith [hx.1, hy.2]

lemma phase_interval {s t : ℝ} (hst : s ≤ t) (hx : x ≠ 0) :
    ‖∫ ξ in Set.Icc s t, phase x ξ‖ ≤ 1/(π*|x|) := by
  let c : ℂ := 2 * π * Complex.I * x
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hx)
  have hn : ‖c‖ = 2 * π * |x| := by
    simp [c, Real.pi_pos.le]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst]
  change ‖∫ ξ in s..t, Complex.exp (c * ξ)‖ ≤ _
  rw [integral_exp_mul_complex hc, norm_div, hn]
  have hu : ‖Complex.exp (c * t) - Complex.exp (c * s)‖ ≤ 2 := by
    apply (norm_sub_le (phase x t) (phase x s)).trans
    rw [phase_norm, phase_norm]
    norm_num
  apply (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ 2 * π * |x|)).trans
  exact le_of_eq (by ring)

lemma sidelobe (hH : 0 < H) (hx : x ≠ 0) :
    ‖wave H (fun _ => 1) x‖ ≤ 2/(π*|x|) := by
  have h : Continuous (phase x) := by unfold phase; fun_prop
  simp only [wave, mul_one, band]
  rw [setIntegral_union (apart hH) measurableSet_Icc h.integrableOn_Icc h.integrableOn_Icc]
  apply (norm_add_le _ _).trans
  apply (add_le_add (phase_interval (show H ≤ 2*H by linarith) hx)
    (phase_interval (show -(2*H) ≤ -H by linarith) hx)).trans
  exact le_of_eq (by ring)

lemma band_size (hH : 0 < H) : volume.real (band H) = 2*H := by
  rw [Measure.real_def, band, measure_union (apart hH) measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

lemma wave_center (hH : 0 < H) :
    wave H (fun _ => 1) 0 = (↑(2*H) : ℂ) := by
  simp [wave, phase, band_size hH]

lemma train_cont (z : Fin n → ℝ) (a : Fin n → ℂ) : Continuous (train z a) := by
  unfold train phase
  fun_prop

lemma mod_integrable {μ : Measure ℝ} (h : Integrable F μ) (x : ℝ) :
    Integrable (fun ξ => phase x ξ * F ξ) μ := by
  have hc : Continuous (phase x) := by unfold phase; fun_prop
  apply h.norm.mono' (hc.aestronglyMeasurable.mul h.aestronglyMeasurable)
  exact Eventually.of_forall fun ξ => by simp [phase_norm]

lemma local_l1 (hf : MemLp F 2 volume) (H : ℝ) : IntegrableOn F (band H) := by
  have : IsFiniteMeasure (volume.restrict (band H)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (band_compact H).measure_lt_top⟩
  exact (hf.restrict _).integrable (by norm_num)

lemma wave_add (hf : MemLp F 2 volume) (z : Fin n → ℝ) (a : Fin n → ℂ) (H x : ℝ) :
    wave H (observed F z a) x = wave H F x + wave H (train z a) x := by
  simp only [wave, observed, mul_add]
  exact integral_add (mod_integrable (local_l1 hf H) x)
    (mod_integrable ((train_cont z a).continuousOn.integrableOn_compact (band_compact H)) x)

def design (z : Fin n → ℝ) (H : ℝ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun a j := ∑ i, a i * wave H (fun _ => 1) (z j - z i)
  map_add' a b := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by ext j; simp [mul_assoc, Finset.mul_sum]

lemma wave_train (z : Fin n → ℝ) (a : Fin n → ℂ) (H : ℝ) (j : Fin n) :
    wave H (train z a) (z j) = design z H a j := by
  have he (ξ : ℝ) : phase (z j) ξ * train z a ξ =
      ∑ i, a i * phase (z j - z i) ξ := by
    simp only [train, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, phase_pair]
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun ξ => a i * phase (z j - z i) ξ) (band H) := by
    apply ContinuousOn.integrableOn_compact (band_compact H)
    unfold phase
    fun_prop
  simp only [wave, he, design, LinearMap.coe_mk, AddHom.coe_mk, mul_one]
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul]

lemma cauchy {α : Type} [MeasurableSpace α] {μ : Measure α} {p q : α → ℝ}
    (hp : MemLp p 2 μ) (hq : MemLp q 2 μ) :
    (∫ x, p x * q x ∂μ)^2 ≤ (∫ x, p x^2 ∂μ) * (∫ x, q x^2 ∂μ) := by
  have ha : MemLp (fun x => |p x|) (ENNReal.ofReal 2) μ := by simpa using! hp.abs
  have hb : MemLp (fun x => |q x|) (ENNReal.ofReal 2) μ := by simpa using! hq.abs
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg (Real.HolderConjugate.two_two)
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => abs_nonneg _)
    ha hb
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at he
  have hi : |∫ x, p x * q x ∂μ| ≤ ∫ x, |p x| * |q x| ∂μ := by
    simpa only [Real.norm_eq_abs, abs_mul] using
      norm_integral_le_integral_norm (μ := μ) (fun x => p x * q x)
  have h := pow_le_pow_left₀ (abs_nonneg _) (hi.trans he) 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h

lemma sensor (hH : 0 < H) (hf : MemLp F 2 volume) (hE : 0 ≤ E)
    (he : energy F ≤ E^2) (x : ℝ) :
    ‖wave H F x‖ ≤ Real.sqrt (2*H) * E := by
  have : IsFiniteMeasure (volume.restrict (band H)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (band_compact H).measure_lt_top⟩
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul, phase_norm, one_mul]
  have h₁ : MemLp (fun _ : ℝ => (1:ℝ)) 2 (volume.restrict (band H)) := memLp_const 1
  have hc := cauchy h₁ (hf.restrict (band H)).norm
  simp only [one_mul, one_pow, setIntegral_const, band_size hH, smul_eq_mul, mul_one] at hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hc.trans (mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
      (Eventually.of_forall fun _ => sq_nonneg _)).trans he) (by positivity))

lemma off_diagonal (hρ : 0 < ρ) (hH : 0 < H)
    (hz : ∀ i j, i ≠ j → ρ ≤ |z i - z j|)
    (j : Fin n) (hj : ∀ i, ‖a i‖ ≤ ‖a j‖) :
    ‖design z H a j - a j * (↑(2*H) : ℂ)‖ ≤ n * (2/(π*ρ)) * ‖a j‖ := by
  let v := fun i => a i * wave H (fun _ => 1) (z j - z i)
  have he : design z H a j = (∑ i ∈ Finset.univ.erase j, v i) + v j :=
    (Finset.sum_erase_add _ v (Finset.mem_univ j)).symm
  have hd : v j = a j * (↑(2*H) : ℂ) := by simp [v, wave_center hH]
  rw [he, hd, add_sub_cancel_right]
  let C := (2/(π*ρ)) * ‖a j‖
  have hc : 0 ≤ C := by unfold C; positivity
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.univ.erase j, C := by
      apply Finset.sum_le_sum
      intro i hi
      have hs := hz j i (Finset.mem_erase.mp hi).1.symm
      have hn := hρ.trans_le hs
      change ‖a i * wave H (fun _ => 1) (z j - z i)‖ ≤ _
      rw [norm_mul, mul_comm]
      exact mul_le_mul ((sidelobe hH (abs_pos.mp hn)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hs Real.pi_pos.le))) (hj i) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show (Finset.univ.erase j).card ≤ n by simp)) hc

lemma inverse_bound (hρ : 0 < ρ) (hH : 0 < H)
    (hz : ∀ i j, i ≠ j → ρ ≤ |z i - z j|) (hd : 0 < 2*H - n*(2/(π*ρ)))
    (hy : ∀ j, ‖design z H a j‖ ≤ E) (i : Fin n) :
    ‖a i‖ ≤ E / (2*H - n*(2/(π*ρ))) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖a i‖)
    ⟨i, Finset.mem_univ i⟩
  apply (hj i (Finset.mem_univ _)).trans
  apply (le_div_iff₀ hd).mpr
  have h₀ := off_diagonal hρ hH hz j (fun k => hj k (Finset.mem_univ _))
  have h₁ := norm_sub_le (design z H a j) (design z H a j - a j * (↑(2*H) : ℂ))
  rw [sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2*H)] at h₁
  linarith [hy j]

lemma unique_fit (hρ : 0 < ρ) (hH : 0 < H)
    (hz : ∀ i j, i ≠ j → ρ ≤ |z i - z j|) (hd : 0 < 2*H - n*(2/(π*ρ)))
    (y : Fin n → ℂ) : ∃! a : Fin n → ℂ, ∀ j, wave H (train z a) (z j) = y j := by
  have hi : Function.Injective (design z H) := by
    intro a c h
    have he : ∀ j, ‖design z H (a-c) j‖ ≤ 0 := by simp [map_sub, h]
    apply sub_eq_zero.mp
    funext j
    exact norm_le_zero_iff.mp (by simpa using inverse_bound hρ hH hz hd he j)
  obtain ⟨a, ha⟩ := LinearMap.surjective_of_injective hi y
  simp_rw [wave_train]
  exact ⟨a, fun j => congrFun ha j, fun b hb => hi ((funext hb).trans ha.symm)⟩

lemma fit_error (hρ : 0 < ρ) (hH : 0 < H)
    (hz : ∀ i j, i ≠ j → ρ ≤ |z i - z j|) (hd : 0 < 2*H - n*(2/(π*ρ)))
    (hf : MemLp F 2 volume) (hE : 0 ≤ E) (he : energy F ≤ E^2)
    (hy : ∀ j, ‖y j - wave H (observed F z c) (z j)‖ ≤ η)
    (ha : ∀ j, wave H (train z a) (z j) = y j) (j : Fin n) :
    ‖a j - c j‖ ≤ (Real.sqrt (2*H)*E + η) / (2*H - n*(2/(π*ρ))) := by
  apply inverse_bound (a := a-c) hρ hH hz hd _ j
  intro i
  rw [map_sub, Pi.sub_apply, ← wave_train, ← wave_train, ha]
  specialize hy i
  rw [wave_add hf] at hy
  have hid : y i - wave H (train z c) (z i) = wave H F (z i) +
      (y i - (wave H F (z i) + wave H (train z c) (z i))) := by abel
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add (sensor hH hf hE he _) hy)

lemma spectral_error (z : Fin n → ℝ) (ha : ∀ i, ‖a i - c i‖ ≤ κ) (ξ : ℝ) :
    ‖train z c ξ - train z a ξ‖ ≤ n * κ := by
  rw [train, train, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, κ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul, norm_mul, phase_norm, mul_one, norm_sub_rev]
      exact ha i
    _ = _ := by simp

def scaleAt (ξ u : ℝ) := |ξ| / 2^u

lemma scaleAt_cont : Continuous (fun q : ℝ × ℝ => scaleAt q.1 q.2) := by
  unfold scaleAt
  exact continuous_fst.abs.div
    (continuous_const.rpow continuous_snd (fun _ => Or.inl (by norm_num))) (fun _ => by positivity)

lemma scale_bounds (hξ : ξ ≠ 0) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    0 < scaleAt ξ u ∧ scaleAt ξ u ≤ |ξ| ∧ |ξ| ≤ 2*scaleAt ξ u := by
  have h₁ := Real.one_le_rpow (show (1:ℝ) ≤ 2 by norm_num) hu.1
  have h₂ : (2:ℝ)^u ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu.2
  unfold scaleAt
  refine ⟨by positivity, div_le_self (abs_nonneg _) h₁, ?_⟩
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm 2]
  exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)

def sliceError (D : ℝ → ℝ → ℂ) (r ξ : ℝ) := ∫ x, phase (-ξ) x * D r x

lemma slice_le (D : ℝ → ℝ → ℂ) (hD : (∫ x, ‖D r x‖) ≤ δ) (ξ : ℝ) :
    ‖sliceError D r ξ‖ ≤ δ := by
  apply (norm_integral_le_integral_norm _).trans
  simpa only [norm_mul, phase_norm, one_mul] using hD

lemma slice_meas (hD : Measurable (Function.uncurry D)) :
    Measurable (fun q : ℝ × ℝ => sliceError D q.1 q.2) := by
  have h : Measurable (fun q : (ℝ × ℝ) × ℝ => phase (-q.1.2) q.2 * D q.1.1 q.2) :=
    (phase_cont.measurable.comp (measurable_fst.snd.neg.prodMk measurable_snd)).mul
      (hD.comp (measurable_fst.fst.prodMk measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma win_meas (hf : Measurable F) :
    Measurable (fun q : ℝ × ℝ => window q.1 F q.2) := by
  apply Measurable.ite _ (hf.comp measurable_snd) measurable_const
  exact (measurableSet_le measurable_fst measurable_snd.abs).inter
    (measurableSet_le measurable_snd.abs (measurable_const.mul measurable_fst))

lemma edited_meas (hf : Measurable F) (z : Fin n → ℝ) (c a : Fin n → ℂ)
    (hD : Measurable (Function.uncurry D)) :
    Measurable (fun q : ℝ × ℝ => edited (observed F z c) z a D q.1 q.2) :=
  ((win_meas (hf.add (train_cont z c).measurable)).sub
    (win_meas (train_cont z a).measurable)).add (slice_meas hD)

lemma synth_meas {Y : ℝ → ℝ → ℂ} (hy : Measurable (Function.uncurry Y)) (B : ℝ) :
    Measurable (synth B Y) := by
  have h : Measurable (fun q : ℝ × ℝ => Y (scaleAt q.1 q.2) q.1) :=
    hy.comp (scaleAt_cont.measurable.prodMk measurable_fst)
  unfold synth
  apply Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
  · exact h.stronglyMeasurable.integral_prod_right'.measurable
  exact measurable_const

lemma synthesis_formula (hD : Measurable (Function.uncurry D))
    (hedit : ∀ r, 0 < r → Integrable (D r) ∧ (∫ x, ‖D r x‖) ≤ δ)
    (U : ℝ → ℂ) (z : Fin n → ℝ) (a : Fin n → ℂ) (hξ : ξ ≠ 0) (hb : |ξ| ≤ B) :
    synth B (edited U z a D) ξ = U ξ - train z a ξ +
      ∫ u in Set.Icc (0:ℝ) 1, sliceError D (scaleAt ξ u) ξ := by
  let S := Set.Icc (0:ℝ) 1
  have hm : Measurable (fun u => sliceError D (scaleAt ξ u) ξ) :=
    by
      have hs : Measurable (fun u : ℝ => scaleAt ξ u) :=
        scaleAt_cont.measurable.comp (measurable_prodMk_left (β := ℝ) (x := ξ))
      have hq : Measurable (fun u : ℝ => (scaleAt ξ u, ξ)) := hs.prodMk measurable_const
      simpa only [Function.comp_def] using (slice_meas hD).comp hq
  have hi : IntegrableOn (fun u => sliceError D (scaleAt ξ u) ξ) S := by
    have hc : IntegrableOn (fun _ : ℝ => δ) S := integrableOn_const (isCompact_Icc.measure_lt_top.ne)
    apply hc.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (s := S) measurableSet_Icc] with u hu
    exact slice_le D (hedit _ (scale_bounds hξ hu).1).2 ξ
  rw [synth, if_pos hb]
  have hc : IntegrableOn (fun _ : ℝ => U ξ - train z a ξ) S :=
    integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  have he : (∫ u in S, edited U z a D (scaleAt ξ u) ξ) =
      ∫ u in S, U ξ - train z a ξ + sliceError D (scaleAt ξ u) ξ := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    change edited U z a D (scaleAt ξ u) ξ = U ξ - train z a ξ + sliceError D (scaleAt ξ u) ξ
    rw [edited, window, window, if_pos (scale_bounds hξ hu).2, if_pos (scale_bounds hξ hu).2]
    rfl
  change (∫ u in S, edited U z a D (scaleAt ξ u) ξ) = _
  rw [he, integral_add hc hi, setIntegral_const]
  simp [S, Measure.real_def, Real.volume_Icc]

lemma retained (hD : Measurable (Function.uncurry D))
    (hedit : ∀ r, 0 < r → Integrable (D r) ∧ (∫ x, ‖D r x‖) ≤ δ)
    (F : ℝ → ℂ) (z : Fin n → ℝ) (ha : ∀ j, ‖a j - c j‖ ≤ κ)
    (hξ : ξ ≠ 0) (hb : |ξ| ≤ B) :
    ‖synth B (edited (observed F z c) z a D) ξ - F ξ‖ ≤ n*κ + δ := by
  have hu : ‖∫ u in Set.Icc (0:ℝ) 1, sliceError D (scaleAt ξ u) ξ‖ ≤ δ := by
    have hi := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun u => sliceError D (scaleAt ξ u) ξ) (C := δ)
      (s := Set.Icc (0:ℝ) 1) isCompact_Icc.measure_lt_top
      (fun u h => slice_le D (hedit _ (scale_bounds hξ h).1).2 ξ)
    simpa [Measure.real_def, Real.volume_Icc] using hi
  rw [synthesis_formula hD hedit _ _ _ hξ hb, observed, add_sub_assoc (F ξ),
    add_assoc, add_sub_cancel_left]
  exact (norm_add_le _ _).trans (add_le_add (spectral_error z ha ξ) hu)

lemma cutoff_energy {R : ℝ → ℂ} {K : ℝ} (hB : 0 < B)
    (hm : Measurable F) (hf : MemLp F 2 volume) (hr : Measurable R)
    (hin : ∀ ξ : ℝ, ξ ≠ 0 → |ξ| ≤ B → ‖R ξ - F ξ‖ ≤ K)
    (hout : ∀ ξ : ℝ, B < |ξ| → R ξ = 0) :
    MemLp (fun ξ => R ξ - F ξ) 2 volume ∧
    energy (fun ξ => R ξ - F ξ) ≤ 2*B*K^2 + ∫ ξ in {ξ | B < |ξ|}, ‖F ξ‖^2 := by
  let S := Set.Icc (-B) B
  let T := {ξ : ℝ | B < |ξ|}
  have hS : MeasurableSet S := measurableSet_Icc
  have hT : MeasurableSet T := measurableSet_lt measurable_const measurable_id.abs
  have h₁ : Integrable (S.indicator (fun _ : ℝ => K^2)) :=
    (integrable_indicator_iff hS).mpr (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
  have h₂ := ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).indicator hT
  have h₃ : (fun ξ => ‖R ξ - F ξ‖^2) ≤ᵐ[volume]
      (S.indicator (fun _ => K^2) + T.indicator (fun ξ => ‖F ξ‖^2)) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with ξ hξ
    simp only [Pi.add_apply]
    rcases le_or_gt |ξ| B with hb | hb
    · rw [Set.indicator_of_mem (show ξ ∈ S from abs_le.mp hb),
        Set.indicator_of_notMem (show ξ ∉ T from not_lt.mpr hb), add_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) (hin ξ hξ hb) 2
    rw [Set.indicator_of_notMem (show ξ ∉ S from fun h => hb.not_ge (abs_le.mpr h)),
      Set.indicator_of_mem (show ξ ∈ T from hb), hout ξ hb, zero_sub, norm_neg, zero_add]
  have hg : Integrable (fun ξ => ‖R ξ - F ξ‖^2) := by
    apply (h₁.add h₂).mono' (((hr.sub hm).norm.pow_const 2).aestronglyMeasurable)
    filter_upwards [h₃] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hξ
  refine ⟨(memLp_two_iff_integrable_sq_norm (hr.sub hm).aestronglyMeasurable).mpr hg, ?_⟩
  apply (integral_mono_ae hg (h₁.add h₂) h₃).trans
  rw [integral_add' h₁ h₂, integral_indicator hS, integral_indicator hT, setIntegral_const,
    smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  rw [show B - -B = 2*B by ring]

lemma pair_energy (P : ℝ → ℂ) : (∫ t, conj (P t) * P t) = (energy P : ℂ) := by
  simp_rw [mul_comm (conj _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact integral_complex_ofReal

lemma complex_stability (hp : MemLp P 2 volume) (he : 0 < energy P)
    (hg : MemLp G 2 volume) (v : ℂ) :
    ‖inverseRay P (fun t => P t * v + G t) - v‖^2 * energy P ≤ energy G := by
  have hs : MemLp (fun t => conj (P t)) 2 volume := hp.star
  have hi : Integrable (fun t => conj (P t) * P t) := hs.integrable_mul hp
  have hj : Integrable (fun t => conj (P t) * G t) := hs.integrable_mul hg
  have hid : inverseRay P (fun t => P t * v + G t) - v =
      (∫ t, conj (P t) * G t) / (energy P : ℂ) := by
    simp only [inverseRay, mul_add, ← mul_assoc]
    rw [integral_add (hi.mul_const v) hj, integral_mul_const, pair_energy]
    have hn : (energy P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
    field_simp
    ring
  have hq : ‖∫ t, conj (P t) * G t‖ ^ 2 ≤ energy P * energy G := by
    have hl := norm_integral_le_integral_norm (μ := volume) (fun t => conj (P t) * G t)
    simp only [norm_mul, RCLike.norm_conj] at hl
    exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans (cauchy hp.norm hg.norm)
  rw [hid, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he, div_pow]
  field_simp
  nlinarith

lemma nonzero_dc (hg : ContinuousAt G 0) (hne : G 0 ≠ 0) :
    ¬MemLp (fun t : ℝ => G (2^t)) 2 volume := by
  intro hf
  let q := ‖G 0‖/2
  have hq : 0 < q := half_pos (norm_pos_iff.mpr hne)
  have ht : Tendsto (fun t : ℝ => ‖G (2^t)‖) atBot (𝓝 ‖G 0‖) :=
    hg.norm.tendsto.comp (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num))
  obtain ⟨T, hT⟩ := eventually_atBot.mp
    (ht.eventually (lt_mem_nhds (show q < ‖G 0‖ from half_lt_self (norm_pos_iff.mpr hne))))
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hc : IntegrableOn (fun _ : ℝ => q^2) (Set.Iic T) := by
    apply (hi.integrableOn (s := Set.Iic T)).mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hq.le (hT t ht).le 2
  simp [integrableOn_const_iff, Real.volume_Iic, hq.ne'] at hc


end ShannonFit
end

open ShannonFit OMA.S_mo_46219

theorem OMA.solution : type_of% @OMA.S_mo_46219.main := by
  refine ⟨fun _ _ hH hx => sidelobe hH hx, ?_, fun _ _ hp he hg =>
    complex_stability hp he hg, fun _ hg hn => nonzero_dc hg hn⟩
  intro n z ρ H hρ hH hz hd F hm hf E η hE _ he c y hy
  refine ⟨unique_fit hρ hH hz hd y, ?_⟩
  intro a ha κ
  have fit : ∀ j, ‖a j - c j‖ ≤ κ := fit_error hρ hH hz hd hf hE he hy ha
  refine ⟨fit, ?_⟩
  intro B δ hB _ D hD hedit R
  have hr : Measurable R := synth_meas (Y := edited (observed F z c) z a D)
    (edited_meas hm z c a hD) B
  refine cutoff_energy hB hm hf hr (fun ξ hn hb => retained hD hedit F z fit hn hb) ?_
  intro ξ hξ
  exact if_neg (not_le.mpr hξ)
