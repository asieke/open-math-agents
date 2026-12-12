import OMAStatements.S_mo_353374

/-!
Each numerical sum integrates a telescoping series. The partial indicator
sums are the truncations of the count of memberships. Order continuity
handles passage to the full count in the function lattice. Finally every
absolute value differs from its integer part by at most the unit.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace OMA.S_mo_353374

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {J : X →L[ℝ] Lp ℝ 1 μ} {p : ℝ} {k : Ω → ℕ}

theorem weight_sum (hp : 0 < p) (m : ℕ) :
    ∑ n ∈ Finset.range m, ENNReal.ofReal (((n : ℝ) + 1) ^ p - (n : ℝ) ^ p) =
      ‖(m : ℝ)‖ₑ ^ p := by
  have h (n : ℕ) : 0 ≤ ((n : ℝ) + 1) ^ p - (n : ℝ) ^ p :=
    sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) (by linarith) hp.le)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => h n),
    Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
  congr 1
  simpa only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, Real.zero_rpow hp.ne', sub_zero] using
    Finset.sum_range_sub (fun n => (n : ℝ) ^ p) m

theorem weighted_iff (μ : Measure Ω) (hp : 0 < p) (hk : Measurable k) :
    Weighted μ p k ↔ MemLp (fun ω => (k ω : ℝ)) (ENNReal.ofReal p) μ := by
  let w := fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1) ^ p - (n : ℝ) ^ p)
  let s := fun n : ℕ => {ω | n < k ω}
  let f := fun n : ℕ => (s n).indicator (fun _ => w n)
  have hs (n) : MeasurableSet (s n) := measurableSet_lt measurable_const hk
  have hf (n) : Measurable (f n) := measurable_const.indicator (hs n)
  have he (ω) : ‖(k ω : ℝ)‖ₑ ^ p = ∑' n, f n ω := by
    rw [tsum_eq_sum (s := Finset.range (k ω)), ← weight_sum hp]
    · exact Finset.sum_congr rfl fun n hn =>
        (Set.indicator_of_mem (show ω ∈ s n from Finset.mem_range.mp hn) (fun _ => w n)).symm
    · intro n hn
      exact Set.indicator_of_notMem (show ω ∉ s n from fun h => hn (Finset.mem_range.mpr h)) _
  have hi (n) : ∫⁻ ω, f n ω ∂μ = w n * μ (s n) := by
    rw [show f n = (s n).indicator (fun _ => w n) from rfl,
      lintegral_indicator (hs n), setLIntegral_const]
  have hm : AEStronglyMeasurable (fun ω => (k ω : ℝ)) μ := ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hk).aestronglyMeasurable
  rw [MemLp, and_iff_right hm, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  simp_rw [he]
  rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
  simp only [hi]
  rfl

theorem partial_counts {u : ℕ → X}
    (hu : ∀ n, ∀ᵐ ω ∂μ, J (u n) ω = if n < k ω then 1 else 0) (N : ℕ) :
    ∀ᵐ ω ∂μ, J (∑ n ∈ Finset.range N, u n) ω = (↑(min N (k ω)) : ℝ) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 1 μ] with ω h
    simpa using h
  | succ N ih =>
    rw [Finset.sum_range_succ, map_add]
    filter_upwards [ih, hu N, Lp.coeFn_add (J (∑ n ∈ Finset.range N, u n)) (J (u N))]
      with ω h h' h''
    rw [h'', Pi.add_apply, h, h']
    split_ifs with e
    · rw [min_eq_left e.le, min_eq_left e, Nat.cast_succ]
    · rw [min_eq_right (le_of_not_gt e), min_eq_right (by omega), add_zero]

theorem indicators_to_count (h : IndicatorSeries J k) :
    ∃ x, ∀ᵐ ω ∂μ, J x ω = (k ω : ℝ) := by
  obtain ⟨u, x, hu, hx⟩ := h
  have ht : Tendsto (fun N => J (∑ n ∈ Finset.range N, u n)) atTop (𝓝 (J x)) :=
    (J.continuous.tendsto x).comp hx
  obtain ⟨s, hs, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨x, ?_⟩
  filter_upwards [hlim, ae_all_iff.mpr (partial_counts hu)] with ω hω he
  apply tendsto_nhds_unique hω
  apply tendsto_const_nhds.congr'
  filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop (k ω))] with i hi
  exact ((he (s i)).trans (by rw [min_eq_right hi])).symm

theorem count_to_indicators (hJ : Representation J) (hk : Measurable k)
    (h : ∃ x, ∀ᵐ ω ∂μ, J x ω = (k ω : ℝ)) : IndicatorSeries J k := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨e, he⟩ := hJ.unit
  have haux (n : ℕ) : ∃ y : X, ∀ᵐ ω ∂μ, J y ω = if n < k ω then 1 else 0 := by
    let f := fun ω => if n < k ω then (1 : ℝ) else 0
    have hm : Measurable f := Measurable.ite (measurableSet_lt measurable_const hk)
      measurable_const measurable_const
    have hd : ∀ᵐ ω ∂μ, |f ω| ≤ |J e ω| := by
      filter_upwards [he] with ω hω
      rw [hω]
      unfold f
      split_ifs <;> simp
    obtain ⟨y, hy, _⟩ := hJ.solid e f hm.aestronglyMeasurable hd
    exact ⟨y, hy⟩
  choose u hu using haux
  let s := fun N => ∑ n ∈ Finset.range N, u n
  have hsub (N) : ∀ᵐ ω ∂μ, J (x - s N) ω = (k ω : ℝ) - (min N (k ω) : ℕ) := by
    rw [map_sub]
    filter_upwards [hx, partial_counts hu N, Lp.coeFn_sub (J x) (J (s N))] with ω ha hb hc
    rw [hc, Pi.sub_apply, ha]
    exact congrArg ((k ω : ℝ) - ·) hb
  have ht : Tendsto (fun N => x - s N) atTop (𝓝 0) := by
    apply hJ.orderContinuous
    filter_upwards [ae_all_iff.mpr hsub] with ω hω
    constructor
    · intro i j hij
      simp only [hω]
      exact sub_le_sub_left (Nat.cast_le.mpr (min_le_min_right (k ω) hij)) _
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (k ω)] with n hn
      rw [hω, min_eq_right hn, sub_self]
  refine ⟨u, x, hu, ?_⟩
  have hv := (tendsto_const_nhds (x := x)).sub ht
  simpa only [sub_zero, sub_sub_cancel, s] using hv

theorem exists_count {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∃ k : Ω → ℕ, Measurable k ∧
      ∀ᵐ ω ∂μ, (k ω : ℝ) ≤ |f ω| ∧ |f ω| ≤ (k ω : ℝ) + 1 := by
  refine ⟨fun ω => ⌊|hf.mk f ω|⌋₊, hf.measurable_mk.abs.nat_floor, ?_⟩
  filter_upwards [hf.ae_eq_mk] with ω hω
  rw [hω]
  exact ⟨Nat.floor_le (abs_nonneg _), (Nat.lt_floor_add_one _).le⟩

theorem count_measurable (μ : Measure Ω) (hk : Measurable k) :
    AEStronglyMeasurable (fun ω => (k ω : ℝ)) μ :=
  ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hk).aestronglyMeasurable

theorem to_lattice (hJ : Representation J) (hp : 0 < p) :
    (∀ f : Ω → ℝ, MemLp f (ENNReal.ofReal p) μ → ∃ x, ∀ᵐ ω ∂μ, J x ω = f ω) ↔
      (∀ k : Ω → ℕ, Measurable k → Weighted μ p k → IndicatorSeries J k) := by
  constructor
  · intro h k hk hw
    exact count_to_indicators hJ hk (h _ ((weighted_iff μ hp hk).mp hw))
  · intro h f hf
    obtain ⟨k, hk, hd⟩ := exists_count hf.1
    have hw : Weighted μ p k := by
      apply (weighted_iff μ hp hk).mpr
      refine hf.mono (count_measurable μ hk) ?_
      filter_upwards [hd] with ω hω
      simpa only [Real.norm_eq_abs, Nat.abs_cast] using hω.1
    obtain ⟨x, hx⟩ := indicators_to_count (h k hk hw)
    obtain ⟨e, he⟩ := hJ.unit
    have ha : ∀ᵐ ω ∂μ, |f ω| ≤ |J (x + e) ω| := by
      rw [map_add]
      filter_upwards [hd, hx, he, Lp.coeFn_add (J x) (J e)] with ω hω h1 h2 h3
      rw [h3, Pi.add_apply, h1, h2]
      exact hω.2.trans (le_abs_self _)
    obtain ⟨y, hy, _⟩ := hJ.solid (x + e) f hf.1 ha
    exact ⟨y, hy⟩

theorem from_lattice [IsProbabilityMeasure μ] (hJ : Representation J) (hp : 0 < p) :
    (∀ x, MemLp (fun ω => J x ω) (ENNReal.ofReal p) μ) ↔
      (∀ k : Ω → ℕ, Measurable k → IndicatorSeries J k → Weighted μ p k) := by
  constructor
  · intro h k hk he
    obtain ⟨x, hx⟩ := indicators_to_count he
    refine (weighted_iff μ hp hk).mpr ((h x).mono (count_measurable μ hk) ?_)
    filter_upwards [hx] with ω hω
    rw [hω]
  · intro h x
    have hx := Lp.aestronglyMeasurable (J x)
    obtain ⟨k, hk, hd⟩ := exists_count hx
    have hs : IndicatorSeries J k := by
      apply count_to_indicators hJ hk
      obtain ⟨y, hy, _⟩ := hJ.solid x _ (count_measurable μ hk) (by
        filter_upwards [hd] with ω hω
        simpa only [Nat.abs_cast] using hω.1)
      exact ⟨y, hy⟩
    have hw := (weighted_iff μ hp hk).mp (h k hk hs)
    refine (hw.add (memLp_const (1 : ℝ))).mono hx ?_
    filter_upwards [hd] with ω hω
    rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hω.2.trans (le_abs_self _)

end OMA.S_mo_353374

open OMA.S_mo_353374

theorem OMA.solution : type_of% @OMA.S_mo_353374.main := by
  intro Ω X _ μ _ _ _ _ J hJ p hp
  exact ⟨to_lattice hJ (by linarith), from_lattice hJ (by linarith)⟩
