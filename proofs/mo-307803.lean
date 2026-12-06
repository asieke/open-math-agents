import OMAStatements.S_mo_307803

open MeasureTheory Filter Topology Set

noncomputable section

namespace OMAP307803

def clampF (x : ℝ) : ℝ := max 0 (min x 1)

lemma clampF_cont : Continuous clampF := by unfold clampF; fun_prop
lemma clampF_mono : Monotone clampF := fun _ _ h => max_le_max le_rfl (min_le_min_right _ h)
lemma clampF_nonneg (x : ℝ) : 0 ≤ clampF x := le_max_left _ _
lemma clampF_le_one (x : ℝ) : clampF x ≤ 1 := max_le zero_le_one (min_le_right _ _)
lemma clampF_of_nonpos {x : ℝ} (h : x ≤ 0) : clampF x = 0 := by
  unfold clampF; rw [min_eq_left (h.trans zero_le_one)]; exact max_eq_left h
lemma clampF_of_one_le {x : ℝ} (h : 1 ≤ x) : clampF x = 1 := by
  unfold clampF; rw [min_eq_right h]; exact max_eq_right zero_le_one

def rho (u : ℝ) : ℝ := ∫ x in (0:ℝ)..u, clampF x

lemma rho_hasDerivAt (u : ℝ) : HasDerivAt rho (clampF u) u :=
  (clampF_cont.integral_hasStrictDerivAt 0 u).hasDerivAt

lemma rho_of_nonpos {u : ℝ} (h : u ≤ 0) : rho u = 0 := by
  unfold rho
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun x hx => ?_)]
  · simp
  · rw [Set.uIcc_of_ge h] at hx; exact clampF_of_nonpos hx.2

lemma rho_nonneg (u : ℝ) : 0 ≤ rho u := by
  rcases le_total u 0 with h | h
  · rw [rho_of_nonpos h]
  · exact intervalIntegral.integral_nonneg h (fun x _ => clampF_nonneg x)

lemma rho_le (u : ℝ) : rho u ≤ max u 0 := by
  rcases le_total u 0 with h | h
  · rw [rho_of_nonpos h]; exact le_max_right _ _
  · calc rho u ≤ ∫ x in (0:ℝ)..u, (1:ℝ) :=
          intervalIntegral.integral_mono_on h (clampF_cont.intervalIntegrable _ _)
            intervalIntegrable_const (fun x _ => clampF_le_one x)
      _ = u := by simp
      _ ≤ max u 0 := le_max_left _ _

lemma rho_ge (u : ℝ) : u - 1 ≤ rho u := by
  rcases le_total u 1 with h | h
  · linarith [rho_nonneg u]
  · unfold rho
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
      (clampF_cont.intervalIntegrable _ _) (clampF_cont.intervalIntegrable _ _)]
    have h1 : 0 ≤ ∫ x in (0:ℝ)..1, clampF x :=
      intervalIntegral.integral_nonneg zero_le_one (fun x _ => clampF_nonneg x)
    have h2 : ∫ x in (1:ℝ)..u, clampF x = ∫ x in (1:ℝ)..u, (1:ℝ) :=
      intervalIntegral.integral_congr (fun x hx => by
        rw [Set.uIcc_of_le h] at hx; exact clampF_of_one_le hx.1)
    rw [h2]; simp; linarith

def S (M : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ := t + ∑ k ∈ Finset.range N, rho (t - M k)
def Phi (M : ℕ → ℝ) (t : ℝ) : ℝ := t + ∑' k, rho (t - M k)

lemma Phi_eq (M : ℕ → ℝ) (hM : ∀ k : ℕ, (k:ℝ) ≤ M k) (N : ℕ) (t : ℝ) (ht : t ≤ N) :
    Phi M t = S M N t := by
  unfold Phi S; congr 1
  apply tsum_eq_sum
  intro k hk
  simp at hk
  apply rho_of_nonpos
  have : (N:ℝ) ≤ k := by exact_mod_cast hk
  linarith [hM k]

lemma S_hasDerivAt (M : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (S M N) (1 + ∑ k ∈ Finset.range N, clampF (t - M k)) t := by
  unfold S
  apply (hasDerivAt_id' t).add
  apply HasDerivAt.fun_sum
  intro k _
  have := (rho_hasDerivAt (t - M k)).comp t ((hasDerivAt_id' t).sub_const (M k))
  rw [mul_one] at this; exact this

lemma S_deriv (M : ℕ → ℝ) (N : ℕ) :
    deriv (S M N) = fun t => 1 + ∑ k ∈ Finset.range N, clampF (t - M k) :=
  funext fun t => (S_hasDerivAt M N t).deriv

lemma S_diff (M : ℕ → ℝ) (N : ℕ) : Differentiable ℝ (S M N) :=
  fun t => (S_hasDerivAt M N t).differentiableAt

lemma S_contDiff (M : ℕ → ℝ) (N : ℕ) : ContDiff ℝ 1 (S M N) := by
  refine contDiff_one_iff_deriv.2 ⟨S_diff M N, ?_⟩
  rw [S_deriv]
  exact continuous_const.add (continuous_finsetSum _ fun k _ =>
    clampF_cont.comp (continuous_id.sub continuous_const))

lemma S_convex (M : ℕ → ℝ) (N : ℕ) : ConvexOn ℝ univ (S M N) := by
  refine Monotone.convexOn_univ_of_deriv (S_diff M N) ?_
  rw [S_deriv]
  intro a b h
  exact add_le_add le_rfl (Finset.sum_le_sum fun k _ => clampF_mono (sub_le_sub_right h _))

lemma S_strictMono (M : ℕ → ℝ) (N : ℕ) : StrictMono (S M N) := by
  refine strictMono_of_deriv_pos (fun x => ?_)
  rw [S_deriv]
  have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.range N) => clampF_nonneg (x - M k))
  linarith

lemma Phi_lower (M : ℕ → ℝ) (hM : ∀ k : ℕ, (k:ℝ) ≤ M k) (n : ℕ) (t : ℝ) :
    t + ∑ k ∈ Finset.range n, (t - M k - 1) ≤ Phi M t := by
  rw [Phi_eq M hM (max n ⌈t⌉₊) t
    (le_trans (Nat.le_ceil t) (by exact_mod_cast le_max_right _ _))]
  unfold S
  have h1 : ∑ k ∈ Finset.range n, (t - M k - 1) ≤ ∑ k ∈ Finset.range n, rho (t - M k) :=
    Finset.sum_le_sum fun k _ => rho_ge _
  have h2 : ∑ k ∈ Finset.range n, rho (t - M k) ≤
      ∑ k ∈ Finset.range (max n ⌈t⌉₊), rho (t - M k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
      (fun k _ _ => rho_nonneg _)
  linarith

lemma Phi_props (M : ℕ → ℝ) (hM : ∀ k : ℕ, (k:ℝ) ≤ M k) :
    (∀ t, 0 ≤ t → 0 ≤ Phi M t) ∧
    StrictMonoOn (Phi M) (Set.Ici 0) ∧
    ConvexOn ℝ (Set.Ici 0) (Phi M) ∧
    ContDiff ℝ 1 (Phi M) ∧
    Filter.Tendsto (fun t => Phi M t / t) Filter.atTop Filter.atTop := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    unfold Phi
    have : 0 ≤ ∑' k, rho (t - M k) := tsum_nonneg fun k => rho_nonneg (t - M k)
    linarith
  · intro x hx y hy hxy
    have hyN : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
    rw [Phi_eq M hM ⌈y⌉₊ x (by linarith), Phi_eq M hM ⌈y⌉₊ y hyN]
    exact S_strictMono M _ hxy
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hm : max x y ≤ (⌈max x y⌉₊ : ℝ) := Nat.le_ceil _
    have hx' : x ≤ max x y := le_max_left _ _
    have hy' : y ≤ max x y := le_max_right _ _
    have hxy : a • x + b • y ≤ max x y := by
      simp only [smul_eq_mul]
      nlinarith
    rw [Phi_eq M hM _ x (hx'.trans hm), Phi_eq M hM _ y (hy'.trans hm),
      Phi_eq M hM _ _ (hxy.trans hm)]
    exact (S_convex M _).2 (mem_univ _) (mem_univ _) ha hb hab
  · refine contDiff_iff_contDiffAt.2 fun t => ?_
    have ht : t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil t]
    refine (S_contDiff M (⌈t⌉₊ + 1)).contDiffAt.congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (Iio_mem_nhds ht) fun x hx => Phi_eq M hM _ x (le_of_lt hx)
  · rw [tendsto_atTop]
    intro b
    set n : ℕ := ⌈b⌉₊ + 1
    have hn : b + 1 ≤ (n : ℝ) := by simp only [n]; push_cast; linarith [Nat.le_ceil b]
    set K := ∑ k ∈ Finset.range n, (M k + 1)
    filter_upwards [eventually_ge_atTop (max 1 K)] with t ht
    have ht1 : 0 < t := lt_of_lt_of_le one_pos ((le_max_left _ _).trans ht)
    have htK : K ≤ t := (le_max_right _ _).trans ht
    rw [le_div_iff₀ ht1]
    have h := Phi_lower M hM n t
    have hs : ∑ k ∈ Finset.range n, (t - M k - 1) = n * t - K := by
      have : ∀ k, t - M k - 1 = t - (M k + 1) := fun k => by ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hs] at h
    nlinarith

lemma tail {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : ι → Ω → ℝ}
    (hf : UniformIntegrable f 1 μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∫⁻ ω, ENNReal.ofReal (max (|f i ω| - C) 0) ∂μ ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC⟩ := hf.spec one_ne_zero ENNReal.one_ne_top hε
  refine ⟨C, C.2, fun i => le_trans ?_ (hC i)⟩
  rw [eLpNorm_one_eq_lintegral_enorm]
  apply lintegral_mono
  intro ω
  dsimp only
  by_cases h : C ≤ ‖f i ω‖₊
  · rw [Set.indicator_of_mem (show ω ∈ {x | C ≤ ‖f i x‖₊} from h), Real.enorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    exact max_le (by linarith [C.2]) (abs_nonneg _)
  · rw [ENNReal.ofReal_eq_zero.2]
    · exact bot_le
    push Not at h
    have h' : |f i ω| < C := by
      have := NNReal.coe_lt_coe.2 h
      simpa using this
    exact max_le (by linarith) le_rfl

lemma pointwise (M : ℕ → ℝ) (hM : ∀ k : ℕ, (k:ℝ) ≤ M k) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (Phi M t) ≤ ENNReal.ofReal (1 + n) * ENNReal.ofReal t +
      ∑' k, ENNReal.ofReal (max (t - M (k + n)) 0) := by
  have hsum : Summable (fun k => rho (t - M k)) := by
    apply summable_of_ne_finset_zero (s := Finset.range ⌈t⌉₊)
    intro k hk
    simp at hk
    apply rho_of_nonpos
    have : t ≤ k := hk
    linarith [hM k]
  unfold Phi
  rw [ENNReal.ofReal_add ht (tsum_nonneg fun k => rho_nonneg _),
    ENNReal.ofReal_tsum_of_nonneg (fun k => rho_nonneg _) hsum,
    ← Summable.sum_add_tsum_nat_add' (k := n) ENNReal.summable]
  have h1 : ∑ k ∈ Finset.range n, ENNReal.ofReal (rho (t - M k)) ≤ n * ENNReal.ofReal t := by
    calc _ ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal t :=
          Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal ((rho_le _).trans
            (max_le (by linarith [hM k, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]) ht))
      _ = n * ENNReal.ofReal t := by simp
  have h2 : ∑' k, ENNReal.ofReal (rho (t - M (k + n))) ≤
      ∑' k, ENNReal.ofReal (max (t - M (k + n)) 0) :=
    ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (rho_le _)
  have h3 : ENNReal.ofReal (1 + n) * ENNReal.ofReal t =
      ENNReal.ofReal t + n * ENNReal.ofReal t := by
    rw [ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg n), ENNReal.ofReal_one,
      ENNReal.ofReal_natCast, add_mul, one_mul]
  rw [h3, add_assoc]
  exact add_le_add le_rfl (add_le_add h1 h2)

lemma key {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : ι → Ω → ℝ}
    (hfm : ∀ i, AEStronglyMeasurable (f i) μ) (M : ℕ → ℝ) (hM : ∀ k : ℕ, (k:ℝ) ≤ M k)
    (hT : ∀ (k : ℕ) i, ∫⁻ ω, ENNReal.ofReal (max (|f i ω| - M k) 0) ∂μ ≤
      ENNReal.ofReal ((1/2 : ℝ)^k))
    (i : ι) (s : Set Ω) (n : ℕ) :
    ∫⁻ ω in s, ENNReal.ofReal (Phi M |f i ω|) ∂μ ≤
      ENNReal.ofReal (1 + n) * ∫⁻ ω in s, ENNReal.ofReal |f i ω| ∂μ +
        ENNReal.ofReal (2 * (1/2 : ℝ)^n) := by
  have hA : AEMeasurable (fun ω => |f i ω|) μ := by
    have := (hfm i).norm.aemeasurable; simpa [Real.norm_eq_abs] using this
  calc ∫⁻ ω in s, ENNReal.ofReal (Phi M |f i ω|) ∂μ
      ≤ ∫⁻ ω in s, (ENNReal.ofReal (1 + n) * ENNReal.ofReal |f i ω| +
          ∑' k, ENNReal.ofReal (max (|f i ω| - M (k + n)) 0)) ∂μ :=
        lintegral_mono fun ω => pointwise M hM n _ (abs_nonneg _)
    _ = ENNReal.ofReal (1 + n) * ∫⁻ ω in s, ENNReal.ofReal |f i ω| ∂μ +
          ∑' k, ∫⁻ ω in s, ENNReal.ofReal (max (|f i ω| - M (k + n)) 0) ∂μ := by
        rw [lintegral_add_left' ((hA.ennreal_ofReal.const_mul _).restrict),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum]
        intro k
        exact ((hA.sub_const _).max aemeasurable_const).ennreal_ofReal.restrict
    _ ≤ ENNReal.ofReal (1 + n) * ∫⁻ ω in s, ENNReal.ofReal |f i ω| ∂μ +
          ∑' k : ℕ, ENNReal.ofReal ((1/2 : ℝ)^n * (1/2 : ℝ)^k) :=
        add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => (setLIntegral_le_lintegral _ _).trans
          ((hT (k+n) i).trans (le_of_eq (by rw [pow_add, mul_comm]))))
    _ = _ := by
        congr 1
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two, mul_comm]

end OMAP307803

end

theorem OMA.solution : type_of% @OMA.S_mo_307803.main := by
  intro Ω ι _ μ f hf
  have hC := fun k : ℕ => OMAP307803.tail hf ((1/2:ℝ)^k) (by positivity)
  choose C hC0 hC using hC
  set M : ℕ → ℝ := fun k => C k + k with hMdef
  have hM : ∀ k : ℕ, (k:ℝ) ≤ M k := fun k => by simp only [M]; linarith [hC0 k]
  have hT : ∀ (k : ℕ) i, ∫⁻ ω, ENNReal.ofReal (max (|f i ω| - M k) 0) ∂μ ≤
      ENNReal.ofReal ((1/2 : ℝ)^k) := by
    intro k i
    refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_) (hC k i)
    exact max_le_max (by simp only [M]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) le_rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := OMAP307803.Phi_props M hM
  refine ⟨OMAP307803.Phi M, h1, h2, h3, h4, h5, ?_⟩
  obtain ⟨hfm, hunif, C0, hC0'⟩ := hf
  have hcont : Continuous (OMAP307803.Phi M) := h4.continuous
  have hnorm : ∀ i (s : Set Ω), MeasurableSet s →
      eLpNorm (s.indicator (fun ω => OMAP307803.Phi M |f i ω|)) 1 μ =
        ∫⁻ ω in s, ENNReal.ofReal (OMAP307803.Phi M |f i ω|) ∂μ := by
    intro i s hs
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp_rw [enorm_indicator_eq_indicator_enorm]
    rw [lintegral_indicator hs]
    exact lintegral_congr fun ω => Real.enorm_eq_ofReal (h1 _ (abs_nonneg _))
  have hnormf : ∀ i (s : Set Ω), MeasurableSet s →
      eLpNorm (s.indicator (f i)) 1 μ = ∫⁻ ω in s, ENNReal.ofReal |f i ω| ∂μ := by
    intro i s hs
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp_rw [enorm_indicator_eq_indicator_enorm]
    rw [lintegral_indicator hs]
    exact lintegral_congr fun ω => Real.enorm_eq_ofReal_abs _
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have := hcont.comp_aestronglyMeasurable (hfm i).norm
    simpa [Real.norm_eq_abs, Function.comp_def] using this
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε/4 by positivity)
      (show (1/2:ℝ) < 1 by norm_num)
    obtain ⟨δ, hδ, hδ'⟩ := hunif (show 0 < ε / (2 * (1 + n)) by positivity)
    refine ⟨δ, hδ, fun i s hs hμs => ?_⟩
    rw [hnorm i s hs]
    refine (OMAP307803.key hfm M hM hT i s n).trans ?_
    have := hδ' i s hs hμs
    rw [hnormf i s hs] at this
    calc _ ≤ ENNReal.ofReal (1 + n) * ENNReal.ofReal (ε / (2 * (1 + n))) +
          ENNReal.ofReal (2 * (1/2 : ℝ)^n) := by gcongr
      _ = ENNReal.ofReal ((1 + n) * (ε / (2 * (1 + n))) + 2 * (1/2 : ℝ)^n) := by
          rw [← ENNReal.ofReal_mul (show (0:ℝ) ≤ 1 + n by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ε := by
          apply ENNReal.ofReal_le_ofReal
          have : (1 + n : ℝ) * (ε / (2 * (1 + n))) = ε / 2 := by field_simp
          rw [this]; linarith
  · refine ⟨C0 + 2, fun i => ?_⟩
    have hk := OMAP307803.key hfm M hM hT i univ 0
    simp only [Measure.restrict_univ] at hk
    have hf0 : ∫⁻ ω, ENNReal.ofReal |f i ω| ∂μ ≤ C0 := by
      have := hC0' i
      rw [eLpNorm_one_eq_lintegral_enorm] at this
      simpa [Real.enorm_eq_ofReal_abs] using this
    rw [eLpNorm_one_eq_lintegral_enorm]
    calc ∫⁻ ω, ‖OMAP307803.Phi M |f i ω|‖ₑ ∂μ
        = ∫⁻ ω, ENNReal.ofReal (OMAP307803.Phi M |f i ω|) ∂μ :=
          lintegral_congr fun ω => Real.enorm_eq_ofReal (h1 _ (abs_nonneg _))
      _ ≤ _ := hk
      _ ≤ ENNReal.ofReal (1 + 0) * C0 + ENNReal.ofReal (2 * (1/2 : ℝ)^0) := by gcongr; simp
      _ = ((C0 + 2 : NNReal) : ENNReal) := by
          simp
