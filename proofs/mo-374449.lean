import OMAStatements.S_mo_374449

namespace OMA.S_mo_374449

open Set Filter Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma transverse (hd : ¬ FiniteDimensional ℝ H) (R : ℝ) (s : Finset H) :
    ∃ x : H, ‖x‖^2 = R^2 ∧ ∀ u ∈ s, inner ℝ u x = 0 := by
  let K := Submodule.span ℝ (s : Set H)
  have hK : FiniteDimensional ℝ K := .span_of_finite ℝ s.finite_toSet
  have hk : K ≠ ⊤ := by
    intro he
    rw [he] at hK
    exact hd (Submodule.topEquiv (R := ℝ) (M := H)).finiteDimensional
  obtain ⟨y,hy,hy'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.orthogonal_eq_bot_iff.not.mpr hk)
  refine ⟨(R / ‖y‖) • y,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,div_mul_cancel₀ _
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hy'))]
  · intro u hu
    rw [real_inner_smul_right,(K.mem_orthogonal y).mp hy u (Submodule.subset_span hu),mul_zero]

lemma fourier_return {I : Type} (c : I → ℂ) (ξ : I → H)
    (hc : Summable (fun i => ‖c i‖))
    (x : Finset H → H) (hx : ∀ s, ∀ u ∈ s, inner ℝ u (x s) = 0) :
    Tendsto (fun s => fourier c ξ (x s)) atTop (𝓝 (fourier c ξ 0)) := by
  let F (z : H) (i : I) := c i * Complex.exp (↑(inner ℝ (ξ i) z) * Complex.I)
  have hlim : Tendsto (fun s => ∑' i, F (x s) i) atTop (𝓝 (∑' i, F 0 i)) := by
    apply tendsto_tsum_of_dominated_convergence hc
    · intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({ξ i} : Finset H)] with s hs
      simp [F,hx s _ (hs (Finset.mem_singleton_self _))]
    · exact Eventually.of_forall fun s i => by simp [F]
  exact (Complex.continuous_re.tendsto _).comp hlim

omit [InnerProductSpace ℝ H] in
lemma gauss_pos (a : ℝ) (h x : H) : 0 < gauss a h x := Real.exp_pos _

lemma gauss_perp (a R : ℝ) (h x : H) (hr : ‖x‖^2 = R^2)
    (hp : inner ℝ h x = 0) :
    gauss a h x = Real.exp (-a * R^2) * gauss a h 0 := by
  unfold gauss
  rw [norm_add_sq_real,hp,hr,add_zero,←Real.exp_add]
  congr 1
  ring

lemma gauss_control (a R : ℝ) (h x : H) (hr : ‖x‖^2 = R^2)
    (ε : ℝ) (hε : 0 < ε) :
    gauss a h x ≤ Real.exp (2*a*R^2) / ε * gauss a h 0 +
      ε * gauss a h ((2:ℝ) • x) := by
  have hs : gauss a h x * gauss a h x =
      Real.exp (2*a*R^2) * gauss a h 0 * gauss a h ((2:ℝ) • x) := by
    unfold gauss
    rw [add_zero,norm_add_sq_real,norm_add_sq_real h ((2:ℝ) • x),
      real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),
      mul_pow,hr,←Real.exp_add,←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  have h₁ := gauss_pos a h x
  have h₂ : 0 < Real.exp (2*a*R^2) / ε * gauss a h 0 :=
    mul_pos (div_pos (Real.exp_pos _) hε) (gauss_pos ..)
  have h₃ := mul_pos hε (gauss_pos a h ((2:ℝ) • x))
  by_contra! hn
  have ht := mul_lt_mul_of_pos_right
    (show Real.exp (2*a*R^2) / ε * gauss a h 0 < gauss a h x by linarith) h₃
  have hh := ht.trans (mul_lt_mul_of_pos_left (show ε * gauss a h ((2:ℝ) • x) < gauss a h x by linarith) h₁)
  rw [hs] at hh
  apply hh.ne
  field_simp

/-- Compare on a net of radius R which eventually annihilates every
frequency. The primal tail requires an extra estimate: we charge it
to the Gaussian sum at twice the shift, with an arbitrarily small
coefficient. This avoids assuming convergence at a slower decay rate. -/
lemma compare_net (hd : ¬ FiniteDimensional ℝ H)
    (A : AddSubgroup H) (a : ℝ)
    (hsum : ∀ x : H, Summable (fun h : A => gauss a h.val x))
    {I : Type} (c : I → ℂ) (ξ : I → H) (hc : Summable (fun i => ‖c i‖))
    (δ : ℝ) (hδ : ∀ x, |theta A a x - fourier c ξ x| ≤ δ)
    (R ε : ℝ) (hε : 0 < ε) :
    fourier c ξ 0 - δ ≤ Real.exp (-a * R^2) * theta A a 0 +
      ε * (fourier c ξ 0 + δ) := by
  classical
  choose x hr hx using transverse hd R
  let B := Real.exp (-a * R^2)
  let C := Real.exp (2*a*R^2) / ε
  let mask (s : Finset H) (h : A) := (if h.val ∈ s then B else C) * gauss a h.val 0
  have hB : 0 < B := Real.exp_pos _
  have hC : 0 < C := div_pos (Real.exp_pos _) hε
  have hbound (s) (h : A) : ‖mask s h‖ ≤ (B + C) * gauss a h.val 0 := by
    unfold mask
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (by split <;> assumption) (gauss_pos ..))]
    exact mul_le_mul_of_nonneg_right (by split <;> linarith) (gauss_pos ..).le
  have hmask (s) := ((hsum 0).mul_left (B + C)).of_norm_bounded (hbound s)
  have hlim : Tendsto (fun s => ∑' h : A, mask s h) atTop (𝓝 (B * theta A a 0)) := by
    rw [theta,←(hsum 0).tsum_mul_left B]
    apply tendsto_tsum_of_dominated_convergence ((hsum 0).mul_left (B+C))
    · intro h
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({h.val} : Finset H)] with s hs
      simp only [mask,if_pos (show h.val ∈ s from hs (Finset.mem_singleton_self _))]
    · exact Eventually.of_forall hbound
  have hf := fourier_return c ξ hc x hx
  have hg := fourier_return c ξ hc (fun s => (2:ℝ) • x s)
    (fun s u hu => by rw [real_inner_smul_right,hx s u hu,mul_zero])
  apply le_of_tendsto_of_tendsto' (hf.sub_const δ)
    (hlim.add ((hg.add_const δ).const_mul ε))
  intro s
  have ht : theta A a (x s) ≤ (∑' h : A, mask s h) + ε * theta A a ((2:ℝ) • x s) := by
    rw [theta,theta,←(hsum _).tsum_mul_left ε,←(hmask s).tsum_add ((hsum _).mul_left ε)]
    refine (hsum _).tsum_le_tsum (fun h => ?_) ((hmask s).add ((hsum _).mul_left ε))
    by_cases hu : h.val ∈ s
    · simp only [mask,if_pos hu,gauss_perp a R _ _ (hr s) (hx s _ hu),B]
      exact le_add_of_nonneg_right (mul_pos hε (gauss_pos ..)).le
    · simp only [mask,if_neg hu]
      exact gauss_control a R _ _ (hr s) ε hε
  have h₁ := (abs_le.mp (hδ (x s))).1
  have h₂ := (abs_le.mp (hδ ((2:ℝ) • x s))).2
  exact (show fourier c ξ (x s) - δ ≤ theta A a (x s) by linarith).trans
    (ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) hε.le) _))

open MeasureTheory
open scoped Pointwise ENNReal

lemma singular_shifts [CompleteSpace H] (hd : ¬ FiniteDimensional ℝ H)
    (A : AddSubgroup H) [MeasurableSpace H] [BorelSpace H] [Countable A]
    (μ : Measure H) [IsFiniteMeasure μ] [Measure.InnerRegular μ] :
    ∃ S : Set H, MeasurableSet S ∧ μ Sᶜ = 0 ∧
      (∀ y ∈ S, ∀ h ∈ A, y + h ∈ S) ∧
      IsMeagre {x | ∃ y ∈ S, x + y ∈ S} ∧
      Dense {x | ∀ y ∈ S, x + y ∉ S} := by
  obtain ⟨u,_,hu,hl⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  have ht : IsTightMeasureSet {μ} := isTightMeasureSet_singleton_of_innerRegular
  choose K hk hμ using fun n =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht (u n) (hu n).1
  let B (p : ℕ × A) := (fun z => z + p.2.val) '' (K p.1)
  let S := ⋃ p, B p
  have hB (p) : IsCompact (B p) := (hk p.1).image (by fun_prop)
  have hn (p q) : IsMeagre (B p + -B q) := by
    have hc := (hB p).add (hB q).neg
    apply IsNowhereDense.isMeagre
    rw [hc.isClosed.isNowhereDense_iff,Set.eq_empty_iff_forall_notMem]
    intro x hx
    have := hc.locallyCompactSpace_of_mem_nhds_of_addGroup (mem_interior_iff_mem_nhds.mp hx)
    exact hd (.of_locallyCompactSpace ℝ)
  have hm : IsMeagre {x | ∃ y ∈ S, x + y ∈ S} := by
    apply IsMeagre.mono _ (isMeagre_iUnion fun p => isMeagre_iUnion fun q => hn p q)
    rintro x ⟨y,hy,hxy⟩
    obtain ⟨p,hp⟩ := mem_iUnion.mp hxy
    obtain ⟨q,hq⟩ := mem_iUnion.mp hy
    exact mem_iUnion₂.mpr ⟨p,q,Set.mem_add.mpr ⟨x+y,hp,-y,
      Set.mem_neg.mpr (by simpa using hq),by simp⟩⟩
  refine ⟨S,MeasurableSet.iUnion (fun p => (hB p).isClosed.measurableSet),?_,?_,hm,?_⟩
  · apply le_bot_iff.mp
    apply ge_of_tendsto hl
    refine Eventually.of_forall fun n => (measure_mono ?_).trans (hμ n μ rfl)
    exact compl_subset_compl.mpr fun x hx => mem_iUnion.mpr
      ⟨(n,0),x,hx,by simp⟩
  · intro y hy h hh
    obtain ⟨⟨n,a⟩,z,hz,rfl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨(n,a + ⟨h,hh⟩),z,hz,by simp [add_assoc]⟩
  · have hc : Dense {x | ∃ y ∈ S, x + y ∈ S}ᶜ := dense_of_mem_residual hm
    apply Dense.mono _ hc
    intro x hx y hy h
    exact hx ⟨y,hy,h⟩

end OMA.S_mo_374449

open OMA.S_mo_374449 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_374449.main := by
  intro H _ _ _ hd A
  constructor
  · intro m b c μ hf hi
    exact singular_shifts hd A μ
  intro a ha hsum
  refine ⟨(hsum 0).tsum_pos (fun i => (gauss_pos ..).le) 0 (gauss_pos ..),?_⟩
  intro I c ξ hc δ hδ
  have h (R : ℝ) : fourier c ξ 0 - δ ≤ Real.exp (-a * R^2) * theta A a 0 := by
    let f (ε : ℝ) := Real.exp (-a * R^2) * theta A a 0 + ε * (fourier c ξ 0 + δ)
    have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      (show Continuous f by unfold f; fun_prop).continuousWithinAt
    have hh : fourier c ξ 0 - δ ≤ f 0 := ge_of_tendsto ht
      (Eventually.mono self_mem_nhdsWithin (fun ε hε => compare_net hd A a hsum c ξ hc δ hδ R ε hε))
    simpa [f] using hh
  have ht : Tendsto (fun R : ℝ => Real.exp (-a * R^2)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop ha)
  have hh := ge_of_tendsto (ht.mul_const (theta A a 0)) (Eventually.of_forall h)
  linarith [(abs_le.mp (hδ 0)).2]
