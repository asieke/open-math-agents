import OMAStatements.S_mo_426108

namespace OMA.S_mo_426108

open Filter Topology Set MeasureTheory Metric Asymptotics
open scoped Pointwise

variable {E : Type} [AddCommGroup E] [Module ℝ E]

lemma derivative_criterion {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace E] [ContinuousSMul ℝ E] (f : X → E) (x : X) (L : X →L[ℝ] E) :
    HasFDerivAt f L x ↔ Tendsto
      (fun y => ‖y-x‖⁻¹ • (f y - f x - L (y-x))) (𝓝 x) (𝓝 0) := by
  have hθ : (fun y => y-x) =Θ[ℝ; 𝓝 x] (fun y => ‖y-x‖) :=
    isThetaTVS_iff_isTheta.mpr (isTheta_refl _ _).norm_right
  have he : ∀ᶠ y in 𝓝 x, ‖y-x‖ = 0 → f y - f x - L (y-x) = 0 := by
    filter_upwards with y
    simp only [norm_eq_zero,sub_eq_zero]
    rintro rfl
    simp
  rw [hasFDerivAt_iff_isLittleOTVS, ← isLittleOTVS_iff_tendsto_inv_smul he]
  exact ⟨fun h => h.trans_isThetaTVS hθ, fun h => h.trans_isThetaTVS hθ.symm⟩

/-- A bounded continuous pulse with fixed positive area per unit length. -/
lemma pulses : ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    ∃ u : ℝ → ℝ, Continuous u ∧ (∀ t, ‖u t‖ ≤ 1) ∧ (∀ t ∉ Ioo a b, u t = 0) ∧
      (∫ t in Icc (0:ℝ) 1, u t) = c*(b-a) := by
  let B : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  refine ⟨(∫ t, B t)/2, half_pos B.integral_pos,fun a b ha hab hb => ?_⟩
  let r := (b-a)/2
  let d := (a+b)/2
  have hr : 0 < r := by unfold r; linarith
  let u (t : ℝ) := B (r⁻¹ • (t-d))
  have hu : ∀ t ∉ Ioo a b, u t = 0 := by
    intro t ht
    apply B.zero_of_le_dist
    change 1 ≤ dist (r⁻¹ • (t-d)) 0
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      Real.norm_eq_abs, le_inv_mul_iff₀ hr]
    all_goals
      simp only [mem_Ioo,not_and] at ht
      unfold r d
      by_cases h : a < t
      · linarith [ht h,le_abs_self (t - (a+b)/2)]
      · linarith [neg_le_abs (t - (a+b)/2)]
  refine ⟨u,B.continuous.comp (by fun_prop),fun t => ?_,hu,?_⟩
  · exact (Real.norm_of_nonneg B.nonneg).trans_le B.le_one
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (0:ℝ) 1) (fun t ht => hu t
    (fun h => ht ⟨ha.trans h.1.le,h.2.le.trans hb⟩))]
  have he := integral_add_right_eq_self (μ := volume) (fun t : ℝ => B (r⁻¹ • t)) (-d)
  simp only [← sub_eq_add_neg] at he
  rw [Measure.integral_comp_inv_smul_of_nonneg volume B hr.le, Module.finrank_self,
    pow_one, smul_eq_mul] at he
  exact he.trans (by unfold r; ring)

abbrev segment : TopologicalSpace.Compacts ℝ := ⟨Icc (0:ℝ) 1,isCompact_Icc⟩
abbrev FixedTest := ContDiffMapSupportedIn ℝ ℝ ⊤ segment

lemma small_tests (A : ℕ → FixedTest) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto (fun n => c n • A n) atTop (𝓝 0) := by
  have : (𝓝 (0 : FixedTest)).IsCountablyGenerated := by
    simp only [FixedTest,nhds_iInf,nhds_induced]
    infer_instance
  obtain ⟨V,hV⟩ := (𝓝 (0 : FixedTest)).exists_antitone_basis
  have h (n : ℕ) : ∃ r : ℝ, 0 < r ∧ r • A n ∈ V n := by
    have ht : Tendsto (fun t : ℝ => t • A n) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t • A n) := by fun_prop
      have hh := hc.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))
      simpa only [zero_smul] using hh.tendsto
    exact ((eventually_mem_nhdsWithin).and (ht.eventually (hV.mem n))).exists
  choose c hc hc' using h
  exact ⟨c,hc,hV.tendsto hc'⟩

section
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- Realize convex combinations by putting pulses side by side. -/
lemma make_block : ∃ c : ℝ, 0 < c ∧ ∀ (V : Set E), Balanced ℝ V →
    ∀ x ∈ convexHull ℝ V, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ f : ℝ → E, Continuous f ∧ (∀ t, f t ∈ V) ∧ (∀ t ∉ Ioo a b, f t = 0) ∧
        (f, (c*(b-a)) • x) ∈ elementary E := by
  obtain ⟨c,hc,h⟩ := pulses
  refine ⟨c,hc,fun V hV => ?_⟩
  let S := {x : E | ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ f : ℝ → E, Continuous f ∧ (∀ t, f t ∈ V) ∧ (∀ t ∉ Ioo a b, f t = 0) ∧
        (f, (c*(b-a)) • x) ∈ elementary E}
  change convexHull ℝ V ⊆ S
  apply convexHull_min
  · intro x hx a b ha hab hb
    obtain ⟨u,hu,h1,h2,h3⟩ := h a b ha hab hb
    refine ⟨fun t => u t • x,hu.smul continuous_const,
      fun t => hV.smul_mem (h1 t) hx, fun t ht => by simp [h2 t ht],?_⟩
    exact Submodule.subset_span ⟨u,x,hu,by rw [h3]⟩
  rw [convex_iff_openSegment_subset]
  rintro x hx y hy _ ⟨s,t,hs,ht,hst,rfl⟩ a b ha hab hb
  let d := a + s*(b-a)
  have hd : a < d := by unfold d; nlinarith
  have hd' : d < b := by unfold d; nlinarith [mul_pos ht (sub_pos.mpr hab)]
  obtain ⟨f,hf,hfV,hf0,hfx⟩ := hx a d ha hd (hd'.le.trans hb)
  obtain ⟨g,hg,hgV,hg0,hgy⟩ := hy d b (ha.trans hd.le) hd' hb
  refine ⟨f+g,hf.add hg,fun u => ?_,fun u hu => ?_,?_⟩
  · rcases le_total u d with hle|hle
    · simpa [hg0 u (fun hu => hle.not_gt hu.1)] using hfV u
    · simpa [hf0 u (fun hu => hle.not_gt hu.2)] using hgV u
  · simp [hf0 u (fun h => hu ⟨h.1,h.2.trans hd'⟩),hg0 u (fun h => hu ⟨hd.trans h.1,h.2⟩)]
  · have he : (c*(b-a)) • (s • x + t • y) = (c*(d-a)) • x + (c*(b-d)) • y := by
      rw [smul_add, ← mul_smul, ← mul_smul]
      rw [show t = 1-s by linarith]
      congr 2 <;> unfold d <;> ring
    rw [he]
    exact (elementary E).add_mem hfx hgy

omit [Module ℝ E] [ContinuousSMul ℝ E] in
/-- Glue disjoint curves with uniformly small ranges. -/
lemma glue (I : ℕ → Set ℝ) (hI : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (f : ℕ → ℝ → E) (hf : ∀ n, Continuous (f n)) (hz : ∀ n t, t ∉ I n → f n t = 0)
    (hs : ∀ U ∈ 𝓝 (0 : E), ∀ᶠ n in atTop, ∀ t, f n t ∈ U) :
    ∃ F : ℝ → E, Continuous F ∧ (∀ n t, t ∈ I n → F t = f n t) ∧
      (∀ t, (∀ n, t ∉ I n) → F t = 0) := by
  classical
  let F (t : ℝ) := ∑' n, f n t
  have hu (t : ℝ) (i : ℕ) (hi : t ∈ I i) (j : ℕ) (hj : j ≠ i) : f j t = 0 :=
    hz _ _ fun ht => disjoint_left.mp (hI _ _ hj) ht hi
  have he (i : ℕ) (t : ℝ) (hi : t ∈ I i) : F t = f i t := tsum_eq_single i (hu t i hi)
  have h0 (t : ℝ) (ht : ∀ n, t ∉ I n) : F t = 0 := by simp [F,fun n => hz n t (ht n)]
  let P (n : ℕ) (t : ℝ) := ∑ i ∈ Finset.range n, f i t
  have hP (n : ℕ) (t : ℝ) (ht : ∃ i < n, t ∈ I i) : P n t = F t := by
    obtain ⟨i,hi,h⟩ := ht
    rw [he i t h]
    exact Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi) (fun j _ => hu t i h j)
  have hP0 (n : ℕ) (t : ℝ) (ht : ¬ ∃ i < n, t ∈ I i) : P n t = 0 :=
    Finset.sum_eq_zero fun i hi => hz _ _ fun h => ht ⟨i,Finset.mem_range.mp hi,h⟩
  refine ⟨F,continuous_iff_continuousAt.mpr fun t U hU => ?_,he,h0⟩
  have hadd : (fun q : E × E => q.1 + q.2) ⁻¹' U ∈ 𝓝 (F t,0) :=
    (continuous_fst.add continuous_snd).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp hadd
  have hpt : ∀ᶠ n in atTop, P n t = F t := by
    by_cases h : ∃ i, t ∈ I i
    · obtain ⟨i,hi⟩ := h
      exact (eventually_gt_atTop i).mono fun n hn => hP _ _ ⟨i,hn,hi⟩
    push Not at h
    exact .of_forall fun n => (hP0 n t fun ⟨i,_,hi⟩ => h i hi).trans (h0 t h).symm
  obtain ⟨n,hn⟩ := (eventually_atTop.mp (hs W hW))
  obtain ⟨m,heq,hm⟩ := (hpt.and (eventually_ge_atTop n)).exists
  have hpm : Continuous (P m) := continuous_finsetSum _ fun i _ => hf i
  have hh : P m ⁻¹' V ∈ 𝓝 t := hpm.continuousAt.preimage_mem_nhds (heq.symm ▸ hV)
  apply mem_of_superset hh
  intro u hu'
  obtain ⟨w,hw,hw'⟩ : ∃ w ∈ W, F u = P m u + w := by
    by_cases h : ∃ i < m, u ∈ I i
    · exact ⟨0,mem_of_mem_nhds hW,by rw [hP m u h,add_zero]⟩
    rw [hP0 m u h]
    by_cases hh' : ∃ i, u ∈ I i
    · obtain ⟨i,hi⟩ := hh'
      have hi' : m ≤ i := le_of_not_gt fun hgt => h ⟨i,hgt,hi⟩
      exact ⟨f i u,hn i (hm.trans hi') u,by rw [zero_add,he i u hi]⟩
    push Not at hh'
    exact ⟨0,mem_of_mem_nhds hW,by rw [h0 u hh',zero_add]⟩
  change F u ∈ U
  rw [hw']
  exact hVW (show (P m u,w) ∈ V ×ˢ W from ⟨hu',hw⟩)

end
lemma probes : ∃ (I : ℕ → Set ℝ) (a b c : ℕ → ℝ) (φ : ℕ → Test),
    (∀ n, I n ⊆ Icc (0:ℝ) 1) ∧ (∀ i j, i ≠ j → Disjoint (I i) (I j)) ∧
    (∀ n, 0 ≤ a n ∧ a n < b n ∧ b n ≤ 1 ∧ 0 < c n ∧ Ioo (a n) (b n) ⊆ I n) ∧
    (∀ n t, t ∈ Ioo (a n) (b n) → φ n t = c n) ∧
    (∀ n t, t ∉ I n → φ n t = 0) ∧ Tendsto φ atTop (𝓝 0) := by
  let r (n : ℕ) : ℝ := 1 / (n+1:ℝ)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hR : StrictAnti r := by
    intro i j hij
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 1)
  have h1 (n : ℕ) : r n ≤ 1 := (hR.antitone (Nat.zero_le n)).trans (by norm_num [r])
  let I (n : ℕ) := Ioo (r (n+1)) (r n)
  let d (n : ℕ) := (r n + r (n+1))/2
  let w (n : ℕ) := (r n - r (n+1))/4
  have hw (n : ℕ) : 0 < w n := by unfold w; linarith [hR (Nat.lt_succ_self n)]
  let B (n : ℕ) : ContDiffBump (d n) := ⟨w n, 2*w n, hw n, by linarith [hw n]⟩
  have hI (n : ℕ) : I n ⊆ Icc (0:ℝ) 1 :=
    fun _ ht => ⟨(hr _).le.trans ht.1.le,ht.2.le.trans (h1 _)⟩
  have hd (n : ℕ) (t : ℝ) (ht : t ∉ I n) : B n t = 0 := by
    apply (B n).zero_of_le_dist
    change 2*w n ≤ dist t (d n)
    rw [Real.dist_eq]
    unfold w d
    by_cases h : t ≤ r (n+1)
    · linarith [neg_le_abs (t - (r n + r (n+1))/2)]
    · have hh : r n ≤ t := le_of_not_gt fun he => ht ⟨lt_of_not_ge h,he⟩
      linarith [le_abs_self (t - (r n + r (n+1))/2)]
  let A (n : ℕ) : FixedTest :=
    ⟨B n, (B n).contDiff,fun t ht => hd n t (fun h => ht (hI n h))⟩
  obtain ⟨c,hc,hAc⟩ := small_tests A
  have hS : (segment : Set ℝ) ⊆ ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) := subset_univ _
  let φ (n : ℕ) : Test := TestFunction.ofSupportedIn hS (c n • A n)
  have hφ (n : ℕ) (t : ℝ) : φ n t = c n * B n t := rfl
  refine ⟨I,fun n => d n - w n,fun n => d n + w n,c,φ,hI,?_,?_,?_,?_,?_⟩
  · intro i j hij
    rw [disjoint_left]
    rintro t ⟨hi,hi'⟩ ⟨hj,hj'⟩
    rcases lt_or_gt_of_ne hij with h|h
    · exact hi.not_ge (hj'.le.trans (hR.antitone h))
    exact hj.not_ge (hi'.le.trans (hR.antitone h))
  · intro n
    have h := hr (n+1)
    have hh := hR (Nat.lt_succ_self n)
    have h' := h1 n
    refine ⟨?_,?_,?_,hc n,fun t ht => ?_⟩
    all_goals try unfold d w; linarith
    change r (n+1) < t ∧ t < r n
    unfold d w at ht
    constructor <;> linarith [ht.1,ht.2]
  · intro n t ht
    rw [hφ,(B n).one_of_mem_closedBall,mul_one]
    change dist t (d n) ≤ w n
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [ht.1,ht.2]
  · intro n t ht
    rw [hφ,hd n t ht,mul_zero]
  · have hh := (TestFunction.continuous_ofSupportedIn (F := ℝ) (n := ⊤) hS).continuousAt
      |>.tendsto |>.comp hAc
    exact hh

lemma necessity (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FirstCountableTopology E]
    (hall : Curves E) : LocallyConvexSpace ℝ E := by
  classical
  rw [locallyConvexSpace_iff_exists_convex_subset_zero]
  intro U hU
  by_contra hbad
  have bad (V : Set E) (hV : V ∈ 𝓝 (0:E)) (r : ℝ) (hr : 0 < r) :
      ∃ x ∈ convexHull ℝ V, r • x ∉ U := by
    by_contra! h
    apply hbad
    refine ⟨r • convexHull ℝ V,?_,(convex_convexHull ℝ _).smul r,?_⟩
    · have hc : Continuous (fun x : E => r⁻¹ • x) := by fun_prop
      apply mem_of_superset (hc.continuousAt.preimage_mem_nhds
        (show V ∈ 𝓝 (r⁻¹ • (0:E)) by simpa using hV))
      intro x hx
      exact ⟨r⁻¹ • x,subset_convexHull ℝ V hx,smul_inv_smul₀ hr.ne' x⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact h _ hx
  obtain ⟨W,hW⟩ := (𝓝 (0:E)).exists_antitone_basis
  choose V hV hVW using fun n => (nhds_basis_balanced ℝ E).mem_iff.mp (hW.mem n)
  obtain ⟨I,a,b,c,φ,hI,hD,hab,hφ,hφ0,hφt⟩ := probes
  obtain ⟨q,hq,hblock⟩ := make_block (E := E)
  choose X hX hXU using fun n => bad (V n) (hV n).1
    (c n * (q * (b n - a n)))
    (mul_pos (hab n).2.2.2.1 (mul_pos hq (sub_pos.mpr (hab n).2.1)))
  choose f hf hfV hf0 hfe using fun n => hblock (V n) (hV n).2 (X n) (hX n)
    (a n) (b n) (hab n).1 (hab n).2.1 (hab n).2.2.1
  have hfI (n : ℕ) (t : ℝ) (ht : t ∉ I n) : f n t = 0 :=
    hf0 n t fun h => ht ((hab n).2.2.2.2 h)
  obtain ⟨F,hF,hFi,hF0⟩ := glue I hD f hf hfI
    (fun S hS => (hW.eventually_subset hS).mono fun n hn t => hn (hVW n (hfV n t)))
  obtain ⟨T,hT⟩ := hall F hF fun t ht => hF0 t fun n hn => ht (hI n hn)
  have ht : Tendsto (fun n => T (φ n)) atTop (𝓝 0) := by
    rw [← T.map_zero]
    exact (T.continuous.tendsto 0).comp hφt
  obtain ⟨n,hn⟩ := (ht.eventually hU).exists
  have he : (fun t => φ n t • F t) = c n • f n := by
    funext t
    rw [Pi.smul_apply]
    by_cases hi : t ∈ I n
    · rw [hFi n t hi]
      by_cases hj : t ∈ Ioo (a n) (b n)
      · rw [hφ n t hj]
      rw [hf0 n t hj,smul_zero,smul_zero]
    rw [hφ0 n t hi,hfI n t hi,zero_smul,smul_zero]
  apply hXU n
  have he' : T (φ n) = (c n * (q * (b n - a n))) • X n := by
    apply hT
    rw [he,mul_smul]
    exact (elementary E).smul_mem (c n) (hfe n)
  rwa [← he']

section

variable [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
  [CompleteSpace E] [LocallyConvexSpace ℝ E]

/-- Finite-dimensional simultaneous scalarization plus compactness. -/
lemma average (h : ℝ → E) (hh : Continuous h) :
    ∃ y ∈ closedConvexHull ℝ (h '' Icc (0:ℝ) 1),
      ∀ l : E →L[ℝ] ℝ, l y = ∫ t in Icc (0:ℝ) 1, l (h t) := by
  classical
  let K := closedConvexHull ℝ (h '' Icc (0:ℝ) 1)
  have hK : IsCompact K := by
    unfold K
    rw [closedConvexHull_eq_closure_convexHull]
    exact isCompact_iff_totallyBounded_isComplete.mpr
      ⟨(isCompact_Icc.image hh).totallyBounded.convexHull.closure,isClosed_closure.isComplete⟩
  let : IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  let S (l : E →L[ℝ] ℝ) := {y | l y = ∫ t in Icc (0:ℝ) 1, l (h t)}
  suffices (K ∩ ⋂ l, S l).Nonempty by
    obtain ⟨x,hx,hxl⟩ := this
    exact ⟨x,hx,mem_iInter.mp hxl⟩
  apply hK.inter_iInter_nonempty S (fun l => isClosed_eq l.continuous continuous_const)
  intro F
  let L : E →L[ℝ] (↥F → ℝ) := ContinuousLinearMap.pi fun i => i.val
  have hc : Convex ℝ (L '' K) := convex_closedConvexHull.linear_image L.toLinearMap
  have hv : (∫ t in Icc (0:ℝ) 1, L (h t)) ∈ L '' K := by
    apply hc.integral_mem (hK.image L.continuous).isClosed _
      (L.continuous.comp hh).integrableOn_Icc
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ⟨_,subset_closedConvexHull (mem_image_of_mem h ht),rfl⟩
  obtain ⟨y,hy,hLy⟩ := hv
  refine ⟨y,hy,mem_iInter₂.mpr ?_⟩
  intro l hl
  let i : ↥F := ⟨l,hl⟩
  change L y i = _
  rw [hLy]
  exact eval_integral (f := fun t => L (h t))
    (fun j => (j.val.continuous.comp hh).integrableOn_Icc) i

end

section

variable [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
  [T2Space E] [CompleteSpace E] [LocallyConvexSpace ℝ E]

omit [T2Space E] [CompleteSpace E] [LocallyConvexSpace ℝ E] in
lemma scalar_elementary (l : E →L[ℝ] ℝ) (p : (ℝ → E) × E) (hp : p ∈ elementary E) :
    Continuous p.1 ∧ l p.2 = ∫ t in Icc (0:ℝ) 1, l (p.1 t) := by
  refine Submodule.span_induction (p := fun z _ =>
    Continuous z.1 ∧ l z.2 = ∫ t in Icc (0:ℝ) 1, l (z.1 t)) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨u,v,hu,rfl⟩
    exact ⟨hu.smul continuous_const,by simp [smul_eq_mul,integral_mul_const]⟩
  · exact ⟨continuous_const,by simp⟩
  · rintro x y _ _ ⟨hx,hex⟩ ⟨hy,hey⟩
    refine ⟨hx.add hy,?_⟩
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,hex,hey]
    exact (integral_add (l.continuous.comp hx).integrableOn_Icc
      (l.continuous.comp hy).integrableOn_Icc).symm
  · rintro a x _ ⟨hx,hex⟩
    refine ⟨continuous_const.smul hx,?_⟩
    simp [hex,integral_const_mul]

omit [T2Space E] [CompleteSpace E] in
lemma average_continuous (f : ℝ → E) (hf : Continuous f) (A : Test →ₗ[ℝ] E)
    (hA : ∀ φ : Test, A φ ∈ closedConvexHull ℝ ((fun t => φ t • f t) '' Icc (0:ℝ) 1)) :
    Continuous A := by
  apply continuous_of_continuousAt_zero A
  rw [ContinuousAt,A.map_zero]
  intro U hU
  obtain ⟨W,hW,hc,hWU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨V,hV,hcv,hVW⟩ :=
    (locallyConvexSpace_iff_exists_convex_subset_zero ℝ E).mp inferInstance W hW
  have hopen : IsOpen {p : ℝ × ℝ | p.1 • f p.2 ∈ interior V} :=
    isOpen_interior.preimage (continuous_fst.smul (hf.comp continuous_snd))
  have hsub : ({0} : Set ℝ) ×ˢ Icc (0:ℝ) 1 ⊆ {p : ℝ × ℝ | p.1 • f p.2 ∈ interior V} := by
    rintro ⟨a,t⟩ ⟨ha,_⟩
    change a = 0 at ha
    change a • f t ∈ interior V
    rw [ha,zero_smul]
    exact mem_interior_iff_mem_nhds.mpr hV
  obtain ⟨S,P,hS,_,h0,hP,hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds (h0 rfl))
  let B : Test →L[ℝ] BoundedContinuousFunction ℝ ℝ :=
    TestFunction.toBoundedContinuousFunctionCLM ℝ
  have hB : Tendsto B (𝓝 0) (𝓝 0) := by rw [← B.map_zero]; exact B.continuous.tendsto _
  apply mem_map.mpr
  apply mem_of_superset (mem_map.mp (hB (ball_mem_nhds 0 hε)))
  intro φ hφ
  refine hWU (closure_minimal hVW hc
    (closedConvexHull_min ?_ hcv.closure isClosed_closure (hA φ)))
  rintro _ ⟨t,ht,rfl⟩
  have he' : φ t ∈ S := by
    apply he
    change dist (B φ t) 0 < ε
    change dist (B φ) 0 < ε at hφ
    rw [dist_zero_right] at hφ ⊢
    exact ((B φ).norm_coe_le_norm t).trans_lt hφ
  exact subset_closure (interior_subset (hprod (show (φ t,t) ∈ S ×ˢ P from ⟨he',hP ht⟩)))

end

section

variable [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
  [T2Space E] [CompleteSpace E] [LocallyConvexSpace ℝ E]

lemma regular (f : ℝ → E) (hf : Continuous f) :
    ∃ T : Test →L[ℝ] E, Compatible E f T ∧ ∀ (φ : Test) (l : E →L[ℝ] ℝ),
      l (T φ) = ∫ t in Icc (0:ℝ) 1, φ t * l (f t) := by
  choose y hy hyl using fun φ : Test =>
    average (fun t => φ t • f t) (φ.continuous.smul hf)
  let A : Test →ₗ[ℝ] E :=
    { toFun := y
      map_add' := by
        intro φ ψ
        apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
        intro l
        rw [map_add,hyl,hyl,hyl]
        have hadd (t : ℝ) : (φ+ψ) t = φ t + ψ t := rfl
        simp only [hadd,add_smul,map_add]
        exact integral_add (l.continuous.comp (φ.continuous.smul hf)).integrableOn_Icc
          (l.continuous.comp (ψ.continuous.smul hf)).integrableOn_Icc
      map_smul' := by
        intro a φ
        apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
        intro l
        change l (y (a • φ)) = l (a • y φ)
        rw [map_smul,hyl,hyl]
        simp [mul_smul, integral_const_mul] }
  let T : Test →L[ℝ] E := ⟨A,average_continuous f hf A hy⟩
  refine ⟨T,?_,?_⟩
  · intro φ x hx
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro l
    exact (hyl φ l).trans (scalar_elementary l _ hx).2.symm
  · intro φ l
    change l (y φ) = _
    simp [hyl]

end

end OMA.S_mo_426108

open OMA.S_mo_426108

theorem OMA.solution : type_of% @OMA.S_mo_426108.main := by
  refine ⟨?_,?_,?_⟩
  · intro X E _ _ _ _ _ _ _ _ f x L
    exact ⟨derivative_criterion f x L,fun h =>
      ⟨h.continuousAt,fun _ h' => h.unique h'⟩⟩
  · intro E _ _ _ _ _ _ _
    exact necessity E
  · intro E _ _ _ _ _ _ _ _
    refine ⟨?_,regular⟩
    intro f hf _
    obtain ⟨T,hT,_⟩ := regular f hf
    exact ⟨T,hT⟩
