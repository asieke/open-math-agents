import OMAStatements.S_mo_160113

/-!
The key separation takes place in a finite-dimensional space of test
values. Compactness then gives one representing norm for all tests.
The reverse direction uses supporting functionals at a dense sequence.
-/

open Set MeasureTheory Topology Filter
open scoped RealInnerProductSpace ContDiff

namespace OMA.S_mo_160113

variable {n : ℕ} {m : V n →ₗ[ℝ] ℝ} {c C : ℝ} {f : V n → ℝ}

def Family (m : V n →ₗ[ℝ] ℝ) (c C : ℝ) (f : V n → ℝ) : Prop :=
  (∀ x, |m x| + c * ‖x‖ ≤ f x) ∧ (∀ x, f x ≤ C * ‖x‖) ∧
  (∀ x y, f (x + y) ≤ f x + f y) ∧ ∀ t : ℝ, ∀ x, f (t • x) = |t| * f x

theorem Family.absbound (h : Family m c C f) (hc : 0 < c) (x : V n) :
    ‖f x‖ ≤ C * ‖x‖ := by
  rw [Real.norm_of_nonneg ((show 0 ≤ |m x| + c * ‖x‖ by positivity).trans (h.1 x))]
  exact h.2.1 x

theorem Family.distbound (h : Family m c C f) (x y : V n) :
    dist (f x) (f y) ≤ C * dist x y := by
  rw [Real.dist_eq, abs_le, dist_eq_norm]
  have hxy := h.2.2.1 (x - y) y
  have hyx := h.2.2.1 (y - x) x
  rw [sub_add_cancel] at hxy hyx
  have h' := h.2.1 (y - x)
  rw [norm_sub_rev] at h'
  constructor <;> linarith [h.2.1 (x - y)]

theorem Family.cont (h : Family m c C f) : Continuous f := by
  exact (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y =>
    (h.distbound x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C)
      dist_nonneg)).continuous

theorem Family.norm (h : Family m c C f) (hc : 0 < c) :
    IsNorm f ∧ ∀ x, x ≠ 0 → |m x| < f x := by
  have hpos : ∀ x, x ≠ 0 → |m x| < f x := fun x hx =>
    lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hc (norm_pos_iff.mpr hx))) (h.1 x)
  refine ⟨⟨⟨h.cont, fun x hx => (abs_nonneg _).trans_lt (hpos x hx), h.2.2.1,
    fun t ht x => by rw [h.2.2.2, abs_of_nonneg ht]⟩, ?_⟩, hpos⟩
  intro x
  simpa using h.2.2.2 (-1) x

theorem IsNorm.smul (h : IsNorm f) (t : ℝ) (x : V n) : f (t • x) = |t| * f x := by
  rcases le_total 0 t with ht|ht
  · rw [h.1.2.2.2 t ht, abs_of_nonneg ht]
  · simpa [abs_of_nonpos ht, h.2] using h.1.2.2.2 (-t) (neg_nonneg.mpr ht) x

theorem uniform_bounds (hf : IsNorm f) (hm : ∀ x, x ≠ 0 → |m x| < f x) :
    ∃ c C, 0 < c ∧ 0 < C ∧ Family m c C f := by
  let s := Metric.sphere (0 : V n) 1
  have hs : s.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hs' : IsCompact s := isCompact_sphere _ _
  have hne : ∀ x ∈ s, x ≠ 0 := by
    rintro _ hx rfl
    simp [s] at hx
  obtain ⟨a, ha, hlo⟩ := hs'.exists_isMinOn hs
    (hf.1.1.sub m.continuous_of_finiteDimensional.abs).continuousOn
  obtain ⟨b, hb, hhi⟩ := hs'.exists_isMaxOn hs hf.1.1.continuousOn
  refine ⟨f a - |m a|, f b, sub_pos.mpr (hm _ (hne a ha)), hf.1.2.1 _ (hne b hb),
    ?_, ?_, hf.1.2.2.1, hf.smul⟩
  · intro x
    by_cases hx : x = 0
    · have h := hf.smul 0 0
      simp at h
      simp [hx, h]
    let y := ‖x‖⁻¹ • x
    have hy : y ∈ s := by
      simp [s, y, norm_smul, norm_ne_zero_iff.mpr hx]
    have hxy : ‖x‖ • y = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
    have hh : f a - |m a| ≤ f y - |m y| := hlo hy
    have h := mul_le_mul_of_nonneg_right hh (norm_nonneg x)
    have eq := hf.smul ‖x‖ y
    have eq' := congrArg (fun z => |z|) (map_smul m ‖x‖ y)
    rw [hxy, abs_of_nonneg (norm_nonneg _)] at eq
    simp only [hxy, smul_eq_mul, abs_mul, abs_of_nonneg (norm_nonneg _)] at eq'
    linarith
  · intro x
    by_cases hx : x = 0
    · have h := hf.smul 0 0
      simp at h
      simp [hx, h]
    let y := ‖x‖⁻¹ • x
    have hy : y ∈ s := by
      simp [s, y, norm_smul, norm_ne_zero_iff.mpr hx]
    have eq := hf.smul ‖x‖ y
    rw [show ‖x‖ • y = x from smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _,
      abs_of_nonneg (norm_nonneg _)] at eq
    rw [eq, mul_comm (f b)]
    exact mul_le_mul_of_nonneg_left (hhi hy) (norm_nonneg _)

theorem model_family (hc : 0 < c) (hm : ∀ x, |m x| + c * ‖x‖ ≤ C * ‖x‖)
    {s : Finset (V n →ₗ[ℝ] ℝ)} (hs : s.Nonempty)
    (hl : ∀ l ∈ s, ∀ x, |l x| ≤ C * ‖x‖) : Family m c C (model m c s hs) := by
  have hl' (x : V n) (l : V n →ₗ[ℝ] ℝ) (h : l ∈ s) :
      |l x| ≤ model m c s hs x :=
    (Finset.le_sup' (s := s) (fun l => |l x|) h).trans (le_max_right _ _)
  have hm' (x : V n) : |m x| + c * ‖x‖ ≤ model m c s hs x := le_max_left _ _
  refine ⟨hm', fun x => max_le (hm x) (Finset.sup'_le _ _ fun l h => hl l h x),
    fun x y => max_le ?_ (Finset.sup'_le _ _ fun l h => ?_), ?_⟩
  · rw [map_add]
    linarith [hm' x, hm' y, abs_add_le (m x) (m y),
      mul_le_mul_of_nonneg_left (norm_add_le x y) hc.le]
  · rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add (hl' x l h) (hl' y l h))
  · intro t x
    unfold model
    have h :
        s.sup' hs (fun l => |l (t • x)|) = |t| * s.sup' hs (fun l => |l x|) := by
      apply le_antisymm
      · apply Finset.sup'_le
        intro l hl
        rw [map_smul, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (s := s) (fun l => |l x|) hl)
          (abs_nonneg _)
      · obtain ⟨l, hl, he⟩ := Finset.exists_mem_eq_sup' hs (fun l => |l x|)
        rw [he, ← abs_mul, ← smul_eq_mul, ← map_smul]
        exact Finset.le_sup' (s := s) (fun l => |l (t • x)|) hl
    rw [h, map_smul, smul_eq_mul, abs_mul, norm_smul, Real.norm_eq_abs,
      mul_max_of_nonneg _ _ (abs_nonneg t), mul_add, mul_left_comm c]

theorem support (h : Family m c C f) (x : V n) :
    ∃ l : V n →ₗ[ℝ] ℝ, l x = f x ∧ ∀ y, |l y| ≤ f y := by
  let p : Seminorm ℝ (V n) := Seminorm.of f h.2.2.1
    fun t y => by rw [Real.norm_eq_abs, h.2.2.2]
  by_cases hx : x = 0
  · refine ⟨0, ?_, fun y => ?_⟩
    · subst x; exact (map_zero p).symm
    · rw [LinearMap.zero_apply, abs_zero]; exact apply_nonneg p y
  let a := LinearEquiv.coord ℝ (V n) x hx
  let g := (f x) • a.toLinearMap
  have he (z : ↥(ℝ ∙ x)) : ‖g z‖ = f z := by
    change ‖f x • a z‖ = f z
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (show 0 ≤ f x from apply_nonneg p x), mul_comm]
    have hh := h.2.2.2 (a z) x
    rw [show a z • x = z.val from LinearEquiv.coord_apply_smul _ _ _ _ z] at hh
    exact hh.symm
  obtain ⟨l, hl, hl'⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm
    (ℝ ∙ x) g (p := p) h.cont (fun z => (he z).le)
  refine ⟨l.toLinearMap, ?_, fun y => by rw [← Real.norm_eq_abs]; exact hl' y⟩
  let z : ↥(ℝ ∙ x) := ⟨x, Submodule.mem_span_singleton_self x⟩
  have ha : a z = 1 := (smul_left_injective ℝ hx)
    ((LinearEquiv.coord_apply_smul ℝ (V n) x hx z).trans (one_smul _ x).symm)
  change l z = f x
  rw [hl]
  change f x • a z = f x
  rw [ha, smul_eq_mul, mul_one]

theorem models_approx (hC : 0 < C) (h : Family m c C f) :
    ∃ (s : ℕ → Finset (V n →ₗ[ℝ] ℝ)) (hs : ∀ i, (s i).Nonempty),
      (∀ i, ∀ l ∈ s i, ∀ x, |l x| ≤ C * ‖x‖) ∧
      ∀ x, Tendsto (fun i => model m c (s i) (hs i) x) atTop (𝓝 (f x)) := by
  classical
  choose l he hl using support h
  let d := TopologicalSpace.denseSeq (V n)
  let s := fun i => (Finset.range (i + 1)).image fun j => l (d j)
  have hs (i : ℕ) : (s i).Nonempty :=
    ⟨l (d i), Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), rfl⟩⟩
  have hb (i : ℕ) (a) (ha : a ∈ s i) (x : V n) : |a x| ≤ C * ‖x‖ := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact (hl _ x).trans (h.2.1 x)
  refine ⟨s, hs, hb, fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq (V n)).exists_dist_lt x
    (show 0 < ε / 2 / C by positivity)
  filter_upwards [eventually_ge_atTop j] with i hi
  have hupper : model m c (s i) (hs i) x ≤ f x := by
    refine max_le (h.1 x) (Finset.sup'_le _ _ ?_)
    intro a ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    exact hl _ x
  have hlower : l (d j) x ≤ model m c (s i) (hs i) x := by
    have hmem : l (d j) ∈ s i := Finset.mem_image.mpr
      ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
    exact (le_abs_self _).trans ((Finset.le_sup' (s := s i) (fun a => |a x|) hmem).trans
      (le_max_right _ _))
  have hd : C * dist x (d j) < ε / 2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hj
  have hdiff := (le_abs_self _).trans (hl (d j) (d j - x))
  rw [map_sub, he] at hdiff
  have h1 := h.2.2.1 (x - d j) (d j)
  rw [sub_add_cancel] at h1
  have h2 := h.2.1 (d j - x)
  rw [norm_sub_rev] at h2
  rw [dist_eq_norm] at hd
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h.2.1 (x - d j)]

def bodies (m : V n →ₗ[ℝ] ℝ) (c C : ℝ) :=
  {f : C(V n, ℝ) | Family m c C f}

theorem compact_bodies (hC : 0 < C) : IsCompact (bodies m c C) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have he : ContinuousMap.toFun '' bodies m c C = {f | Family m c C f} := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact hg
      · intro hf
        exact ⟨⟨f, Family.cont hf⟩, hf, rfl⟩
    rw [he]
    refine (isCompact_pi_infinite (s := fun x : V n =>
      Icc (|m x| + c * ‖x‖) (C * ‖x‖)) (fun _ => isCompact_Icc)).of_isClosed_subset
      ?_ (fun f hf x => ⟨hf.1 x, hf.2.1 x⟩)
    simp only [Family, ofPred_and, ofPred_forall]
    refine (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
      ((isClosed_iInter fun x => isClosed_le (continuous_apply x) continuous_const).inter
        ((isClosed_iInter fun x => isClosed_iInter fun y =>
          isClosed_le (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))).inter
        (isClosed_iInter fun t => isClosed_iInter fun x =>
          isClosed_eq (continuous_apply (t • x)) (continuous_const.mul (continuous_apply x)))))
  · apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformity_basis_dist.uniformEquicontinuous_iff Metric.uniformity_basis_dist]
    intro ε hε
    refine ⟨ε / C, div_pos hε hC, fun x y hxy f => ?_⟩
    refine (Family.distbound f.property x y).trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hxy

theorem Family.mix {g : V n → ℝ} (hf : Family m c C f) (hg : Family m c C g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    Family m c C (fun x => a * f x + b * g x) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_, fun t x => ?_⟩
  · exact (show _ = a * (|m x| + c * ‖x‖) + b * (|m x| + c * ‖x‖) by
      rw [← add_mul, hs, one_mul]).trans_le
      (add_le_add (mul_le_mul_of_nonneg_left (hf.1 x) ha) (mul_le_mul_of_nonneg_left (hg.1 x) hb))
  · exact (add_le_add (mul_le_mul_of_nonneg_left (hf.2.1 x) ha)
      (mul_le_mul_of_nonneg_left (hg.2.1 x) hb)).trans_eq (by rw [← add_mul, hs, one_mul])
  · linarith [mul_le_mul_of_nonneg_left (hf.2.2.1 x y) ha,
      mul_le_mul_of_nonneg_left (hg.2.2.1 x y) hb]
  · dsimp only
    rw [hf.2.2.2, hg.2.2.2]
    ring

theorem integrable_test (f : V n → ℝ) (hf : Continuous f) (φ : Test n) :
    Integrable (fun v => f v * φ.val v) := by
  exact (hf.mul φ.property.1.continuous).integrable_of_hasCompactSupport
    (φ.property.2.mul_left (f := f))

theorem continuous_pair (hc : 0 < c) (φ : Test n) :
    ContinuousOn (fun f : C(V n, ℝ) => pair f φ) (bodies m c C) := by
  refine MeasureTheory.continuousOn_of_dominated (μ := volume)
    (F := fun (f : C(V n, ℝ)) (v : V n) => f v * φ.val v)
    (bound := fun v => C * ‖v‖ * ‖φ.val v‖) ?_ ?_ ?_ ?_
  · exact fun f _ => (integrable_test f f.continuous φ).aestronglyMeasurable
  · intro f hf
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (Family.absbound hf hc x) (norm_nonneg _)
  · exact ((continuous_const.mul continuous_norm).mul φ.property.1.continuous.norm
      ).integrable_of_hasCompactSupport (φ.property.2.norm.mul_left (f := fun v => C * ‖v‖))
  · filter_upwards with x
    exact (continuous_eval_const x |>.mul continuous_const).continuousOn

theorem test_combine {ι : Type} [Fintype ι] (b : ι → ℝ) (ψ : ι → Test n) :
    ∃ φ : Test n, (∀ f : V n → ℝ, Continuous f → pair f φ = ∑ i, b i * pair f (ψ i)) ∧
      ∀ μ : Functional n, μ (kernel φ) = ∑ i, b i * μ (kernel (ψ i)) := by
  classical
  let h := fun i x => b i * (ψ i).val x
  have hcd : ContDiff ℝ ∞ (fun x => ∑ i, h i x) :=
    ContDiff.sum fun i _ => contDiff_const.mul (ψ i).property.1
  have hcs : ∀ s : Finset ι, HasCompactSupport (fun x => ∑ i ∈ s, h i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp; exact HasCompactSupport.zero
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact HasCompactSupport.add ((ψ a).property.2.mul_left (f := fun _ => b a)) ih
  let φ : Test n := ⟨_, hcd, hcs _⟩
  have he (f : V n → ℝ) (hf : Continuous f) : pair f φ = ∑ i, b i * pair f (ψ i) := by
    have hx (x : V n) : f x * φ.val x = ∑ i, b i * (f x * (ψ i).val x) := by
      change f x * (∑ i, h i x) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    unfold pair
    simp_rw [hx]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · exact fun i _ => (integrable_test f hf (ψ i)).const_mul (b i)
  refine ⟨φ, he, fun μ => ?_⟩
  have hk : kernel φ = ∑ i, b i • kernel (ψ i) := by
    ext ξ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact he (fun v => |⟪(ξ : V n), v⟫|) (continuous_const.inner continuous_id).abs
  rw [hk, map_sum]
  simp only [map_smul, smul_eq_mul]

theorem collapse_test {ι : Type} [Fintype ι] (ψ : ι → Test n) (μ : Functional n)
    (L : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ φ : Test n, (∀ f : V n → ℝ, Continuous f → pair f φ = L (fun i => pair f (ψ i))) ∧
      μ (kernel φ) = L (fun i => μ (kernel (ψ i))) := by
  classical
  let b := fun i => L (Pi.single i 1)
  have he (x : ι → ℝ) : L x = ∑ i, b i * x i := by
    have hx : (∑ i, x i • (Pi.single i 1 : ι → ℝ)) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      L x = L (∑ i, x i • (Pi.single i 1 : ι → ℝ)) := congrArg L hx.symm
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨φ, hφ, hμ⟩ := test_combine b ψ
  exact ⟨φ, fun f h => (hφ f h).trans (he _).symm, (hμ μ).trans (he _).symm⟩

theorem convex_values {ι : Type} (ψ : ι → Test n) :
    Convex ℝ ((fun f : C(V n, ℝ) => fun i => pair f (ψ i)) '' bodies m c C) := by
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ a b ha hb hs
  let k : C(V n, ℝ) := ⟨fun x => a * f x + b * g x,
    (continuous_const.mul f.continuous).add (continuous_const.mul g.continuous)⟩
  refine ⟨k, Family.mix hf hg ha hb hs, ?_⟩
  ext i
  change (∫ x, (a * f x + b * g x) * (ψ i).val x) =
    a * pair f (ψ i) + b * pair g (ψ i)
  simp_rw [add_mul, mul_assoc]
  rw [integral_add ((integrable_test _ f.continuous _).const_mul a)
    ((integrable_test _ g.continuous _).const_mul b), integral_const_mul, integral_const_mul]
  rfl

theorem assemble (μ : Functional n) (hc : 0 < c) (hC : 0 < C)
    (hh : ∀ (φ : Test n) (ε : ℝ), 0 < ε →
      ∃ f : C(V n, ℝ), f ∈ bodies m c C ∧ μ (kernel φ) < pair f φ + ε) :
    ∃ f, Family m c C f ∧ Represents μ f := by
  have hcpt : IsCompact (bodies m c C) := compact_bodies hC
  have hfin (s : Finset (Test n)) :
      (fun i : s => μ (kernel i.val)) ∈
        ((fun f : C(V n, ℝ) => fun i : s => pair f i.val) '' bodies m c C) := by
    by_contra h
    have hcont : ContinuousOn (fun f : C(V n, ℝ) => fun i : s => pair f i.val)
        (bodies m c C) := continuousOn_pi.mpr fun i => continuous_pair hc _
    obtain ⟨L, u, hL, hμ⟩ := geometric_hahn_banach_closed_point
      (convex_values fun i : s => i.val) (hcpt.image_of_continuousOn hcont).isClosed h
    obtain ⟨φ, hp, he⟩ := collapse_test (fun i : s => i.val) μ L
    rw [← he] at hμ
    obtain ⟨f, hf, hφ⟩ := hh φ _ (sub_pos.mpr hμ)
    rw [hp _ f.continuous] at hφ
    have hu := hL _ (mem_image_of_mem _ hf)
    linarith
  let B := bodies m c C
  have : CompactSpace B := isCompact_iff_compactSpace.mp hcpt
  let K := fun φ : Test n => {f : B | μ (kernel φ) = pair f.val φ}
  have hK : ∀ φ, IsClosed (K φ) := fun φ =>
    isClosed_eq continuous_const (continuousOn_iff_continuous_domRestrict.mp
      (continuous_pair (m := m) (C := C) hc φ))
  have hne (s : Finset (Test n)) : ((univ : Set B) ∩ ⋂ φ ∈ s, K φ).Nonempty := by
    obtain ⟨f, hf, he⟩ := hfin s
    exact ⟨⟨f, hf⟩, mem_univ _, mem_iInter₂.mpr fun φ hφ =>
      (congrFun he ⟨φ,hφ⟩).symm⟩
  obtain ⟨f, _, hf⟩ := isCompact_univ.inter_iInter_nonempty K hK hne
  exact ⟨f.val, f.property, fun φ => mem_iInter.mp hf φ⟩

theorem test_iff (μ : Functional n) (m : V n →ₗ[ℝ] ℝ) :
    (∃ f, IsNorm f ∧ (∀ x, x ≠ 0 → |m x| < f x) ∧ Represents μ f) ↔ Passes μ m := by
  constructor
  · rintro ⟨f, hf, hm, hrep⟩
    obtain ⟨c, C, hc, hC, h⟩ := uniform_bounds hf hm
    have hb (x) := (h.1 x).trans (h.2.1 x)
    refine ⟨c, C, hc, hb, fun φ ε hε => ?_⟩
    obtain ⟨s, hs, hl, he⟩ := models_approx hC h
    let F := fun i => model m c (s i) (hs i)
    have hF (i : ℕ) : Family m c C (F i) := model_family hc hb _ (hl i)
    have ht : Tendsto (fun i => pair (F i) φ) atTop (𝓝 (pair f φ)) := by
      refine tendsto_integral_of_dominated_convergence (μ := volume)
        (F := fun i x => F i x * φ.val x) (fun x => C * ‖x‖ * ‖φ.val x‖)
        (fun i => (integrable_test _ (hF i).cont _).aestronglyMeasurable) ?_ ?_ ?_
      · exact ((continuous_const.mul continuous_norm).mul φ.property.1.continuous.norm
          ).integrable_of_hasCompactSupport (φ.property.2.norm.mul_left (f := fun v => C * ‖v‖))
      · intro i
        filter_upwards with x
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hF i).absbound hc x) (norm_nonneg _)
      · filter_upwards with x
        exact (he x).mul tendsto_const_nhds
    obtain ⟨i, hi⟩ := (ht.eventually (lt_mem_nhds (sub_lt_self (pair f φ) hε))).exists
    exact ⟨s i, hs i, hl i, by rw [hrep]; exact sub_lt_iff_lt_add.mp hi⟩
  · rintro ⟨c, C, hc, hb, hh⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : V n)
    have hC : 0 < C := pos_of_mul_pos_left
      ((add_pos_of_nonneg_of_pos (abs_nonneg (m v))
        (mul_pos hc (norm_pos_iff.mpr hv))).trans_le (hb v)) (norm_nonneg _)
    have he (φ : Test n) (ε : ℝ) (hε : 0 < ε) :
        ∃ f : C(V n, ℝ), f ∈ bodies m c C ∧ μ (kernel φ) < pair f φ + ε := by
      obtain ⟨s, hs, hl, he⟩ := hh φ ε hε
      have h := model_family hc hb hs hl
      exact ⟨⟨_, h.cont⟩, h, he⟩
    obtain ⟨f, hf, hrep⟩ := assemble μ hc hC he
    exact ⟨f, (hf.norm hc).1, (hf.norm hc).2, hrep⟩

noncomputable def firstMoment (μ : Functional n) : V n →ₗ[ℝ] ℝ where
  toFun := moment μ
  map_add' x y := by
    unfold moment
    rw [← map_add]
    congr 1
    ext ξ
    exact inner_add_right _ _ _
  map_smul' t x := by
    unfold moment
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext ξ
    exact real_inner_smul_right _ _ _

theorem asym_iff (μ : Functional n) :
    (∃ g, Gauge g ∧ PositivePart μ g) ↔ Passes μ (moment μ) := by
  let l := firstMoment μ
  refine Iff.trans ?_ (test_iff μ l)
  constructor
  · rintro ⟨g, hg, f, hrep, he, hg'⟩
    have h (x) : g x = (f x + l x) / 2 := hg' x
    have h' (x) : f x = 2 * g x - l x := by linarith [h x]
    have hpos (x) (hx : x ≠ 0) : |l x| < f x := by
      have hneg := h (-x)
      rw [he, map_neg] at hneg
      rw [abs_lt]
      constructor <;> linarith [hg.2.1 x hx, hg.2.1 _ (neg_ne_zero.mpr hx), h x]
    refine ⟨f, ⟨⟨?_, fun x hx => (abs_nonneg _).trans_lt (hpos _ hx), ?_, ?_⟩,
      he⟩, hpos, hrep⟩
    · rw [show f = _ from funext h']
      exact (continuous_const.mul hg.1).sub l.continuous_of_finiteDimensional
    · intro x y
      rw [h', h' x, h' y, map_add]
      linarith [hg.2.2.1 x y]
    · intro t ht x
      rw [h', h' x, map_smul, smul_eq_mul, hg.2.2.2 t ht]
      ring
  · rintro ⟨f, hf, hm, hrep⟩
    let g := fun x => (f x + l x) / 2
    refine ⟨g, ⟨(hf.1.1.add l.continuous_of_finiteDimensional).div_const 2, ?_, ?_, ?_⟩,
      f, hrep, hf.2, fun _ => rfl⟩
    · intro x hx
      dsimp [g]
      linarith [(abs_lt.mp (hm x hx)).1]
    · intro x y
      dsimp [g]
      rw [map_add]
      linarith [hf.1.2.2.1 x y]
    · intro t ht x
      dsimp [g]
      rw [map_smul, smul_eq_mul, hf.1.2.2.2 t ht]
      ring

theorem asym_example : ∃ g : V 1 → ℝ, Gauge g ∧ ∀ μ, ¬ PositivePart μ g := by
  let g := fun x : V 1 => max (max |x 0| |x 1|) (2 * x 0)
  have h0 (x) : |x 0| ≤ g x := (le_max_left _ _).trans (le_max_left _ _)
  have h1 (x) : |x 1| ≤ g x := (le_max_right _ _).trans (le_max_left _ _)
  have h2 (x) : 2 * x 0 ≤ g x := le_max_right _ _
  refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold g
    fun_prop
  · intro x hx
    by_contra! hn
    apply hx
    have e0 := abs_nonpos_iff.mp ((h0 x).trans hn)
    have e1 := abs_nonpos_iff.mp ((h1 x).trans hn)
    ext i
    fin_cases i
    · exact e0
    · exact e1
  · intro x y
    exact max_le (max_le ((abs_add_le _ _).trans (add_le_add (h0 x) (h0 y)))
      ((abs_add_le _ _).trans (add_le_add (h1 x) (h1 y))))
      (show 2 * (x 0 + y 0) ≤ _ by rw [mul_add]; exact add_le_add (h2 x) (h2 y))
  · intro t ht x
    simp only [g, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht,
      mul_max_of_nonneg _ _ ht, mul_left_comm (2 : ℝ) t]
  · rintro μ ⟨f, _, he, hg⟩
    have hh (x) : firstMoment μ x = g x - g (-x) := by
      have h (y) : g y = (f y + firstMoment μ y) / 2 := hg y
      rw [h, h, he, map_neg]
      ring
    let a : V 1 := !₂[1, 0]
    let b : V 1 := !₂[0, 2]
    have h := map_add (firstMoment μ) a b
    rw [hh, hh, hh] at h
    norm_num [g, a, b] at h

theorem measure_formula (ν : Measure (S n)) [IsFiniteMeasure ν] (φ : Test n) :
    (∫ ξ, kernel φ ξ ∂ν) = pair (fun v => ∫ ξ, |⟪(ξ : V n), v⟫| ∂ν) φ := by
  let G := fun (ξ : S n) (v : V n) => |⟪(ξ : V n), v⟫| * φ.val v
  have hc : Continuous (Function.uncurry G) := by
    unfold Function.uncurry G
    exact ((continuous_fst.subtype_val.inner continuous_snd).abs).mul
      (φ.property.1.continuous.comp continuous_snd)
  have hs : HasCompactSupport (Function.uncurry G) := by
    refine HasCompactSupport.intro (isCompact_univ.prod φ.property.2) ?_
    rintro ⟨ξ, v⟩ h
    have hv : v ∉ tsupport φ.val := fun hx => h ⟨mem_univ _, hx⟩
    simp [Function.uncurry, G, image_eq_zero_of_notMem_tsupport hv]
  have hi : Integrable (Function.uncurry G) (ν.prod volume) :=
    hc.integrable_of_hasCompactSupport hs
  unfold kernel pair
  rw [integral_integral_swap hi]
  simp only [G, integral_mul_const]

end OMA.S_mo_160113

open OMA.S_mo_160113

theorem OMA.solution : type_of% @OMA.S_mo_160113.main := by
  refine ⟨fun n μ => ⟨?_, asym_iff μ⟩, asym_example, fun _ ν _ => measure_formula ν⟩
  refine Iff.trans ?_ (test_iff μ 0)
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun x hx => by simpa using hf.1.2.1 x hx, h⟩
  · rintro ⟨f, hf, _, h⟩
    exact ⟨f, hf, h⟩
