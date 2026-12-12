import OMAStatements.S_mo_335530

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal

namespace OMA.S_mo_335530

section

variable {l : ℕ → ℝ → ℝ} {a : ℕ → ℝ} {θ σ : ℝ}

/-- Only the score at the true parameter is needed on the right. -/
lemma normalized_error (hr : Regular l a θ σ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      |(k:ℝ) * (a k - θ) - σ^2 * deriv (l k) θ| ≤ ε * |σ^2 * deriv (l k) θ| := by
  let η := min (1/2:ℝ) (ε/2)
  have hη : 0 < η := by unfold η; positivity
  have hm : η ≤ 1/2 := min_le_left _ _
  have hm' : η ≤ ε/2 := min_le_right _ _
  obtain ⟨δ,hd,hinfo⟩ := hr.2.2 η hη
  filter_upwards [hinfo,hr.2.1,hr.1.eventually (Metric.ball_mem_nhds _ hd)] with k hi hk ha
  let F (z : ℝ) := σ^2 * deriv (l k) z + k * z
  have hi' (z) (hz : z ∈ Metric.ball θ δ) := hi z (by simpa [Metric.mem_ball,Real.dist_eq] using hz)
  have hF (z) (hz : z ∈ Metric.ball θ δ) :
      HasDerivAt F (σ^2 * deriv (deriv (l k)) z + k) z := by
    have hh := ((hi' z hz).1.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    simpa [F] using! (hh.hasDerivAt.const_mul (σ^2)).add ((hasDerivAt_id z).const_mul (k:ℝ))
  have hh := (convex_ball θ δ).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hF z hz).differentiableAt)
    (fun z hz => by rw [(hF z hz).deriv,Real.norm_eq_abs]; exact (hi' z hz).2)
    (Metric.mem_ball_self hd) ha
  let A := (k:ℝ) * (a k - θ)
  let B := σ^2 * deriv (l k) θ
  have hAB : |A-B| ≤ η * |A| := by
    rw [show A-B = F (a k) - F θ by unfold A B F; rw [hk.deriv_eq_zero]; ring,
      show |A| = k * ‖a k - θ‖ by simp [A,abs_mul], ← mul_assoc]
    exact hh
  have ha' : |A| ≤ 2 * |B| := by
    have htr : |A| ≤ |A-B| + |B| := by simpa using abs_add_le (A-B) B
    nlinarith [mul_le_mul_of_nonneg_right hm (abs_nonneg A)]
  exact hAB.trans ((mul_le_mul hm' ha' (abs_nonneg A) (by positivity)).trans (le_of_eq (by ring)))

end

section

variable {l : ℕ → ℝ → ℝ} {a : ℕ → ℝ} {θ σ : ℝ}

lemma prefix_bound (hr : Regular l a θ σ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, |(k:ℝ) * (a k - θ) - σ^2 * deriv (l k) θ| + |a k - θ| ≤
      C + ε * |σ^2 * deriv (l k) θ| := by
  let g := fun k : ℕ => |(k:ℝ) * (a k - θ) - σ^2 * deriv (l k) θ| + |a k - θ|
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((normalized_error hr he).and
    (hr.1.eventually (Metric.ball_mem_nhds _ zero_lt_one)))
  have h0 (k : ℕ) : 0 ≤ g k := by unfold g; positivity
  let C := ∑ k ∈ Finset.range N, g k
  have hc : 0 ≤ C := Finset.sum_nonneg fun k _ => h0 k
  refine ⟨C+1,fun k => ?_⟩
  by_cases hk : N ≤ k
  · obtain ⟨ha,hb⟩ := hN k hk
    rw [Real.dist_eq] at hb
    linarith
  · have hh : g k ≤ C := Finset.single_le_sum (f := g) (fun i _ => h0 i)
      (Finset.mem_range.mpr (not_le.mp hk))
    exact hh.trans (by linarith [mul_nonneg he.le (abs_nonneg (σ^2 * deriv (l k) θ))])

lemma size_le (n : ℕ) (t : Time) : size n t ≤ n :=
  Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) t.property.2)

lemma uniform (hr : Regular l a θ σ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : Time,
      let S := σ^2 * deriv (l (size n t)) θ / Real.sqrt n
      |t.val * Real.sqrt n * (a (size n t) - θ) - S| ≤ ε * (1 + |S|) := by
  obtain ⟨C,hC⟩ := prefix_bound hr he
  have hh : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (eventually_ge_atTop (C/ε)),hh.eventually (eventually_gt_atTop 0)]
    with n hn hn' t
  let k := size n t
  let A := a k - θ
  let B := σ^2 * deriv (l k) θ
  change |t.val * Real.sqrt n * A - B / Real.sqrt n| ≤ ε * (1 + |B / Real.sqrt n|)
  have h₁ : (k:ℝ) ≤ n * t.val := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.property.1)
  have h₂ : n * t.val < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have h₃ : |(n:ℝ) * t.val - k| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₄ : |(n:ℝ) * t.val * A - B| ≤ ε * Real.sqrt n + ε * |B| := by
    rw [show (n:ℝ) * t.val * A - B = ((n:ℝ)*t.val-k)*A + ((k:ℝ)*A-B) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hbc : |(k:ℝ)*A-B| + |A| ≤ C + ε * |B| := hC k
    linarith [mul_le_mul_of_nonneg_right h₃ (abs_nonneg A),(div_le_iff₀ he).mp hn]
  rw [show t.val * Real.sqrt n * A - B / Real.sqrt n =
      ((n:ℝ)*t.val*A-B) / Real.sqrt n by field_simp; rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring,
    abs_div,abs_div,abs_of_pos hn',div_le_iff₀ hn']
  field_simp
  linarith

end

section

variable {Ω : Type} [MeasurableSpace Ω] {F : Path → ℝ}

lemma JTest.simple (hf : JTest F) (x y : Path) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ t, |x t - y t| ≤ r) : |F x - F y| ≤ r :=
  hf.2 x y (OrderIso.refl Time) r (fun t => by simpa) h

lemma test_meas (hf : JTest F) (n : ℕ)
    {c : Time → ℝ} (hc : ∀ t, |c t| ≤ 1)
    {a : ℕ → Ω → ℝ} (ha : ∀ k, Measurable (a k)) :
    Measurable (fun ω => F (fun t => c t * a (size n t) ω)) := by
  let idx (t : Time) : Fin (n+1) := ⟨size n t,Nat.lt_succ_of_le (size_le n t)⟩
  let G := fun x : Fin (n+1) → ℝ => F fun t => c t * x (idx t)
  have hG : LipschitzWith 1 G := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm]
    apply hf.simple _ _ (norm_nonneg _)
    intro t
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc t)).trans (norm_le_pi_norm (x-y) (idx t))
  exact hG.continuous.measurable.comp
    (measurable_pi_lambda (fun ω (i : Fin (n+1)) => a i.val ω) fun i => ha i.val)

lemma mle_meas (hf : JTest F) {T : ℕ → Ω → ℝ} (hT : ∀ k, Measurable (T k)) (θ : ℝ) (n : ℕ) :
    Measurable (fun ω => F (mle T θ n ω)) := by
  unfold mle
  simp_rw [mul_assoc]
  exact test_meas hf n (c := fun t => t.val)
    (fun t => by rw [abs_of_nonneg t.property.1]; exact t.property.2)
    (a := fun k ω => Real.sqrt n * (T k ω - θ)) (fun k => by fun_prop)

lemma score_meas (hf : JTest F) {L : ℕ → Ω → ℝ → ℝ} {θ : ℝ}
    (hL : ∀ k, Measurable fun ω => deriv (L k ω) θ) (σ : ℝ) (n : ℕ) :
    Measurable (fun ω => F (score L θ σ n ω)) := by
  have h := test_meas hf n (c := fun _ => 1) (fun _ => by norm_num)
    (a := fun k ω => σ^2 * deriv (L k ω) θ / Real.sqrt n) (fun k =>
      (measurable_const.mul (hL k)).div_const _)
  unfold score
  simpa only [one_mul] using h

end

section

noncomputable def clip (R z : ℝ) : ℝ := max (1 - max (R+1-|z|) 0) 0

noncomputable def cutoff (R : ℝ) (x : Path) := ⨆ t, clip R (x t)

lemma clip_le (R z : ℝ) : clip R z ≤ 1 :=
  max_le (sub_le_self _ (le_max_right _ _)) zero_le_one

lemma clip_dist (R z w : ℝ) : |clip R z - clip R w| ≤ |z-w| := by
  unfold clip
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  exact abs_abs_sub_abs_le_abs_sub _ _

lemma clip_below (R : ℝ) (x : Path) (t : Time) : clip R (x t) ≤ cutoff R x :=
  le_ciSup (f := fun t => clip R (x t)) ⟨1,by rintro _ ⟨s,rfl⟩; exact clip_le _ _⟩ t

lemma cutoff_nonneg (R : ℝ) (x : Path) : 0 ≤ cutoff R x :=
  (le_max_right _ _).trans (clip_below R x ⟨0,le_rfl,zero_le_one⟩)

lemma cutoff_test (R : ℝ) : JTest (cutoff R) := by
  have : Nonempty Time := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  constructor
  · intro x
    rw [abs_of_nonneg (cutoff_nonneg _ _)]
    exact ciSup_le fun _ => clip_le _ _
  intro x y e r _ h
  apply abs_le.mpr
  have hd (t : Time) := (clip_dist R _ _).trans (h t)
  constructor
  · have he : cutoff R y ≤ r + cutoff R x := by
      apply ciSup_le
      intro s
      obtain ⟨t,rfl⟩ := e.surjective s
      linarith [(abs_le.mp (hd t)).1, clip_below R x t]
    linarith
  · have he : cutoff R x ≤ r + cutoff R y := by
      apply ciSup_le
      intro t
      linarith [(abs_le.mp (hd t)).2, clip_below R y (e t)]
    linarith

lemma cutoff_small {R : ℝ} {x : Path} (h : cutoff R x < 1) (t : Time) :
    |x t| ≤ R+1 := by
  by_contra! hx
  have he := clip_below R x t
  unfold clip at he
  rw [max_eq_right (show R+1-|x t| ≤ 0 by linarith), sub_zero,max_eq_left zero_le_one] at he
  exact (not_le.mpr h) he

lemma cutoff_limit {x : Path} (hx : Continuous x) :
    Tendsto (fun k : ℕ => cutoff (k:ℝ) x) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hx.continuousOn
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with k hk
  apply le_antisymm (cutoff_nonneg _ _)
  apply Real.iSup_le _ le_rfl
  intro t
  have ht : |x t| ≤ C := hC _ (mem_univ _)
  exact max_le (by linarith [le_max_left ((k:ℝ)+1-|x t|) 0]) le_rfl

end

section

def Close (x y : ℕ → Path) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t,
    |y n t - x n t| ≤ ε * (1 + |x n t|)

lemma Close.symm {x y : ℕ → Path} (h : Close x y) : Close y x := by
  intro ε he
  let a := min (1/2:ℝ) (ε/2)
  filter_upwards [h a (by unfold a; positivity)] with n hn t
  have h1 : a ≤ 1/2 := min_le_left _ _
  have h2 : a ≤ ε/2 := min_le_right _ _
  have h3 := hn t
  rw [abs_sub_comm] at h3
  have h4 : 1 + |x n t| ≤ 2 * (1 + |y n t|) := by
    nlinarith [(abs_sub_abs_le_abs_sub (x n t) (y n t)),
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + |x n t| by positivity)]
  exact h3.trans ((mul_le_mul h2 h4 (by positivity) (by positivity)).trans (le_of_eq (by ring)))

noncomputable def excess (F : Path → ℝ) (k : ℕ) (x y : Path) :=
  max (|F y - F x| - 2 * cutoff k x) 0

lemma excess_bound {F : Path → ℝ} (hf : JTest F) (k : ℕ) (x y : Path) :
    ‖excess F k x y‖ ≤ 2 := by
  unfold excess
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [abs_sub (F y) (F x),hf.1 x,hf.1 y,cutoff_nonneg k x]) (by norm_num)

lemma Close.excess_tendsto {x y : ℕ → Path} (h : Close x y)
    {F : Path → ℝ} (hf : JTest F) (k : ℕ) :
    Tendsto (fun n => excess F k (x n) (y n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ha : 0 < (k:ℝ)+2 := by positivity
  filter_upwards [h (ε/2/(k+2)) (by positivity)] with n hn
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ excess _ _ _ _ from le_max_right _ _)]
  apply max_lt _ he
  by_cases hcut : cutoff k (x n) < 1
  · have ht : |F (y n) - F (x n)| ≤ ε/2 := by
      apply hf.simple _ _ (by positivity)
      intro t
      refine (hn t).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ ha]
      nlinarith [cutoff_small hcut t]
    linarith [cutoff_nonneg k (x n)]
  · linarith [abs_sub (F (y n)) (F (x n)),hf.1 (x n),hf.1 (y n)]

end

section

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {X Y : ℕ → Ω → Path} {Z : Ω' → Path}

omit [IsProbabilityMeasure P] in
lemma excess_meas {x y : Ω → Path} {F : Path → ℝ} {k : ℕ}
    (hx : AEStronglyMeasurable (fun ω => F (x ω)) P)
    (hy : AEStronglyMeasurable (fun ω => F (y ω)) P)
    (hc : AEStronglyMeasurable (fun ω => cutoff k (x ω)) P) :
    AEStronglyMeasurable (fun ω => excess F k (x ω) (y ω)) P := by
  exact (((hy.sub hx).aemeasurable.abs.sub
    (hc.const_mul 2).aemeasurable).max aemeasurable_const).aestronglyMeasurable

lemma test_bound {x y : Ω → Path} {F : Path → ℝ} {k : ℕ}
    (hf : JTest F)
    (hx : AEStronglyMeasurable (fun ω => F (x ω)) P)
    (hy : AEStronglyMeasurable (fun ω => F (y ω)) P)
    (hc : AEStronglyMeasurable (fun ω => cutoff k (x ω)) P) :
    |(∫ ω, F (y ω) ∂P) - ∫ ω, F (x ω) ∂P| ≤
      (∫ ω, excess F k (x ω) (y ω) ∂P) + 2 * ∫ ω, cutoff k (x ω) ∂P := by
  have h1 := Integrable.of_bound hy 1 (Eventually.of_forall fun ω => hf.1 (y ω))
  have h2 := Integrable.of_bound hx 1 (Eventually.of_forall fun ω => hf.1 (x ω))
  have h3 := Integrable.of_bound hc 1 (Eventually.of_forall fun ω => (cutoff_test _).1 (x ω))
  have h4 := Integrable.of_bound (excess_meas hx hy hc) 2
    (Eventually.of_forall fun ω => excess_bound hf _ _ _)
  rw [← integral_sub h1 h2, ← integral_const_mul, ← integral_add h4 (h3.const_mul 2)]
  refine norm_integral_le_of_norm_le (f := fun ω => F (y ω) - F (x ω)) (h4.add (h3.const_mul 2)) ?_
  exact Eventually.of_forall fun ω =>
    sub_le_iff_le_add.mp (le_max_left _ _)

lemma weak_transfer (hx : WeakJ P Q X Z) (hz : ∀ᵐ ω ∂Q, Continuous (Z ω))
    (hy : ∀ F, JTest F → ∀ n, AEStronglyMeasurable (fun ω => F (Y n ω)) P)
    (h : ∀ᵐ ω ∂P, Close (fun n => X n ω) (fun n => Y n ω)) :
    WeakJ P Q Y Z := by
  intro F hf
  refine ⟨hy _ hf,(hx _ hf).2.1,?_⟩
  have hc : Tendsto (fun k : ℕ => ∫ ω, cutoff k (Z ω) ∂Q) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_dominated_convergence (μ := Q)
      (F := fun (k : ℕ) ω => cutoff k (Z ω)) (f := fun _ => 0) (fun _ => 1)
      (fun k => (hx _ (cutoff_test k)).2.1) (integrable_const _)
      (fun k => Eventually.of_forall fun ω => (cutoff_test k).1 (Z ω))
      (hz.mono fun _ hω => cutoff_limit hω)
    simpa using hh
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := (hc.eventually (gt_mem_nhds (show (0:ℝ) < ε/8 by positivity))).exists
  have hd : Tendsto (fun n => ∫ ω, excess F k (X n ω) (Y n ω) ∂P) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω => excess F k (X n ω) (Y n ω)) (f := fun _ => 0) (fun _ => 2)
      (fun n => excess_meas ((hx _ hf).1 n) (hy _ hf n) ((hx _ (cutoff_test k)).1 n))
      (integrable_const _) (fun n => Eventually.of_forall fun ω => excess_bound hf _ _ _)
      (h.mono fun _ hω => hω.excess_tendsto hf k)
    simpa using hh
  filter_upwards [hd.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity)),
    ((hx _ (cutoff_test k)).2.2.eventually (gt_mem_nhds (show
      (∫ ω, cutoff k (Z ω) ∂Q) < ε/4 by linarith))),
    Metric.tendsto_nhds.mp (hx _ hf).2.2 (ε/4) (by positivity)] with n hn hn' hn''
  rw [Real.dist_eq] at hn'' ⊢
  refine (abs_sub_le _ (∫ ω, F (X n ω) ∂P) _).trans_lt ?_
  linarith [test_bound hf ((hx _ hf).1 n) (hy _ hf n) ((hx _ (cutoff_test k)).1 n)]

end

end OMA.S_mo_335530

open OMA.S_mo_335530

theorem OMA.solution : type_of% @OMA.S_mo_335530.main := by
  intro Ω Ω' _ _ P Q _ _ L T θ σ _ hT hL hr B hb Z
  have hz : ∀ᵐ ω ∂Q, Continuous (Z ω) := by
    filter_upwards [hb.cont] with ω hω
    have hc : Continuous (fun t : Time => (⟨t.val,t.property.1⟩ : ℝ≥0)) :=
      continuous_subtype_val.subtype_mk _
    exact continuous_const.mul (hω.comp hc)
  have h : ∀ᵐ ω ∂P, Close (fun n => score L θ σ n ω) (fun n => mle T θ n ω) := by
    filter_upwards [hr] with ω hω
    exact fun _ he => OMA.S_mo_335530.uniform hω he
  exact ⟨h,fun hx => weak_transfer hx hz
      (fun _ hf n => (mle_meas hf hT θ n).aestronglyMeasurable) h,
    fun hx => weak_transfer hx hz
      (fun _ hf n => (score_meas hf hL σ n).aestronglyMeasurable)
      (h.mono fun _ hh => hh.symm)⟩
