import OMAStatements.S_mo_478543

/-!
For the strict dual inequality, integrate the slope of the cost along
the monotone matching. The remaining arguments are deterministic once
the scalar laws of large numbers hold. For equal laws the nearest
surviving red points act as barriers on either side of an arrival.
For unequal laws, an early positive fraction of the arrivals are forced
to make matches uniformly separated from the monotone graph.
-/

open OMA.S_mo_478543 MeasureTheory Set Real Filter Topology ProbabilityTheory
noncomputable section
namespace RandomTransport

variable {α : ℝ} {R B : Quantile} {u v : ℕ → ℝ} {σ : Plan}

private lemma prob : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Ioo]

private lemma inside : ∀ᵐ z ∂uniform, z ∈ Ioo (0:ℝ) 1 :=
  self_mem_ae_restrict measurableSet_Ioo

private lemma intU {g : ℝ → ℝ} (hg : Continuous g) : Integrable g uniform :=
  hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma cp (ha : 1 < α) (R B : Quantile) :
    Continuous (fun p : ℝ × ℝ => price α R B p.1 p.2) :=
  (Real.continuous_rpow_const (by linarith : 0 ≤ α)).comp
    (((R.continuous.comp continuous_fst).sub (B.continuous.comp continuous_snd)).abs)

private def slope (α x : ℝ) :=
  α * (max x 0 ^ (α-1) - max (-x) 0 ^ (α-1))

private lemma slope_c (ha : 1 < α) : Continuous (slope α) := by
  have h := Real.continuous_rpow_const (by linarith : 0 ≤ α-1)
  exact continuous_const.mul ((h.comp (continuous_id.max continuous_const)).sub
    (h.comp (continuous_id.neg.max continuous_const)))

private lemma slope_lt (ha : 1 < α) : StrictMono (slope α) := by
  intro x y h
  have hp : 0 < α-1 := by linarith
  apply mul_lt_mul_of_pos_left _ (by linarith : 0 < α)
  rw [sub_eq_add_neg, sub_eq_add_neg]
  rcases le_or_gt y 0 with hy | hy
  · refine add_lt_add_of_le_of_lt (Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max h.le le_rfl) hp.le) ?_
    apply neg_lt_neg
    apply Real.rpow_lt_rpow (le_max_right _ _) _ hp
    exact max_lt (lt_of_lt_of_le (by linarith) (le_max_left _ _))
      (lt_of_lt_of_le (by linarith) (le_max_left _ _))
  · refine add_lt_add_of_lt_of_le ?_ (neg_le_neg (Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max (neg_le_neg h.le) le_rfl) hp.le))
    exact Real.rpow_lt_rpow (le_max_right _ _) (max_lt (h.trans_le (le_max_left _ _))
      (hy.trans_le (le_max_left _ _))) hp

private lemma slope_d (ha : 1 < α) (x y : ℝ) :
    HasDerivAt (fun z : ℝ => |z-y|^α) (slope α (x-y)) x := by
  have he (r : ℝ) : slope α r = α * |r| ^ (α-2) * r := by
    have h₀ := Real.zero_rpow (show α-1 ≠ 0 by linarith)
    rcases lt_trichotomy r 0 with h | h | h
    · simp only [slope, max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le),
        abs_of_neg h, h₀]
      rw [show α-1 = α-2+1 by ring, Real.rpow_add_one (neg_ne_zero.mpr h.ne)]
      ring
    · simp [slope, h]
    · simp only [slope, max_eq_left h.le, max_eq_right (neg_nonpos.mpr h.le),
        abs_of_pos h, h₀]
      rw [show α-1 = α-2+1 by ring, Real.rpow_add_one h.ne']
      ring
  rw [he]
  simpa only [Function.comp_def, mul_one] using
    (hasDerivAt_abs_rpow (x-y) ha).comp x ((hasDerivAt_id' x).sub_const y)

private def primitive (α : ℝ) (R B : Quantile) (x : ℝ) :=
  ∫ z in (0 : ℝ)..x, slope α (z - B (R.symm z))

private lemma prim_d (ha : 1 < α) (R B : Quantile) (x : ℝ) :
    HasDerivAt (primitive α R B) (slope α (x - B (R.symm x))) x := by
  have h : Continuous fun z => slope α (z - B (R.symm z)) :=
    (slope_c ha).comp (continuous_id.sub (B.continuous.comp R.symm.continuous))
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private def left (α : ℝ) (R B : Quantile) (x : ℝ) := primitive α R B (R x)

private def right (α : ℝ) (R B : Quantile) (y : ℝ) := price α R B y y - left α R B y

private lemma left_c (ha : 1 < α) (R B : Quantile) : Continuous (left α R B) :=
  (continuous_iff_continuousAt.mpr fun x => (prim_d ha R B x).continuousAt).comp R.continuous

private lemma right_c (ha : 1 < α) (R B : Quantile) : Continuous (right α R B) :=
  ((cp ha R B).comp (continuous_id.prodMk continuous_id)).sub (left_c ha R B)

private lemma strict_price (ha : 1 < α) (R B : Quantile) {x y : ℝ} (hxy : x ≠ y) :
    left α R B x + right α R B y < price α R B x y := by
  let g := fun z : ℝ => |z-B y|^α - primitive α R B z
  have hd z : HasDerivAt g (slope α (z - B y) - slope α (z - B (R.symm z))) z :=
    (slope_d ha z (B y)).sub (prim_d ha R B z)
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun _ => (hd _).continuousAt
  suffices g (R y) < g (R x) by
    change price α R B y y - left α R B y < price α R B x y - left α R B x at this
    unfold right
    linarith
  rcases hxy.lt_or_gt with h | h
  · have hanti : StrictAntiOn g (Iic (R y)) := by
      apply strictAntiOn_of_deriv_neg (convex_Iic _) hc.continuousOn
      intro z hz
      rw [interior_Iic, mem_Iio] at hz
      have ht := R.symm.strictMono hz
      rw [R.symm_apply_apply] at ht
      rw [(hd z).deriv]
      exact sub_neg.mpr ((slope_lt ha) (sub_lt_sub_left (B.strictMono ht) _))
    exact hanti (R.strictMono h).le Set.self_mem_Iic (R.strictMono h)
  · have hmono : StrictMonoOn g (Ici (R y)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
      intro z hz
      rw [interior_Ici, mem_Ioi] at hz
      have ht := R.symm.strictMono hz
      rw [R.symm_apply_apply] at ht
      rw [(hd z).deriv]
      exact sub_pos.mpr ((slope_lt ha) (sub_lt_sub_left (B.strictMono ht) _))
    exact hmono Set.self_mem_Ici (R.strictMono h).le (R.strictMono h)

private lemma dual (ha : 1 < α) (R B : Quantile) (x y : ℝ) :
    left α R B x + right α R B y ≤ price α R B x y := by
  by_cases h : x = y
  · rw [h, right, add_sub_cancel]
  exact (strict_price ha R B h).le

private lemma exact_dual (ha : 1 < α) (R B : Quantile) :
    (∫ x, left α R B x ∂uniform) + (∫ y, right α R B y ∂uniform) = opt α R B := by
  rw [← integral_add (intU (left_c ha R B)) (intU (right_c ha R B))]
  simp [right, opt]

private lemma diagonal (ha : 1 < α) (R B : Quantile) :
    ∃ γ, coupling γ ∧ transport α R B γ = opt α R B := by
  have := prob
  let d : ℝ → ℝ × ℝ := fun t => (t,t)
  have hd : Measurable d := measurable_id.prodMk measurable_id
  refine ⟨uniform.map d, ⟨Measure.isProbabilityMeasure_map hd.aemeasurable, ?_, ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst hd]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hd]
    exact Measure.map_id
  · exact integral_map hd.aemeasurable (cp ha R B).aestronglyMeasurable

private lemma lower (ha : 1 < α) (R B : Quantile) {γ : Measure (ℝ × ℝ)} (h : coupling γ) :
    opt α R B ≤ transport α R B γ := by
  have := h.1
  have h₁ : MeasurePreserving Prod.fst γ uniform := ⟨measurable_fst,h.2.1⟩
  have h₂ : MeasurePreserving Prod.snd γ uniform := ⟨measurable_snd,h.2.2⟩
  have hi : Integrable (fun p : ℝ × ℝ => price α R B p.1 p.2) γ := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1) |>.prod
      (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
        (cp ha R B).continuousOn
    refine (integrable_const C).mono' (cp ha R B).aestronglyMeasurable ?_
    filter_upwards [h₁.quasiMeasurePreserving.ae inside, h₂.quasiMeasurePreserving.ae inside]
      with p hp hq
    exact hC p ⟨Ioo_subset_Icc_self hp, Ioo_subset_Icc_self hq⟩
  rw [← exact_dual ha R B]
  have hl := h₁.integrable_comp_of_integrable (intU (left_c ha R B))
  have hr := h₂.integrable_comp_of_integrable (intU (right_c ha R B))
  calc
    _ = (∫ p, left α R B p.1 ∂γ) + (∫ p, right α R B p.2 ∂γ) := by
      congr 1
      · rw [← h.2.1]
        exact integral_map measurable_fst.aemeasurable (left_c ha R B).aestronglyMeasurable
      · rw [← h.2.2]
        exact integral_map measurable_snd.aemeasurable (right_c ha R B).aestronglyMeasurable
    _ ≤ _ := by
      erw [← integral_add hl hr]
      exact integral_mono (hl.add hr) hi fun p => dual ha R B p.1 p.2

end RandomTransport
end

noncomputable section
namespace RandomTransport

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {U : ℕ → Ω → ℝ} {u : ℕ → ℝ}

private lemma scalar (h : stream P U) (g : ℝ → ℝ) (hg : Measurable g) (hi : Integrable g uniform) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, g (U i ω)) / (n:ℝ))
      atTop (𝓝 (∫ t, g t ∂uniform)) := by
  have hm (i : ℕ) : MeasurePreserving (U i) P uniform := ⟨(h.1 i).1,(h.1 i).2⟩
  have hid (i) : IdentDistrib (U i) (U 0) P P :=
    ⟨(hm i).measurable.aemeasurable, (hm 0).measurable.aemeasurable,
      (hm i).map_eq.trans (hm 0).map_eq.symm⟩
  have H := strong_law_ae_real (fun i => g ∘ U i)
    ((hm 0).integrable_comp_of_integrable hi)
    (fun i j hij => (h.2 i j hij).comp hg hg) (fun i => (hid i).comp hg)
  rw [← (hm 0).map_eq, integral_map (hm 0).measurable.aemeasurable hg.aestronglyMeasurable]
  exact H

private def cnt (u : ℕ → ℝ) (n : ℕ) (l r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, if l < u i ∧ u i < r then (1:ℝ) else 0

private def balanced (u : ℕ → ℝ) : Prop :=
  (∀ i, u i ∈ Ioo (0:ℝ) 1) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 →
      (r-l-ε) * n ≤ cnt u n l r ∧ cnt u n l r ≤ (r-l+ε) * n

private def cdf (u : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range n, if u i < x then (1:ℝ) else 0

private def Lower (u : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range n, if u i ≤ x then (1:ℝ) else 0

private lemma at_cut (h : stream P U) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n => cdf (fun i => U i ω) n x / n) atTop (𝓝 x) ∧
      Tendsto (fun n => Lower (fun i => U i ω) n x / n) atTop (𝓝 x) := by
  have := prob
  have H := scalar h ((Ioo 0 x).indicator 1)
    (measurable_const.indicator measurableSet_Ioo) ((integrable_const _).indicator measurableSet_Ioo)
  have hs : Ioo 0 x ⊆ Ioo 0 1 := Ioo_subset_Ioo le_rfl hx.2
  rw [integral_indicator_one measurableSet_Ioo, uniform, measureReal_restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr hs, Real.volume_real_Ioo, sub_zero, max_eq_left hx.1] at H
  have hv : ∀ᵐ ω ∂P, ∀ i, U i ω ∈ Ioo 0 1 ∧ U i ω ≠ x := by
    apply ae_all_iff.mpr
    intro i
    have hm : MeasurePreserving (U i) P uniform := ⟨(h.1 i).1,(h.1 i).2⟩
    have hn : ∀ᵐ t ∂uniform, t ≠ x := by
      unfold uniform
      apply ae_restrict_of_ae
      simp [ae_iff]
    exact hm.quasiMeasurePreserving.ae (inside.and hn)
  filter_upwards [hv,H] with ω hω hlim
  have he (i) : (Ioo 0 x).indicator (1 : ℝ → ℝ) (U i ω) =
      if U i ω < x then (1:ℝ) else 0 := by
    simp [Set.indicator, (hω i).1.1]
  have he' (i) : (U i ω ≤ x) = (U i ω < x) := propext ⟨fun hle => hle.lt_of_ne (hω i).2, fun hlt => hlt.le⟩
  simp_rw [he] at hlim
  simp only [Lower, cdf, he']
  exact ⟨hlim,hlim⟩

private lemma cdf_mono (u : ℕ → ℝ) (n : ℕ) {x y : ℝ} (h : x ≤ y) :
    cdf u n x ≤ cdf u n y ∧ Lower u n x ≤ Lower u n y := by
  constructor <;> apply Finset.sum_le_sum <;> intro i _ <;> split_ifs <;> linarith

private lemma cnt_eq (u : ℕ → ℝ) (n : ℕ) {l r : ℝ} (hn : l < r) :
    cnt u n l r = cdf u n r - Lower u n l := by
  rw [cnt,cdf,Lower,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> grind

-- Uniformity in the endpoints is essential, since they will be chosen
-- after the sample is known. Sandwich by neighboring rational grid points.
private lemma good (h : stream P U) : ∀ᵐ ω ∂P, balanced (fun i => U i ω) := by
  have hi : ∀ᵐ ω ∂P, ∀ i, U i ω ∈ Ioo (0:ℝ) 1 := by
    apply ae_all_iff.mpr
    intro i
    have hm : MeasurePreserving (U i) P uniform := ⟨(h.1 i).1,(h.1 i).2⟩
    exact hm.quasiMeasurePreserving.ae inside
  have hgrid : ∀ᵐ ω ∂P, ∀ d j : ℕ, (j:ℝ) / d ∈ Icc (0:ℝ) 1 →
      Tendsto (fun n => cdf (fun i => U i ω) n (j/d) / n) atTop (𝓝 (j/d : ℝ)) ∧
      Tendsto (fun n => Lower (fun i => U i ω) n (j/d) / n) atTop (𝓝 (j/d : ℝ)) := by
    apply ae_all_iff.mpr
    intro d
    apply ae_all_iff.mpr
    intro j
    by_cases hx : (j:ℝ) / d ∈ Icc (0:ℝ) 1
    · exact (at_cut h hx).mono fun _ hh _ => hh
    · exact Eventually.of_forall fun _ H => (hx H).elim
  filter_upwards [hi,hgrid] with ω hω hG
  refine ⟨hω, fun ε hε => ?_⟩
  let a := fun i => U i ω
  obtain ⟨d,hd⟩ := exists_nat_gt (4/ε)
  have hd' : 0 < (d:ℝ) := lt_trans (by positivity) hd
  have hstep : 1 < (ε/4) * d := by
    have := (div_lt_iff₀ hε).mp hd
    nlinarith
  have hg : ∀ᶠ n in atTop, ∀ j : Fin (d+1),
      ((j.val:ℝ) / d - ε/4) * n ≤ cdf a n (j.val / d) ∧
      Lower a n (j.val / d) ≤ ((j.val:ℝ) / d + ε/4) * n := by
    apply eventually_all.mpr
    intro j
    have hj : (j.val:ℝ) / d ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one hd').mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩
    obtain ⟨hc,hl⟩ := hG d j.val hj
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_order.mp hc).1 _ (sub_lt_self _ (by positivity : 0 < ε/4)),
      (tendsto_order.mp hl).2 _ (lt_add_of_pos_right _ (by positivity : 0 < ε/4))]
      with n hn h₁ h₂
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    exact ⟨((lt_div_iff₀ hn').mp h₁).le, ((div_lt_iff₀ hn').mp h₂).le⟩
  filter_upwards [hg] with n hcut
  have H (x) (hx : x ∈ Icc (0:ℝ) 1) :
      (x-ε/2) * n ≤ cdf a n x ∧ Lower a n x ≤ (x+ε/2) * n := by
    rcases hx.2.eq_or_lt with he | hl
    · subst x
      simp only [cdf, Lower, a, (hω _).2, (hω _).2.le, if_true, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
      constructor <;> nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
    let j := ⌊x*d⌋₊
    have hp : 0 ≤ x * d := mul_nonneg hx.1 hd'.le
    have hj : j < d := (Nat.floor_lt hp).mpr (by nlinarith)
    have h₁ : (j:ℝ)/d ≤ x := (div_le_iff₀ hd').mpr (Nat.floor_le hp)
    have h₂ : x ≤ ((j+1:ℕ):ℝ)/d := (le_div_iff₀ hd').mpr
      (by push_cast; exact (Nat.lt_floor_add_one (x*d)).le)
    constructor
    · refine le_trans ?_ (((hcut ⟨j,by omega⟩).1).trans (cdf_mono a n h₁).1)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
      change x - ε/2 ≤ (j:ℝ) / d - ε/4
      have h₃ : x - ε/4 ≤ (j:ℝ) / d := (le_div_iff₀ hd').mpr
        (by have := (le_div_iff₀ hd').mp h₂; push_cast at this; nlinarith)
      linarith
    · refine le_trans ((cdf_mono a n h₂).2.trans (hcut ⟨j+1,by omega⟩).2) ?_
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
      change ((j+1:ℕ):ℝ) / d + ε/4 ≤ x + ε/2
      have h₃ : ((j+1:ℕ):ℝ) / d ≤ x + ε/4 := (div_le_iff₀ hd').mpr
        (by have := (div_le_iff₀ hd').mp h₁; push_cast; nlinarith)
      linarith
  intro l r hl hlr hr
  rcases hlr.eq_or_lt with he | hlt
  · subst r
    have hc : cnt a n l l = 0 := Finset.sum_eq_zero fun i _ =>
      if_neg fun h' => (not_lt.mpr h'.1.le) h'.2
    change _ ≤ cnt a n l l ∧ cnt a n l l ≤ _
    rw [hc]
    constructor <;> nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
  have aux (x) : cdf a n x ≤ Lower a n x := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> linarith
  change _ ≤ cnt a n l r ∧ cnt a n l r ≤ _
  rw [cnt_eq a n hlt]
  obtain ⟨h₁,h₂⟩ := H l ⟨hl,hlr.trans hr⟩
  obtain ⟨h₃,h₄⟩ := H r ⟨hl.trans hlr,hr⟩
  constructor <;> linarith [aux l,aux r]

end RandomTransport
end

noncomputable section
namespace RandomTransport

variable {α : ℝ} {R B : Quantile} {u v : ℕ → ℝ} {σ : Plan} {i k n : ℕ}

private lemma plan_exists (R B : Quantile) (u v : ℕ → ℝ) : ∃ σ, greedy R B u v σ := by
  classical
  have h (s : Finset ℕ) (k : ℕ) : ∃ f : ℕ → ℕ,
      BijOn f (Ico k (k+s.card)) ↑s ∧
      ∀ i j : ℕ, k ≤ i → i ≤ j → j < k+s.card →
        |R (u (f i)) - B (v i)| ≤ |R (u (f j)) - B (v i)| := by
    induction s using Finset.strongInductionOn generalizing k with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with he | hs
      · subst s
        refine ⟨id, ?_, ?_⟩
        · simp
        · simp only [Finset.card_empty]; intros; omega
      obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image s (fun x => |R (u x) - B (v k)|) hs
      obtain ⟨f,hf,hfg⟩ := ih (s.erase x) (Finset.erase_ssubset hx) (k+1)
      have he : k+1+(s.erase x).card = k+s.card := by
        rw [Finset.card_erase_of_mem hx]
        have := Finset.card_pos.mpr hs
        omega
      rw [he] at hf hfg
      have hmem (i : ℕ) (hi : i ∈ Ico k (k+s.card)) (hne : i ≠ k) : f i ≠ x ∧ f i ∈ s :=
        Finset.mem_erase.mp (hf.mapsTo ⟨by have := hi.1; omega, hi.2⟩)
      let g := fun i => if i = k then x else f i
      refine ⟨g, ⟨?_,?_,?_⟩, ?_⟩
      · intro i hi
        by_cases hi' : i = k
        · simpa only [Finset.mem_coe,g,hi',if_true] using hx
        · simpa only [Finset.mem_coe,g, if_neg hi'] using (hmem i hi hi').2
      · intro i hi j hj hij
        have h₁ := hi.1
        have h₂ := hj.1
        unfold g at hij
        split_ifs at hij with hi' hj' hj'
        · exact hi'.trans hj'.symm
        · exact ((hmem j hj hj').1 hij.symm).elim
        · exact ((hmem i hi hi').1 hij).elim
        · exact hf.injOn ⟨by omega,hi.2⟩ ⟨by omega,hj.2⟩ hij
      · intro y hy
        by_cases hy' : y = x
        · exact ⟨k, ⟨le_rfl, by have := Finset.card_pos.mpr hs; omega⟩, by simp [g,hy']⟩
        obtain ⟨i,hi,heq⟩ := hf.surjOn (show y ∈ (↑(s.erase x) : Set ℕ) from
          Finset.mem_erase.mpr ⟨hy',hy⟩)
        have hi' : k+1 ≤ i := hi.1
        exact ⟨i, ⟨by omega, hi.2⟩, by simp [g, show i ≠ k by omega, heq]⟩
      · intro i j hi hij hj
        rcases hi.eq_or_lt with heq | hi'
        · subst i
          simp only [g, if_true]
          by_cases hj' : j = k
          · simp [hj']
          · rw [if_neg hj']
            exact hmin _ (hmem j ⟨hij,hj⟩ hj').2
        · simp only [g, if_neg hi'.ne', if_neg (hi'.trans_le hij).ne']
          exact hfg i j hi' hij hj
  choose σ hσ hg using fun n => h (Finset.range n) 0
  refine ⟨σ, fun n => ⟨?_,fun i j hij hj => hg n i j (Nat.zero_le _) hij (by simpa)⟩⟩
  simpa only [Finset.coe_range, Finset.card_range, zero_add, show Ico (0:ℕ) n = Iio n by ext; simp] using hσ n

private lemma reindex (h : greedy R B u v σ) (n : ℕ) (g : ℝ → ℝ) :
    ∑ i ∈ Finset.range n, g (u (σ n i)) = ∑ i ∈ Finset.range n, g (u i) := by
  have H : BijOn (σ n) ↑(Finset.range n) ↑(Finset.range n) := by
    rw [Finset.coe_range]
    exact (h n).1
  exact Finset.sum_nbij (σ n) (fun _ h' => H.mapsTo h') H.injOn H.surjOn (fun _ _ => rfl)

private lemma cnt_perm (h : greedy R B u v σ) (n : ℕ) (l r : ℝ) :
    cnt u n l r = cnt (fun i => u (σ n i)) n l r :=
  (reindex h n (fun y => if l < y ∧ y < r then 1 else 0)).symm

private lemma cnt_le {l r : ℝ} (h : i ≤ n)
    (hin : ∀ j, i ≤ j → j < n → ¬(l < u j ∧ u j < r)) :
    cnt u n l r = cnt u i l r := by
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro j hj hij
  exact if_neg (hin j (not_lt.mp (mt Finset.mem_range.mpr hij)) (Finset.mem_range.mp hj))

private lemma cnt_top (u : ℕ → ℝ) (i : ℕ) (l r : ℝ) : cnt u i l r ≤ i := by
  calc
    _ ≤ ∑ _ ∈ Finset.range i, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      split <;> norm_num
    _ = _ := by simp

-- For a prefix of length k, a gap (l,r) between remaining points
-- could consume only blue arrivals from the gap itself. The end gaps
-- use 0 and 1 as sentinels.
private lemma barrier (he : EqOn R B (Icc 0 1)) (hu : balanced u) (hv : balanced v)
    (h : greedy R B u v σ) (hk : k < n) :
    ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧ cnt u n l r ≤ cnt v k l r ∧
      ∃ j, k ≤ j ∧ j < n ∧ |u (σ n j) - v i| ≤ r-l := by
  classical
  let w := fun j => u (σ n j)
  let T := (Finset.Ico k n).image w
  let L := insert (0 : ℝ) (T.filter (· ≤ v i))
  let D := insert (1 : ℝ) (T.filter (v i ≤ ·))
  have hL : L.Nonempty := Finset.insert_nonempty _ _
  have hD : D.Nonempty := Finset.insert_nonempty _ _
  let l := L.max' hL
  let r := D.min' hD
  have h₀ : 0 ≤ l := L.le_max' _ (Finset.mem_insert_self _ _)
  have h₁ : r ≤ 1 := D.min'_le _ (Finset.mem_insert_self _ _)
  have h₂ : l ≤ v i := L.max'_le _ _ (by
    intro x hx
    rcases Finset.mem_insert.mp hx with h' | h'
    · exact h'.trans_le (hv.1 i).1.le
    · exact (Finset.mem_filter.mp h').2)
  have h₃ : v i ≤ r := D.le_min' _ _ (by
    intro x hx
    rcases Finset.mem_insert.mp hx with h' | h'
    · exact (hv.1 i).2.le.trans_eq h'.symm
    · exact (Finset.mem_filter.mp h').2)
  have hmem (j) (hj : k ≤ j) (hj' : j < n) : w j ∈ T :=
    Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj,hj'⟩, rfl⟩
  have hout (j) (hj : k ≤ j) (hj' : j < n) : w j ≤ l ∨ r ≤ w j := by
    rcases le_total (w j) (v i) with h' | h'
    · exact Or.inl (L.le_max' _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨hmem j hj hj',h'⟩)))
    · exact Or.inr (D.min'_le _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨hmem j hj hj',h'⟩)))
  have landmark {a : ℝ} (ha : a ∈ T) :
      ∃ j, k ≤ j ∧ j < n ∧ w j = a := by
    obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp ha
    exact ⟨j,(Finset.mem_Ico.mp hj).1,(Finset.mem_Ico.mp hj).2,heq⟩
  have hl : l = 0 ∨ l ∈ T :=
    (Finset.mem_insert.mp (L.max'_mem hL)).imp_right fun h' => (Finset.mem_filter.mp h').1
  have hr : r = 1 ∨ r ∈ T :=
    (Finset.mem_insert.mp (D.min'_mem hD)).imp_right fun h' => (Finset.mem_filter.mp h').1
  refine ⟨l,r,h₀,h₂.trans h₃,h₁,?_,?_⟩
  · rw [cnt_perm h, cnt_le hk.le (fun j hj hj' => by
      change ¬(l < w j ∧ w j < r)
      rcases hout j hj hj' with h' | h' <;> grind)]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    split
    · rename_i hjin
      change l < w j ∧ w j < r at hjin
      have hvj : R (v j) = B (v j) := he (Ioo_subset_Icc_self (hv.1 j))
      have near {a : ℝ} (ha : a ∈ T) : |R (w j) - R (v j)| ≤ |R a - R (v j)| := by
        obtain ⟨s,hs,hs',heq⟩ := landmark ha
        rw [← heq,hvj]
        exact (h n).2 j s (hj'.le.trans hs) hs'
      have hleft : l < v j := by
        by_contra! hh
        rcases hl with h' | h'
        · linarith [(hv.1 j).1]
        have H := near h'
        have H₀ := R.monotone hh
        have H₁ := R.strictMono hjin.1
        rw [abs_of_nonneg (sub_nonneg.mpr (H₀.trans H₁.le)),
          abs_of_nonneg (sub_nonneg.mpr H₀)] at H
        linarith
      have hright : v j < r := by
        by_contra! hh
        rcases hr with h' | h'
        · linarith [(hv.1 j).2]
        have H := near h'
        have H₀ := R.monotone hh
        have H₁ := R.strictMono hjin.2
        rw [abs_of_nonpos (sub_nonpos.mpr (H₁.le.trans H₀)),
          abs_of_nonpos (sub_nonpos.mpr H₀)] at H
        linarith
      rw [if_pos (And.intro hleft hright)]
    · split <;> norm_num
  · have hsome : l ∈ T ∨ r ∈ T := by
      rcases hout k le_rfl hk with h' | h'
      · exact Or.inl (hl.resolve_left (by
          have hpos : 0 < w k := (hu.1 _).1
          linarith))
      · exact Or.inr (hr.resolve_left (by
          have hlt : w k < 1 := (hu.1 _).2
          linarith))
    rcases hsome with ha | ha
    · obtain ⟨j,hj,hj',heq⟩ := landmark ha
      refine ⟨j,hj,hj',?_⟩
      change |w j - v i| ≤ _
      rw [abs_le]; constructor <;> linarith
    · obtain ⟨j,hj,hj',heq⟩ := landmark ha
      refine ⟨j,hj,hj',?_⟩
      change |w j - v i| ≤ _
      rw [abs_le]; constructor <;> linarith

end RandomTransport
end

noncomputable section
namespace RandomTransport

variable {α : ℝ} {R B : Quantile} {u v : ℕ → ℝ} {σ : Plan} {i k n : ℕ} {q : ℝ}

private def cutoff (q : ℝ) (n : ℕ) := ⌊q * n⌋₊

private lemma cut_top (hq : 0 < q) : Tendsto (cutoff q) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hq)

private lemma cut_le (hq : 0 < q) (n : ℕ) : (cutoff q n : ℝ) ≤ q * n :=
  Nat.floor_le (by positivity)

private lemma cut_lt (hq : 0 < q) (hq' : q < 1) (hn : 0 < n) : cutoff q n < n :=
  (Nat.floor_lt (by positivity : 0 ≤ q*(n:ℝ))).mpr
    (mul_lt_of_lt_one_left (by positivity) hq')

private lemma small_price (ha : 1 < α) (he : EqOn R B (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |x-y| < δ → price α R B x y < ε := by
  have hu := (isCompact_Icc (a := (0:ℝ)) (b := 1) |>.prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).uniformContinuousOn_of_continuous
      (cp ha R B).continuousOn
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ,hδ,fun x hx y hy hxy => ?_⟩
  have h₀ : price α R B y y = 0 := by
    simp [price,he hy,Real.zero_rpow (show α ≠ 0 by linarith)]
  have h₁ : dist (x,y) (y,y) < δ := by
    simpa [Prod.dist_eq,Real.dist_eq,hδ] using And.intro hxy hδ
  have h₂ : dist (price α R B x y) (price α R B y y) < ε :=
    H (x,y) ⟨hx,hy⟩ (y,y) ⟨hy,hy⟩ h₁
  rw [h₀, Real.dist_eq, sub_zero] at h₂
  exact (le_abs_self _).trans_lt h₂

-- At any fixed positive fraction before the end, the red mesh goes
-- to zero uniformly. Any remaining interval longer than δ would have
-- contained more red points than all arrivals there up to the cutoff.
private lemma early (ha : 1 < α) (he : EqOn R B (Icc 0 1)) (hu : balanced u) (hv : balanced v)
    (h : greedy R B u v σ) (hq : 0 < q) (hq' : q < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i < cutoff q n, price α R B (u (σ n i)) (v i) ≤ ε := by
  obtain ⟨δ,hδ,hs⟩ := small_price ha he hε
  let η := (1-q)*δ/4
  have hη : 0 < η := by unfold η; exact div_pos (mul_pos (sub_pos.mpr hq') hδ) (by norm_num)
  filter_upwards [hu.2 _ hη, (cut_top hq).eventually (hv.2 _ hη), eventually_gt_atTop 0]
    with n hr hb hn
  intro i hi
  have hkn := cut_lt hq hq' hn
  obtain ⟨l,r,hl,hlr,hrr,hcnt,j,hj,hjn,hnear⟩ := barrier (i := i) he hu hv h hkn
  have hgap : r-l < δ := by
    have h₁ := (hr l r hl hlr hrr).1
    have h₂ := (hb l r hl hlr hrr).2
    have h₃ : (r-l-η) * (n:ℝ) ≤ (r-l+η) * (q*n) :=
      h₁.trans (hcnt.trans (h₂.trans (mul_le_mul_of_nonneg_left (cut_le hq n)
        (by linarith))))
    rw [← mul_assoc] at h₃
    have h₄ := le_of_mul_le_mul_right h₃ (by positivity)
    by_contra! hδ'
    have h₅ := mul_le_mul_of_nonneg_left hδ' (sub_nonneg.mpr hq'.le)
    have h₆ := mul_le_mul_of_nonneg_right hq'.le hη.le
    unfold η at *
    linarith
  exact (Real.rpow_le_rpow (abs_nonneg _) ((h n).2 i j (hi.le.trans hj) hjn)
    (by linarith : 0 ≤ α)).trans (hs _ (Ioo_subset_Icc_self (hu.1 _)) _
      (Ioo_subset_Icc_self (hv.1 _)) (hnear.trans_lt hgap)).le

private lemma equal_laws (ha : 1 < α) (he : EqOn R B (Icc 0 1)) (hu : balanced u) (hv : balanced v)
    (h : greedy R B u v σ) : Tendsto (rnd α R B u v σ) atTop (𝓝 (opt α R B)) := by
  have ho : opt α R B = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [inside] with x hx
    simp [price, he (Ioo_subset_Icc_self hx), Real.zero_rpow (show α ≠ 0 by linarith)]
  rw [ho]
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1) |>.prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
      (cp ha R B).continuousOn
  let M := max C 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let τ := min (1/2) (ε / (8*M))
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hτ : τ * M ≤ ε/8 := by
    have H : τ * (8*M) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  have hq := sub_pos.mpr ht'
  have hq' := sub_lt_self (1:ℝ) ht
  filter_upwards [early ha he hu hv h hq hq' (by positivity : 0 < ε/2),
    eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.const_mul_atTop ht).eventually
      (eventually_ge_atTop 1)] with n hcost hn hbig
  let k := cutoff (1-τ) n
  have hkn : k ≤ n := (cut_lt hq hq' hn).le
  have htail : ((n-k:ℕ) : ℝ) ≤ 2 * τ * n := by
    rw [Nat.cast_sub hkn]
    have hfl : (1-τ) * n < (k:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  let g := fun i => price α R B (u (σ n i)) (v i)
  have h₀ (i) : 0 ≤ g i := Real.rpow_nonneg (abs_nonneg _) _
  have h₁ (i) : g i ≤ M := by
    have h' : ‖g i‖ ≤ C := hC (u (σ n i),v i)
      ⟨Ioo_subset_Icc_self (hu.1 _),Ioo_subset_Icc_self (hv.1 _)⟩
    exact (le_abs_self _).trans (h'.trans (le_max_left _ _))
  have hfront : ∑ i ∈ Finset.range k, g i ≤ (n:ℝ) * (ε/2) := by
    have H := Finset.sum_le_card_nsmul (Finset.range k) g (ε/2) (fun i hi =>
      hcost i (Finset.mem_range.mp hi))
    rw [Finset.card_range, nsmul_eq_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) (by positivity))
  have hend : ∑ i ∈ Finset.Ico k n, g i ≤ ε/4 * n := by
    have H := Finset.sum_le_card_nsmul (Finset.Ico k n) g M (fun i _ => h₁ i)
    rw [Nat.card_Ico, nsmul_eq_mul] at H
    exact H.trans ((mul_le_mul_of_nonneg_right htail hM.le).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg n)]))
  rw [Real.dist_eq, sub_zero]
  change |(∑ i ∈ Finset.range n, g i) / (n:ℝ)| < ε
  rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => h₀ i) (Nat.cast_nonneg n))]
  rw [div_lt_iff₀ (by positivity), ← Finset.sum_range_add_sum_Ico g hkn]
  nlinarith [show (0:ℝ) < n by exact_mod_cast hn]

end RandomTransport
end

noncomputable section
namespace RandomTransport

variable {α : ℝ} {R B : Quantile} {u v : ℕ → ℝ} {σ : Plan} {i k n : ℕ} {q : ℝ}

private lemma example_pair (hne : ¬EqOn R B (Icc 0 1)) :
    ∃ x ∈ Ioo (0:ℝ) 1, ∃ y ∈ Ioo (0:ℝ) 1, |R x - B y| < |R y - B y| := by
  have h : ∃ y ∈ Ioo (0:ℝ) 1, R y ≠ B y := by
    by_contra! H
    have he : EqOn R B (Ioo 0 1) := fun _ hx => H _ hx
    apply hne
    simpa only [closure_Ioo zero_ne_one] using he.closure R.continuous B.continuous
  obtain ⟨y,hy,hy'⟩ := h
  rcases hy'.lt_or_gt with ht | ht
  · have hh : y < R.symm (B y) := by
      simpa using R.symm.strictMono ht
    obtain ⟨x,h₁,h₂⟩ := exists_between (lt_min hy.2 hh)
    have h₃ := R.strictMono (lt_of_lt_of_le h₂ (min_le_right _ _))
    rw [R.apply_symm_apply] at h₃
    refine ⟨x,⟨hy.1.trans h₁,h₂.trans_le (min_le_left _ _)⟩,y,hy,?_⟩
    rw [abs_of_neg (sub_neg.mpr h₃), abs_of_neg (sub_neg.mpr ht)]
    linarith [R.strictMono h₁]
  · have hh : R.symm (B y) < y := by
      simpa using R.symm.strictMono ht
    obtain ⟨x,h₁,h₂⟩ := exists_between (max_lt hy.1 hh)
    have h₃ := R.strictMono (lt_of_le_of_lt (le_max_right _ _) h₁)
    rw [R.apply_symm_apply] at h₃
    refine ⟨x,⟨lt_of_le_of_lt (le_max_left _ _) h₁,h₂.trans hy.2⟩,y,hy,?_⟩
    rw [abs_of_pos (sub_pos.mpr h₃),abs_of_pos (sub_pos.mpr ht)]
    linarith [R.strictMono h₂]

private lemma box {x : ℝ} {S : Set ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hs : S ∈ 𝓝 x) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ Icc a b ⊆ S := by
  obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hx.1 hlr.1)
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hx.2 hlr.2)
  refine ⟨a,b,(le_max_left _ _).trans_lt ha,ha'.trans hb,hb'.trans_le (min_le_left _ _),?_⟩
  exact fun _ h => hsub ⟨((le_max_right _ _).trans_lt ha).trans_le h.1,
    h.2.trans_lt (hb'.trans_le (min_le_right _ _))⟩

-- An interval of red points is strictly preferable to the monotone
-- target for every blue point in another interval. Compactness makes
-- the resulting dual gap uniform, even if a still better red is chosen.
private lemma mismatch (ha : 1 < α) (hne : ¬EqOn R B (Icc 0 1)) :
    ∃ a b c d η : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ 0 < c ∧ c < d ∧ d < 1 ∧ 0 < η ∧
    ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, ∀ z ∈ Icc (0:ℝ) 1, |R z - B y| ≤ |R x - B y| →
      left α R B z + right α R B y + η ≤ price α R B z y := by
  obtain ⟨x,hx,y,hy,hxy⟩ := example_pair hne
  let S := {p : ℝ × ℝ | |R p.1 - B p.2| < |R p.2 - B p.2|}
  have hS : S ∈ 𝓝 (x,y) :=
    (isOpen_lt ((R.continuous.comp continuous_fst).sub (B.continuous.comp continuous_snd)).abs
      ((R.continuous.comp continuous_snd).sub (B.continuous.comp continuous_snd)).abs).mem_nhds hxy
  obtain ⟨T,hT,U,hU,hTU⟩ := mem_nhds_prod_iff.mp hS
  obtain ⟨a,b,ha₁,ha₂,hb,hsub⟩ := box hx hT
  obtain ⟨c,d,hc₁,hc₂,hd,hsub'⟩ := box hy hU
  let K := (Icc a b ×ˢ Icc c d ×ˢ Icc (0:ℝ) 1) ∩
    {p | |R p.2.2 - B p.2.1| ≤ |R p.1 - B p.2.1|}
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (isClosed_le ((R.continuous.comp continuous_snd.snd).sub
      (B.continuous.comp continuous_snd.fst)).abs ((R.continuous.comp continuous_fst).sub
      (B.continuous.comp continuous_snd.fst)).abs)
  have hn : K.Nonempty := ⟨(a,c,a), ⟨⟨le_rfl,ha₂.le⟩,⟨le_rfl,hc₂.le⟩,
    ha₁.le,ha₂.le.trans hb.le⟩,by simp⟩
  let g := fun p : ℝ × ℝ × ℝ =>
    price α R B p.2.2 p.2.1 - (left α R B p.2.2 + right α R B p.2.1)
  have hg : Continuous g :=
    ((cp ha R B).comp (continuous_snd.snd.prodMk continuous_snd.fst)).sub
      (((left_c ha R B).comp continuous_snd.snd).add
        ((right_c ha R B).comp continuous_snd.fst))
  obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hn hg.continuousOn
  have hne' : p.2.2 ≠ p.2.1 := by
    have H : |R p.1 - B p.2.1| < |R p.2.1 - B p.2.1| :=
      hTU (show (p.1,p.2.1) ∈ T ×ˢ U from ⟨hsub hp.1.1,hsub' hp.1.2.1⟩)
    intro he
    have hle : |R p.2.2 - B p.2.1| ≤ |R p.1 - B p.2.1| := hp.2
    rw [he] at hle
    exact not_lt.mpr hle H
  refine ⟨a,b,c,d,g p,ha₁,ha₂,hb,hc₁,hc₂,hd,sub_pos.mpr (strict_price ha R B hne'),?_⟩
  intro x' hx' y' hy' z hz hz'
  have H : g p ≤ g (x',y',z) :=
    hmin (show (x',y',z) ∈ K from ⟨⟨Ioo_subset_Icc_self hx',Ioo_subset_Icc_self hy',hz⟩,hz'⟩)
  exact add_le_of_le_sub_left H

private lemma available (h : greedy R B u v σ) {a b : ℝ} (hk : k ≤ n)
    (hlen : (k:ℝ) < cnt u n a b) :
    ∃ j, k ≤ j ∧ j < n ∧ u (σ n j) ∈ Ioo a b := by
  by_contra hno
  rw [cnt_perm h, cnt_le hk (fun j hj hj' hm => hno ⟨j,hj,hj',hm⟩)] at hlen
  exact not_lt.mpr (cnt_top _ _ _ _) hlen

private def average (u : ℕ → ℝ) (g : ℝ → ℝ) (n : ℕ) :=
  (∑ i ∈ Finset.range n, g (u i)) / (n:ℝ)

private lemma extra (ha : 1 < α) (h : greedy R B u v σ) {c d η : ℝ} (hk : k ≤ n)
    (him : ∀ i < k, v i ∈ Ioo c d → left α R B (u (σ n i)) + right α R B (v i) + η ≤
      price α R B (u (σ n i)) (v i)) :
    average u (left α R B) n + average v (right α R B) n + cnt v k c d * η / n ≤
      rnd α R B u v σ n := by
  let gain := fun i => price α R B (u (σ n i)) (v i) -
    (left α R B (u (σ n i)) + right α R B (v i))
  have h₁ : cnt v k c d * η ≤ ∑ i ∈ Finset.range n, gain i := by
    rw [cnt,Finset.sum_mul]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := gain)
      (Finset.range_mono hk) (fun i _ _ => sub_nonneg.mpr (dual ha _ _ _ _)))
    apply Finset.sum_le_sum
    intro i hi
    split
    · rename_i hh
      rw [one_mul]
      exact le_sub_iff_add_le'.mpr (him i (Finset.mem_range.mp hi) hh)
    · rw [zero_mul]
      exact sub_nonneg.mpr (dual ha _ _ _ _)
  unfold gain at h₁
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, reindex h] at h₁
  rw [average, average, rnd, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

end RandomTransport
end

noncomputable section
namespace RandomTransport

variable {α : ℝ} {R B : Quantile} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {U V : ℕ → Ω → ℝ}

private lemma unequal_laws (ha : 1 < α) (hne : ¬EqOn R B (Icc 0 1)) (hu : stream P U) (hv : stream P V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ ω ∂P, ∀ σ,
      greedy R B (fun i => U i ω) (fun i => V i ω) σ →
      ∀ᶠ n in atTop, opt α R B + δ ≤ rnd α R B (fun i => U i ω) (fun i => V i ω) σ n := by
  obtain ⟨a,b,c,d,η,ha₀,hab,hb,hc,hcd,hd,hη,hgap⟩ := mismatch ha hne
  let q := (b-a)/4
  let w := (d-c)/2
  have hq : 0 < q := by unfold q; linarith
  have hq' : q < 1 := by unfold q; linarith
  have hw : 0 < w := by unfold w; linarith
  let δ := w * (q/2) * η / 2
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [good hu,good hv,scalar hu _ (left_c ha R B).measurable (intU (left_c ha R B)),
    scalar hv _ (right_c ha R B).measurable (intU (right_c ha R B))] with ω hU hV hL hR
  let u := fun i => U i ω
  let v := fun i => V i ω
  have hav : Tendsto (fun n => average u (left α R B) n + average v (right α R B) n)
      atTop (𝓝 (opt α R B)) := by
    rw [← exact_dual ha R B]
    exact hL.add hR
  intro σ h
  filter_upwards [hU.2 q hq, (cut_top hq).eventually (hV.2 w hw), eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hq).eventually (eventually_ge_atTop 2),
    (tendsto_order.mp hav).1 _ (sub_lt_self _ hδ)] with n hr hb' hn hn' hdual
  let k := cutoff q n
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hkn : k ≤ n := (cut_lt hq hq' hn).le
  have hk : (q/2) * n ≤ k := by
    have hfloor : q*n < (k:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hred : (k:ℝ) < cnt u n a b := by
    have hq₂ : q < b-a-q := by unfold q; linarith
    exact ((cut_le hq n).trans_lt (mul_lt_mul_of_pos_right hq₂ hn₀)).trans_le
      (hr a b ha₀.le hab.le hb.le).1
  obtain ⟨j,hj,hjn,hj'⟩ := available h hkn hred
  have hble : w * ((q/2)*n) ≤ cnt v k c d := by
    have H : d-c-w = w := by unfold w; ring
    exact (mul_le_mul_of_nonneg_left hk hw.le).trans
      (by have hcnt := (hb' c d hc.le hcd.le hd.le).1; rw [H] at hcnt; exact hcnt)
  have hmore : 2*δ ≤ cnt v k c d * η / n := by
    rw [le_div_iff₀ hn₀]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hble hη.le)
    unfold δ
    exact le_of_eq (by ring)
  have he := extra (c := c) (d := d) (η := η) ha h hkn (fun i hi hvi =>
    hgap _ hj' _ hvi _ (Ioo_subset_Icc_self (hU.1 _)) ((h n).2 i j (hi.le.trans hj) hjn))
  change opt α R B + δ ≤ rnd α R B u v σ n
  exact le_trans (by linarith only [hdual,hmore]) he

end RandomTransport
end

open RandomTransport

theorem OMA.solution : type_of% @OMA.S_mo_478543.main := by
  intro α ha R B
  refine ⟨diagonal ha R B,fun _ h => lower ha R B h,plan_exists R B,?_⟩
  intro Ω _ P _ U V hU hV
  refine ⟨?_,fun hne => unequal_laws ha hne hU hV⟩
  intro he
  filter_upwards [good hU, good hV] with ω hu hv
  exact fun _ h => equal_laws ha he hu hv h

