import OMAStatements.S_mo_222101

/-!
# Averaged outer perimeter for all planar lattices

Source https://mathoverflow.net/questions/222101 (Alexey Ustinov)

We use Victor Kleptsyn's disk interpretation in his answer at
https://mathoverflow.net/a/221638. For the pointwise distortion conjecture
see Edelsbrunner, Garber, Ghafari, Heiss, Saghafian and Wintraecken,
*Brillouin Zones of Integer Lattices and Their Perturbations*, §4.3 and
open question 2. We obtain the proposed constant for short-window means.

The key summation counts each line element just once, at its rank.
The sum through n is consequently the sum of bisector chord lengths
in the n-nearest region. Slice *all* the chords by the same signed
arclength parameter t. Their number at a slice is trapped between two
quadratic profiles in t, using bounded fundamental cells twice.
Integration gives a cubic leading term in the equal-area radius with
only quadratic error.
-/

namespace ChordSum
open MeasureTheory Metric Filter Real OMA.S_mo_222101
open scoped ENNReal Pointwise Topology
noncomputable section

theorem bisector_sq {w : ℂ} (hw : w ≠ 0) (t : ℝ) :
    ‖bisector w t‖^2 = ‖w‖^2/4 + t^2 := by
  rw [bisector,norm_mul,mul_pow,Complex.sq_norm ((2:ℂ)⁻¹ + _),Complex.normSq_apply]
  simp
  have hp := norm_pos_iff.mpr hw
  field_simp
  ring

theorem signed_arclength {w : ℂ} (hw : w ≠ 0) (s t : ℝ) :
    dist (bisector w s) (bisector w t) = dist s t := by
  rw [dist_eq_norm,dist_eq_norm,bisector,bisector,← mul_sub,add_sub_add_left_eq_sub,
    ← mul_sub,← Complex.ofReal_sub,← sub_div,norm_mul,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real,norm_div,Real.norm_of_nonneg (norm_nonneg w)]
  have hp := norm_pos_iff.mpr hw
  field_simp

theorem equidistant (w : ℂ) (t : ℝ) :
    dist (bisector w t) w = ‖bisector w t‖ := by
  rw [dist_eq_norm,bisector,show ∀ a : ℂ, w*a-w=w*(a-1) by intro a; ring,norm_mul,norm_mul]
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp
  ring

variable (L : Submodule ℤ ℂ) [DiscreteTopology L]

def sites (z : ℂ) (r : ℝ) := {w : L | dist (w:ℂ) z < r}
def N (z : ℂ) (r : ℝ) := (sites L z r).ncard

theorem sites_finite (z : ℂ) (r : ℝ) : (sites L z r).Finite := by
  have hf : (ball z r ∩ (L:Set ℂ)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_ball (by
        have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
        exact @AddSubgroup.isClosed_of_discrete _ _ _ _ _ L.toAddSubgroup this)
  exact Set.Finite.of_injOn (t := ball z r ∩ (L:Set ℂ)) (f := fun w : L => (w:ℂ))
    (fun w hw => ⟨hw,w.property⟩) Subtype.val_injective.injOn hf

theorem rank_open (j : ℕ) : IsOpen {z | j ≤ closer L z} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hd := sites_finite L z ‖z‖
  have h : ∀ᶠ y in 𝓝 z, sites L z ‖z‖ ⊆ sites L y ‖y‖ := by
    apply hd.eventually_all.mpr
    intro w hw
    exact ((continuous_const.dist continuous_id).continuousAt.eventually_lt
      continuous_norm.continuousAt hw)
  exact h.mono fun y hy => (show j ≤ closer L z from hz).trans
    (Set.ncard_le_ncard hy (sites_finite L y ‖y‖))

def edge (L : Submodule ℤ ℂ) (j : ℕ) (w : L) :=
  {t : ℝ | w ≠ 0 ∧ closer L (bisector w t) = j}

def chord (n : ℕ) (w : L) := {t : ℝ | w ≠ 0 ∧ closer L (bisector w t) < n}

theorem measurable_chord (n : ℕ) (w : L) : MeasurableSet (chord L n w) := by
  by_cases h : w = 0
  · simp [chord,h]
  · have hc : Continuous (bisector (w:ℂ)) := by unfold bisector; fun_prop
    have ht := ((rank_open L n).preimage hc).measurableSet.compl
    simpa [chord,h,Set.preimage_ofPred_eq,Set.compl_ofPred] using ht

theorem measurable_edge (j : ℕ) (w : L) : MeasurableSet (edge L j w) := by
  have he : edge L j w = chord L (j+1) w \ chord L j w := by
    ext t
    simp only [edge,chord,Set.mem_ofPred_eq,Set.mem_sdiff]
    grind
  rw [he]
  exact (measurable_chord ..).diff (measurable_chord ..)

def cumulative (n : ℕ) := ∑ j ∈ Finset.range n, outer L j

theorem line_sum (n : ℕ) (w : L) :
    (∑ j ∈ Finset.range n, volume (edge L j w)) = volume (chord L n w) := by
  have hd : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun j => edge L j w) := by
    intro i _ j _ h
    apply Set.disjoint_left.mpr
    exact fun t hi hj => h (hi.2.symm.trans hj.2)
  rw [← measure_biUnion_finset hd (fun _ _ => measurable_edge ..)]
  congr 1
  ext t
  simp only [Set.mem_iUnion,Finset.mem_range,edge,chord,Set.mem_ofPred_eq]
  exact ⟨fun ⟨j,hj,h₀,he⟩ => ⟨h₀,he.symm ▸ hj⟩,fun h => ⟨_,h.2,h.1,rfl⟩⟩

def slice (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑' w : L, (chord L n w).indicator (1 : ℝ → ℝ≥0∞) t

variable [IsZLattice ℝ L]


omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem cast_ne {L : Submodule ℤ ℂ} {w : L} (h : w ≠ 0) : (w:ℂ) ≠ 0 :=
  fun he => h (Subtype.ext he)

end

/-! ## Covering the topological boundary by bisectors -/

noncomputable section

theorem dist_diff (w a z : ℂ) :
    dist (w*a) (w*z)^2 - ‖w*z‖^2 =
      ‖w‖^2 * (a.re^2+a.im^2-2*(a.re*z.re+a.im*z.im)) := by
  rw [dist_eq_norm,← mul_sub,norm_mul,norm_mul,mul_pow,mul_pow,
    Complex.sq_norm (a-z),Complex.sq_norm z,Complex.normSq_apply,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im]
  ring

theorem other_tie {w v : ℂ} (hw : w ≠ 0) {t : ℝ}
    (h : dist v (bisector w t) = ‖bisector w t‖) :
    (v/w).re^2 + (v/w).im^2 - (v/w).re - 2*(v/w).im*(t/‖w‖) = 0 := by
  have he := dist_diff w (v/w) ((2:ℂ)⁻¹ + Complex.I * ((t/‖w‖:ℝ):ℂ))
  rw [mul_div_cancel₀ v hw,← bisector,h,sub_self] at he
  have ht := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr hw))
  simp at ht
  linarith

theorem tie_unique {w v : ℂ} (hw : w ≠ 0) (hv : v ≠ 0) (hne : v ≠ w) :
    Set.Subsingleton {t : ℝ | dist v (bisector w t) = ‖bisector w t‖} := by
  intro s hs t ht
  have he := other_tie (v := v) (t := s) hw hs
  have hf := other_tie (v := v) (t := t) hw ht
  have hi : (v/w).im ≠ 0 := by
    intro hz
    have hq : (v/w).re * ((v/w).re-1) = 0 := by rw [hz] at he; linarith
    rcases mul_eq_zero.mp hq with h|h
    · exact div_ne_zero hv hw (Complex.ext h hz)
    · exact hne ((div_eq_one_iff_eq hw).mp (Complex.ext (sub_eq_zero.mp h) hz))
  apply (div_left_inj' (norm_ne_zero_iff.mpr hw)).mp
  apply mul_left_cancel₀ hi
  linarith

theorem parametrize {w z : ℂ} (hw : w ≠ 0) (h : dist w z = ‖z‖) :
    ∃ t, z = bisector w t := by
  have he := dist_diff w 1 (z/w)
  rw [mul_one,mul_div_cancel₀ z hw,h,sub_self] at he
  have ht := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr hw))
  simp at ht
  refine ⟨(z/w).im * ‖w‖,?_⟩
  rw [bisector,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hw),mul_comm w,← div_eq_iff hw]
  apply Complex.ext <;> simp
  linarith

theorem nearer {w : ℂ} (hw : w ≠ 0) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    dist w (bisector w t + w*s) < ‖bisector w t + w*s‖ := by
  rw [bisector,← mul_add]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [← sub_neg]
  have ht := dist_diff w 1 ((2:ℂ)⁻¹ + Complex.I * ((t/‖w‖:ℝ):ℂ) + s)
  rw [mul_one] at ht
  rw [ht]
  apply mul_neg_of_pos_of_neg (sq_pos_of_pos (norm_pos_iff.mpr hw))
  simp
  linarith

variable {L : Submodule ℤ ℂ} [DiscreteTopology L]

theorem domain_closed (L : Submodule ℤ ℂ) [DiscreteTopology L] (j : ℕ) :
    IsClosed (domain L j) := by
  have h := (rank_open L (j+1)).isClosed_compl
  simpa [domain,Set.compl_ofPred,Nat.lt_succ_iff] using h

theorem nearby (z : ℂ) {T : Set L}
    (h : ∀ u : L, u ≠ 0 → dist (u:ℂ) z ≤ ‖z‖ → u ∈ T) :
    ∀ᶠ y in 𝓝 z, sites L y ‖y‖ ⊆ T := by
  have he : ∀ᶠ y in 𝓝 z, ∀ u ∈ sites L z (‖z‖+2),
      u ≠ 0 → u ∉ T → ‖y‖ < dist (u:ℂ) y := by
    apply (sites_finite ..).eventually_all.mpr
    intro u _
    by_cases hu : u = 0
    · simp [hu]
    by_cases ht : u ∈ T
    · simp [ht]
    have hz : ‖z‖ < dist (u:ℂ) z := lt_of_not_ge fun hl => ht (h u hu hl)
    filter_upwards [continuous_norm.continuousAt.eventually_lt
      (continuous_const.dist continuous_id).continuousAt hz] with y hy _ _
    exact hy
  filter_upwards [he,ball_mem_nhds z (show (0:ℝ) < 1 by norm_num)] with y hy hb
  intro u hu
  have hl : dist (u:ℂ) y < ‖y‖ := hu
  have hn : u ≠ 0 := by intro h; simp [h] at hl
  have hr := mem_ball.mp hb
  have ht : u ∈ sites L z (‖z‖+2) := by
    change dist (u:ℂ) z < _
    have hm := norm_le_norm_add_norm_sub z y
    rw [← dist_eq_norm,dist_comm] at hm
    linarith [dist_triangle (u:ℂ) y z]
  exact by_contra fun hu => (hy u ht hn hu).not_ge hl.le

theorem covers (j : ℕ) {z : ℂ} (hz : z ∈ frontier (domain L j)) :
    ∃ (w : L) (t : ℝ), t ∈ arc L j w ∧ z = bisector w t := by
  have hl : closer L z ≤ j := (domain_closed ..).frontier_subset hz
  by_cases h : ∃ w : L, w ≠ 0 ∧ dist (w:ℂ) z = ‖z‖
  · obtain ⟨w,hw,he⟩ := h
    obtain ⟨t,ht⟩ := parametrize (cast_ne hw) he
    exact ⟨w,t,⟨hw,ht ▸ hz⟩,ht⟩
  · rw [(domain_closed L j).frontier_eq] at hz
    apply (hz.2 _).elim
    rw [mem_interior_iff_mem_nhds]
    have hs := nearby (L := L) z (T := sites L z ‖z‖) fun u hu hk =>
      lt_of_le_of_ne hk (fun he => h ⟨u,hu,he⟩)
    exact hs.mono fun _ hy => (Set.ncard_le_ncard hy (sites_finite ..)).trans hl

end

/-! ## Identification of lengths away from multiple ties -/

noncomputable section
variable {L : Submodule ℤ ℂ} [DiscreteTopology L] {w : L} {t : ℝ} {j : ℕ}

theorem from_edge (h : t ∈ edge L j w) : t ∈ arc L j w := by
  let z := bisector (w:ℂ) t
  have hj : closer L z = j := h.2
  have hw := cast_ne h.1
  have he : w ∉ sites L z ‖z‖ := by
    change ¬ dist (w:ℂ) z < ‖z‖
    rw [dist_comm,equidistant]
    exact lt_irrefl _
  refine ⟨h.1,?_⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hj.le,?_⟩
  let g : ℝ → ℂ := fun s => z + (w:ℂ)*s
  have hg : Tendsto g (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous g := by unfold g; fun_prop
    simpa [g] using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply mem_closure_of_tendsto hg
  have hs : ∀ᶠ s in 𝓝[>] 0, ∀ u ∈ sites L z ‖z‖, u ∈ sites L (g s) ‖g s‖ := by
    apply (sites_finite ..).eventually_all.mpr
    intro u hu
    exact ((tendsto_const_nhds.dist hg).eventually_lt hg.norm hu)
  filter_upwards [hs,self_mem_nhdsWithin] with s hs hp
  have hl : insert w (sites L z ‖z‖) ⊆ sites L (g s) ‖g s‖ :=
    Set.insert_subset (nearer hw t hp) (fun _ hu => hs _ hu)
  have hu := Set.ncard_le_ncard hl (sites_finite ..)
  rw [Set.ncard_insert_of_notMem he (sites_finite ..)] at hu
  change closer L z + 1 ≤ closer L (g s) at hu
  exact not_le_of_gt (hj ▸ hu : j < closer L (g s))

theorem from_arc (h : t ∈ arc L j w)
    (ht : ∀ u : L, u ≠ 0 → u ≠ w →
      dist (u:ℂ) (bisector w t) ≠ ‖bisector w t‖) : t ∈ edge L j w := by
  let z := bisector (w:ℂ) t
  have hz : z ∈ frontier (domain L j) := h.2
  have hj : closer L z ≤ j := (domain_closed ..).frontier_subset hz
  refine ⟨h.1,le_antisymm hj ?_⟩
  by_contra! hl
  rw [(domain_closed L j).frontier_eq] at hz
  apply hz.2
  rw [mem_interior_iff_mem_nhds]
  have hs : ∀ u : L, u ≠ 0 → dist (u:ℂ) z ≤ ‖z‖ → u ∈ insert w (sites L z ‖z‖) := by
    intro u hu hd
    by_cases he : u = w
    · exact Set.mem_insert_iff.mpr (Or.inl he)
    · exact Set.mem_insert_iff.mpr (Or.inr (lt_of_le_of_ne hd (ht u hu he)))
  filter_upwards [nearby z hs] with y hy
  exact (Set.ncard_le_ncard hy ((sites_finite ..).insert w)).trans
    ((Set.ncard_insert_le ..).trans hl)

variable [IsZLattice ℝ L]

theorem arc_measure (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] (j : ℕ) (w : L) :
    volume (arc L j w) = volume (edge L j w) := by
  by_cases hw : w = 0
  · simp [hw,arc,edge]
  let bad := ⋃ u : L, {t : ℝ | u ≠ 0 ∧ u ≠ w ∧ dist (u:ℂ) (bisector w t) = ‖bisector w t‖}
  have hb : bad.Countable := by
    apply Set.countable_iUnion
    intro u
    apply Set.Subsingleton.countable
    intro s hs t ht
    exact tie_unique (cast_ne hw) (cast_ne hs.1)
      (fun he => hs.2.1 (Subtype.ext he)) hs.2.2 ht.2.2
  have hv : ∀ᵐ t : ℝ, t ∉ bad := by
    rw [ae_iff]
    simpa using hb.measure_zero volume
  apply measure_congr
  filter_upwards [hv] with t ht
  exact propext ⟨fun h => from_arc h (fun u hu he hv =>
    ht (Set.mem_iUnion.mpr ⟨u,hu,he,hv⟩)),from_edge⟩

end

/-! ## Slicing the union of the edges -/

noncomputable section

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]

theorem slice_integral (n : ℕ) : cumulative L n = ∫⁻ t, slice L n t := by
  unfold slice cumulative outer
  simp_rw [arc_measure]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
    lintegral_tsum (f := fun w : L => (chord L n w).indicator (1 : ℝ → ℝ≥0∞))
      (fun w => (measurable_one.indicator (measurable_chord L n w)).aemeasurable)]
  exact tsum_congr fun w => (line_sum L n w).trans
    (lintegral_indicator_one (measurable_chord ..)).symm

end

/-! ## Uniform disk estimates from a bounded fundamental domain -/

noncomputable section

variable (L : Submodule ℤ ℂ) [DiscreteTopology L]

theorem count_volume (z : ℂ) (r : ℝ) (v : ℝ≥0∞) :
    (N L z r : ℝ≥0∞) * v = ∑' w : L, (sites L z r).indicator (fun _ => v) w := by
  classical
  have hs := sites_finite L z r
  rw [N,Set.ncard_eq_toFinset_card _ hs,tsum_eq_sum (s := hs.toFinset)]
  · symm
    calc
      _ = ∑ _ ∈ hs.toFinset, v :=
        Finset.sum_congr rfl fun _ h => Set.indicator_of_mem (hs.mem_toFinset.mp h) _
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  · intro w hw
    exact Set.indicator_of_notMem (mt hs.mem_toFinset.mpr hw) _

omit [DiscreteTopology L] in
theorem cell_bound {F : Set ℂ} {B : ℝ} (hb : F ⊆ closedBall 0 B)
    {w : L} {x : ℂ} (hx : x ∈ w +ᵥ F) : dist x (w:ℂ) ≤ B := by
  obtain ⟨y,hy,rfl⟩ := Set.mem_vadd_set.mp hx
  have ht := mem_closedBall.mp (hb hy)
  change dist ((w:ℂ) + y) w ≤ B
  simpa using ht

variable [IsZLattice ℝ L]

theorem scale_pos : 0 < scale L :=
  Real.sqrt_pos_of_pos (div_pos (ZLattice.covolume_pos L) Real.pi_pos)

theorem upper_area {F : Set ℂ} {B : ℝ} (hf : IsAddFundamentalDomain L F volume)
    (hb : F ⊆ closedBall 0 B) (z : ℂ) (r : ℝ) :
    (N L z r : ℝ≥0∞) * volume F ≤ volume (ball z (r+B)) := by
  have : VAddInvariantMeasure L ℂ volume := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup ℂ volume)
  rw [count_volume,hf.measure_eq_tsum' (ball z (r+B))]
  apply ENNReal.tsum_le_tsum
  intro w
  by_cases h : w ∈ sites L z r
  · rw [Set.indicator_of_mem h,← measure_vadd volume w F]
    apply measure_mono
    intro x hx
    have ht : dist (w:ℂ) z < r := h
    exact ⟨mem_ball.mpr (by linarith [dist_triangle x (w:ℂ) z,cell_bound L hb hx]),hx⟩
  · rw [Set.indicator_of_notMem h]
    exact bot_le

theorem lower_area {F : Set ℂ} {B : ℝ} (hf : IsAddFundamentalDomain L F volume)
    (hb : F ⊆ closedBall 0 B) (z : ℂ) (r : ℝ) :
    volume (ball z (r-B)) ≤ (N L z r : ℝ≥0∞) * volume F := by
  have : VAddInvariantMeasure L ℂ volume := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup ℂ volume)
  rw [count_volume,hf.measure_eq_tsum']
  apply ENNReal.tsum_le_tsum
  intro w
  by_cases h : w ∈ sites L z r
  · rw [Set.indicator_of_mem h,← measure_vadd volume w F]
    exact measure_mono Set.inter_subset_right
  · have ht : ball z (r-B) ∩ (w +ᵥ F) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply h
      change dist (w:ℂ) z < r
      linarith [dist_triangle_left (w:ℂ) z x,cell_bound L hb hx.2,mem_ball.mp hx.1]
    rw [ht,measure_empty]
    exact bot_le

def Estimate (B : ℝ) : Prop :=
  0 < B ∧ ∀ (z : ℂ) (r : ℝ), 0 ≤ r →
    N L z r * (scale L)^2 ≤ (r+B)^2 ∧
    (B ≤ r → (r-B)^2 ≤ N L z r * (scale L)^2)

theorem estimate : ∃ B, Estimate L B := by
  let b := Module.Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hf : IsAddFundamentalDomain L F volume := ZLattice.isAddFundamentalDomain b _
  have hb : Bornology.IsBounded F := ZSpan.fundamentalDomain_isBounded _
  obtain ⟨d,hd⟩ := hb.subset_closedBall 0
  let B := max 1 d
  have h : F ⊆ closedBall 0 B := hd.trans (closedBall_subset_closedBall (le_max_right ..))
  have hp : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  have he : scale L ^ 2 * π = (volume F).toReal := by
    rw [scale,Real.sq_sqrt (div_pos (ZLattice.covolume_pos L volume) Real.pi_pos).le,
      div_mul_cancel₀ _ Real.pi_ne_zero,ZLattice.covolume_eq_measure_fundamentalDomain L volume hf]
    rfl
  refine ⟨B,hp,?_⟩
  intro z r hr
  constructor
  · have hv := ENNReal.toReal_mono measure_ball_ne_top (upper_area L hf h z r)
    rw [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_natCast,← he,
      ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),
      ENNReal.coe_toReal,NNReal.coe_real_pi,← mul_assoc] at hv
    exact le_of_mul_le_mul_right hv Real.pi_pos
  · intro ht
    have hv := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hb.measure_lt_top.ne)
      (lower_area L hf h z r)
    rw [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht),ENNReal.coe_toReal,NNReal.coe_real_pi,
      ENNReal.toReal_mul,ENNReal.toReal_natCast,← he,← mul_assoc] at hv
    exact le_of_mul_le_mul_right hv Real.pi_pos

end

/-! ## Comparison of slices with lattice-point counts -/

noncomputable section
variable {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]
variable {n : ℕ} {B r t : ℝ} {z : ℂ}

def radius (L : Submodule ℤ ℂ) (n : ℕ) := scale L * √(n:ℝ)

theorem rad_nn (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] (n : ℕ) : 0 ≤ radius L n :=
  mul_nonneg (scale_pos L).le (Real.sqrt_nonneg _)

theorem rad_sq (L : Submodule ℤ ℂ) (n : ℕ) : radius L n ^ 2 = n * scale L ^ 2 := by
  rw [radius,mul_pow,Real.sq_sqrt (by positivity),mul_comm]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem rank_small (h : Estimate L B) (hz : ‖z‖ + B < radius L n) :
    closer L z < n := by
  have ht : (‖z‖+B)^2 < radius L n ^ 2 := by
    have hb := h.1
    gcongr
  rw [rad_sq] at ht
  have hv := (h.2 z ‖z‖ (norm_nonneg _)).1.trans_lt ht
  have hl := lt_of_mul_lt_mul_right hv (sq_nonneg _)
  change N L z ‖z‖ < n
  exact_mod_cast hl

theorem rank_large (h : Estimate L B) (hz : closer L z < n) :
    ‖z‖ < radius L n + B := by
  have hr := rad_nn L n
  by_cases ht : B ≤ ‖z‖
  · have he : (N L z ‖z‖:ℝ) < n := by exact_mod_cast (show N L z ‖z‖ < n from hz)
    have hl := (h.2 z ‖z‖ (norm_nonneg _)).2 ht
    have hv := hl.trans_lt (mul_lt_mul_of_pos_right he (sq_pos_of_pos (scale_pos L)))
    rw [← rad_sq] at hv
    nlinarith
  · linarith

theorem active (h : Estimate L B) {w : L} (ht : t ∈ chord L n w) :
    ‖(w:ℂ)‖^2/4+t^2 < (radius L n+B)^2 := by
  rw [← bisector_sq (cast_ne ht.1)]
  exact pow_lt_pow_left₀ (rank_large h ht.2) (norm_nonneg _) (by decide)

theorem dormant (h : Estimate L B) (ht : radius L n + B ≤ |t|) : slice L n t = 0 := by
  apply ENNReal.tsum_eq_zero.mpr
  intro w
  apply Set.indicator_of_notMem
  intro hm
  have hb := h.1
  have hv := active h hm
  nlinarith [rad_nn L n,sq_abs t,sq_nonneg ‖(w:ℂ)‖]

theorem upper_slice (h : Estimate L B) :
    slice L n t ≤ (N L 0 (2*√((radius L n+B)^2-t^2)) : ℝ≥0∞) := by
  rw [← mul_one (N L 0 _ : ℝ≥0∞),count_volume]
  apply ENNReal.tsum_le_tsum
  intro w
  by_cases ht : t ∈ chord L n w
  · have he := active h ht
    have hd : ‖(w:ℂ)‖/2 < √((radius L n+B)^2-t^2) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith)
    have hs : w ∈ sites L 0 (2*√((radius L n+B)^2-t^2)) := by
      change dist (w:ℂ) 0 < _
      rw [dist_zero_right]
      linarith
    rw [Set.indicator_of_mem ht,Set.indicator_of_mem hs]
    exact le_rfl
  · rw [Set.indicator_of_notMem ht]
    exact bot_le

def zeroLine (r : ℝ) := (Set.Ioo (-r) r).indicator (1 : ℝ → ℝ≥0∞)

omit [IsZLattice ℝ L] in
theorem lower_slice (h : Estimate L B) (ht : |t| < radius L n - B) :
    (N L 0 (2*√((radius L n-B)^2-t^2)) : ℝ≥0∞) ≤
      zeroLine (radius L n) t + slice L n t := by
  have ht' : t ∈ Set.Ioo (-radius L n) (radius L n) := abs_lt.mp (by linarith [h.1])
  rw [← mul_one (N L 0 _ : ℝ≥0∞),count_volume,ENNReal.tsum_eq_add_tsum_ite (0:L)]
  apply add_le_add
  · rw [zeroLine,Set.indicator_of_mem ht']
    exact Set.indicator_le_self _ _ _
  · apply ENNReal.tsum_le_tsum
    intro w
    split_ifs with hw
    · exact bot_le
    by_cases hs : w ∈ sites L 0 (2*√((radius L n-B)^2-t^2))
    · have hx : ‖(w:ℂ)‖ < 2*√((radius L n-B)^2-t^2) := by
        simpa [sites] using hs
      have hg : 0 < radius L n - B := (abs_nonneg _).trans_lt ht
      have hy : 0 ≤ (radius L n-B)^2-t^2 := by nlinarith [sq_abs t,abs_nonneg t]
      have ht₁ : ‖bisector (w:ℂ) t‖^2 < (radius L n-B)^2 := by
        rw [bisector_sq (cast_ne hw)]
        nlinarith [Real.sq_sqrt hy,norm_nonneg (w:ℂ)]
      have hl : t ∈ chord L n w :=
        ⟨hw,rank_small h (by nlinarith [norm_nonneg (bisector (w:ℂ) t)])⟩
      rw [Set.indicator_of_mem hs,Set.indicator_of_mem hl]
      exact le_rfl
    · rw [Set.indicator_of_notMem hs]
      exact bot_le

end

/-! ## Quadratic profiles for the slices -/

noncomputable section
variable {a r t B : ℝ}

def profile (a r t : ℝ) := ENNReal.ofReal (4 / a^2 * (r^2-t^2))

theorem vanish (a : ℝ) (hr : 0 ≤ r) (ht : r ≤ |t|) : profile a r t = 0 := by
  apply ENNReal.ofReal_eq_zero.mpr
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  nlinarith [sq_abs t]

theorem chord_hi (hb : 0 < B) (hr : 0 ≤ r) (ht : |t| < r+B) :
    (2*√((r+B)^2-t^2)+B)^2 ≤ 4*((r+2*B)^2-t^2) := by
  have hx : 0 ≤ (r+B)^2-t^2 := by nlinarith [sq_abs t,abs_nonneg t]
  have hy : √((r+B)^2-t^2) ≤ r+B :=
    Real.sqrt_le_iff.mpr ⟨by positivity,sub_le_self _ (sq_nonneg _)⟩
  nlinarith [Real.sq_sqrt hx,mul_le_mul_of_nonneg_right hy hb.le]

theorem chord_lo (hb : 0 < B) (ht : |t| < r-2*B) :
    B ≤ 2*√((r-B)^2-t^2) ∧
      4*((r-2*B)^2-t^2) ≤ (2*√((r-B)^2-t^2)-B)^2 := by
  have ha := abs_nonneg t
  have hr : 2*B ≤ r := by linarith
  have hx : B^2 ≤ (r-B)^2-t^2 := by
    nlinarith [sq_abs t,mul_le_mul_of_nonneg_right hr hb.le]
  have hy : √((r-B)^2-t^2) ≤ r-B :=
    Real.sqrt_le_iff.mpr ⟨by linarith,sub_le_self _ (sq_nonneg _)⟩
  have hd := (Real.le_sqrt hb.le ((sq_nonneg _).trans hx)).mpr hx
  constructor
  · linarith
  · nlinarith [Real.sq_sqrt ((sq_nonneg _).trans hx),mul_le_mul_of_nonneg_right hy hb.le,
      mul_le_mul_of_nonneg_right hr hb.le]

variable {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]

theorem profile_hi (h : Estimate L B) (n : ℕ) (t : ℝ) :
    slice L n t ≤ profile (scale L) (radius L n + 2*B) t := by
  by_cases ht : |t| < radius L n+B
  · have hp := scale_pos L
    let d := 2*√((radius L n+B)^2-t^2)
    have hn := (h.2 0 d (by unfold d; positivity)).1
    have hl := hn.trans (chord_hi h.1 (rad_nn L n) ht)
    apply (upper_slice h).trans
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact hl
  · rw [dormant h (le_of_not_gt ht)]
    exact bot_le

theorem profile_lo (h : Estimate L B) (n : ℕ) (t : ℝ) :
    profile (scale L) (max 0 (radius L n - 2*B)) t ≤ zeroLine (radius L n) t + slice L n t := by
  by_cases ht : |t| < max 0 (radius L n - 2*B)
  · have hu : |t| < radius L n - 2*B :=
      (lt_max_iff.mp ht).resolve_left (not_lt_of_ge (abs_nonneg t))
    rw [max_eq_right ((abs_nonneg t).trans hu.le)]
    have hp := scale_pos L
    obtain ⟨hb,hl⟩ := chord_lo h.1 hu
    let d := 2*√((radius L n-B)^2-t^2)
    have hn := (h.2 0 d (by unfold d; positivity)).2 hb
    apply le_trans _ (lower_slice h (show |t| < radius L n - B by linarith [h.1]))
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact hl.trans hn
  · rw [vanish _ (le_max_left ..) (le_of_not_gt ht)]
    exact bot_le

end

/-! ## Integration and finiteness of all perimeters -/

noncomputable section
variable {r B : ℝ}

def cubic (a r : ℝ) := 16 / (3*a^2) * r^3

theorem integral_profile (a : ℝ) (hr : 0 ≤ r) :
    (∫⁻ t, profile a r t) = ENNReal.ofReal (cubic a r) := by
  let g : ℝ → ℝ := fun t => 4 / a^2 * (r^2-t^2)
  have he : profile a r = (Set.Ioc (-r) r).indicator (fun t => ENNReal.ofReal (g t)) := by
    funext t
    by_cases ht : t ∈ Set.Ioc (-r) r
    · rw [Set.indicator_of_mem ht]
      rfl
    · have hu : r ≤ |t| := le_of_not_gt fun h =>
        ht ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
      rw [Set.indicator_of_notMem ht,vanish _ hr hu]
  have hg : IntegrableOn g (Set.Ioc (-r) r) volume :=
    (show Continuous g by unfold g; fun_prop).integrableOn_Ioc
  have hs : 0 ≤ᵐ[volume.restrict (Set.Ioc (-r) r)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨hl,hu⟩ := ht
    change 0 ≤ 4 / a^2 * (r^2-t^2)
    exact mul_nonneg (by positivity) (by nlinarith)
  rw [he,lintegral_indicator measurableSet_Ioc,← ofReal_integral_eq_lintegral_ofReal hg hs,
    ← intervalIntegral.integral_of_le (show -r ≤ r by linarith)]
  congr 1
  unfold g cubic
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_pow 2).intervalIntegrable _ _),intervalIntegral.integral_const,integral_pow,
    smul_eq_mul]
  push_cast
  ring

theorem integral_zero (r : ℝ) :
    (∫⁻ t, zeroLine r t) = ENNReal.ofReal (2*r) := by
  rw [zeroLine,lintegral_indicator_one measurableSet_Ioo,Real.volume_Ioo]
  congr 1
  ring

variable {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]

theorem sum_hi (h : Estimate L B) (n : ℕ) :
    cumulative L n ≤ ENNReal.ofReal (cubic (scale L) (radius L n + 2*B)) := by
  rw [slice_integral,← integral_profile _ (by linarith [h.1,rad_nn L n] :
    0 ≤ radius L n + 2*B)]
  exact lintegral_mono (profile_hi h n)

theorem sum_lo (h : Estimate L B) (n : ℕ) :
    ENNReal.ofReal (cubic (scale L) (max 0 (radius L n - 2*B))) ≤
      ENNReal.ofReal (2*radius L n) + cumulative L n := by
  have hm : Measurable (zeroLine (radius L n)) := measurable_one.indicator measurableSet_Ioo
  rw [← integral_profile _ (le_max_left ..),← integral_zero,slice_integral,
    ← lintegral_add_left hm]
  exact lintegral_mono (profile_lo h n)

theorem sum_finite (h : Estimate L B) (n : ℕ) : cumulative L n < ⊤ :=
  (sum_hi h n).trans_lt ENNReal.ofReal_lt_top

theorem edge_finite (h : Estimate L B) (j : ℕ) : outer L j < ⊤ :=
  ENNReal.sum_lt_top.mp (sum_finite h (j+1)) j (Finset.mem_range.mpr (by omega))

theorem total_eq (h : Estimate L B) (n : ℕ) : total L n = (cumulative L n).toReal :=
  (ENNReal.toReal_sum (fun j _ => (edge_finite h j).ne)).symm

theorem total_hi (h : Estimate L B) (n : ℕ) :
    total L n ≤ cubic (scale L) (radius L n + 2*B) := by
  rw [total_eq h]
  have hr := rad_nn L n
  have hb := h.1
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (sum_hi h n)
  rwa [ENNReal.toReal_ofReal (by unfold cubic; positivity)] at hu

theorem total_lo (h : Estimate L B) (n : ℕ) :
    cubic (scale L) (radius L n - 2*B) ≤ 2 * radius L n + total L n := by
  have he := (sum_finite h n).ne
  have hv := (ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,he⟩)).mp (sum_lo h n)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top he,ENNReal.toReal_ofReal
    (mul_nonneg (by norm_num) (rad_nn L n)),← total_eq h] at hv
  apply le_trans _ hv
  unfold cubic
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Odd.strictMono_pow (by decide : Odd 3)).monotone (le_max_right ..)

end

/-! ## The cubic main term and its quadratic error -/

noncomputable section
variable {a B n : ℝ}

def mainTerm (a n : ℝ) := 16/3 * a * n * √n
def errorCoeff (a B : ℝ) :=
  16 / (3*a^2) * (6*B*a^2 + 12*B^2*a + 8*B^3) + 2*a

theorem cube_center (ha : 0 < a) (hn : 0 ≤ n) :
    cubic a (a*√n) = mainTerm a n := by
  unfold mainTerm cubic
  rw [mul_pow,pow_succ (√n),Real.sq_sqrt hn]
  field_simp

theorem cube_error (ha : 0 < a) (hb : 0 < B) (hn : 1 ≤ n) {x : ℝ}
    (lo : cubic a (a*√n - 2*B) ≤ 2 * (a*√n) + x)
    (hi : x ≤ cubic a (a*√n + 2*B)) :
    |x - mainTerm a n| ≤ errorCoeff a B * n := by
  have hn' : 0 ≤ n := by linarith
  have hr : √n ≤ n := Real.sqrt_le_iff.mpr ⟨hn',by nlinarith⟩
  have hw := mul_le_mul_of_nonneg_left hr (show 0 ≤ 12 * B^2 * a by positivity)
  have hv := mul_le_mul_of_nonneg_left hn (show 0 ≤ 8 * B^3 by positivity)
  have h₁ : (a*√n+2*B)^3 - (a*√n)^3 ≤
      (6*B*a^2 + 12*B^2*a + 8*B^3)*n := by
    linear_combination hw + hv + 6*B*a^2 * Real.sq_sqrt hn'
  have h₂ : (a*√n)^3 - (a*√n-2*B)^3 ≤
      (a*√n+2*B)^3 - (a*√n)^3 := by
    linarith [show 0 ≤ a*√n*B^2 by positivity]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 16 / (3*a^2) by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (h₂.trans h₁) (show 0 ≤ 16 / (3*a^2) by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hr ha.le
  rw [← cube_center ha hn',abs_le]
  unfold cubic at *
  unfold errorCoeff
  constructor <;> linarith [show (0:ℝ) ≤ a*n by positivity]

variable {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]

theorem asymptotic (h : Estimate L B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |total L n - mainTerm (scale L) n| ≤ C * n := by
  have ha := scale_pos L
  have hb := h.1
  refine ⟨errorCoeff (scale L) B,by unfold errorCoeff; positivity,?_⟩
  intro n hn
  exact cube_error ha hb (by exact_mod_cast hn) (total_lo h n) (total_hi h n)

end

/-! ## Passage to short windows -/

noncomputable section

def factor (s : ℝ) := 8 / (3*π) * (s + 1/(s+1))
def normal (a n h : ℝ) := h * (2 * π * a * √n)

theorem factor_main {a n h : ℝ} (ha : 0 < a) (hn : 0 < n) (hh : 0 < h) :
    (mainTerm a (n+h) - mainTerm a n) / normal a n h = factor (√(1+h/n)) := by
  let s := √(1+h/n)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hn' : √(n+h) = √n * s := by
    rw [show n+h = n*(1+h/n) by field_simp,Real.sqrt_mul hn.le]
  have ht : (n+h)*s - n = h * (s + 1/(s+1)) := by
    field_simp
    have he : s^2 = 1+h/n := Real.sq_sqrt (by positivity)
    field_simp at he
    linarith
  change _ = factor s
  rw [div_eq_iff (by unfold normal; positivity)]
  unfold normal mainTerm factor
  rw [hn']
  field_simp at ht ⊢
  linarith

theorem window_error {a n h C x y : ℝ} (ha : 0 < a) (hn : 0 < n) (hh : 0 < h)
    (hx : |x-mainTerm a (n+h)| ≤ C * (n+h))
    (hy : |y-mainTerm a n| ≤ C * n) :
    |(x-y) / normal a n h - factor (√(1+h/n))| ≤
      (C / (2 * π * a)) * (2+h/n) * (√n/h) := by
  have hp : 0 < normal a n h := by unfold normal; positivity
  rw [← factor_main ha hn hh,← sub_div,abs_div,abs_of_pos hp]
  apply le_trans (b := C * (2*n+h) / normal a n h)
  · apply div_le_div_of_nonneg_right _ hp.le
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    obtain ⟨h₃,h₄⟩ := abs_le.mp hy
    rw [abs_le]
    constructor <;> linarith
  · unfold normal
    apply le_of_eq
    field_simp
    rw [Real.sq_sqrt hn.le]

theorem short_windows {a C : ℝ} {S : ℕ → ℝ} (ha : 0 < a)
    (hS : ∀ n : ℕ, 1 ≤ n → |S n - mainTerm a n| ≤ C * n)
    (h : ℕ → ℕ)
    (h₁ : Tendsto (fun n : ℕ => √(n:ℝ) / h n) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => (h n:ℝ) / n) atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < h n) :
    Tendsto (fun n => (S (n+h n) - S n) / normal a n (h n)) atTop (𝓝 (4/π)) := by
  let s (n : ℕ) := √(1 + (h n:ℝ)/n)
  have hs : Tendsto s atTop (𝓝 1) := by
    simpa [s] using ((tendsto_const_nhds (x := (1:ℝ))).add h₂).sqrt
  have hc : ContinuousAt factor 1 := by unfold factor; fun_prop (disch := norm_num)
  have hf : Tendsto (fun n => factor (s n)) atTop (𝓝 (4/π)) := by
    rw [show 4/π = factor 1 by unfold factor; ring]
    exact hc.tendsto.comp hs
  let g (n : ℕ) := (C/(2*π*a)) * (2+(h n:ℝ)/n) * (√(n:ℝ)/h n)
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa [g] using ((tendsto_const_nhds (x := C/(2*π*a))).mul
      ((tendsto_const_nhds (x := (2:ℝ))).add h₂)).mul h₁
  have he : ∀ᶠ n in atTop,
      |(S (n+h n) - S n) / normal a n (h n) - factor (s n)| ≤ g n := by
    filter_upwards [eventually_ge_atTop 1,hp] with n hn hh
    have hx := hS (n+h n) (by omega)
    rw [Nat.cast_add] at hx
    exact window_error ha (by exact_mod_cast hn) (by exact_mod_cast hh) hx (hS n hn)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hf.sub hg)
    (by simpa using hf.add hg)
  · filter_upwards [he] with n hn
    linarith [(abs_le.mp hn).1]
  · filter_upwards [he] with n hn
    linarith [(abs_le.mp hn).2]

end
end ChordSum

open ChordSum OMA.S_mo_222101 in
theorem OMA.solution : type_of% @OMA.S_mo_222101.main := by
  intro L _ _
  obtain ⟨B,h⟩ := estimate L
  obtain ⟨C,hc,he⟩ := asymptotic h
  exact ⟨edge_finite h,⟨C,hc,he⟩,short_windows (scale_pos L) he⟩
