import OMAStatements.S_mo_89145

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open OMA.S_mo_89145

noncomputable section
namespace BrownianWindows

variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {F : Filtration ℕ m} {B : ℝ → Ω → ℂ} {hp : ∀ ω, Continuous (fun t => B t ω)}
  {L T j k n : ℕ} {c : ℂ} {r : ℝ} {V : Set Block}

local instance : MeasurableSpace Block := borel _
local instance : BorelSpace Block := ⟨rfl⟩

def step (B : ℝ → Ω → ℂ) (n : ℕ) (ω : Ω) := B n ω

def offset (B : ℝ → Ω → ℂ) (k n : ℕ) (ω : Ω) := step B (k+n) ω - step B k ω

def tag (B : ℝ → Ω → ℂ) (hp : ∀ ω, Continuous (fun t => B t ω))
    (L : ℕ) (V : Set Block) (k : ℕ) := window B hp k L ⁻¹' V

def hit (B : ℝ → Ω → ℂ) (c : ℂ) (r : ℝ) (k : ℕ) := step B k ⁻¹' ball c r

def rate (μ : Measure Ω) (B : ℝ → Ω → ℂ) (hp : ∀ ω, Continuous (fun t => B t ω))
    (L : ℕ) (V : Set Block) := μ.real (tag B hp L V 0)

def marked (B : ℝ → Ω → ℂ) (hp : ∀ ω, Continuous (fun t => B t ω))
    (c : ℂ) (r : ℝ) (L : ℕ) (V : Set Block) (T j : ℕ) : Set Ω :=
  if T ≤ j+1 then hit B c r (j+1) ∩ tag B hp L V (j+1) else ∅

section
variable (hB : BrownianBlocks μ F B hp)
include hB

lemma step_meas (n) : Measurable (step B n) :=
  (hB.adapted n).mono (F.le n) le_rfl

lemma offset_meas (k n) : Measurable (offset B k n) :=
  (step_meas hB (k+n)).sub (step_meas hB k)

lemma window_meas (n L) : Measurable (window B hp n L) :=
  (hB.visible n L).mono (F.le _) le_rfl

lemma hit_meas (c r k) : MeasurableSet[F k] (hit B c r k) :=
  measurableSet_ball.preimage (hB.adapted k)

lemma marked_meas (hV : IsOpen V) (c r L T j) :
    MeasurableSet[F (j+1+L)] (marked B hp c r L V T j) := by
  rw [marked]
  split
  · exact (F.mono (Nat.le_add_right _ _) _ (hit_meas hB c r _)).inter
      (hV.measurableSet.preimage (hB.visible _ _))
  · exact @MeasurableSet.empty _ (F (j+1+L))

lemma tag_prob (hV : IsOpen V) {A : Set Ω} (hA : MeasurableSet[F n] A) :
    μ.real (A ∩ tag B hp L V n) = μ.real A * rate μ B hp L V := by
  have hm : MeasurableSet[MeasurableSpace.comap (window B hp n L) (borel Block)]
      (tag B hp L V n) := ⟨V, hV.measurableSet, rfl⟩
  rw [measureReal_def, (Indep_iff _ _ _).mp (hB.fresh n L) _ _ hA hm, ENNReal.toReal_mul]
  unfold tag rate
  rw [hB.stationary n L V hV]
  rfl

lemma offset_indep {E : Type} [MeasurableSpace E] (Y : Ω → E) (hY : Measurable[F k] Y) :
    IndepFun Y (offset B k n) μ := by
  have hi : IndepFun Y (window B hp k n) μ := by
    rw [IndepFun_iff]
    intro s t hs ht
    exact (Indep_iff _ _ _).mp (hB.fresh k n) s t (hY.comap_le _ hs) ht
  let one : Icc (0:ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hm : Measurable (fun b : Block => b one) := (continuous_eval_const one).measurable
  have he : offset B k n = (fun b : Block => b one) ∘ window B hp k n := by
    funext ω
    simp [offset, step, window, one]
  rw [he]
  exact hi.comp measurable_id hm

end


/-- The leading coefficient in the probability of hitting a disk. -/
def mass (r : ℝ) : ℝ := volume.real (ball (0:ℂ) r) / (2*Real.pi)

lemma mass_pos (hr : 0 < r) : 0 < mass r :=
  div_pos (ENNReal.toReal_pos (ne_of_gt (volume.measure_pos_of_mem_nhds
    (ball_mem_nhds (0:ℂ) hr))) measure_ball_lt_top.ne) (by positivity)

lemma heat_integrable (n : ℕ) (c : ℂ) (r : ℝ) :
    IntegrableOn (heat n) (ball c r) volume := by
  have hc : Continuous (heat n) := by unfold heat; fun_prop
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set
    ball_subset_closedBall

lemma disk_constant (hr : 0 < r) (a : ℝ) (c : ℂ) (n : ℕ) :
    (∫ _ : ℂ in ball c r, a / (2 * Real.pi * n)) = a * mass r / n := by
  rw [setIntegral_const, smul_eq_mul, mass, measureReal_def, measureReal_def,
    Measure.addHaar_ball_of_pos _ c hr, Measure.addHaar_ball_of_pos _ (0:ℂ) hr]
  ring

section
variable (hB : BrownianBlocks μ F B hp)
include hB

lemma disk_prob (hn : 0 < n) (k : ℕ) (c : ℂ) (r : ℝ) :
    μ.real (offset B k n ⁻¹' ball c r) = ∫ z in ball c r, heat n z := by
  convert hB.gaussian k n hn (ball c r) measurableSet_ball isBounded_ball using 2
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, offset, step, Nat.cast_add]

lemma disk_upper (hn : 0 < n) (hr : 0 < r) (k : ℕ) (c : ℂ) :
    μ.real (offset B k n ⁻¹' ball c r) ≤ mass r / n := by
  rw [disk_prob hB hn]
  calc
    _ ≤ ∫ _ : ℂ in ball c r, 1 / (2 * Real.pi * n) := by
      apply setIntegral_mono_on (heat_integrable _ _ _)
        (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
      intro z _
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
    _ = _ := by rw [disk_constant hr, one_mul]

lemma disk_lower (hn : 0 < n) (hr : 0 < r) (c : ℂ) :
    Real.exp (-((‖c‖+r)^2) / (2*n)) * mass r / n ≤ μ.real (hit B c r n) := by
  have he : hit B c r n = offset B 0 n ⁻¹' ball c r := by
    ext ω
    simp [hit, step, offset, hB.start]
  rw [he, disk_prob hB hn, ← disk_constant hr _ c n]
  apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
    (heat_integrable _ _ _) measurableSet_ball
  intro z hz
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply neg_le_neg
  have ha : ‖z‖ ≤ ‖c‖ + r := by
    have := norm_sub_norm_le z c
    rw [mem_ball, dist_eq_norm] at hz
    linarith
  gcongr

lemma marked_lower (hr : 0 < r) (hV : IsOpen V) (c : ℂ) (T : ℕ) {a : ℝ}
    (ha : a < mass r * rate μ B hp L V) :
    ∀ᶠ j : ℕ in atTop,
      a / ↑(j+1:ℕ) ≤ μ.real (marked B hp c r L V T j) := by
  have htop : Tendsto (fun j : ℕ => (2:ℝ) * ↑(j+1:ℕ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
      (by norm_num)
  have hlim : Tendsto (fun j : ℕ => Real.exp (-((‖c‖+r)^2) / (2 * ↑(j+1:ℕ))) *
      (mass r * rate μ B hp L V)) atTop (𝓝 (mass r * rate μ B hp L V)) := by
    simpa using ((tendsto_const_nhds (x := -((‖c‖+r)^2))).div_atTop htop).rexp.mul
      (tendsto_const_nhds (x := mass r * rate μ B hp L V))
  filter_upwards [eventually_ge_atTop T, hlim.eventually (lt_mem_nhds ha)] with j hj h
  rw [marked, if_pos (by omega), tag_prob hB hV (hit_meas hB c r _)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (disk_lower hB (Nat.succ_pos j) hr c) (show 0 ≤ rate μ B hp L V from measureReal_nonneg))
  rw [div_mul_eq_mul_div, mul_assoc]
  exact div_le_div_of_nonneg_right h.le (by positivity)

end

section
variable [IsProbabilityMeasure μ]

/-- Retain a single bit of past information when applying the independent
transition law. The bound is uniform in the current location. -/
lemma conditional_ball (W : Ω → ℂ × ℝ) (Y : Ω → ℂ)
    (hw : Measurable W) (hy : Measurable Y) (hi : IndepFun W Y μ)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ z, μ.real (Y ⁻¹' ball z r) ≤ K) (c : ℂ) :
    μ.real {ω | (W ω).2 = 1 ∧ (W ω).1 + Y ω ∈ ball c r} ≤
      μ.real {ω | (W ω).2 = 1} * K := by
  let A : Set (ℂ × ℝ) := {p | p.2 = 1}
  let D : Set ((ℂ × ℝ) × ℂ) := {p | p.1 ∈ A ∧ p.1.1 + p.2 ∈ ball c r}
  have ha : MeasurableSet A := measurableSet_eq_fun measurable_snd measurable_const
  have hd : MeasurableSet D := (ha.preimage measurable_fst).inter
    (measurableSet_ball.preimage ((measurable_fst.comp measurable_fst).add measurable_snd))
  have hb : μ.map (fun ω => (W ω, Y ω)) D ≤ ENNReal.ofReal K * (μ.map W) A := by
    rw [hi.map_prod_eq_prod_map_map hw.aemeasurable hy.aemeasurable, Measure.prod_apply hd,
      ← setLIntegral_const A, ← lintegral_indicator ha]
    apply lintegral_mono
    intro p
    dsimp only
    by_cases hp : p ∈ A
    · have he : Prod.mk p ⁻¹' D = ball (c - p.1) r := by
        ext y
        simp only [mem_preimage, D, mem_ofPred_eq, hp, true_and, mem_ball, dist_eq_norm]
        rw [show p.1 + y - c = y - (c - p.1) by ring]
      rw [indicator_of_mem hp, he, Measure.map_apply hy measurableSet_ball,
        ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (h _)
    · have he : Prod.mk p ⁻¹' D = ∅ := by ext y; simp [D, hp]
      rw [he, measure_empty]
      exact bot_le
  rw [Measure.map_apply (hw.prodMk hy) hd, Measure.map_apply hw ha] at hb
  have hb' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, mul_comm] at hb'
  exact hb'

lemma transition (hB : BrownianBlocks μ F B hp) (hn : 0 < n) (hr : 0 < r)
    {A : Set Ω} (ha : MeasurableSet[F k] A) (c : ℂ) :
    μ.real (A ∩ hit B c r (k+n)) ≤ μ.real A * (mass r / n) := by
  let W : Ω → ℂ × ℝ := fun ω => (step B k ω, A.indicator (fun _ => 1) ω)
  have hw : Measurable[F k] W := by
    exact Measurable.prodMk (m := F k) (f := step B k) (hB.adapted k)
      (@Measurable.indicator Ω ℝ A (fun _ => 1) (F k) _ _ (@measurable_const ℝ Ω _ (F k) 1) ha)
  have hb := conditional_ball W (offset B k n) (hw.mono (F.le k) le_rfl) (offset_meas hB _ _)
    (offset_indep hB W hw) (div_nonneg (mass_pos hr).le (by positivity))
    (disk_upper hB hn hr k) c
  have he : {ω | (W ω).2 = 1} = A := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [W, hω]
  have he' : {ω | (W ω).2 = 1 ∧ (W ω).1 + offset B k n ω ∈ ball c r} =
      A ∩ hit B c r (k+n) := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hit, offset, W, hω]
  rwa [he, he'] at hb

end

/-- The first marked visit, where a mark takes L units of time to observe. -/
def firstVisit (U : ℕ → Set Ω) (k : ℕ) := U k \ ⋃ i ∈ Finset.range k, U i

omit m in
lemma first_meas {U : ℕ → Set Ω} {m' : MeasurableSpace Ω}
    (hm : ∀ i ≤ k, MeasurableSet[m'] (U i)) : MeasurableSet[m'] (firstVisit U k) := by
  apply (hm k le_rfl).diff
  exact MeasurableSet.biUnion (Finset.range k).countable_toSet
    (fun i hi => hm i (Finset.mem_range.mp hi).le)

omit m in
lemma first_earlier (U : ℕ → Set Ω) (hj : j < k) : Disjoint (firstVisit U k) (U j) := by
  exact Set.disjoint_left.mpr fun ω hf hj' =>
    hf.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, hj'⟩)

omit m in
lemma first_disjoint (U : ℕ → Set Ω) (s : Set ℕ) : s.PairwiseDisjoint (firstVisit U) := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact ((first_earlier U h).mono_right sdiff_subset).symm
  · exact (first_earlier U h).mono_right sdiff_subset

omit m in
lemma first_cover (U : ℕ → Set Ω) (hj : j < n) :
    U j ⊆ ⋃ k ∈ Finset.range n, firstVisit U k ∩ U j := by
  classical
  intro ω hω
  have hex : ∃ k, ω ∈ U k := ⟨j, hω⟩
  refine mem_iUnion₂.mpr ⟨Nat.find hex, Finset.mem_range.mpr
    ((Nat.find_min' hex hω).trans_lt hj), ⟨Nat.find_spec hex, ?_⟩, hω⟩
  intro he
  obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp he
  exact Nat.find_min hex (Finset.mem_range.mp hi) h

section
variable [IsProbabilityMeasure μ]

lemma after_visit (hB : BrownianBlocks μ F B hp) (hr : 0 < r) (hV : IsOpen V)
    (T : ℕ) (c : ℂ) (hn : k+L < n) :
    let U := marked B hp c r L V T
    μ.real (firstVisit U k ∩ U n) ≤
      μ.real (firstVisit U k) * ((mass r * rate μ B hp L V) / ↑(n-(k+L):ℕ)) := by
  let U := marked B hp c r L V T
  let A := firstVisit U k
  have hm : MeasurableSet[F (k+1+L)] A := by
    apply first_meas
    intro i hi
    exact F.mono (show i+1+L ≤ k+1+L by omega) _ (marked_meas hB hV c r L T i)
  have ha : MeasurableSet[F (n+1)] (A ∩ hit B c r (n+1)) :=
    (F.mono (by omega : k+1+L ≤ n+1) _ hm).inter (hit_meas hB c r _)
  have hb := transition hB (show 0 < n-(k+L) by omega) hr hm c
  rw [show k+1+L + (n-(k+L)) = n+1 by omega] at hb
  have hr' : 0 ≤ rate μ B hp L V := measureReal_nonneg
  calc
    μ.real (A ∩ U n) ≤ μ.real ((A ∩ hit B c r (n+1)) ∩ tag B hp L V (n+1)) := by
      refine measureReal_mono ?_
      rw [inter_assoc]
      apply inter_subset_inter_right
      unfold U marked
      split
      · exact Subset.rfl
      · exact empty_subset _
    _ = _ := tag_prob hB hV ha
    _ ≤ μ.real A * (mass r / ↑(n-(k+L):ℕ)) * rate μ B hp L V :=
      mul_le_mul_of_nonneg_right hb hr'
    _ = _ := by ring

end

def H (N : ℕ) := ∑ i ∈ Finset.range N, (1:ℝ) / ↑(i+1:ℕ)

lemma H_succ (n : ℕ) : H (n+1) = H n + 1 / ↑(n+1:ℕ) := Finset.sum_range_succ _ _

lemma H_top : Tendsto H atTop atTop := by
  unfold H
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg (by intro i; positivity)]
  exact fun h => Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ => (1:ℝ)/n) 1).mp h)

lemma H_mono : Monotone H :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun _ _ _ => by positivity)

lemma H_nonneg (n : ℕ) : 0 ≤ H n := Finset.sum_nonneg fun _ _ => by positivity

section
variable [IsProbabilityMeasure μ] {U : ℕ → Set Ω} {C : ℝ}

/-- Between the first observed visit and the first fresh window we may
have up to L extra hits. They contribute only a bounded term. -/
lemma row_sum (ha : ∀ k n, k+L < n →
    μ.real (firstVisit U k ∩ U n) ≤ μ.real (firstVisit U k) * (C / ↑(n-(k+L):ℕ)))
    (k N : ℕ) :
    ∑ i ∈ Finset.range N, μ.real (firstVisit U k ∩ U i) ≤
      μ.real (firstVisit U k) * (↑(min (N-k) (L+1)) + C * H (N-(k+L+1))) := by
  induction N with
  | zero => simp [H]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases he : N < k
    · rw [(first_earlier U he).inter_eq, measureReal_empty, add_zero,
        show N+1-k = N-k by omega, show N+1-(k+L+1) = N-(k+L+1) by omega]
      exact ih
    by_cases hl : k+L < N
    · refine (add_le_add ih (ha k N hl)).trans ?_
      rw [show min (N+1-k) (L+1) = min (N-k) (L+1) by omega,
        show N+1-(k+L+1) = N-(k+L+1)+1 by omega, H_succ,
        show N-(k+L+1)+1 = N-(k+L) by omega]
      exact le_of_eq (by ring)
    · have ht : μ.real (firstVisit U k ∩ U N) ≤ μ.real (firstVisit U k) :=
        measureReal_mono inter_subset_left
      refine (add_le_add ih ht).trans ?_
      rw [show min (N+1-k) (L+1) = min (N-k) (L+1)+1 by omega,
        Nat.cast_add, Nat.cast_one, show N+1-(k+L+1) = N-(k+L+1) by omega]
      exact le_of_eq (by ring)

lemma renewal_bound (hm : ∀ i, MeasurableSet (U i)) (hc : 0 < C)
    (ha : ∀ k n, k+L < n →
      μ.real (firstVisit U k ∩ U n) ≤ μ.real (firstVisit U k) * (C / ↑(n-(k+L):ℕ)))
    (N : ℕ) : ∑ i ∈ Finset.range N, μ.real (U i) ≤
      μ.real (⋃ i, U i) * (↑(L+1:ℕ) + C * H N) := by
  have hh : 0 ≤ H N := H_nonneg _
  calc
    _ ≤ ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, μ.real (firstVisit U k ∩ U i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact (measureReal_mono (first_cover U (Finset.mem_range.mp hi)) (measure_ne_top μ _)).trans
        (measureReal_biUnion_finset_le _ _)
    _ = ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range N, μ.real (firstVisit U k ∩ U i) :=
      Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range N, μ.real (firstVisit U k) * (↑(L+1:ℕ) + C * H N) := by
      refine Finset.sum_le_sum fun k _ => (row_sum ha k N).trans ?_
      apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
      exact add_le_add (Nat.cast_le.mpr (min_le_right _ _))
        (mul_le_mul_of_nonneg_left (H_mono (Nat.sub_le _ _)) hc.le)
    _ = μ.real (⋃ k ∈ Finset.range N, firstVisit U k) * (↑(L+1:ℕ) + C * H N) := by
      rw [← Finset.sum_mul, measureReal_biUnion_finset (first_disjoint U _)
        (fun _ _ => first_meas (fun i _ => hm i))]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (measureReal_mono ?_) (by positivity)
      exact iUnion₂_subset fun k _ => sdiff_subset.trans (subset_iUnion U k)

end

section
variable [IsProbabilityMeasure μ] {U : ℕ → Set Ω} {C : ℝ}

/-- A first-visit comparison with the same leading coefficient in the
unconditional lower bound and the conditional upper bound. -/
lemma recurrent (hm : ∀ i, MeasurableSet (U i)) (hc : 0 < C)
    (hl : ∀ a < C, ∀ᶠ j : ℕ in atTop, a / ↑(j+1:ℕ) ≤ μ.real (U j))
    (ha : ∀ k n, k+L < n →
      μ.real (firstVisit U k ∩ U n) ≤ μ.real (firstVisit U k) * (C / ↑(n-(k+L):ℕ))) :
    ∀ᵐ ω ∂μ, ∃ i, ω ∈ U i := by
  let E := ⋃ i, U i
  have h1 : μ.real E = 1 := by
    refine le_antisymm measureReal_le_one (le_of_not_gt fun ht => ?_)
    obtain ⟨a, hlow, hhigh⟩ := exists_between (show μ.real E * C < C by
      simpa using mul_lt_mul_of_pos_right ht hc)
    obtain ⟨j, hj⟩ := eventually_atTop.mp (hl a hhigh)
    have hlo (N) (hN : j ≤ N) : a * H N ≤
        (∑ i ∈ Finset.range N, μ.real (U i)) + a * H j := by
      induction N, hN using Nat.le_induction with
      | base => exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
      | succ N hn ih =>
        rw [H_succ, Finset.sum_range_succ, mul_add, ← mul_div_assoc, mul_one,
          add_right_comm _ (μ.real (U N))]
        exact add_le_add ih (hj N hn)
    have hd := H_top.const_mul_atTop (sub_pos.mpr hlow)
    obtain ⟨N, hn, hlt⟩ := ((eventually_ge_atTop j).and
      (hd.eventually (eventually_gt_atTop (μ.real E * ↑(L+1:ℕ) + a * H j)))).exists
    have hu : (∑ i ∈ Finset.range N, μ.real (U i)) ≤
        μ.real E * (↑(L+1:ℕ) + C * H N) := renewal_bound hm hc ha N
    linarith [hlo N hn]
  rw [ae_iff]
  have eq : {ω | ¬∃ i, ω ∈ U i} = Eᶜ := by ext; simp [E]
  rw [eq, ← measureReal_eq_zero_iff, measureReal_compl (show MeasurableSet E from
    MeasurableSet.iUnion hm), h1, probReal_univ, sub_self]

lemma ae_visit (hB : BrownianBlocks μ F B hp) (hr : 0 < r) (hV : IsOpen V)
    (ht : 0 < rate μ B hp L V) (T : ℕ) (c : ℂ) :
    ∀ᵐ ω ∂μ, ∃ i : ℕ, T ≤ i ∧ step B i ω ∈ ball c r ∧ window B hp i L ω ∈ V := by
  have hm : ∀ i, MeasurableSet (marked B hp c r L V T i) :=
    fun i => F.le _ _ (marked_meas hB hV c r L T i)
  have h := recurrent hm (mul_pos (mass_pos hr) ht)
    (fun _ ha => marked_lower hB hr hV c T ha) (L := L)
    (fun _ _ hn => after_visit hB hr hV T c hn)
  filter_upwards [h] with ω hω
  obtain ⟨i, hi⟩ := hω
  rw [marked] at hi
  split at hi
  next hti => exact ⟨i+1, hti, hi.1, hi.2⟩
  next => exact False.elim hi

end

section
open TopologicalSpace
variable [IsProbabilityMeasure μ]

/-- Choose a single supported increment path. Every basic neighborhood of
it has a positive chance, which suffices without a small-ball estimate. -/
lemma supported (hB : BrownianBlocks μ F B hp) (L : ℕ) :
    ∃ w : Block, ∀ V ∈ 𝓝 w, IsOpen V → 0 < rate μ B hp L V := by
  have hn : μ.map (window B hp 0 L) ≠ 0 :=
    (Measure.map_ne_zero_iff (window_meas hB 0 L).aemeasurable).mpr (NeZero.ne μ)
  obtain ⟨w, hw⟩ := Measure.nonempty_support hn
  refine ⟨w, fun V hv ho => ?_⟩
  have h := (Measure.mem_support_iff_forall w).mp hw V hv
  rw [Measure.map_apply (window_meas hB 0 L) ho.measurableSet] at h
  exact ENNReal.toReal_pos h.ne' (measure_ne_top μ _)

lemma ae_joint (hB : BrownianBlocks μ F B hp) (L T : ℕ) (w : Block)
    (hw : ∀ V ∈ 𝓝 w, IsOpen V → 0 < rate μ B hp L V) :
    ∀ᵐ ω ∂μ, ∀ x : ℂ, ∀ U ∈ 𝓝 x, ∀ V ∈ 𝓝 w,
      ∃ i : ℕ, T ≤ i ∧ step B i ω ∈ U ∧ window B hp i L ω ∈ V := by
  have hb := isBasis_countableBasis ℂ
  have hv := isBasis_countableBasis Block
  have : Countable (countableBasis ℂ) := (countable_countableBasis ℂ).to_subtype
  have : Countable (countableBasis Block) := (countable_countableBasis Block).to_subtype
  have ha : ∀ᵐ ω ∂μ, ∀ U : countableBasis ℂ, ∀ V : countableBasis Block,
      U.val.Nonempty → w ∈ V.val →
      ∃ i : ℕ, T ≤ i ∧ step B i ω ∈ U.val ∧ window B hp i L ω ∈ V.val := by
    refine ae_all_iff.mpr fun U => ae_all_iff.mpr fun V =>
      ae_all_iff.mpr fun hU => ae_all_iff.mpr fun hV => ?_
    obtain ⟨x, hx⟩ := hU
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hb.isOpen U.property) x hx
    have ho := hv.isOpen V.property
    filter_upwards [ae_visit hB hr ho (hw _ (ho.mem_nhds hV) ho) T x] with ω h
    obtain ⟨i, hi, hi', hi''⟩ := h
    exact ⟨i, hi, hsub hi', hi''⟩
  filter_upwards [ha] with ω hω
  intro x U hu V hv'
  obtain ⟨A, hA, hx, ha'⟩ := hb.mem_nhds_iff.mp hu
  obtain ⟨D, hD, hw', hd⟩ := hv.mem_nhds_iff.mp hv'
  obtain ⟨i, hi, hi', hi''⟩ := hω ⟨A,hA⟩ ⟨D,hD⟩ ⟨x,hx⟩ hw'
  exact ⟨i, hi, ha' hi', hd hi''⟩

lemma universal (hB : BrownianBlocks μ F B hp) :
    ∀ᵐ ω ∂μ, ∀ L : ℕ, 0 < L → ∀ Φ : Block → ℂ, Continuous Φ → ∀ T : ℕ,
      Dense (range fun n : ℕ => B ((T+n:ℕ):ℝ) ω + Φ (window B hp (T+n) L ω)) := by
  refine ae_all_iff.mpr fun L => ?_
  obtain ⟨w, hw⟩ := supported hB L
  filter_upwards [ae_all_iff.mpr (fun T => ae_joint hB L T w hw)] with ω hω
  intro _ Φ hΦ T x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h : 0 < ε/2 := half_pos hε
  obtain ⟨i, hi, hp', hq⟩ := hω T (x - Φ w) _ (ball_mem_nhds _ h) _
    (hΦ.continuousAt.preimage_mem_nhds (ball_mem_nhds (Φ w) h))
  have hd := dist_add_add_le (step B i ω) (Φ (window B hp i L ω)) (x-Φ w) (Φ w)
  rw [sub_add_cancel] at hd
  rw [mem_ball] at hp'
  rw [mem_preimage, mem_ball] at hq
  refine ⟨_, ⟨i-T, rfl⟩, ?_⟩
  dsimp only
  rw [Nat.add_sub_of_le hi, dist_comm]
  exact hd.trans_lt (by linarith)

end

/-- Radial projection detects dimension at least one close to every
accumulation point of a nonconstant connected trace. -/
lemma local_lower {S : Set ℂ} {x : ℂ} (hs : IsPreconnected S) (hx : x ∈ closure S)
    (hy : ∃ y ∈ S, y ≠ x) (hr : 0 < r) :
    1 ≤ dimH (S ∩ ball x r) := by
  obtain ⟨y, hy, hne⟩ := hy
  let a := min r (dist y x)
  have ha : 0 < a := lt_min hr (dist_pos.mpr hne)
  let f : ℂ → ℝ := fun z => dist z x
  have hl : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    simpa [Real.dist_eq, f] using abs_dist_sub_le u v x
  have hi : Ioo 0 a ⊆ f '' (S ∩ ball x r) := by
    intro t ht
    obtain ⟨z, hz, hzt⟩ := Metric.mem_closure_iff.mp hx t ht.1
    rw [dist_comm] at hzt
    obtain ⟨u, hu, hut⟩ := hs.intermediate_value hz hy hl.continuous.continuousOn
      (show t ∈ Icc (f z) (f y) from ⟨hzt.le, (lt_min_iff.mp ht.2).2.le⟩)
    refine ⟨u, ⟨hu, ?_⟩, hut⟩
    change f u < r
    rw [hut]
    exact (lt_min_iff.mp ht.2).1
  have hd : dimH (Ioo 0 a) = 1 := by
    rw [Real.dimH_of_nonempty_interior]
    · simp
    · rw [isOpen_Ioo.interior_eq]
      exact ⟨a/2, half_pos ha, half_lt_self ha⟩
  exact hd.symm.le.trans ((dimH_mono hi).trans (hl.dimH_image_le _))

open EuclideanGeometry

lemma geometry (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (ha : ∀ t, R ≤ dist (γ t) c) (hu : ∀ b : ℝ, ∃ t, b < dist (γ t) c) :
    let S := range (inversion c R ∘ γ)
    c ∈ closure S ∧ ∀ x ∈ closure S, ∀ r : ℝ, 0 < r →
      dimH (insert c S ∩ ball x r) = 1 := by
  let g := inversion c R ∘ γ
  let S := range g
  have hd (t : ℝ) : 0 < dist (γ t) c := hR.trans_le (ha t)
  have hc : ContDiff ℝ 1 g :=
    ContDiff.inversion (n := 1) (c := fun _ => c) (R := fun _ => R)
      contDiff_const contDiff_const hγ (fun t => dist_pos.mp (hd t))
  have he (t : ℝ) : dist (g t) c = R ^ 2 / dist (γ t) c := dist_inversion_center _ _ _
  have hlim : c ∈ closure S := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨t, ht⟩ := hu (R^2 / ε)
    refine ⟨g t, ⟨t, rfl⟩, ?_⟩
    rw [dist_comm, he, div_lt_iff₀ (hd t), mul_comm]
    exact (div_lt_iff₀ hε).mp ht
  have hconn : IsPreconnected (insert c S) :=
    (isPreconnected_range hc.continuous).subset_closure (subset_insert _ _)
      (insert_subset hlim subset_closure)
  refine ⟨hlim, fun x hx r hr => le_antisymm ?_ ?_⟩
  · refine (dimH_mono inter_subset_left).trans ?_
    rw [← singleton_union, dimH_union, dimH_singleton]
    exact max_le zero_le_one (by simpa [g] using hc.dimH_range_le)
  · apply local_lower hconn (closure_mono (subset_insert _ _) hx) _ hr
    by_cases h : c = x
    · refine ⟨g 0, mem_insert_of_mem _ (mem_range_self _), ?_⟩
      rw [← h, ← dist_pos, he]
      exact div_pos (sq_pos_of_pos hR) (hd _)
    · exact ⟨c, mem_insert _ _, h⟩

end BrownianWindows
end

open BrownianWindows

theorem OMA.solution : type_of% @OMA.S_mo_89145.main := by
  exact ⟨fun _ _ _ _ _ _ _ hB => universal hB, geometry⟩
