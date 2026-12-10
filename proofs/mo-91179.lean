import OMAStatements.S_mo_91179

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace OMA.Mo91179
variable {Ω : Type}

/- A continuous path beginning at zero hits the boundary at its first crossing. -/
noncomputable def firstExit (f : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | 1 ≤ f t})

lemma firstExit_spec {f : ℝ≥0 → ℝ} (hf : Continuous f) (h0 : f 0 = 0) :
    (firstExit f = ⊤ ∧ ∀ t, f t < 1) ∨
      ∃ t : ℝ≥0, firstExit f = t ∧ 0 < t ∧ f t = 1 ∧ ∀ u < t, f u < 1 := by
  let s := {t : ℝ≥0 | 1 ≤ f t}
  by_cases hs : s.Nonempty
  · let t := sInf s
    have ht : t ∈ s := (isClosed_le continuous_const hf).csInf_mem hs (OrderBot.bddBelow s)
    have ht0 : 0 < t := by
      apply pos_of_ne_zero
      intro he
      have : 1 ≤ f 0 := by simpa [he, s] using ht
      linarith
    have hb u (hu : u < t) : f u < 1 := by
      apply lt_of_not_ge
      intro h
      exact hu.not_ge (csInf_le (OrderBot.bddBelow s) (show u ∈ s from h))
    have ht1 : f t = 1 := by
      by_contra! hn
      have hgt : 1 < f t := lt_of_le_of_ne ht (Ne.symm hn)
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc (show 0 ≤ t from bot_le) hf.continuousOn
        (show (1 : ℝ) ∈ Icc (f 0) (f t) by rw [h0]; exact ⟨zero_le_one, hgt.le⟩)
      have hne : u ≠ t := fun h => hgt.ne (h ▸ he).symm
      exact (hb u (lt_of_le_of_ne hu.2 hne)).ne he
    refine Or.inr ⟨t, le_antisymm (sInf_le ⟨t, ht, rfl⟩) ?_, ht0, ht1, hb⟩
    apply le_sInf
    rintro _ ⟨u, hu, rfl⟩
    change (t : ℝ≥0∞) ≤ (u : ℝ≥0∞)
    exact ENNReal.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow s) hu)
  · left
    have he := Set.not_nonempty_iff_eq_empty.mp hs
    constructor
    · simp [firstExit, ← show s = {t | 1 ≤ f t} from rfl, he]
    · intro u
      exact lt_of_not_ge fun h => hs ⟨u, h⟩

lemma hitting_eq_firstExit (X Y : ℝ≥0 → Ω → ℝ) (ρ : ℝ) (ω : Ω)
    (hX : Continuous (X · ω)) (hY : Continuous (Y · ω))
    (hX0 : X 0 ω = 0) (hY0 : Y 0 ω = 0) :
    OMA.S_mo_91179.hitting X Y ρ ω =
      firstExit (fun t => max |X t ω| |ρ * X t ω + Real.sqrt (1 - ρ ^ 2) * Y t ω|) := by
  let f (t : ℝ≥0) := max |X t ω| |ρ * X t ω + Real.sqrt (1 - ρ ^ 2) * Y t ω|
  have hf : Continuous f := hX.abs.max ((continuous_const.mul hX).add (continuous_const.mul hY)).abs
  have h0 : f 0 = 0 := by simp [f, hX0, hY0]
  change _ = firstExit f
  apply le_antisymm
  · rcases firstExit_spec hf h0 with ⟨h, _⟩ | ⟨t, ht, ht0, ht1, _⟩
    · simp [h]
    · rw [ht]
      apply sInf_le
      refine ⟨t, ht0, rfl, ?_⟩
      rcases le_total |X t ω| |ρ * X t ω + Real.sqrt (1 - ρ ^ 2) * Y t ω| with hh | hh
      · exact Or.inr (by simpa [f, max_eq_right hh] using ht1)
      · exact Or.inl (by simpa [f, max_eq_left hh] using ht1)
  · apply le_sInf
    rintro _ ⟨t, ht0, rfl, ht | ht⟩
    · exact sInf_le ⟨t, le_max_of_le_left ht.ge, rfl⟩
    · exact sInf_le ⟨t, le_max_of_le_right ht.ge, rfl⟩

lemma firstExit_le_iff {f : ℝ≥0 → ℝ} (hf : Continuous f) (h0 : f 0 = 0) (t : ℝ≥0) :
    firstExit f ≤ t ↔ ∃ u ≤ t, 1 ≤ f u := by
  constructor
  · intro h
    rcases firstExit_spec hf h0 with ⟨he, _⟩ | ⟨u, hu, _, he, _⟩
    · simp [he] at h
    · exact ⟨u, ENNReal.coe_le_coe.mp (hu ▸ h), he.ge⟩
  · rintro ⟨u, hu, h⟩
    have h' : firstExit f ≤ (u : ℝ≥0∞) := sInf_le ⟨u, h, rfl⟩
    exact h'.trans (ENNReal.coe_le_coe.mpr hu)

noncomputable def pastMax (t : ℝ≥0) (f : ℝ≥0 → ℝ) : Prop :=
  ∀ n : ℕ, ∃ i : ℕ, 1 - (n + 1 : ℝ)⁻¹ < f (denseSeq (Iic t) i)

lemma pastMax_iff {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    pastMax t f ↔ ∃ u ≤ t, 1 ≤ f u := by
  letI : Nonempty (Iic t) := ⟨⟨t, mem_Iic.mpr le_rfl⟩⟩
  constructor
  · intro h
    have hcompact : IsCompact (Iic t) := by
      convert isCompact_Icc (a := (0 : ℝ≥0)) (b := t) using 1
      ext u
      simp
    obtain ⟨u, hu, hm⟩ := hcompact.exists_isMaxOn ⟨t, mem_Iic.mpr le_rfl⟩ hf.continuousOn
    refine ⟨u, hu, le_of_tendsto' (f := fun n : ℕ => 1 - ((n : ℝ) + 1)⁻¹) (x := atTop) ?_ ?_⟩
    · simpa [one_div] using tendsto_const_nhds.sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · intro n
      obtain ⟨i, hi⟩ := h n
      exact hi.le.trans (hm (denseSeq (Iic t) i).property)
  · rintro ⟨u, hu, h⟩ n
    obtain ⟨i, hi⟩ := (denseRange_denseSeq (Iic t)).exists_mem_open
      (s := {x : Iic t | 1 - ((n : ℝ) + 1)⁻¹ < f x.1})
      (isOpen_lt continuous_const (hf.comp continuous_subtype_val))
      ⟨⟨u, hu⟩, lt_of_lt_of_le (sub_lt_self _ (by positivity)) h⟩
    exact ⟨i, hi⟩

end OMA.Mo91179

namespace OMA.Mo91179
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X Z : ℝ≥0 → Ω → ℝ}

noncomputable def observedTime (s : ℝ≥0) : ℕ → Iic s
  | 0 => ⟨s, mem_Iic.mpr le_rfl⟩
  | n + 1 => by
    letI : Nonempty (Iic s) := ⟨⟨s, mem_Iic.mpr le_rfl⟩⟩
    exact denseSeq (Iic s) n

noncomputable def past (X Z : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    (ℕ ⊕ ℕ) → ℝ :=
  fun k => Sum.elim (fun u => X (observedTime s u) ω) (fun u => Z (observedTime s u) ω) k

lemma past_ae (hX : IsPreBrownianReal X P) (hZ : IsPreBrownianReal Z P) (s : ℝ≥0) :
    AEMeasurable (past X Z s) P := by
  apply aemeasurable_pi_lambda
  rintro (i | i)
  · exact hX.aemeasurable (observedTime s i)
  · exact hZ.aemeasurable (observedTime s i)

lemma joint_gaussian (hX : IsPreBrownianReal X P) (hZ : IsPreBrownianReal Z P)
    (hI : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P) :
    IsGaussianProcess (Sum.elim X Z) P := by
  classical
  constructor
  intro I
  have hi := hI.comp (measurable_pi_lambda _ (fun i : I.toLeft => measurable_pi_apply i.1))
    (measurable_pi_lambda _ (fun i : I.toRight => measurable_pi_apply i.1))
  have hg := hi.hasGaussianLaw (hX.isGaussianProcess.hasGaussianLaw I.toLeft)
    (hZ.isGaussianProcess.hasGaussianLaw I.toRight)
  let L : ((I.toLeft → ℝ) × (I.toRight → ℝ)) →L[ℝ] (I → ℝ) :=
    { toFun := fun x i => match i with
        | ⟨.inl j, hj⟩ => x.1 ⟨j, Finset.mem_toLeft.mpr hj⟩
        | ⟨.inr j, hj⟩ => x.2 ⟨j, Finset.mem_toRight.mpr hj⟩
      map_add' := by intro x y; ext ⟨_ | _, _⟩ <;> rfl
      map_smul' := by intro c x; ext ⟨_ | _, _⟩ <;> rfl
      cont := by
        apply continuous_pi
        rintro ⟨_ | _, _⟩ <;> exact (continuous_apply _).comp (by fun_prop) }
  have he : (fun ω => I.restrict (fun t => Sum.elim X Z t ω)) =
      L ∘ (fun ω => (I.toLeft.restrict (fun t => X t ω), I.toRight.restrict (fun t => Z t ω))) := by
    funext ω i
    obtain ⟨_ | _, _⟩ := i <;> rfl
  rw [he]
  exact hg.map L

noncomputable def linearProcess (X Z : ℝ≥0 → Ω → ℝ) (a b : ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  a * X u ω + b * Z u ω

lemma increment_law (hX : IsPreBrownianReal X P) (hZ : IsPreBrownianReal Z P)
    (hI : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P)
    (a b : ℝ) (s t : ℝ≥0) (hst : s ≤ t) :
    HasLaw (fun ω => linearProcess X Z a b t ω - linearProcess X Z a b s ω)
      (gaussianReal 0 (NNReal.mk (a ^ 2 + b ^ 2) (by positivity) * (t - s))) P := by
  have hx := gaussianReal_const_mul (hX.hasLaw_sub t s) a
  have hz := gaussianReal_const_mul (hZ.hasLaw_sub t s) b
  have hi := hI.comp (φ := fun w => a * (w t - w s)) (ψ := fun w => b * (w t - w s))
    (by fun_prop) (by fun_prop)
  have he : nndist (t : ℝ) s = t - s := by
    apply NNReal.eq
    simp [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)), NNReal.coe_sub hst]
  refine ⟨(hx.aemeasurable.add hz.aemeasurable).congr (ae_of_all _ fun ω => by
    simp [linearProcess]; ring), ?_⟩
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hi hx.map_eq hz.map_eq
  have hf : (fun ω => linearProcess X Z a b t ω - linearProcess X Z a b s ω) =
      (fun ω => a * (X t ω - X s ω)) + (fun ω => b * (Z t ω - Z s ω)) := by
    ext ω
    simp [linearProcess, Pi.add_apply]
    ring
  rw [hf]
  change Measure.map ((((fun w : ℝ≥0 → ℝ => a * (w t - w s)) ∘ fun ω t => X t ω) +
    ((fun w : ℝ≥0 → ℝ => b * (w t - w s)) ∘ fun ω t => Z t ω))) P = _
  rw [hmap]
  congr 1
  · ring
  · apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
    erw [he]
    ring

lemma increment_indep (hX : IsPreBrownianReal X P) (hZ : IsPreBrownianReal Z P)
    (hI : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P)
    (a b : ℝ) (s t : ℝ≥0) (hst : s ≤ t) :
    IndepFun (past X Z s)
      (fun ω => linearProcess X Z a b t ω - linearProcess X Z a b s ω) P := by
  classical
  letI := hX.isGaussianProcess.isProbabilityMeasure
  let D : Unit → Ω → ℝ := fun _ ω => linearProcess X Z a b t ω - linearProcess X Z a b s ω
  let F : (ℕ ⊕ ℕ) → Ω → ℝ := fun k ω => past X Z s ω k
  have hjoint : IsGaussianProcess (Sum.elim F D) P := by
    apply (joint_gaussian hX hZ hI).of_isGaussianProcess
    rintro ((u | u) | _)
    · exact ⟨{Sum.inl (observedTime s u : ℝ≥0)},
        { toFun := fun x => x ⟨Sum.inl (observedTime s u : ℝ≥0), by simp⟩
          map_add' := by simp
          map_smul' := by simp }, fun _ => rfl⟩
    · exact ⟨{Sum.inr (observedTime s u : ℝ≥0)},
        { toFun := fun x => x ⟨Sum.inr (observedTime s u : ℝ≥0), by simp⟩
          map_add' := by simp
          map_smul' := by simp }, fun _ => rfl⟩
    · refine ⟨{Sum.inl s, Sum.inl t, Sum.inr s, Sum.inr t},
        { toFun := fun x => a * x ⟨Sum.inl t, by simp⟩ + b * x ⟨Sum.inr t, by simp⟩ -
            (a * x ⟨Sum.inl s, by simp⟩ + b * x ⟨Sum.inr s, by simp⟩)
          map_add' := by intros; simp; ring
          map_smul' := by intros; simp; ring }, fun _ => rfl⟩
  have hx u := (hX.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hz u := (hZ.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hcross (u v : ℝ≥0) : cov[X u, Z v; P] = 0 :=
    (hI.comp (measurable_pi_apply u) (measurable_pi_apply v)).covariance_eq_zero (hx u) (hz v)
  have hcross' (u v : ℝ≥0) : cov[Z u, X v; P] = 0 :=
    (covariance_comm _ _).trans (hcross v u)
  have hi : IndepFun (fun ω k => F k ω) (fun ω k => D k ω) P := by
    apply hjoint.indepFun_of_covariance_eq_zero
    · rintro (u | u)
      · exact hX.aemeasurable (observedTime s u)
      · exact hZ.aemeasurable (observedTime s u)
    · intro k
      exact (increment_law hX hZ hI a b s t hst).aemeasurable
    · rintro (u | u) k
      all_goals
        simp only [F, D, past, Sum.elim_inl, Sum.elim_inr, linearProcess]
        change cov[_, (fun ω => a * X t ω) + (fun ω => b * Z t ω) -
          ((fun ω => a * X s ω) + (fun ω => b * Z s ω)); P] = 0
        rw [covariance_sub_right, covariance_add_right, covariance_add_right]
        · have hu : (observedTime s u : ℝ≥0) ≤ s := (observedTime s u).2
          simp [covariance_const_mul_right, hX.covariance_fun_eval, hZ.covariance_fun_eval,
            hcross, hcross', min_eq_left (hu.trans hst), min_eq_left hu]
        all_goals first | exact hx _ | exact hz _ | exact (hx _).const_mul _ |
          exact (hz _).const_mul _ | exact ((hx _).const_mul _).add ((hz _).const_mul _)
  exact hi.comp measurable_id (measurable_pi_apply ())

end OMA.Mo91179

namespace OMA.Mo91179
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

noncomputable def clipped (τ : Ω → ℝ≥0∞) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (τ ω) (T : ℝ≥0∞)).toNNReal

lemma clipped_le (τ : Ω → ℝ≥0∞) (T : ℝ≥0) (ω : Ω) : clipped τ T ω ≤ T :=
  ENNReal.coe_le_coe.mp (by
    unfold clipped
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))]
    exact min_le_right _ _)

lemma lt_clipped {τ : Ω → ℝ≥0∞} {T s : ℝ≥0} {ω : Ω} (hs : s < T) :
    s < clipped τ T ω ↔ (s : ℝ≥0∞) < τ ω := by
  rw [← ENNReal.coe_lt_coe, clipped,
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))]
  simp [lt_min_iff, hs]

noncomputable def mesh (T : ℝ≥0) (n : ℕ) : ℝ≥0 := T / ((n : ℝ≥0) + 1)

noncomputable def grid (T : ℝ≥0) (n i : ℕ) : ℝ≥0 := (i : ℝ≥0) * mesh T n

noncomputable def gridIndex (T : ℝ≥0) (n : ℕ) (r : ℝ≥0) : ℕ := ⌈r / mesh T n⌉₊

lemma mesh_pos {T : ℝ≥0} (hT : 0 < T) (n : ℕ) : 0 < mesh T n := by
  unfold mesh
  positivity

lemma grid_last (T : ℝ≥0) (n : ℕ) : grid T n (n + 1) = T := by
  simp [grid, mesh, mul_div_cancel₀ T (show ((n : ℝ≥0) + 1) ≠ 0 by positivity), mul_comm]

lemma grid_mono (T : ℝ≥0) (n : ℕ) : Monotone (grid T n) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

lemma gridIndex_le {T : ℝ≥0} (hT : 0 < T) (n i : ℕ) (r : ℝ≥0) :
    gridIndex T n r ≤ i ↔ r ≤ grid T n i := by
  rw [gridIndex, Nat.ceil_le, div_le_iff₀ (mesh_pos hT n), grid]

lemma grid_tendsto {T r : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun n => grid T n (gridIndex T n r)) atTop (𝓝 r) := by
  have ha n : 0 < mesh T n := mesh_pos hT n
  have hb n : r ≤ grid T n (gridIndex T n r) := (gridIndex_le hT ..).mp le_rfl
  have hc n : grid T n (gridIndex T n r) ≤ r + mesh T n := by
    have h' := Nat.ceil_le_floor_add_one (r / mesh T n)
    have h'' : (gridIndex T n r : ℝ≥0) ≤ r / mesh T n + 1 := by
      have H : (⌊r / mesh T n⌋₊ : ℝ≥0) ≤ r / mesh T n := Nat.floor_le (by positivity)
      exact (Nat.cast_le.mpr h').trans (by rw [Nat.cast_add, Nat.cast_one]; gcongr)
    calc
      _ ≤ (r / mesh T n + 1) * mesh T n := mul_le_mul_of_nonneg_right h'' (by positivity)
      _ = _ := by rw [add_mul, div_mul_cancel₀ _ (ha n).ne', one_mul]
  have hm : Tendsto (mesh T) atTop (𝓝 0) := by
    unfold mesh
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
      (show Tendsto (fun n : ℕ => ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) from by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using tendsto_const_nhds.add hm) hb hc

lemma ae_eval_nat {E : Type*} [MeasurableSpace E] {M : ℕ → Ω → E} {i : Ω → ℕ}
    (hM : ∀ k, AEMeasurable (M k) P) (hi : AEMeasurable i P) :
    AEMeasurable (fun ω => M (i ω) ω) P := by
  choose m hm he using hM
  have H : Measurable (fun p : Ω × ℕ => m p.2 p.1) :=
    measurable_from_prod_countable_left hm
  refine (H.comp_aemeasurable (aemeasurable_id.prodMk hi)).congr ?_
  filter_upwards [ae_all_iff.mpr he] with ω hω
  exact (hω (i ω)).symm

lemma ae_eval_continuous {E : Type*} [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {M : ℝ≥0 → Ω → E} {σ : Ω → ℝ≥0}
    (hm : ∀ t, AEMeasurable (M t) P) (hs : AEMeasurable σ P)
    (hc : ∀ᵐ ω ∂P, Continuous (M · ω)) :
    AEMeasurable (fun ω => M (σ ω) ω) P := by
  apply aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun n : ℕ => fun ω => M (grid 1 n (gridIndex 1 n (σ ω))) ω)
  · intro n
    exact ae_eval_nat (fun i => hm (grid 1 n i))
      (Nat.measurable_ceil.comp_aemeasurable (hs.div aemeasurable_const))
  · filter_upwards [hc] with ω hω
    exact (hω.tendsto _).comp (grid_tendsto (by norm_num))

/- Approximate a bounded stopping time from above by finite time grids. -/
lemma sample_stopped {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {M : ℝ≥0 → Ω → E} {τ : Ω → ℝ≥0∞} {T : ℝ≥0}
    (hm : ∀ t, AEMeasurable (M t) P) (ht : AEMeasurable τ P)
    (hcont : ∀ᵐ ω ∂P, Continuous (M · ω))
    (C : ℝ) (hC : ∀ t ≤ T, ∀ ω, ‖M t ω‖ ≤ C)
    (hstep : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      (∫ ω, {ω | (s : ℝ≥0∞) < τ ω}.indicator (M t) ω ∂P) =
      ∫ ω, {ω | (s : ℝ≥0∞) < τ ω}.indicator (M s) ω ∂P) :
    (∫ ω, M (clipped τ T ω) ω ∂P) = ∫ ω, M 0 ω ∂P := by
  classical
  obtain rfl | hT := eq_or_ne T 0
  · simp [clipped]
  have hTpos := pos_of_ne_zero hT
  let K n ω := gridIndex T n (clipped τ T ω)
  let S n i ω := M (grid T n (min i (K n ω))) ω
  have hK n : AEMeasurable (K n) P := by
    apply Nat.measurable_ceil.comp_aemeasurable
    exact (ENNReal.measurable_toNNReal.comp_aemeasurable (ht.min aemeasurable_const)).div
      aemeasurable_const
  have hk n ω : K n ω ≤ n + 1 := (gridIndex_le hTpos ..).mpr
    (by rw [grid_last]; exact clipped_le _ _ _)
  have hs n i : AEMeasurable (S n i) P :=
    ae_eval_nat (fun k => hm (grid T n k)) (aemeasurable_const.min (hK n))
  have hB n i ω : ‖S n i ω‖ ≤ C := hC _ (by
    exact (grid_mono T n ((min_le_right i _).trans (hk n ω))).trans_eq (grid_last T n)) _
  have hsi n i : Integrable (S n i) P :=
    Integrable.of_bound (hs n i).aestronglyMeasurable C (ae_of_all _ (hB n i))
  have hsum n i (hi : i ≤ n + 1) :
      (∫ ω, S n i ω ∂P) = ∫ ω, M 0 ω ∂P := by
    induction i with
    | zero => simp [S, grid]
    | succ i ih =>
      have hi' : i ≤ n + 1 := Nat.le_of_succ_le hi
      let s := grid T n i
      let t := grid T n (i + 1)
      have hst : s ≤ t := grid_mono T n (Nat.le_succ _)
      have htT : t ≤ T := (grid_mono T n hi).trans_eq (grid_last T n)
      by_cases hst' : s < T
      · -- Only paths that survive to the left endpoint contribute to the increment.
        have he : (fun ω => S n (i + 1) ω - S n i ω) =
            fun ω => {ω | (s : ℝ≥0∞) < τ ω}.indicator (M t) ω -
              {ω | (s : ℝ≥0∞) < τ ω}.indicator (M s) ω := by
          funext ω
          have hii : K n ω ≤ i ↔ clipped τ T ω ≤ s := gridIndex_le hTpos ..
          by_cases hj : K n ω ≤ i
          · have hh : ω ∉ {ω | (s : ℝ≥0∞) < τ ω} := fun h =>
              (not_lt_of_ge (hii.mp hj)) (lt_clipped hst' |>.mpr h)
            simp [S, min_eq_right hj, min_eq_right (hj.trans (Nat.le_succ _)), hh]
          · have hji : i + 1 ≤ K n ω := Nat.succ_le_of_lt (Nat.lt_of_not_ge hj)
            have hh : ω ∈ {ω | (s : ℝ≥0∞) < τ ω} :=
              lt_clipped hst' |>.mp (lt_of_not_ge (hii.not.mp hj))
            simp [S, min_eq_left hji, min_eq_left ((Nat.le_succ _).trans hji), hh, s, t]
        have hmI q (hq : q ≤ T) : Integrable ({ω | (s : ℝ≥0∞) < τ ω}.indicator (M q)) P :=
          (Integrable.of_bound (hm q).aestronglyMeasurable C (ae_of_all _ (hC q hq))).indicator₀
            (nullMeasurableSet_lt aemeasurable_const ht)
        have heq : (∫ ω, S n (i + 1) ω ∂P) = ∫ ω, S n i ω ∂P := by
          rw [← sub_eq_zero, ← integral_sub (hsi n _) (hsi n _), he,
            integral_sub (hmI t htT) (hmI s (hst.trans htT)), hstep s t hst htT, sub_self]
        exact heq.trans (ih hi')
      · have hii ω : K n ω ≤ i := (gridIndex_le hTpos ..).mpr
          ((clipped_le τ T ω).trans (le_of_not_gt hst'))
        have he : S n (i + 1) = S n i := by
          funext ω
          simp [S, min_eq_right (hii ω), min_eq_right ((hii ω).trans (Nat.le_succ _))]
        rw [he]
        exact ih hi'
  refine tendsto_nhds_unique (l := atTop)
    (f := fun n => ∫ ω, S n (n + 1) ω ∂P) ?_ ?_
  · apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · exact fun n => (hs n (n + 1)).aestronglyMeasurable
    · exact integrable_const C
    · exact fun n => ae_of_all _ (hB n (n + 1))
    · filter_upwards [hcont] with ω hω
      have H := (hω.tendsto (clipped τ T ω)).comp (grid_tendsto (r := clipped τ T ω) hTpos)
      simpa [S, min_eq_right (hk _ _), K, Function.comp_def] using H
  · simpa [hsum] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∫ ω, M 0 ω ∂P) atTop _)

end OMA.Mo91179

namespace OMA.Mo91179
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : ℝ≥0 → Ω → ℝ}

noncomputable def radius (X Z : ℝ≥0 → Ω → ℝ) (c d : ℝ) (ω : Ω) (t : ℝ≥0) : ℝ :=
  max |X t ω| |linearProcess X Z c d t ω|

noncomputable def exitTime (X Z : ℝ≥0 → Ω → ℝ) (c d : ℝ) (ω : Ω) : ℝ≥0∞ :=
  firstExit (radius X Z c d ω)

lemma radius_cont {ω : Ω} (hx : Continuous (X · ω)) (hz : Continuous (Z · ω)) (c d : ℝ) :
    Continuous (radius X Z c d ω) :=
  hx.abs.max ((continuous_const.mul hx).add (continuous_const.mul hz)).abs

lemma radius_zero {ω : Ω} (hx : X 0 ω = 0) (hz : Z 0 ω = 0) (c d : ℝ) :
    radius X Z c d ω 0 = 0 := by simp [radius, linearProcess, hx, hz]

noncomputable def survived (c d : ℝ) : Set ((ℕ ⊕ ℕ) → ℝ) :=
  {w | ¬ ∀ n : ℕ, ∃ i : ℕ, 1 - ((n : ℝ) + 1)⁻¹ <
    max |w (.inl (i + 1))| |c * w (.inl (i + 1)) + d * w (.inr (i + 1))|}

lemma survived_measurable (c d : ℝ) : MeasurableSet (survived c d) := by
  change MeasurableSet ({w : (ℕ ⊕ ℕ) → ℝ | ∀ n : ℕ, ∃ i : ℕ, 1 - ((n : ℝ) + 1)⁻¹ <
      max |w (.inl (i + 1))| |c * w (.inl (i + 1)) + d * w (.inr (i + 1))|}ᶜ)
  apply MeasurableSet.compl
  simp only [Set.setOf_forall, Set.setOf_exists]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro i
  apply measurableSet_lt measurable_const
  fun_prop

lemma survived_iff {ω : Ω} (hx : Continuous (X · ω)) (hz : Continuous (Z · ω))
    (hx0 : X 0 ω = 0) (hz0 : Z 0 ω = 0) (c d : ℝ) (s : ℝ≥0) :
    past X Z s ω ∈ survived c d ↔ (s : ℝ≥0∞) < exitTime X Z c d ω := by
  rw [lt_iff_not_ge, exitTime, firstExit_le_iff (radius_cont hx hz c d) (radius_zero hx0 hz0 c d),
    ← pastMax_iff (radius_cont hx hz c d)]
  rfl

lemma exitTime_ae (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P) (c d : ℝ) :
    AEMeasurable (exitTime X Z c d) P := by
  apply NullMeasurable.aemeasurable
  change Measurable (α := NullMeasurableSpace Ω P) (exitTime X Z c d)
  apply measurable_of_Iic
  intro q
  by_cases hq : q = ⊤
  · simp [hq]
  lift q to ℝ≥0 using hq
  have hsurv : NullMeasurableSet ((past X Z q) ⁻¹' survived c d) P :=
    (past_ae hX.toIsPreBrownianReal hZ.toIsPreBrownianReal q).nullMeasurable
      (survived_measurable _ _)
  apply hsurv.compl.congr
  filter_upwards [hX.cont, hZ.cont, hX.eval_zero_ae_eq_zero, hZ.eval_zero_ae_eq_zero]
    with ω hx hz hx0 hz0
  change (past X Z q ω ∉ survived c d) = (exitTime X Z c d ω ≤ (q : ℝ≥0∞))
  rw [survived_iff hx hz hx0 hz0, not_lt]

noncomputable def expMart (X Z : ℝ≥0 → Ω → ℝ) (a b : ℝ) (s : ℝ≥0) (ω : Ω) : ℂ :=
  Complex.exp (((a ^ 2 + b ^ 2) * (s : ℝ) / 2 : ℝ) : ℂ) *
    Complex.exp ((linearProcess X Z a b s ω : ℂ) * Complex.I)

lemma expMart_ae (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P) (a b : ℝ) (s : ℝ≥0) :
    AEMeasurable (expMart X Z a b s) P := by
  unfold expMart linearProcess
  have hx := hX.aemeasurable s
  have hz := hZ.aemeasurable s
  fun_prop

lemma expMart_norm (a b : ℝ) (s : ℝ≥0) (ω : Ω) :
    ‖expMart X Z a b s ω‖ = Real.exp ((a ^ 2 + b ^ 2) * (s : ℝ) / 2) := by
  unfold expMart
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp_ofReal]

lemma expMart_step (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hI : IndepFun (fun ω u => X u ω) (fun ω u => Z u ω) P)
    (a b c d : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, {ω | (s : ℝ≥0∞) < exitTime X Z c d ω}.indicator (expMart X Z a b t) ω ∂P) =
      ∫ ω, {ω | (s : ℝ≥0∞) < exitTime X Z c d ω}.indicator (expMart X Z a b s) ω ∂P := by
  classical
  let F := past X Z s
  let D := fun ω => linearProcess X Z a b t ω - linearProcess X Z a b s ω
  let ψ := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
  let φ := (survived c d).indicator (fun w =>
    Complex.exp (((a ^ 2 + b ^ 2) * (s : ℝ) / 2 : ℝ) : ℂ) *
      ψ (a * w (.inl 0) + b * w (.inr 0)))
  let K := Complex.exp (((a ^ 2 + b ^ 2) * ((t : ℝ) - s) / 2 : ℝ) : ℂ)
  have hφ : Measurable φ := by
    apply Measurable.indicator _ (survived_measurable ..)
    unfold ψ
    fun_prop
  have hψ : Measurable ψ := by unfold ψ; fun_prop
  have hF := past_ae hX.toIsPreBrownianReal hZ.toIsPreBrownianReal s
  let v := NNReal.mk (a ^ 2 + b ^ 2) (by positivity) * (t - s)
  have hD : HasLaw D (gaussianReal 0 v) P :=
    increment_law hX.toIsPreBrownianReal hZ.toIsPreBrownianReal hI a b s t hst
  have h := (increment_indep hX.toIsPreBrownianReal hZ.toIsPreBrownianReal hI a b s t hst).comp hφ hψ
  have hmul := h.integral_fun_mul_eq_mul_integral
    ((hφ.comp_aemeasurable hF).aestronglyMeasurable)
    ((hψ.comp_aemeasurable hD.aemeasurable).aestronglyMeasurable)
  have hgauss : (∫ ω, ψ (D ω) ∂P) = K⁻¹ := by
    change (∫ ω, (ψ ∘ fun ω => linearProcess X Z a b t ω - linearProcess X Z a b s ω) ω ∂P) = _
    rw [hD.integral_comp hψ.aestronglyMeasurable]
    change (∫ x : ℝ, Complex.exp ((x : ℂ) * Complex.I) ∂_) = _
    have hc : charFun (gaussianReal 0 v) (1 : ℝ) =
        ∫ x : ℝ, Complex.exp ((x : ℂ) * Complex.I) ∂gaussianReal 0 v := by
      simp [charFun_apply_real]
    rw [← hc, charFun_gaussianReal]
    unfold K v
    rw [← Complex.exp_neg]
    congr 1
    simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, zero_mul, zero_sub,
      one_pow, mul_one, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_sub hst]
    push_cast
    ring
  have he u : (fun ω => {ω | (s : ℝ≥0∞) < exitTime X Z c d ω}.indicator (expMart X Z a b u) ω) =ᵐ[P]
      fun ω => (F ⁻¹' survived c d).indicator (expMart X Z a b u) ω := by
    filter_upwards [hX.cont, hZ.cont, hX.eval_zero_ae_eq_zero, hZ.eval_zero_ae_eq_zero]
      with ω hx hz hx0 hz0
    have H := survived_iff hx hz hx0 hz0 c d s
    by_cases hh : F ω ∈ survived c d
    · have h' : ω ∈ {ω | (s : ℝ≥0∞) < exitTime X Z c d ω} := H.mp hh
      have h'' : ω ∈ F ⁻¹' survived c d := hh
      rw [indicator_of_mem h', indicator_of_mem h'']
    · have h' : ω ∉ {ω | (s : ℝ≥0∞) < exitTime X Z c d ω} := fun h => hh (H.mpr h)
      have h'' : ω ∉ F ⁻¹' survived c d := hh
      rw [indicator_of_notMem h', indicator_of_notMem h'']
  rw [integral_congr_ae (he t), integral_congr_ae (he s)]
  have hs : (fun ω => (F ⁻¹' survived c d).indicator (expMart X Z a b s) ω) = fun ω => φ (F ω) := by
    funext ω
    by_cases hω : F ω ∈ survived c d <;>
      simp [φ, indicator, hω, F, past, observedTime, expMart, linearProcess, ψ]
  have ht : (fun ω => (F ⁻¹' survived c d).indicator (expMart X Z a b t) ω) =
      fun ω => K * (φ (F ω) * ψ (D ω)) := by
    funext ω
    by_cases hω : F ω ∈ survived c d
    · rw [indicator_of_mem (show ω ∈ F ⁻¹' survived c d from hω)]
      simp only [φ, indicator_of_mem hω, F, past, observedTime, Sum.elim_inl, Sum.elim_inr,
        expMart, ψ, D, K]
      simp_rw [← Complex.exp_add]
      congr 1
      unfold linearProcess
      push_cast
      ring
    · rw [indicator_of_notMem (show ω ∉ F ⁻¹' survived c d from hω)]
      simp [φ, indicator_of_notMem hω]
  rw [ht, hs, integral_const_mul]
  change _ * (∫ ω, (φ ∘ F) ω * (ψ ∘ D) ω ∂P) = _
  rw [hmul]
  change _ * (_ * (∫ ω, ψ (D ω) ∂P)) = _
  rw [hgauss]
  have hK : K ≠ 0 := Complex.exp_ne_zero _
  field_simp
  <;> rfl

lemma stopped_cos (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hI : IndepFun (fun ω u => X u ω) (fun ω u => Z u ω) P)
    (a b c d : ℝ) (T : ℝ≥0) :
    let r := clipped (exitTime X Z c d) T
    (∫ ω, Real.exp ((a ^ 2 + b ^ 2) * (r ω : ℝ) / 2) *
      Real.cos (linearProcess X Z a b (r ω) ω) ∂P) = 1 := by
  dsimp
  let r := clipped (exitTime X Z c d) T
  have H := sample_stopped (M := expMart X Z a b) (τ := exitTime X Z c d)
    (T := T) (expMart_ae hX hZ a b) (exitTime_ae hX hZ c d) (by
      filter_upwards [hX.cont, hZ.cont] with ω hx hz
      unfold expMart linearProcess
      fun_prop) (Real.exp ((a ^ 2 + b ^ 2) * (T : ℝ) / 2)) (by
      intro t ht ω
      rw [expMart_norm]
      gcongr) (fun _ _ hst _ => expMart_step hX hZ hI a b c d hst)
  have h0 : (∫ ω, expMart X Z a b 0 ω ∂P) = 1 := by
    rw [integral_congr_ae (g := fun _ => (1 : ℂ)) ?_, integral_const]
    · simp
    · filter_upwards [hX.eval_zero_ae_eq_zero, hZ.eval_zero_ae_eq_zero] with ω hx hz
      simp [expMart, linearProcess, hx, hz]
  rw [h0] at H
  have hM : AEMeasurable (fun ω => expMart X Z a b (r ω) ω) P := by
    apply ae_eval_continuous (M := expMart X Z a b) (σ := r) (expMart_ae hX hZ a b)
    · exact ENNReal.measurable_toNNReal.comp_aemeasurable ((exitTime_ae hX hZ c d).min aemeasurable_const)
    · filter_upwards [hX.cont, hZ.cont] with ω hx hz
      unfold expMart linearProcess
      fun_prop
  have hInt : Integrable (fun ω => expMart X Z a b (r ω) ω) P :=
    Integrable.of_bound hM.aestronglyMeasurable (Real.exp ((a ^ 2 + b ^ 2) * (T : ℝ) / 2))
      (ae_of_all _ (fun ω => by
        rw [expMart_norm]
        have h := clipped_le (exitTime X Z c d) T ω
        gcongr))
  have hreal := congrArg Complex.re H
  have hre : (∫ ω, (expMart X Z a b (r ω) ω).re ∂P) =
      (∫ ω, expMart X Z a b (r ω) ω ∂P).re := integral_re hInt
  calc
    _ = ∫ ω, (expMart X Z a b (r ω) ω).re ∂P := by
      apply integral_congr_ae
      apply ae_of_all
      intro ω
      dsimp only [expMart]
      rw [← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    _ = 1 := hre.trans hreal

end OMA.Mo91179

namespace OMA.Mo91179
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/- Extract the second moment from the stopped cosine identity at frequency zero. -/
noncomputable def expRatio : ℝ → ℝ := dslope Real.exp 0

lemma expRatio_zero : expRatio 0 = 1 := by simp [expRatio, dslope_same]

lemma expRatio_cont : Continuous expRatio := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain rfl | hx := eq_or_ne x 0
  · exact continuousAt_dslope_same.mpr Real.differentiable_exp.differentiableAt
  · exact (continuousAt_dslope_of_ne hx).mpr Real.continuous_exp.continuousAt

lemma cosine_increment (k q x : ℝ) :
    Real.exp (k ^ 2 * q / 2) * Real.cos (k * x) - 1 =
      k ^ 2 / 2 * (q * expRatio (k ^ 2 * q / 2) * Real.cos (k * x)
        - x ^ 2 * Real.sinc (k * x / 2) ^ 2) := by
  have h := sub_smul_dslope Real.exp (0 : ℝ) (k ^ 2 * q / 2)
  simp only [sub_zero, smul_eq_mul, Real.exp_zero] at h
  have hs : (k * x / 2) * Real.sinc (k * x / 2) = Real.sin (k * x / 2) := by
    by_cases hh : k * x / 2 = 0
    · simp [hh]
    · rw [Real.sinc_of_ne_zero hh]; exact mul_div_cancel₀ _ hh
  have hc := Real.cos_two_mul_eq_one_sub (k * x / 2)
  rw [show 2 * (k * x / 2) = k * x by ring, ← hs] at hc
  calc
    _ = (Real.exp (k ^ 2 * q / 2) - 1) * Real.cos (k * x) + (Real.cos (k * x) - 1) := by ring
    _ = _ := by rw [← h, sub_eq_iff_eq_add.mp (show Real.cos (k * x) - 1 =
      -(2 * (k * x / 2 * Real.sinc (k * x / 2)) ^ 2) by linarith [hc])]; unfold expRatio; ring

lemma second_from_cos {L Q : Ω → ℝ} (hl : AEMeasurable L P) (hq : AEMeasurable Q P)
    (B C : ℝ) (hb : ∀ᵐ ω ∂P, |L ω| ≤ B) (hc : ∀ᵐ ω ∂P, Q ω ∈ Icc 0 C)
    (hm : ∀ k : ℝ, (∫ ω, Real.exp (k ^ 2 * Q ω / 2) * Real.cos (k * L ω) ∂P) = 1) :
    (∫ ω, L ω ^ 2 ∂P) = ∫ ω, Q ω ∂P := by
  classical
  let k (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hk n : 0 < k n := by unfold k; positivity
  have hk1 n : k n ≤ 1 := by
    unfold k
    apply inv_le_one_of_one_le₀
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg _]
  have hC : 0 ≤ C := by
    obtain ⟨ω, hω⟩ := hc.exists
    exact hω.1.trans hω.2
  obtain ⟨m, hm', hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).exists_isMaxOn
    ⟨0, le_rfl, hC⟩ expRatio_cont.abs.continuousOn
  let J (n : ℕ) (ω : Ω) :=
    Q ω * expRatio (k n ^ 2 * Q ω / 2) * Real.cos (k n * L ω) -
      L ω ^ 2 * Real.sinc (k n * L ω / 2) ^ 2
  have hJm n : AEStronglyMeasurable (J n) P := by
    apply AEMeasurable.aestronglyMeasurable
    have he : Measurable expRatio := expRatio_cont.measurable
    unfold J
    fun_prop
  have hbound n : ∀ᵐ ω ∂P, ‖J n ω‖ ≤ C * |expRatio m| + B ^ 2 := by
    filter_upwards [hb, hc] with ω hω hqω
    have hI : k n ^ 2 * Q ω / 2 ∈ Icc 0 C := by
      have hp : k n ^ 2 ≤ 1 := by nlinarith [hk n, hk1 n, mul_nonneg (hk n).le (sub_nonneg.mpr (hk1 n))]
      have hQ : 0 ≤ Q ω := hqω.1
      refine ⟨by positivity, ?_⟩
      nlinarith [hqω.2, mul_nonneg (sub_nonneg.mpr hp) hQ]
    have hb₀ := (abs_nonneg (L ω)).trans hω
    have H := (hmax hI : |expRatio (k n ^ 2 * Q ω / 2)| ≤ |expRatio m|)
    rw [Real.norm_eq_abs]
    unfold J
    apply (abs_sub ..).trans
    simp only [abs_mul, abs_pow, abs_of_nonneg hqω.1]
    calc
      _ ≤ C * |expRatio m| * 1 + B ^ 2 * 1 ^ 2 := by
        apply add_le_add
        · exact mul_le_mul (mul_le_mul hqω.2 H (abs_nonneg _) hC)
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        · exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hω _)
            (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one _) _) (by positivity) (by positivity)
      _ = _ := by ring
  have hJ n : Integrable (J n) P := .of_bound (hJm n) _ (hbound n)
  have hjzero n : (∫ ω, J n ω ∂P) = 0 := by
    have he : (fun ω => Real.exp (k n ^ 2 * Q ω / 2) * Real.cos (k n * L ω)) =
        fun ω => k n ^ 2 / 2 * J n ω + 1 := by
      funext ω
      have hh := cosine_increment (k n) (Q ω) (L ω)
      unfold J
      linarith only [hh]
    have H := hm (k n)
    rw [he, integral_add ((hJ n).const_mul _) (integrable_const _),
      integral_const_mul, integral_const] at H
    simp only [probReal_univ, one_smul] at H
    exact (mul_eq_zero.mp (by linarith only [H] : k n ^ 2 / 2 * (∫ ω, J n ω ∂P) = 0)).resolve_left (by positivity)
  have hk0 : Tendsto k atTop (𝓝 0) := by
    simpa [k, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => J n ω) atTop (𝓝 (Q ω - L ω ^ 2)) := by
    apply ae_of_all
    intro ω
    have hq0 : Tendsto (fun n => k n ^ 2 * Q ω / 2) atTop (𝓝 0) := by
      simpa using ((hk0.pow 2).mul_const (Q ω)).div_const 2
    have hl0 : Tendsto (fun n => k n * L ω) atTop (𝓝 0) := by simpa using hk0.mul_const (L ω)
    have hA := (expRatio_cont.tendsto 0).comp hq0
    have hB := (Real.continuous_cos.tendsto 0).comp hl0
    have hD := (Real.continuous_sinc.tendsto 0).comp
      (show Tendsto (fun n => k n * L ω / 2) atTop (𝓝 0) by simpa using hl0.div_const 2)
    have H := ((hA.const_mul (Q ω)).mul hB).sub ((hD.pow 2).const_mul (L ω ^ 2))
    simpa [J, Function.comp_def, expRatio_zero] using H
  have H := tendsto_integral_of_dominated_convergence _ hJm
    (integrable_const (C * |expRatio m| + B ^ 2)) hbound hconv
  have h0 : (∫ ω, Q ω - L ω ^ 2 ∂P) = 0 := tendsto_nhds_unique H (by
    simpa only [hjzero] using (tendsto_const_nhds (x := (0 : ℝ))))
  have hiQ : Integrable Q P := .of_bound hq.aestronglyMeasurable C (by
    filter_upwards [hc] with ω hω using by simpa [Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2)
  have hiL : Integrable (fun ω => L ω ^ 2) P := .of_bound (hl.pow_const 2).aestronglyMeasurable (B ^ 2) (by
    filter_upwards [hb] with ω hω
    simp only [Real.norm_eq_abs, abs_pow]
    gcongr)
  rw [integral_sub hiQ hiL] at h0
  exact (sub_eq_zero.mp h0).symm

end OMA.Mo91179

namespace OMA.Mo91179
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : ℝ≥0 → Ω → ℝ}

lemma radius_clipped {ω : Ω} (hx : Continuous (X · ω)) (hz : Continuous (Z · ω))
    (hx0 : X 0 ω = 0) (hz0 : Z 0 ω = 0) (c d : ℝ) (T : ℝ≥0) :
    radius X Z c d ω (clipped (exitTime X Z c d) T ω) ≤ 1 := by
  rcases firstExit_spec (radius_cont hx hz c d) (radius_zero hx0 hz0 c d) with ⟨he, hh⟩ | ⟨t, ht, _, he, hh⟩
  · have h : exitTime X Z c d ω = ⊤ := he
    simp only [clipped, h, min_eq_right le_top, ENNReal.toNNReal_coe]
    exact (hh T).le
  · have h : exitTime X Z c d ω = t := ht
    simp only [clipped, h, ← ENNReal.coe_min, ENNReal.toNNReal_coe]
    by_cases hT : t ≤ T
    · simpa [min_eq_left hT] using he.le
    · rw [min_eq_right (le_of_not_ge hT)]
      exact (hh _ (lt_of_not_ge hT)).le

lemma radius_at_exit {ω : Ω} (hx : Continuous (X · ω)) (hz : Continuous (Z · ω))
    (hx0 : X 0 ω = 0) (hz0 : Z 0 ω = 0) (c d : ℝ)
    (hfin : exitTime X Z c d ω ≠ ⊤) :
    radius X Z c d ω (exitTime X Z c d ω).toNNReal = 1 := by
  rcases firstExit_spec (radius_cont hx hz c d) (radius_zero hx0 hz0 c d) with ⟨he, _⟩ | ⟨t, ht, _, he, _⟩
  · exact False.elim (hfin he)
  · have h : exitTime X Z c d ω = t := ht
    simpa only [h, ENNReal.toNNReal_coe] using he

lemma radius_before_exit {ω : Ω} (hx : Continuous (X · ω)) (hz : Continuous (Z · ω))
    (hx0 : X 0 ω = 0) (hz0 : Z 0 ω = 0) (c d : ℝ) (T : ℝ≥0)
    (hT : (T : ℝ≥0∞) < exitTime X Z c d ω) : radius X Z c d ω T < 1 := by
  by_contra! h
  exact hT.not_ge ((firstExit_le_iff (radius_cont hx hz c d) (radius_zero hx0 hz0 c d) T).mpr
    ⟨T, le_rfl, h⟩)

lemma clipped_second (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hI : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P) (a b c d : ℝ) (T : ℝ≥0)
    (hB : ∀ᵐ ω ∂P, |linearProcess X Z a b (clipped (exitTime X Z c d) T ω) ω| ≤ 1) :
    (∫ ω, (linearProcess X Z a b (clipped (exitTime X Z c d) T ω) ω)^2 ∂P) =
      (a ^ 2 + b ^ 2) * (∫ ω, (clipped (exitTime X Z c d) T ω : ℝ) ∂P) := by
  let r := clipped (exitTime X Z c d) T
  have hr : AEMeasurable r P :=
    ENNReal.measurable_toNNReal.comp_aemeasurable ((exitTime_ae hX hZ c d).min aemeasurable_const)
  have hx := ae_eval_continuous hX.aemeasurable hr hX.cont
  have hz := ae_eval_continuous hZ.aemeasurable hr hZ.cont
  have hl : AEMeasurable (fun ω => linearProcess X Z a b (r ω) ω) P := by
    exact (aemeasurable_const.mul hx).add (aemeasurable_const.mul hz)
  have hq : AEMeasurable (fun ω => (a ^ 2 + b ^ 2) * (r ω : ℝ)) P := by fun_prop
  rw [← integral_const_mul]
  apply second_from_cos hl hq 1 ((a ^ 2 + b ^ 2) * (T : ℝ)) hB
  · apply ae_of_all
    intro ω
    refine ⟨by positivity, ?_⟩
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (clipped_le ..)) (by positivity)
  · intro k
    have H := stopped_cos hX hZ hI (k * a) (k * b) c d T
    change (∫ ω, Real.exp (((k * a) ^ 2 + (k * b) ^ 2) * (r ω : ℝ) / 2) *
      Real.cos (linearProcess X Z (k * a) (k * b) (r ω) ω) ∂P) = 1 at H
    have ee (ω : Ω) : linearProcess X Z (k * a) (k * b) (r ω) ω =
        k * linearProcess X Z a b (r ω) ω := by
      unfold linearProcess
      ring
    simp_rw [ee, show (k * a) ^ 2 + (k * b) ^ 2 = k ^ 2 * (a ^ 2 + b ^ 2) by ring, mul_assoc] at H
    exact H

lemma ae_clipped_limit {τ : Ω → ℝ≥0∞} (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, clipped τ (n : ℝ≥0) ω = (τ ω).toNNReal := by
  filter_upwards [hf] with ω hω
  rw [eventually_atTop]
  refine ⟨⌈(τ ω).toNNReal⌉₊, fun n hn => ?_⟩
  have h : (τ ω).toNNReal ≤ (n : ℝ≥0) := Nat.ceil_le.mp hn
  have H := ENNReal.coe_le_coe.mpr h
  rw [ENNReal.coe_toNNReal hω] at H
  unfold clipped
  rw [min_eq_left H]

lemma exit_second (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hI : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P) (a b c d : ℝ)
    (hfin : (∫⁻ ω, exitTime X Z c d ω ∂P) ≠ ⊤)
    (hB : ∀ T, ∀ᵐ ω ∂P, |linearProcess X Z a b (clipped (exitTime X Z c d) T ω) ω| ≤ 1) :
    (∫ ω, (linearProcess X Z a b (exitTime X Z c d ω).toNNReal ω) ^ 2 ∂P) =
      (a ^ 2 + b ^ 2) * (∫⁻ ω, exitTime X Z c d ω ∂P).toReal := by
  let τ := exitTime X Z c d
  let r (n : ℕ) := clipped τ (n : ℝ≥0)
  have hτ : AEMeasurable τ P := exitTime_ae hX hZ c d
  have hf := ae_lt_top' hτ hfin
  have he := ae_clipped_limit (hf.mono fun _ h => h.ne)
  have hr n : AEMeasurable (r n) P :=
    ENNReal.measurable_toNNReal.comp_aemeasurable (hτ.min aemeasurable_const)
  have hL n : AEMeasurable (fun ω => (linearProcess X Z a b (r n ω) ω) ^ 2) P := by
    have hx := ae_eval_continuous hX.aemeasurable (hr n) hX.cont
    have hz := ae_eval_continuous hZ.aemeasurable (hr n) hZ.cont
    exact ((aemeasurable_const.mul hx).add (aemeasurable_const.mul hz)).pow_const 2
  have hLI := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (hL n).aestronglyMeasurable) (integrable_const 1)
    (fun n => (hB n).mono fun ω hω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hω)
    (f := fun ω => (linearProcess X Z a b (τ ω).toNNReal ω) ^ 2)
    (he.mono fun ω hω => by
      exact (tendsto_const_nhds (x := (linearProcess X Z a b (τ ω).toNNReal ω) ^ 2)).congr'
        (hω.mono fun n hn => congrArg (fun t => (linearProcess X Z a b t ω) ^ 2) hn.symm))
  have hRI := tendsto_integral_of_dominated_convergence (fun ω => (τ ω).toReal)
    (fun n => (hr n).coe_nnreal_real.aestronglyMeasurable)
    (integrable_toReal_of_lintegral_ne_top hτ hfin)
    (fun n => hf.mono fun ω hω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact ENNReal.toReal_mono hω.ne (min_le_left _ _))
    (f := fun ω => (τ ω).toReal)
    (he.mono fun ω hω => by
      exact tendsto_const_nhds.congr' (hω.mono fun n hn => by
        change (τ ω).toReal = (r n ω : ℝ)
        rw [show r n ω = (τ ω).toNNReal from hn]
        rfl))
  rw [integral_toReal hτ hf] at hRI
  refine tendsto_nhds_unique hLI ((hRI.const_mul (a ^ 2 + b ^ 2)).congr' ?_)
  apply Eventually.of_forall
  intro n
  exact (clipped_second hX hZ hI a b c d n (hB n)).symm

lemma exitTime_coordinate_le (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hI : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P) :
    (∫⁻ ω, exitTime X Z 0 0 ω ∂P) ≤ 1 := by
  let τ := exitTime X Z 0 0
  have hB T : ∀ᵐ ω ∂P, |linearProcess X Z 1 0 (clipped τ T ω) ω| ≤ 1 := by
    filter_upwards [hX.cont, hZ.cont, hX.eval_zero_ae_eq_zero, hZ.eval_zero_ae_eq_zero]
      with ω hx hz hx0 hz0
    have h := radius_clipped hx hz hx0 hz0 0 0 T
    simpa [radius, linearProcess] using h
  have hi (T : ℝ≥0) : (∫⁻ ω, min (τ ω) (T : ℝ≥0∞) ∂P) ≤ 1 := by
    have ht : AEMeasurable (fun ω => min (τ ω) (T : ℝ≥0∞)) P :=
      (exitTime_ae hX hZ 0 0).min aemeasurable_const
    have hf : ∀ᵐ ω ∂P, min (τ ω) (T : ℝ≥0∞) < ⊤ :=
      ae_of_all _ fun ω => (min_le_right _ _).trans_lt ENNReal.coe_lt_top
    have hN : (∫⁻ ω, min (τ ω) (T : ℝ≥0∞) ∂P) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top
      (by simpa using (lintegral_mono (μ := P) (fun ω => (min_le_right (τ ω) (T : ℝ≥0∞)))))
    apply (ENNReal.toReal_le_toReal hN (by simp)).mp
    rw [← integral_toReal ht hf]
    have hm := clipped_second hX hZ hI 1 0 0 0 T (hB T)
    norm_num at hm
    change (∫ ω, (clipped τ T ω : ℝ) ∂P) ≤ _
    rw [← hm]
    simpa using (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (integrable_const (1 : ℝ)) ((hB T).mono fun ω hω => (sq_le_one_iff_abs_le_one _).mpr hω))
  have he ω : τ ω = ⨆ n : ℕ, min (τ ω) (n : ℝ≥0∞) := by
    symm
    apply iSup_eq_of_tendsto (fun _ _ hij => min_le_min_left _ (Nat.cast_le.mpr hij))
    have hc : Tendsto (fun n : ℕ => (n : ℝ≥0∞)) atTop (𝓝 ⊤) := by
      simpa only [ENNReal.iSup_natCast] using
        tendsto_atTop_iSup (f := fun n : ℕ => (n : ℝ≥0∞)) (fun _ _ h => Nat.cast_le.mpr h)
    simpa only [min_eq_left le_top] using (tendsto_const_nhds (x := τ ω)).min hc
  change (∫⁻ ω, τ ω ∂P) ≤ 1
  rw [lintegral_congr_ae (ae_of_all P he), lintegral_iSup'  (fun n => (exitTime_ae hX hZ 0 0).min aemeasurable_const)
    (ae_of_all _ fun ω i j hij => min_le_min_left _ (Nat.cast_le.mpr hij))]
  exact iSup_le fun n => by simpa using hi (n : ℝ≥0)

lemma exitTime_le_coordinate (c d : ℝ) (ω : Ω) :
    exitTime X Z c d ω ≤ exitTime X Z 0 0 ω := by
  apply sInf_le_sInf
  rintro _ ⟨t, ht, rfl⟩
  have h : 1 ≤ |X t ω| := by simpa [radius, linearProcess] using ht
  exact ⟨t, h.trans (le_max_left _ _), rfl⟩

lemma exitTime_coordinate_mean (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hI : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P) :
    (∫⁻ ω, exitTime X Z 0 0 ω ∂P) = 1 := by
  let τ := exitTime X Z 0 0
  have hf := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) (exitTime_coordinate_le hX hZ hI)
  have hB T : ∀ᵐ ω ∂P, |linearProcess X Z 1 0 (clipped τ T ω) ω| ≤ 1 := by
    filter_upwards [hX.cont, hZ.cont, hX.eval_zero_ae_eq_zero, hZ.eval_zero_ae_eq_zero]
      with ω hx hz hx0 hz0
    simpa [radius, linearProcess] using radius_clipped hx hz hx0 hz0 0 0 T
  have hm := exit_second hX hZ hI 1 0 0 0 hf hB
  have h1 : (fun ω => (linearProcess X Z 1 0 (τ ω).toNNReal ω) ^ 2) =ᵐ[P] fun _ => (1 : ℝ) := by
    filter_upwards [hX.cont, hZ.cont, hX.eval_zero_ae_eq_zero, hZ.eval_zero_ae_eq_zero,
      ae_lt_top' (exitTime_ae hX hZ 0 0) hf] with ω hx hz hx0 hz0 hω
    have h := radius_at_exit hx hz hx0 hz0 0 0 hω.ne
    have hX1 : |X (τ ω).toNNReal ω| = 1 := by simpa [τ, radius, linearProcess] using h
    simp only [linearProcess, one_mul, zero_mul, add_zero]
    rw [← sq_abs, hX1, one_pow]
  rw [integral_congr_ae h1, integral_const] at hm
  apply (ENNReal.toReal_eq_toReal_iff' hf (by simp)).mp
  simpa using hm.symm

lemma exitTime_bounds (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hI : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P)
    (c d : ℝ) (hcd : c ^ 2 + d ^ 2 = 1) :
    (1 / 2 : ℝ≥0∞) ≤ (∫⁻ ω, exitTime X Z c d ω ∂P) ∧
      (∫⁻ ω, exitTime X Z c d ω ∂P) ≤ 1 := by
  let τ := exitTime X Z c d
  have hu : (∫⁻ ω, τ ω ∂P) ≤ 1 :=
    (lintegral_mono (exitTime_le_coordinate c d)).trans (exitTime_coordinate_le hX hZ hI)
  have hf := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) hu
  refine ⟨?_, hu⟩
  have hB T : ∀ᵐ ω ∂P, |linearProcess X Z 1 0 (clipped τ T ω) ω| ≤ 1 ∧
      |linearProcess X Z c d (clipped τ T ω) ω| ≤ 1 := by
    filter_upwards [hX.cont, hZ.cont, hX.eval_zero_ae_eq_zero, hZ.eval_zero_ae_eq_zero]
      with ω hx hz hx0 hz0
    simpa [radius, linearProcess, max_le_iff] using radius_clipped hx hz hx0 hz0 c d T
  have h1 := exit_second hX hZ hI 1 0 c d hf (fun T => (hB T).mono fun _ h => h.1)
  have h2 := exit_second hX hZ hI c d c d hf (fun T => (hB T).mono fun _ h => h.2)
  let u ω := (linearProcess X Z 1 0 (τ ω).toNNReal ω) ^ 2
  let v ω := (linearProcess X Z c d (τ ω).toNNReal ω) ^ 2
  have hb : ∀ᵐ ω ∂P, u ω ≤ 1 ∧ v ω ≤ 1 ∧ 1 ≤ u ω + v ω := by
    filter_upwards [hX.cont, hZ.cont, hX.eval_zero_ae_eq_zero, hZ.eval_zero_ae_eq_zero,
      ae_lt_top' (exitTime_ae hX hZ c d) hf] with ω hx hz hx0 hz0 hω
    have H := radius_at_exit hx hz hx0 hz0 c d hω.ne
    have H' := max_le_iff.mp H.le
    unfold radius at H H'
    refine ⟨(sq_le_one_iff_abs_le_one _).mpr (by simpa [linearProcess] using H'.1),
      (sq_le_one_iff_abs_le_one _).mpr H'.2, ?_⟩
    rcases max_choice |X (τ ω).toNNReal ω| |linearProcess X Z c d (τ ω).toNNReal ω| with h | h
    · have h' : |X (τ ω).toNNReal ω| = 1 := h.symm.trans H
      unfold u v
      simp only [linearProcess, one_mul, zero_mul, add_zero]
      rw [← sq_abs (X _ _), h', one_pow]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have h' : |linearProcess X Z c d (τ ω).toNNReal ω| = 1 := h.symm.trans H
      unfold u v
      rw [← sq_abs (linearProcess X Z c d _ _), h', one_pow]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have ht := (exitTime_ae hX hZ c d).ennreal_toNNReal
  have hx := ae_eval_continuous hX.aemeasurable ht hX.cont
  have hz := ae_eval_continuous hZ.aemeasurable ht hZ.cont
  have hum : AEMeasurable u P :=
    ((aemeasurable_const.mul hx).add (aemeasurable_const.mul hz)).pow_const 2
  have hvm : AEMeasurable v P :=
    ((aemeasurable_const.mul hx).add (aemeasurable_const.mul hz)).pow_const 2
  have huI : Integrable u P := .of_bound hum.aestronglyMeasurable 1
    (hb.mono fun ω hω => by
      change ‖u ω‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ u ω from sq_nonneg _)]
      exact hω.1)
  have hvI : Integrable v P := .of_bound hvm.aestronglyMeasurable 1
    (hb.mono fun ω hω => by
      change ‖v ω‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ v ω from sq_nonneg _)]
      exact hω.2.1)
  have H := integral_mono_ae (integrable_const (1 : ℝ)) (huI.add hvI) (hb.mono fun _ h => h.2.2)
  change _ ≤ (∫ ω, u ω + v ω ∂P) at H
  rw [integral_add huI hvI] at H
  change _ ≤ (∫ ω, u ω ∂P) + ∫ ω, v ω ∂P at H
  rw [show (∫ ω, u ω ∂P) = _ from h1, show (∫ ω, v ω ∂P) = _ from h2, hcd] at H
  norm_num at H
  apply (ENNReal.toReal_le_toReal (by simp) hf).mp
  rw [ENNReal.toReal_div]
  norm_num
  linarith

end OMA.Mo91179

namespace OMA.Mo91179

noncomputable def oddReal (n : ℕ) : ℝ := 2 * (n : ℝ) + 1

noncomputable def freq (n : ℕ) : ℝ := oddReal n * (Real.pi / 2)

lemma oddReal_pos (n : ℕ) : 0 < oddReal n := by unfold oddReal; positivity

lemma boundary_cos (n : ℕ) {x : ℝ} (hx : |x| = 1) : Real.cos (freq n * x) = 0 := by
  have he : freq n = Real.pi / 2 + (n : ℝ) * Real.pi := by unfold freq oddReal; ring
  have h : Real.cos (freq n) = 0 := by rw [he, Real.cos_add_nat_mul_pi]; simp
  rcases abs_cases x with ⟨h', _⟩ | ⟨h', _⟩
  · have : x = 1 := h'.symm.trans hx
    simp [this, h]
  · have : x = -1 := by linarith
    simp [this, h]

noncomputable def abelCoeff (r : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * r ^ (2 * n + 1) / oddReal n

/- Abel damping gives a bounded cosine expansion converging to one inside the interval. -/
noncomputable def abelCos (r x : ℝ) : ℝ :=
  (4 / Real.pi) * (Complex.arctan ((r : ℂ) *
    Complex.exp (((Real.pi / 2 * x : ℝ) : ℂ) * Complex.I))).re

lemma abelCos_sum {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (x : ℝ) :
    HasSum (fun n => (4 / Real.pi) * (abelCoeff r n * Real.cos (freq n * x))) (abelCos r x) := by
  let z := (r : ℂ) * Complex.exp (((Real.pi / 2 * x : ℝ) : ℂ) * Complex.I)
  have hz : ‖z‖ < 1 := by
    unfold z
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact hr'
  have hs := (Complex.hasSum_arctan hz).map Complex.reCLM Complex.reCLM.continuous
  refine (hs.mul_left (4 / Real.pi)).congr_fun ?_
  intro n
  have he : (((2 * n + 1 : ℕ) : ℂ) * (((Real.pi / 2 * x : ℝ) : ℂ) * Complex.I)) =
      ((freq n * x : ℝ) : ℂ) * Complex.I := by
    unfold freq oddReal
    push_cast
    ring
  have hn : (((2 * n + 1 : ℕ) : ℂ)) = (oddReal n : ℂ) := by
    unfold oddReal
    push_cast
    ring
  have hh : (-1 : ℂ) ^ n * z ^ (2 * n + 1) / ↑(2 * n + 1) =
      (abelCoeff r n : ℂ) * Complex.exp ((freq n * x : ℝ) * Complex.I) := by
    unfold z abelCoeff
    rw [mul_pow, ← Complex.exp_nat_mul, he, hn]
    push_cast
    ring
  simp only [Function.comp_apply, Complex.reCLM_apply, hh, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

noncomputable def argRatio (r x : ℝ) : ℂ :=
  let z := (r : ℂ) * Complex.exp (((Real.pi / 2 * x : ℝ) : ℂ) * Complex.I)
  (1 + z * Complex.I) / (1 - z * Complex.I)

lemma abelCos_arg (r x : ℝ) : abelCos r x = (2 / Real.pi) * (argRatio r x).arg := by
  unfold abelCos argRatio Complex.arctan
  simp [Complex.mul_re, Complex.div_re, Complex.div_im, Complex.log_im]
  ring

lemma argRatio_parts (r x : ℝ) :
    let s := Real.sin (Real.pi / 2 * x)
    let c := Real.cos (Real.pi / 2 * x)
    let D := (1 + r * s) ^ 2 + (r * c) ^ 2
    (argRatio r x).re = (1 - r ^ 2) / D ∧ (argRatio r x).im = (2 * r * c) / D := by
  dsimp
  unfold argRatio
  simp only [Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.normSq_apply]
  rw [← add_div, ← sub_div]
  constructor
  · apply congrArg₂ (· / ·)
    · linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq (Real.pi / 2 * x)
    · ring
  · apply congrArg₂ (· / ·) <;> ring

lemma abelCos_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (x : ℝ) :
    |abelCos r x| ≤ 1 := by
  rw [abelCos_arg, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
  calc
    _ ≤ (2 / Real.pi) * (Real.pi / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Complex.abs_arg_le_pi_div_two_iff.mpr
      rw [(argRatio_parts r x).1]
      apply div_nonneg _ (by positivity)
      nlinarith
    _ = 1 := by field_simp [Real.pi_ne_zero]

lemma abelCos_limit {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun r => abelCos r x) (𝓝 1) (𝓝 1) := by
  have hc : 0 < Real.cos (Real.pi / 2 * x) := by
    have h := abs_lt.mp hx
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hz : (1 - (1 : ℂ) * Complex.exp (((Real.pi / 2 * x : ℝ) : ℂ) * Complex.I) *
      Complex.I) ≠ 0 := by
    intro H
    have hi := congrArg Complex.im H
    simp only [one_mul, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_sub, Complex.zero_im,
      Complex.exp_ofReal_mul_I_re, neg_eq_zero] at hi
    exact hc.ne' hi
  have hdiv : ContinuousAt (fun r => argRatio r x) 1 := by
    unfold argRatio
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hz
  have him : 0 < (argRatio 1 x).im := by
    rw [(argRatio_parts 1 x).2]
    positivity
  have hre : (argRatio 1 x).re = 0 := by rw [(argRatio_parts 1 x).1]; norm_num
  have ha := Complex.continuousAt_arg (x := argRatio 1 x) (Or.inr him.ne')
  have hb : (argRatio 1 x).arg = Real.pi / 2 := Complex.arg_eq_pi_div_two_iff.mpr ⟨hre, him⟩
  simp_rw [abelCos_arg]
  have H := (ha.tendsto.comp hdiv.tendsto).const_mul (2 / Real.pi)
  rw [hb, show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero]] at H
  exact H

noncomputable def abelRadius (n : ℕ) : ℝ := 1 - ((n : ℝ) + 2)⁻¹

lemma abelRadius_pos (n : ℕ) : 0 ≤ abelRadius n := by
  unfold abelRadius
  have h : (1 : ℝ) < (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg _]
  exact sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h).le

lemma abelRadius_lt (n : ℕ) : abelRadius n < 1 := sub_lt_self _ (by positivity)

lemma abelRadius_limit : Tendsto abelRadius atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    exact (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  change Tendsto (fun n : ℕ => (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

end OMA.Mo91179

namespace OMA.Mo91179

noncomputable def heatWeight (r : ℝ) (n : ℕ) : ℝ := (4 / Real.pi) * abelCoeff r n

noncomputable def heatRate (p : ℕ × ℕ) : ℝ := (freq p.1 ^ 2 + freq p.2 ^ 2) / 2

lemma heatRate_pos (p : ℕ × ℕ) : 0 < heatRate p := by
  have h : 0 < freq p.1 := mul_pos (oddReal_pos _) (by positivity)
  unfold heatRate
  positivity

noncomputable def heatTerm (r : ℝ) (p : ℕ × ℕ) (t : ℝ) : ℝ :=
  (heatWeight r p.1 * heatWeight r p.2) * Real.exp (-heatRate p * t)

noncomputable def heatIntegral (r : ℝ) (p : ℕ × ℕ) : ℝ :=
  heatWeight r p.1 * heatWeight r p.2 / heatRate p

noncomputable def seriesBound (p : ℕ × ℕ) : ℝ :=
  (128 / Real.pi ^ 4) * ((oddReal p.1 ^ 2)⁻¹ * (oddReal p.2 ^ 2)⁻¹)

lemma heatWeight_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) :
    |heatWeight r n| ≤ (4 / Real.pi) / oddReal n := by
  have hp := pow_le_one₀ hr hr' (n := 2 * n + 1)
  simp only [heatWeight, abelCoeff, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
    abs_of_nonneg hr, one_pow, one_mul, abs_of_pos (oddReal_pos n), abs_of_pos Real.pi_pos,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (oddReal_pos n).le
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (show 0 ≤ 4 / Real.pi by positivity)

lemma heatIntegral_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (p : ℕ × ℕ) :
    ‖heatIntegral r p‖ ≤ seriesBound p := by
  have ha := oddReal_pos p.1
  have hb := oddReal_pos p.2
  have hπ := Real.pi_pos
  unfold heatIntegral
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (heatRate_pos p)]
  calc
    _ ≤ ((4 / Real.pi) / oddReal p.1 * ((4 / Real.pi) / oddReal p.2)) / heatRate p := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul (heatWeight_bound hr hr' _) (heatWeight_bound hr hr' _)
          (abs_nonneg _) (by positivity)) (heatRate_pos p).le
    _ = (128 / Real.pi ^ 4) / (oddReal p.1 * oddReal p.2 * (oddReal p.1 ^ 2 + oddReal p.2 ^ 2)) := by
      unfold heatRate freq
      field_simp
      <;> ring
    _ ≤ seriesBound p := by
      unfold seriesBound
      rw [← mul_inv, ← div_eq_mul_inv]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have h : oddReal p.1 * oddReal p.2 ≤ oddReal p.1 ^ 2 + oddReal p.2 ^ 2 := by
        nlinarith [sq_nonneg (oddReal p.1 - oddReal p.2)]
      calc
        _ = (oddReal p.1 * oddReal p.2) * (oddReal p.1 * oddReal p.2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

lemma seriesBound_summable : Summable seriesBound := by
  have hs : Summable fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hs' : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    (summable_nat_add_iff 1).mpr hs
  have h : Summable fun n : ℕ => (oddReal n ^ 2)⁻¹ :=
    hs'.of_nonneg_of_le (fun _ => by positivity) (fun n => by
      apply inv_anti₀ (by positivity)
      unfold oddReal
      gcongr
      push_cast
      linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg _])
  exact (h.mul_of_nonneg h (fun _ => by positivity) (fun _ => by positivity)).mul_left _

lemma heatTerm_integrable (r : ℝ) (p : ℕ × ℕ) :
    IntegrableOn (heatTerm r p) (Ioi 0) := by
  unfold heatTerm
  exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos (heatRate_pos p)) 0).const_mul _

lemma heatTerm_integral (r : ℝ) (p : ℕ × ℕ) :
    (∫ t in Ioi 0, heatTerm r p t) = heatIntegral r p := by
  unfold heatTerm heatIntegral
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (heatRate_pos p))]
  simp [div_eq_mul_inv]

lemma heatTerm_abs_integral (r : ℝ) (p : ℕ × ℕ) :
    (∫ t in Ioi 0, ‖heatTerm r p t‖) = ‖heatIntegral r p‖ := by
  simp_rw [heatTerm, Real.norm_eq_abs, abs_mul, Real.abs_exp, integral_const_mul,
    integral_exp_mul_Ioi (neg_neg_of_pos (heatRate_pos p)), mul_zero, Real.exp_zero,
    neg_div_neg_eq, heatIntegral, abs_div, abs_mul, abs_of_pos (heatRate_pos p), div_eq_mul_inv, one_mul]

lemma heat_integral_tsum {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∫ t in Ioi 0, ∑' p, heatTerm r p t) = ∑' p, heatIntegral r p := by
  have hs : Summable fun p => ∫ t in Ioi 0, ‖heatTerm r p t‖ := by
    simp_rw [heatTerm_abs_integral]
    exact seriesBound_summable.of_nonneg_of_le (fun _ => norm_nonneg _) (heatIntegral_bound hr hr')
  rw [← integral_tsum_of_summable_integral_norm (heatTerm_integrable r) hs]
  simp_rw [heatTerm_integral]

lemma heatIntegral_limit :
    Tendsto (fun n => ∑' p, heatIntegral (abelRadius n) p) atTop
      (𝓝 OMA.S_mo_91179.independentMean) := by
  have hlim : Tendsto (fun n => ∑' p, heatIntegral (abelRadius n) p) atTop
      (𝓝 (∑' p, heatIntegral 1 p)) := by
    apply tendsto_tsum_of_dominated_convergence seriesBound_summable
    · intro p
      have hc : Continuous (fun r => heatIntegral r p) := by
        unfold heatIntegral heatWeight abelCoeff
        fun_prop
      exact (hc.tendsto 1).comp abelRadius_limit
    · exact Eventually.of_forall fun n p => heatIntegral_bound (abelRadius_pos n) (abelRadius_lt n).le p
  convert hlim using 2
  unfold OMA.S_mo_91179.independentMean
  rw [← tsum_mul_left]
  congr 1
  funext p
  have hπ := Real.pi_pos
  have ha := oddReal_pos p.1
  have hb := oddReal_pos p.2
  unfold heatIntegral heatWeight heatRate freq abelCoeff
  simp only [one_pow, mul_one, pow_add]
  change (128 / Real.pi ^ 4) * ((-1 : ℝ)^p.1 * (-1 : ℝ)^p.2 /
    (oddReal p.1 * oddReal p.2 * (oddReal p.1 ^ 2 + oddReal p.2 ^ 2))) = _
  field_simp
  <;> ring

end OMA.Mo91179

namespace OMA.Mo91179
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : ℝ≥0 → Ω → ℝ}

lemma killed_cos (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hI : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P)
    (p : ℕ × ℕ) (T : ℝ≥0) :
    (∫ ω, {ω | (T : ℝ≥0∞) < exitTime X Z 0 1 ω}.indicator
      (fun ω => Real.cos (freq p.1 * X T ω) * Real.cos (freq p.2 * Z T ω)) ω ∂P) =
        Real.exp (-heatRate p * (T : ℝ)) := by
  let a := freq p.1
  let b := freq p.2
  let τ := exitTime X Z 0 1
  let r := clipped τ T
  let F (k : ℝ) (ω : Ω) := Real.exp (heatRate p * (r ω : ℝ)) *
    Real.cos (a * X (r ω) ω + k * Z (r ω) ω)
  have hr : AEMeasurable r P := (exitTime_ae hX hZ 0 1 |>.min aemeasurable_const).ennreal_toNNReal
  have hx := ae_eval_continuous hX.aemeasurable hr hX.cont
  have hz := ae_eval_continuous hZ.aemeasurable hr hZ.cont
  have hF (k : ℝ) : Integrable (F k) P := by
    apply Integrable.of_bound (C := Real.exp (heatRate p * (T : ℝ)))
    · apply AEMeasurable.aestronglyMeasurable
      exact (Real.continuous_exp.measurable.comp_aemeasurable
        (aemeasurable_const.mul hr.coe_nnreal_real)).mul
          (Real.continuous_cos.measurable.comp_aemeasurable
            ((aemeasurable_const.mul hx).add (aemeasurable_const.mul hz)))
    · apply ae_of_all
      intro ω
      have h : (r ω : ℝ) ≤ T := NNReal.coe_le_coe.mpr (clipped_le _ _ _)
      have bnd := (heatRate_pos p).le
      simp only [F, Real.norm_eq_abs, abs_mul, Real.abs_exp]
      calc
        _ ≤ Real.exp (heatRate p * (T : ℝ)) * 1 := by
          gcongr
          exact Real.abs_cos_le_one _
        _ = _ := mul_one _
  have hplus : (∫ ω, F b ω ∂P) = 1 := by
    simpa only [F, a, b, r, τ, heatRate, linearProcess, div_mul_eq_mul_div₀] using
      stopped_cos hX hZ hI a b 0 1 T
  have hminus : (∫ ω, F (-b) ω ∂P) = 1 := by
    simpa only [F, a, b, r, τ, heatRate, linearProcess, neg_sq, div_mul_eq_mul_div₀] using
      stopped_cos hX hZ hI a (-b) 0 1 T
  have hc : ∀ ω, F b ω + F (-b) ω =
      2 * (Real.exp (heatRate p * (r ω : ℝ)) *
        (Real.cos (a * X (r ω) ω) * Real.cos (b * Z (r ω) ω))) := by
    intro ω
    simp only [F, neg_mul, ← mul_add, Real.cos_add, Real.cos_neg, Real.sin_neg]
    ring
  have hs : (∫ ω, Real.exp (heatRate p * (r ω : ℝ)) *
        (Real.cos (a * X (r ω) ω) * Real.cos (b * Z (r ω) ω)) ∂P) = 1 := by
    have h := integral_add (hF b) (hF (-b))
    simp_rw [hc] at h
    rw [integral_const_mul, hplus, hminus] at h
    linarith
  have he : (fun ω => Real.exp (heatRate p * (r ω : ℝ)) *
        (Real.cos (a * X (r ω) ω) * Real.cos (b * Z (r ω) ω))) =ᵐ[P]
      fun ω => Real.exp (heatRate p * (T : ℝ)) *
        {ω | (T : ℝ≥0∞) < τ ω}.indicator
          (fun ω => Real.cos (a * X T ω) * Real.cos (b * Z T ω)) ω := by
    filter_upwards [hX.cont, hZ.cont, hX.eval_zero_ae_eq_zero, hZ.eval_zero_ae_eq_zero]
      with ω hx hz hx0 hz0
    by_cases hw : ω ∈ {ω | (T : ℝ≥0∞) < τ ω}
    · have h : (T : ℝ≥0∞) ≤ τ ω := le_of_lt hw
      simp [indicator_of_mem hw, r, clipped, min_eq_right h]
    · rw [indicator_of_notMem hw, mul_zero]
      have h : τ ω ≤ (T : ℝ≥0∞) := le_of_not_gt hw
      have hf : τ ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
      have hrad := radius_at_exit hx hz hx0 hz0 0 1 hf
      have her : r ω = (τ ω).toNNReal := by simp [r, clipped, min_eq_left h]
      rw [her]
      have hh : max |X (τ ω).toNNReal ω| |Z (τ ω).toNNReal ω| = 1 := by
        simpa [radius, linearProcess] using hrad
      rcases max_choice |X (τ ω).toNNReal ω| |Z (τ ω).toNNReal ω| with h1 | h1
      · rw [boundary_cos p.1 (h1.symm.trans hh), zero_mul, mul_zero]
      · rw [boundary_cos p.2 (h1.symm.trans hh), mul_zero, mul_zero]
  rw [integral_congr_ae he, integral_const_mul] at hs
  change (∫ ω, {ω | (T : ℝ≥0∞) < τ ω}.indicator
      (fun ω => Real.cos (a * X T ω) * Real.cos (b * Z T ω)) ω ∂P) = _
  rw [neg_mul, Real.exp_neg]
  apply (mul_left_cancel₀ (Real.exp_ne_zero _))
  rw [hs, mul_inv_cancel₀ (Real.exp_ne_zero _)]

noncomputable def abelMass (X Z : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (r : ℝ) (T : ℝ≥0) : ℝ :=
  ∫ ω, {ω | (T : ℝ≥0∞) < exitTime X Z 0 1 ω}.indicator
    (fun ω => abelCos r (X T ω) * abelCos r (Z T ω)) ω ∂P

lemma abelMass_eq (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hI : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (T : ℝ≥0) :
    abelMass X Z P r T = ∑' p, heatTerm r p T := by
  let E := {ω | (T : ℝ≥0∞) < exitTime X Z 0 1 ω}
  let f (p : ℕ × ℕ) := E.indicator (fun ω =>
    (heatWeight r p.1 * heatWeight r p.2) *
      (Real.cos (freq p.1 * X T ω) * Real.cos (freq p.2 * Z T ω)))
  have hE : NullMeasurableSet E P := nullMeasurableSet_lt aemeasurable_const (exitTime_ae hX hZ 0 1)
  have hb (p : ℕ × ℕ) : ∀ ω, ‖f p ω‖ ≤ |heatWeight r p.1| * |heatWeight r p.2| := by
    intro ω
    by_cases hω : ω ∈ E
    · simp only [f, indicator_of_mem hω, Real.norm_eq_abs, abs_mul]
      calc
        _ ≤ (|heatWeight r p.1| * |heatWeight r p.2|) * (1 * 1) := by
          gcongr <;> exact Real.abs_cos_le_one _
        _ = _ := by ring
    · simp [f, indicator_of_notMem hω, mul_nonneg]
  have hf p : Integrable (f p) P := by
    apply Integrable.of_bound _ _ (ae_of_all _ (hb p))
    apply AEMeasurable.aestronglyMeasurable
    unfold f
    apply AEMeasurable.indicator₀ _ hE
    have hxt := hX.aemeasurable T
    have hzt := hZ.aemeasurable T
    fun_prop
  have hw : Summable fun n => |heatWeight r n| := by
    simpa [heatWeight, mul_assoc] using (abelCos_sum hr hr' 0).summable.abs
  have hsum : Summable fun p => ∫ ω, ‖f p ω‖ ∂P :=
    (hw.mul_of_nonneg hw (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun p => by
        simpa using (integral_mono_ae (hf p).norm
          (integrable_const (|heatWeight r p.1| * |heatWeight r p.2|)) (ae_of_all _ (hb p))))
  unfold abelMass
  calc
    _ = ∫ ω, ∑' p, f p ω ∂P := by
      apply integral_congr_ae
      apply ae_of_all
      intro ω
      by_cases hω : ω ∈ E
      · rw [show {ω | (T : ℝ≥0∞) < exitTime X Z 0 1 ω} = E from rfl, indicator_of_mem hω]
        rw [← (abelCos_sum hr hr' (X T ω)).tsum_eq, ← (abelCos_sum hr hr' (Z T ω)).tsum_eq]
        have hU := (abelCos_sum hr hr' (X T ω)).summable.norm
        have hV := (abelCos_sum hr hr' (Z T ω)).summable.norm
        rw [tsum_mul_tsum_of_summable_norm hU hV]
        apply tsum_congr
        intro p
        simp [f, indicator_of_mem hω, heatWeight]
        ring
      · rw [show {ω | (T : ℝ≥0∞) < exitTime X Z 0 1 ω} = E from rfl, indicator_of_notMem hω]
        simp [f, indicator_of_notMem hω]
    _ = ∑' p, ∫ ω, f p ω ∂P := (integral_tsum_of_summable_integral_norm hf hsum).symm
    _ = _ := by
      apply tsum_congr
      intro p
      change (∫ ω, E.indicator (fun ω => (heatWeight r p.1 * heatWeight r p.2) *
        (Real.cos (freq p.1 * X T ω) * Real.cos (freq p.2 * Z T ω))) ω ∂P) = heatTerm r p T
      simp_rw [Set.indicator_const_mul]
      rw [integral_const_mul, killed_cos hX hZ hI]
      rfl

lemma abelMass_bound (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (T : ℝ≥0) :
    ‖abelMass X Z P r T‖ ≤ P.real {ω | (T : ℝ≥0∞) < exitTime X Z 0 1 ω} := by
  have ht := nullMeasurableSet_lt (f := fun _ : Ω => (T : ℝ≥0∞)) aemeasurable_const (exitTime_ae hX hZ 0 1)
  rw [abelMass, integral_indicator₀ ht]
  have h := norm_integral_le_of_norm_le_const (μ := P.restrict {ω | (T : ℝ≥0∞) < exitTime X Z 0 1 ω})
    (f := fun ω => abelCos r (X T ω) * abelCos r (Z T ω)) (C := 1) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (abelCos_bound hr hr' _) (abs_nonneg _) (abelCos_bound hr hr' _))
  simpa [Measure.real, Measure.restrict_apply_univ] using h

lemma abelMass_limit (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P) (T : ℝ≥0) :
    Tendsto (fun n => abelMass X Z P (abelRadius n) T) atTop
      (𝓝 (P.real {ω | (T : ℝ≥0∞) < exitTime X Z 0 1 ω})) := by
  let E := {ω | (T : ℝ≥0∞) < exitTime X Z 0 1 ω}
  have hE : NullMeasurableSet E P := nullMeasurableSet_lt aemeasurable_const (exitTime_ae hX hZ 0 1)
  change Tendsto (fun n => ∫ ω, E.indicator
    (fun ω => abelCos (abelRadius n) (X T ω) * abelCos (abelRadius n) (Z T ω)) ω ∂P)
    atTop (𝓝 (P.real E))
  simp_rw [integral_indicator₀ hE]
  have h1 : P.real E = ∫ _ : Ω, (1 : ℝ) ∂P.restrict E := by
    simp [Measure.real, Measure.restrict_apply_univ]
  rw [h1]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    apply AEMeasurable.aestronglyMeasurable
    have hmc : Measurable (abelCos (abelRadius n)) := by unfold abelCos Complex.arctan; fun_prop
    exact ((hmc.comp_aemeasurable (hX.aemeasurable T)).mul
      (hmc.comp_aemeasurable (hZ.aemeasurable T))).restrict
  · exact integrable_const _
  · intro n
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (abelCos_bound (abelRadius_pos n) (abelRadius_lt n).le _) (abs_nonneg _)
      (abelCos_bound (abelRadius_pos n) (abelRadius_lt n).le _)
  · filter_upwards [ae_restrict_mem₀ hE, ae_restrict_of_ae hX.cont, ae_restrict_of_ae hZ.cont,
      ae_restrict_of_ae hX.eval_zero_ae_eq_zero, ae_restrict_of_ae hZ.eval_zero_ae_eq_zero]
      with ω hω hx hz hx0 hz0
    have h := radius_before_exit hx hz hx0 hz0 0 1 T hω
    have H : |X T ω| < 1 ∧ |Z T ω| < 1 := by
      simpa [radius, linearProcess, max_lt_iff] using h
    simpa only [mul_one, Function.comp_def] using ((abelCos_limit H.1).comp abelRadius_limit).mul
      ((abelCos_limit H.2).comp abelRadius_limit)

lemma independent_exit_mean (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hI : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P) :
    (∫⁻ ω, exitTime X Z 0 1 ω ∂P).toReal = OMA.S_mo_91179.independentMean := by
  let τ := exitTime X Z 0 1
  let Q : Measure ℝ := volume.restrict (Ioi 0)
  let S : ℝ → ℝ≥0∞ := fun t => P {ω | (ENNReal.ofReal t) < τ ω}
  have hτ : AEMeasurable τ P := exitTime_ae hX hZ 0 1
  have hf : (∫⁻ ω, τ ω ∂P) ≠ ⊤ := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤)
    ((lintegral_mono (exitTime_le_coordinate 0 1)).trans (exitTime_coordinate_le hX hZ hI))
  have htop := ae_lt_top' hτ hf
  have he : (∫⁻ t, S t ∂Q) = ∫⁻ ω, τ ω ∂P := by
    have H := lintegral_eq_lintegral_meas_lt P (f := fun ω => (τ ω).toReal)
      (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hτ.ennreal_toReal
    calc
      (∫⁻ t, S t ∂Q) = ∫⁻ t in Ioi 0, P {ω | t < (τ ω).toReal} := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro t ht
        apply measure_congr
        filter_upwards [htop] with ω hw
        change (ENNReal.ofReal t < τ ω) = (t < (τ ω).toReal)
        rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt ht), ENNReal.ofReal_toReal hw.ne]
      _ = _ := H.symm
      _ = _ := lintegral_congr_ae (htop.mono fun _ h => ENNReal.ofReal_toReal h.ne)
  have hS : Measurable S := Antitone.measurable
    (fun _ _ h => measure_mono (fun _ hω => (ENNReal.ofReal_le_ofReal h).trans_lt hω))
  have hSI := integrable_toReal_of_lintegral_ne_top hS.aemeasurable (by rwa [he])
  have hM n : Measurable (fun t : ℝ => ∑' p, heatTerm (abelRadius n) p t) := by
    apply Measurable.tsum
    intro p
    unfold heatTerm
    fun_prop
  have haux (t : ℝ) (ht : t ∈ Ioi 0) :
      (((Real.toNNReal t : ℝ≥0) : ℝ≥0∞)) = ENNReal.ofReal t ∧
      ((Real.toNNReal t : ℝ≥0) : ℝ) = t := by
    exact ⟨rfl, Real.coe_toNNReal _ (le_of_lt ht)⟩
  have Hdct := tendsto_integral_of_dominated_convergence (μ := Q) (fun t => (S t).toReal)
    (fun n => (hM n).aestronglyMeasurable) hSI
    (F := fun n t => ∑' p, heatTerm (abelRadius n) p t)
    (fun n => (ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      have H := abelMass_bound hX hZ (abelRadius_pos n) (abelRadius_lt n).le (Real.toNNReal t)
      rw [abelMass_eq hX hZ hI (abelRadius_pos n) (abelRadius_lt n), (haux t ht).2, (haux t ht).1] at H
      exact H)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      have H := abelMass_limit hX hZ (Real.toNNReal t)
      simp_rw [abelMass_eq hX hZ hI (abelRadius_pos _) (abelRadius_lt _), (haux t ht).2, (haux t ht).1] at H
      exact H)
  have hm : (∫ t, (S t).toReal ∂Q) = (∫⁻ ω, τ ω ∂P).toReal := by
    rw [integral_toReal hS.aemeasurable (ae_of_all _ fun _ => measure_lt_top P _), he]
  change Tendsto (fun n => ∫ t, ∑' p, heatTerm (abelRadius n) p t ∂Q) atTop
    (𝓝 (∫ t, (S t).toReal ∂Q)) at Hdct
  rw [hm] at Hdct
  simp_rw [show ∀ n : ℕ, (∫ t, ∑' p, heatTerm (abelRadius n) p t ∂Q) =
      ∑' p, heatIntegral (abelRadius n) p from fun n =>
        heat_integral_tsum (abelRadius_pos n) (abelRadius_lt n).le] at Hdct
  exact tendsto_nhds_unique Hdct heatIntegral_limit

end OMA.Mo91179

open OMA.Mo91179

theorem OMA.solution : type_of% @OMA.S_mo_91179.main := by
  intro Ω mΩ P hP X Z hX hZ hI ρ hρ
  let d := Real.sqrt (1 - ρ ^ 2)
  have hd : ρ ^ 2 + d ^ 2 = 1 := by
    have h : ρ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hρ
    dsimp [d]
    rw [Real.sq_sqrt (sub_nonneg.mpr h)]
    ring
  have he : OMA.S_mo_91179.hitting X Z ρ =ᵐ[P] exitTime X Z ρ d := by
    filter_upwards [hX.cont, hZ.cont, hX.eval_zero_ae_eq_zero, hZ.eval_zero_ae_eq_zero]
      with ω hx hz hx0 hz0
    exact hitting_eq_firstExit X Z ρ ω hx hz hx0 hz0
  change let mean := ∫⁻ ω, OMA.S_mo_91179.hitting X Z ρ ω ∂P; _
  dsimp only
  rw [lintegral_congr_ae he]
  obtain ⟨hl, hu⟩ := exitTime_bounds hX hZ hI ρ d hd
  refine ⟨hl, hu, ?_, ?_⟩
  · intro h
    have hρ₂ : ρ ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
    have hD : d = 0 := by simp [d, hρ₂]
    have hh : exitTime X Z ρ d = exitTime X Z 0 0 := by
      funext ω
      unfold exitTime
      congr 1
      funext t
      simp [radius, linearProcess, hD, abs_mul, h]
    rw [hh]
    exact exitTime_coordinate_mean hX hZ hI
  · intro h
    have hD : d = 1 := by simp [d, h]
    rw [h, hD]
    exact independent_exit_mean hX hZ hI
