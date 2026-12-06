import OMAStatements.S_mo_448357
open OMA.S_mo_448357 MeasureTheory

instance unif_prob : IsProbabilityMeasure unifAngle := by
  constructor
  unfold unifAngle
  simp [Real.pi_pos.le]
  rw [ENNReal.ofReal_inv_of_pos Real.pi_pos]
  have h1 : (ENNReal.ofReal Real.pi) ≠ 0 := by simp [Real.pi_pos]
  have h2 : (ENNReal.ofReal Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc _ = (ENNReal.ofReal Real.pi)⁻¹ * (ENNReal.ofReal Real.pi) * (2⁻¹ * 2) := by ring
    _ = 1 := by
      rw [ENNReal.inv_mul_cancel h1 h2, ENNReal.inv_mul_cancel (by simp) (by simp)]; simp

lemma pi_succ_lintegral (n : ℕ) (F : (Fin (n+1) → ℝ) → ENNReal) (hF : Measurable F) :
    ∫⁻ φ, F φ ∂(Measure.pi fun _ : Fin (n+1) => unifAngle) =
      ∫⁻ ψ, ∫⁻ a, F (Fin.snoc ψ a) ∂unifAngle ∂(Measure.pi fun _ : Fin n => unifAngle) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unifAngle) (Fin.last n)
  have h2 := h.symm
  rw [← h2.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm.measurableEmbedding]
  rw [lintegral_prod_symm']
  · congr 1; ext ψ; congr 1; ext a
    congr 1
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  · exact hF.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm.measurable

noncomputable def gstep (p : ℝ × ℝ) (a : ℝ) : ℝ × ℝ :=
  (p.1 + (if p.1 * Real.cos a + p.2 * Real.sin a ≤ 0 then (1:ℝ) else -1) * Real.cos a,
   p.2 + (if p.1 * Real.cos a + p.2 * Real.sin a ≤ 0 then (1:ℝ) else -1) * Real.sin a)

noncomputable def gp : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ
  | 0, _ => (0, 0)
  | n + 1, φ => gstep (gp n (Fin.init φ)) (φ (Fin.last n))

lemma gstep_meas : Measurable (fun z : (ℝ × ℝ) × ℝ => gstep z.1 z.2) := by
  unfold gstep
  have hc : Measurable (fun z : (ℝ × ℝ) × ℝ => Real.cos z.2) := Real.measurable_cos.comp measurable_snd
  have hs : Measurable (fun z : (ℝ × ℝ) × ℝ => Real.sin z.2) := Real.measurable_sin.comp measurable_snd
  have h1 : Measurable (fun z : (ℝ × ℝ) × ℝ => z.1.1) := measurable_fst.fst
  have h2 : Measurable (fun z : (ℝ × ℝ) × ℝ => z.1.2) := measurable_fst.snd
  have hset : MeasurableSet {z : (ℝ × ℝ) × ℝ | z.1.1 * Real.cos z.2 + z.1.2 * Real.sin z.2 ≤ 0} :=
    measurableSet_le ((h1.mul hc).add (h2.mul hs)) measurable_const
  have hsg : Measurable (fun z : (ℝ × ℝ) × ℝ => (if z.1.1 * Real.cos z.2 + z.1.2 * Real.sin z.2 ≤ 0 then (1:ℝ) else -1)) :=
    Measurable.ite hset measurable_const measurable_const
  exact (h1.add (hsg.mul hc)).prodMk (h2.add (hsg.mul hs))

lemma gp_meas : ∀ n, Measurable (gp n)
  | 0 => measurable_const
  | n + 1 => by
    have h : Measurable (fun φ : Fin (n+1) → ℝ => (gp n (Fin.init φ), φ (Fin.last n))) :=
      ((gp_meas n).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)).prodMk (measurable_pi_apply _)
    exact gstep_meas.comp h

noncomputable def greedy : Strategy where
  choice n φ := decide ((gp n (Fin.init φ)).1 * Real.cos (φ (Fin.last n)) + (gp n (Fin.init φ)).2 * Real.sin (φ (Fin.last n)) ≤ 0)
  meas n := by
    have h : Measurable (fun φ : Fin (n+1) → ℝ => (gp n (Fin.init φ), φ (Fin.last n))) :=
      ((gp_meas n).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)).prodMk (measurable_pi_apply _)
    have hset : MeasurableSet {φ : Fin (n+1) → ℝ | (gp n (Fin.init φ)).1 * Real.cos (φ (Fin.last n)) + (gp n (Fin.init φ)).2 * Real.sin (φ (Fin.last n)) ≤ 0} := by
      have h1 : Measurable (fun φ : Fin (n+1) → ℝ => (gp n (Fin.init φ)).1) := measurable_fst.comp ((gp_meas n).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _))
      have h2 : Measurable (fun φ : Fin (n+1) → ℝ => (gp n (Fin.init φ)).2) := measurable_snd.comp ((gp_meas n).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _))
      have hc : Measurable (fun φ : Fin (n+1) → ℝ => Real.cos (φ (Fin.last n))) := Real.measurable_cos.comp (measurable_pi_apply _)
      have hs : Measurable (fun φ : Fin (n+1) → ℝ => Real.sin (φ (Fin.last n))) := Real.measurable_sin.comp (measurable_pi_apply _)
      exact measurableSet_le ((h1.mul hc).add (h2.mul hs)) measurable_const
    refine measurable_to_bool ?_
    convert hset using 1
    ext φ
    simp

lemma pos_greedy (θ : ℕ → ℝ) : ∀ k, pos greedy θ k = gp k (fun i : Fin k => θ i)
  | 0 => by simp [pos, gp]
  | k + 1 => by
    rw [pos, pos_greedy θ k]
    simp only [gp, greedy, gstep]
    have e : Fin.init (fun i : Fin (k+1) => θ i) = fun i : Fin k => θ i := rfl
    simp only [e, Fin.val_last, decide_eq_true_eq]
lemma gstep_sq (p : ℝ × ℝ) (a : ℝ) :
    (gstep p a).1 ^ 2 + (gstep p a).2 ^ 2 =
      p.1 ^ 2 + p.2 ^ 2 + 1 - 2 * |p.1 * Real.cos a + p.2 * Real.sin a| := by
  unfold gstep
  have h := Real.cos_sq_add_sin_sq a
  by_cases hc : p.1 * Real.cos a + p.2 * Real.sin a ≤ 0
  · rw [abs_of_nonpos hc]; simp only [hc, if_true]; nlinarith
  · rw [abs_of_pos (not_le.1 hc)]; simp only [hc, if_false]; nlinarith

-- polar form
lemma polar (p : ℝ × ℝ) : ∃ α : ℝ, p.1 = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * Real.cos α ∧
    p.2 = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * Real.sin α := by
  refine ⟨Complex.arg ⟨p.1, p.2⟩, ?_, ?_⟩
  · have := Complex.norm_mul_cos_arg (⟨p.1, p.2⟩ : ℂ)
    rw [Complex.norm_def, Complex.normSq_apply] at this
    simpa [pow_two] using this.symm
  · have := Complex.norm_mul_sin_arg (⟨p.1, p.2⟩ : ℂ)
    rw [Complex.norm_def, Complex.normSq_apply] at this
    simpa [pow_two] using this.symm

lemma dot_polar (p : ℝ × ℝ) (a : ℝ) : ∃ α : ℝ,
    p.1 * Real.cos a + p.2 * Real.sin a = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * Real.cos (a - α) := by
  obtain ⟨α, h1, h2⟩ := polar p
  refine ⟨α, ?_⟩
  have : p.1 * Real.cos a + p.2 * Real.sin a =
      Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * Real.cos α * Real.cos a +
      Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * Real.sin α * Real.sin a := by
    rw [← h1, ← h2]
  rw [this, Real.cos_sub]; ring

lemma Phi_tendsto : Filter.Tendsto (fun k : ℝ => ∫ a in (0:ℝ)..2 * Real.pi, Real.exp (-k * |Real.cos a|))
    Filter.atTop (nhds 0) := by
  have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := (0:ℝ)) (b := 2 * Real.pi) (l := Filter.atTop)
    (F := fun (k : ℝ) a => Real.exp (-k * |Real.cos a|)) (f := fun _ => (0:ℝ))
    (fun _ => 1) ?_ ?_ ?_ ?_
  · simpa using this
  · refine Filter.Eventually.of_forall fun k => ?_
    exact (by fun_prop : Continuous fun a : ℝ => Real.exp (-k * |Real.cos a|)).aestronglyMeasurable
  · filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with k hk
    refine Filter.Eventually.of_forall fun x _ => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.2
    have := abs_nonneg (Real.cos x)
    nlinarith
  · exact intervalIntegrable_const
  · have hnull : (volume : Measure ℝ) {a : ℝ | Real.cos a = 0} = 0 := by
      apply Set.Countable.measure_zero
      refine (Set.countable_range (fun k : ℤ => (2 * (k:ℝ) + 1) * Real.pi / 2)).mono ?_
      intro a ha
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 ha
      exact ⟨k, hk.symm⟩
    have : ∀ᵐ a : ℝ ∂(volume : Measure ℝ), Real.cos a ≠ 0 := by
      rw [ae_iff]; simpa using hnull
    filter_upwards [this] with a ha _
    have hpos : 0 < |Real.cos a| := abs_pos.2 ha
    have h1 : Filter.Tendsto (fun k : ℝ => k * |Real.cos a|) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const hpos Filter.tendsto_id
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    refine this.congr fun k => ?_
    simp [neg_mul]

lemma shift_int (k α : ℝ) : ∫ a in (0:ℝ)..2 * Real.pi, Real.exp (-k * |Real.cos (a - α)|) =
    ∫ a in (0:ℝ)..2 * Real.pi, Real.exp (-k * |Real.cos a|) := by
  have hper : Function.Periodic (fun u : ℝ => Real.exp (-k * |Real.cos u|)) (2 * Real.pi) := by
    intro u; simp [Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ => Real.exp (-k * |Real.cos u|)) α]
  have h := hper.intervalIntegral_add_eq (-α) 0
  rw [show 2 * Real.pi - α = -α + 2 * Real.pi by ring, zero_sub, h, zero_add]

lemma unif_lintegral (f : ℝ → ℝ) (hf : Continuous f) (hpos : ∀ a, 0 ≤ f a) :
    ∫⁻ a, ENNReal.ofReal (f a) ∂unifAngle =
      ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal (∫ a in (0:ℝ)..2 * Real.pi, f a) := by
  unfold unifAngle
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  rw [intervalIntegral.integral_of_le (by positivity), ← integral_Ico_eq_integral_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · exact (hf.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  · exact Filter.Eventually.of_forall hpos

lemma dot_polar' (p : ℝ × ℝ) : ∃ α : ℝ, ∀ a : ℝ,
    p.1 * Real.cos a + p.2 * Real.sin a = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * Real.cos (a - α) := by
  obtain ⟨α, h1, h2⟩ := polar p
  refine ⟨α, fun a => ?_⟩
  have : p.1 * Real.cos a + p.2 * Real.sin a =
      Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * Real.cos α * Real.cos a +
      Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * Real.sin α * Real.sin a := by
    rw [← h1, ← h2]
  rw [this, Real.cos_sub]; ring

lemma step_avg (l : ℝ) (hl : 0 < l) : ∃ s0 : ℝ, 0 < s0 ∧ ∀ p : ℝ × ℝ, s0 ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 →
    ∫⁻ a, ENNReal.ofReal (Real.exp (l * ((gstep p a).1 ^ 2 + (gstep p a).2 ^ 2))) ∂unifAngle
      ≤ ENNReal.ofReal (Real.exp (l * (p.1 ^ 2 + p.2 ^ 2)) / 2) := by
  have hpos : 0 < Real.pi * Real.exp (-l) := by positivity
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.1 (Phi_tendsto.eventually (Iio_mem_nhds hpos))
  refine ⟨max (k0 / (2 * l)) 1, by positivity, fun p hp => ?_⟩
  set ρ := p.1 ^ 2 + p.2 ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set s := Real.sqrt ρ with hs
  have hs0 : max (k0 / (2 * l)) 1 ≤ s := Real.le_sqrt_of_sq_le hp
  have hk : k0 ≤ 2 * l * s := by
    have h1 : k0 / (2 * l) ≤ s := le_trans (le_max_left _ _) hs0
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨α, hα⟩ := dot_polar' p
  have hfun : (fun a => Real.exp (l * ((gstep p a).1 ^ 2 + (gstep p a).2 ^ 2))) =
      fun a => Real.exp (l * (ρ + 1)) * Real.exp (-(2 * l * s) * |Real.cos (a - α)|) := by
    funext a
    rw [gstep_sq, ← Real.exp_add, hα a, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    congr 1
    ring
  have hcont : Continuous (fun a : ℝ => Real.exp (l * (ρ + 1)) * Real.exp (-(2 * l * s) * |Real.cos (a - α)|)) := by
    fun_prop
  have e : ∀ a, Real.exp (l * ((gstep p a).1 ^ 2 + (gstep p a).2 ^ 2)) = Real.exp (l * (ρ + 1)) * Real.exp (-(2 * l * s) * |Real.cos (a - α)|) := fun a => congrFun hfun a
  simp_rw [e]
  rw [unif_lintegral _ hcont (fun a => by positivity)]
  rw [intervalIntegral.integral_const_mul, shift_int]
  have hPhi := hk0 (2 * l * s) hk
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hexp : Real.exp (l * (ρ + 1)) = Real.exp (l * ρ) * Real.exp l := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-l) * Real.exp l = 1 := by rw [← Real.exp_add]; simp
  have hE := Real.exp_pos (l * ρ)
  have hE2 := Real.exp_pos l
  have hpi := Real.pi_pos
  rw [hexp]
  have : Real.exp (l * ρ) * Real.exp l * ∫ a in (0:ℝ)..2 * Real.pi, Real.exp (-(2 * l * s) * |Real.cos a|)
      ≤ Real.exp (l * ρ) * Real.exp l * (Real.pi * Real.exp (-l)) :=
    mul_le_mul_of_nonneg_left hPhi.le (by positivity)
  calc 1 / (2 * Real.pi) * (Real.exp (l * ρ) * Real.exp l * ∫ a in (0:ℝ)..2 * Real.pi, Real.exp (-(2 * l * s) * |Real.cos a|))
      ≤ 1 / (2 * Real.pi) * (Real.exp (l * ρ) * Real.exp l * (Real.pi * Real.exp (-l))) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = Real.exp (l * ρ) / 2 := by
        field_simp
        nlinarith [hexp2]

lemma one_step (l : ℝ) (hl : 0 < l) : ∃ B : ℝ, 1 ≤ B ∧ ∀ p : ℝ × ℝ,
    ∫⁻ a, ENNReal.ofReal (Real.exp (l * ((gstep p a).1 ^ 2 + (gstep p a).2 ^ 2))) ∂unifAngle
      ≤ ENNReal.ofReal (Real.exp (l * (p.1 ^ 2 + p.2 ^ 2)) / 2) + ENNReal.ofReal B := by
  obtain ⟨s0, hs0, h⟩ := step_avg l hl
  refine ⟨Real.exp (l * (s0 ^ 2 + 1)), ?_, fun p => ?_⟩
  · apply Real.one_le_exp; positivity
  by_cases hp : s0 ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2
  · exact (h p hp).trans le_self_add
  · push Not at hp
    refine le_trans ?_ le_add_self
    calc ∫⁻ a, ENNReal.ofReal (Real.exp (l * ((gstep p a).1 ^ 2 + (gstep p a).2 ^ 2))) ∂unifAngle
        ≤ ∫⁻ a, ENNReal.ofReal (Real.exp (l * (s0 ^ 2 + 1))) ∂unifAngle := by
          apply lintegral_mono
          intro a
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.2
          rw [gstep_sq]
          have := abs_nonneg (p.1 * Real.cos a + p.2 * Real.sin a)
          nlinarith
      _ = ENNReal.ofReal (Real.exp (l * (s0 ^ 2 + 1))) := by simp

noncomputable def mu (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => unifAngle

instance (n : ℕ) : IsProbabilityMeasure (mu n) := by unfold mu; infer_instance

lemma rho_meas (l : ℝ) (n : ℕ) : Measurable (fun φ : Fin n → ℝ =>
    ENNReal.ofReal (Real.exp (l * ((gp n φ).1 ^ 2 + (gp n φ).2 ^ 2)))) := by
  have h1 : Measurable (fun φ : Fin n → ℝ => (gp n φ).1) := measurable_fst.comp (gp_meas n)
  have h2 : Measurable (fun φ : Fin n → ℝ => (gp n φ).2) := measurable_snd.comp (gp_meas n)
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ((h1.pow_const 2).add (h2.pow_const 2))))

lemma gp_snoc (n : ℕ) (ψ : Fin n → ℝ) (a : ℝ) : gp (n + 1) (Fin.snoc ψ a) = gstep (gp n ψ) a := by
  simp [gp]

lemma moment (l : ℝ) (hl : 0 < l) : ∃ B : ℝ, 1 ≤ B ∧ ∀ n,
    ∫⁻ φ, ENNReal.ofReal (Real.exp (l * ((gp n φ).1 ^ 2 + (gp n φ).2 ^ 2))) ∂(mu n)
      ≤ ENNReal.ofReal (2 * B) := by
  obtain ⟨B, hB, h⟩ := one_step l hl
  refine ⟨B, hB, fun n => ?_⟩
  induction n with
  | zero =>
    simp [gp]
    have : (1:ENNReal) ≤ ENNReal.ofReal B := by
      simpa using ENNReal.ofReal_le_ofReal hB
    calc (1:ENNReal) ≤ ENNReal.ofReal B := this
      _ ≤ 2 * ENNReal.ofReal B := le_mul_of_one_le_left' (by norm_num)
  | succ n ih =>
    unfold mu at *
    rw [pi_succ_lintegral n _ (rho_meas l (n+1))]
    simp_rw [gp_snoc]
    calc _ ≤ ∫⁻ ψ, (ENNReal.ofReal (Real.exp (l * ((gp n ψ).1 ^ 2 + (gp n ψ).2 ^ 2)) / 2) + ENNReal.ofReal B) ∂(Measure.pi fun _ : Fin n => unifAngle) :=
          lintegral_mono fun ψ => h _
      _ = (∫⁻ ψ, ENNReal.ofReal (Real.exp (l * ((gp n ψ).1 ^ 2 + (gp n ψ).2 ^ 2)) / 2) ∂(Measure.pi fun _ : Fin n => unifAngle)) + ENNReal.ofReal B := by
          rw [lintegral_add_right _ measurable_const]; simp
      _ ≤ _ := by
          have h1 : ∫⁻ ψ, ENNReal.ofReal (Real.exp (l * ((gp n ψ).1 ^ 2 + (gp n ψ).2 ^ 2)) / 2) ∂(Measure.pi fun _ : Fin n => unifAngle)
              = ENNReal.ofReal (1/2) * ∫⁻ ψ, ENNReal.ofReal (Real.exp (l * ((gp n ψ).1 ^ 2 + (gp n ψ).2 ^ 2))) ∂(Measure.pi fun _ : Fin n => unifAngle) := by
            rw [← lintegral_const_mul _ (rho_meas l n)]
            congr 1; ext ψ
            rw [← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
          have h2 : ENNReal.ofReal (1/2) * ∫⁻ ψ, ENNReal.ofReal (Real.exp (l * ((gp n ψ).1 ^ 2 + (gp n ψ).2 ^ 2))) ∂(Measure.pi fun _ : Fin n => unifAngle) ≤ ENNReal.ofReal B := by
            calc _ ≤ ENNReal.ofReal (1/2) * ENNReal.ofReal (2 * B) := by gcongr
              _ = ENNReal.ofReal B := by
                rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
          rw [h1]
          calc _ ≤ ENNReal.ofReal B + ENNReal.ofReal B := by gcongr
            _ = ENNReal.ofReal (2 * B) := by
              rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

lemma marg (k : ℕ) (G : (Fin k → ℝ) → ENNReal) (hG : Measurable G) :
    ∀ t (h : k ≤ t), ∫⁻ φ, G (fun i => φ (Fin.castLE h i)) ∂(mu t) = ∫⁻ ψ, G ψ ∂(mu k) := by
  intro t h
  induction t, h using Nat.le_induction with
  | base => simp
  | succ t h ih =>
    unfold mu at *
    have hm : Measurable (fun φ : Fin (t+1) → ℝ => G (fun i => φ (Fin.castLE (Nat.le_succ_of_le h) i))) :=
      hG.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
    rw [pi_succ_lintegral t _ hm]
    have : ∀ ψ : Fin t → ℝ, ∀ a : ℝ, G (fun i => (Fin.snoc ψ a : Fin (t+1) → ℝ) (Fin.castLE (Nat.le_succ_of_le h) i)) = G (fun i => ψ (Fin.castLE h i)) := by
      intro ψ a
      congr 1
      ext i
      have : Fin.castLE (Nat.le_succ_of_le h) i = Fin.castSucc (Fin.castLE h i) := rfl
      rw [this, Fin.snoc_castSucc]
    simp_rw [this]
    simpa using ih

lemma bad_bound (l B : ℝ) (hl : 0 < l)
    (hmom : ∀ n, ∫⁻ φ, ENNReal.ofReal (Real.exp (l * ((gp n φ).1 ^ 2 + (gp n φ).2 ^ 2))) ∂(mu n)
      ≤ ENNReal.ofReal (2 * B))
    (t k : ℕ) (hk : k ≤ t) (r : ℝ) :
    mu t {φ | r ^ 2 ≤ (gp k (fun i => φ (Fin.castLE hk i))).1 ^ 2 + (gp k (fun i => φ (Fin.castLE hk i))).2 ^ 2}
      ≤ ENNReal.ofReal (2 * B / Real.exp (l * r ^ 2)) := by
  have hm : Measurable (fun φ : Fin t → ℝ => ENNReal.ofReal (Real.exp (l * ((gp k (fun i => φ (Fin.castLE hk i))).1 ^ 2 + (gp k (fun i => φ (Fin.castLE hk i))).2 ^ 2)))) :=
    (rho_meas l k).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  have hM := mul_meas_ge_le_lintegral hm (ENNReal.ofReal (Real.exp (l * r ^ 2))) (μ := mu t)
  have hint : ∫⁻ φ, ENNReal.ofReal (Real.exp (l * ((gp k (fun i => φ (Fin.castLE hk i))).1 ^ 2 + (gp k (fun i => φ (Fin.castLE hk i))).2 ^ 2))) ∂(mu t)
      = ∫⁻ ψ, ENNReal.ofReal (Real.exp (l * ((gp k ψ).1 ^ 2 + (gp k ψ).2 ^ 2))) ∂(mu k) :=
    marg k _ (rho_meas l k) t hk
  rw [hint] at hM
  have hsub : mu t {φ | r ^ 2 ≤ (gp k (fun i => φ (Fin.castLE hk i))).1 ^ 2 + (gp k (fun i => φ (Fin.castLE hk i))).2 ^ 2}
      ≤ mu t {φ | ENNReal.ofReal (Real.exp (l * r ^ 2)) ≤ ENNReal.ofReal (Real.exp (l * ((gp k (fun i => φ (Fin.castLE hk i))).1 ^ 2 + (gp k (fun i => φ (Fin.castLE hk i))).2 ^ 2)))} := by
    apply measure_mono
    intro φ hφ
    simp only [Set.mem_ofPred_eq] at hφ ⊢
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    nlinarith
  have hpos : 0 < Real.exp (l * r ^ 2) := Real.exp_pos _
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.le_div_iff_mul_le (by simp [hpos]) (by simp)]
  calc _ ≤ mu t {φ | ENNReal.ofReal (Real.exp (l * r ^ 2)) ≤ ENNReal.ofReal (Real.exp (l * ((gp k (fun i => φ (Fin.castLE hk i))).1 ^ 2 + (gp k (fun i => φ (Fin.castLE hk i))).2 ^ 2)))} * ENNReal.ofReal (Real.exp (l * r ^ 2)) := by gcongr
    _ = ENNReal.ofReal (Real.exp (l * r ^ 2)) * mu t {φ | ENNReal.ofReal (Real.exp (l * r ^ 2)) ≤ ENNReal.ofReal (Real.exp (l * ((gp k (fun i => φ (Fin.castLE hk i))).1 ^ 2 + (gp k (fun i => φ (Fin.castLE hk i))).2 ^ 2)))} := mul_comm _ _
    _ ≤ _ := hM.trans (hmom k)

lemma survives_of (r : ℝ) (t : ℕ) (θ : Fin t → ℝ)
    (h : ∀ k (hk : k ≤ t), (gp k (fun i => θ (Fin.castLE hk i))).1 ^ 2 + (gp k (fun i => θ (Fin.castLE hk i))).2 ^ 2 < r ^ 2) :
    Survives greedy r t θ := by
  intro k hk
  rw [pos_greedy]
  have e : (fun i : Fin k => if h : (i : ℕ) < t then θ ⟨(i : ℕ), h⟩ else 0) = fun i => θ (Fin.castLE hk i) := by
    funext i
    rw [dif_pos (lt_of_lt_of_le i.isLt hk)]
    rfl
  have := h k hk
  simp only [e]
  exact this

lemma surv_half (l B : ℝ) (hl : 0 < l) (hB : 1 ≤ B)
    (hmom : ∀ n, ∫⁻ φ, ENNReal.ofReal (Real.exp (l * ((gp n φ).1 ^ 2 + (gp n φ).2 ^ 2))) ∂(mu n)
      ≤ ENNReal.ofReal (2 * B))
    (r : ℝ) (T : ℕ) (hT : (T : ℝ) * (2 * B / Real.exp (l * r ^ 2)) ≤ 1 / 2) (t : ℕ) (ht : t < T) :
    (2 : ENNReal)⁻¹ ≤ (Measure.pi fun _ : Fin t => unifAngle) {θ | Survives greedy r t θ} := by
  change (2 : ENNReal)⁻¹ ≤ mu t {θ | Survives greedy r t θ}
  set δ : ℝ := 2 * B / Real.exp (l * r ^ 2) with hδ
  set bad : Set (Fin t → ℝ) := ⋃ k ∈ Finset.range (t + 1),
    {φ | ∃ hk : k ≤ t, r ^ 2 ≤ (gp k (fun i => φ (Fin.castLE hk i))).1 ^ 2 + (gp k (fun i => φ (Fin.castLE hk i))).2 ^ 2} with hbad
  have hcover : (Set.univ : Set (Fin t → ℝ)) ⊆ {θ | Survives greedy r t θ} ∪ bad := by
    intro φ _
    by_cases hS : ∀ k (hk : k ≤ t), (gp k (fun i => φ (Fin.castLE hk i))).1 ^ 2 + (gp k (fun i => φ (Fin.castLE hk i))).2 ^ 2 < r ^ 2
    · exact Or.inl (survives_of r t φ hS)
    · right
      push Not at hS
      obtain ⟨k, hk, hk2⟩ := hS
      simp only [hbad, Set.mem_iUnion, Finset.mem_range]
      exact ⟨k, Nat.lt_succ_of_le hk, hk, hk2⟩
  have h1 : (1 : ENNReal) ≤ mu t {θ | Survives greedy r t θ} + mu t bad := by
    calc (1 : ENNReal) = mu t Set.univ := by simp
      _ ≤ mu t ({θ | Survives greedy r t θ} ∪ bad) := measure_mono hcover
      _ ≤ _ := measure_union_le _ _
  have h2 : mu t bad ≤ (2 : ENNReal)⁻¹ := by
    calc mu t bad ≤ ∑ k ∈ Finset.range (t + 1), mu t
          {φ | ∃ hk : k ≤ t, r ^ 2 ≤ (gp k (fun i => φ (Fin.castLE hk i))).1 ^ 2 + (gp k (fun i => φ (Fin.castLE hk i))).2 ^ 2} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range (t + 1), ENNReal.ofReal δ := by
          apply Finset.sum_le_sum
          intro k hk
          have hkt : k ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          have : {φ : Fin t → ℝ | ∃ hk : k ≤ t, r ^ 2 ≤ (gp k (fun i => φ (Fin.castLE hk i))).1 ^ 2 + (gp k (fun i => φ (Fin.castLE hk i))).2 ^ 2}
              = {φ | r ^ 2 ≤ (gp k (fun i => φ (Fin.castLE hkt i))).1 ^ 2 + (gp k (fun i => φ (Fin.castLE hkt i))).2 ^ 2} := by
            ext φ
            simp [hkt]
          rw [this]
          exact bad_bound l B hl hmom t k hkt r
      _ = ((t + 1 : ℕ) : ENNReal) * ENNReal.ofReal δ := by simp
      _ = ENNReal.ofReal (((t + 1 : ℕ) : ℝ) * δ) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hδ0 : 0 ≤ δ := by positivity
          have : ((t + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast ht
          nlinarith
      _ = (2 : ENNReal)⁻¹ := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have h3 : 1 - (2 : ENNReal)⁻¹ ≤ mu t {θ | Survives greedy r t θ} := by
    rw [tsub_le_iff_right]
    exact h1.trans (add_le_add le_rfl h2)
  rwa [ENNReal.one_sub_inv_two] at h3

lemma exit_lb (l B : ℝ) (hl : 0 < l) (hB : 1 ≤ B)
    (hmom : ∀ n, ∫⁻ φ, ENNReal.ofReal (Real.exp (l * ((gp n φ).1 ^ 2 + (gp n φ).2 ^ 2))) ∂(mu n)
      ≤ ENNReal.ofReal (2 * B))
    (r : ℝ) (T : ℕ) (hT : (T : ℝ) * (2 * B / Real.exp (l * r ^ 2)) ≤ 1 / 2) :
    ENNReal.ofReal ((T : ℝ) / 2) ≤ expectedExit greedy r := by
  unfold expectedExit
  calc ENNReal.ofReal ((T : ℝ) / 2) = ∑ t ∈ Finset.range T, (2 : ENNReal)⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
        simp
    _ ≤ ∑ t ∈ Finset.range T, (Measure.pi fun _ : Fin t => unifAngle) {θ | Survives greedy r t θ} := by
        apply Finset.sum_le_sum
        intro t ht
        exact surv_half l B hl hB hmom r T hT t (Finset.mem_range.1 ht)
    _ ≤ _ := ENNReal.sum_le_tsum _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448357.main) := by
  rintro ⟨c, C, R, hc, hC, hR, h⟩
  obtain ⟨B, hB, hmom⟩ := moment (C + 1) (by linarith)
  have hB0 : 0 < B := by linarith
  set r : ℝ := |R| + |Real.log (16 * B)| + 1 with hr
  have hrR : R < r := by
    have := le_abs_self R
    have := abs_nonneg (Real.log (16 * B))
    linarith
  have hr1 : 1 ≤ r := by
    have := abs_nonneg R
    have := abs_nonneg (Real.log (16 * B))
    linarith
  have hrlog : Real.log (16 * B) ≤ r ^ 2 := by
    have := le_abs_self (Real.log (16 * B))
    have := abs_nonneg R
    nlinarith
  have hX : 16 * B ≤ Real.exp (r ^ 2) := by
    calc 16 * B = Real.exp (Real.log (16 * B)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (r ^ 2) := Real.exp_le_exp.2 hrlog
  set E : ℝ := Real.exp (C * r ^ 2) with hE
  set X : ℝ := Real.exp (r ^ 2) with hXdef
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hEX : Real.exp ((C + 1) * r ^ 2) = E * X := by
    rw [hE, hXdef, ← Real.exp_add]; congr 1; ring
  have hEXpos : 0 < E * X := by positivity
  set T : ℕ := ⌊E * X / (4 * B)⌋₊ with hTdef
  have hTle : (T : ℝ) ≤ E * X / (4 * B) := Nat.floor_le (by positivity)
  have hTlt : E * X / (4 * B) < T + 1 := Nat.lt_floor_add_one _
  have hT : (T : ℝ) * (2 * B / Real.exp ((C + 1) * r ^ 2)) ≤ 1 / 2 := by
    rw [hEX]
    have : (T : ℝ) * (2 * B / (E * X)) ≤ E * X / (4 * B) * (2 * B / (E * X)) := by
      apply mul_le_mul_of_nonneg_right hTle (by positivity)
    have h2 : E * X / (4 * B) * (2 * B / (E * X)) = 1 / 2 := by
      have hE0 : E ≠ 0 := by positivity
      have hX0 : X ≠ 0 := by positivity
      have hB0' : B ≠ 0 := hB0.ne'
      field_simp
      ring
    linarith
  have hbig : 4 * E ≤ E * X / (4 * B) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hTE : E < (T : ℝ) / 2 := by
    nlinarith
  have hexit := exit_lb (C + 1) B (by linarith) hB hmom r T hT
  have hr0 := h r hrR
  by_cases htop : (⨆ σ : Strategy, expectedExit σ r) = ⊤
  · have : optTime r = 0 := by simp [optTime, htop]
    have h1 := hr0.1
    rw [this, Real.log_zero] at h1
    have : 0 < c * r ^ 2 := by positivity
    linarith
  · have hle : ENNReal.ofReal ((T : ℝ) / 2) ≤ ⨆ σ : Strategy, expectedExit σ r :=
      hexit.trans (le_iSup (fun σ : Strategy => expectedExit σ r) greedy)
    have hopt : (T : ℝ) / 2 ≤ optTime r := by
      have := ENNReal.toReal_mono htop hle
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hpos : 0 < optTime r := lt_of_lt_of_le (lt_of_le_of_lt (by positivity) hTE) hopt
    have h2 := (Real.log_le_iff_le_exp hpos).1 hr0.2
    linarith
