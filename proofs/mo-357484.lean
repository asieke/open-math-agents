import OMAStatements.S_mo_357484

namespace OMA.D_mo_357484

open MeasureTheory Filter Topology OMA.S_mo_357484

/-- uniform probability on eight points -/
noncomputable abbrev P8 : Measure (Fin 8) := (PMF.uniformOfFintype (Fin 8)).toMeasure

/-- the common coordinate: values 2, -2 with probability 1/8 each, 0 otherwise -/
noncomputable def xi (ω : Fin 8) : ℝ := if ω = 0 then 2 else if ω = 1 then -2 else 0

/-- the vector with all coordinates equal to xi -/
noncomputable def XX (n : ℕ) (ω : Fin 8) : Fin n → ℝ := fun _ => xi ω

lemma P8_single (x : Fin 8) : P8 {x} = ENNReal.ofReal (1 / 8) := by
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton x), PMF.uniformOfFintype_apply]
  simp

lemma P8_real_single (x : Fin 8) : P8.real {x} = 1 / 8 := by
  rw [measureReal_def, P8_single]
  rw [ENNReal.toReal_ofReal (by norm_num)]

lemma int_eq (f : Fin 8 → ℝ) : ∫ ω, f ω ∂P8 = ∑ ω, f ω / 8 := by
  rw [integral_fintype (hf := Integrable.of_finite)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [P8_real_single]
  simp
  ring

lemma lint_eq (f : Fin 8 → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂P8 = ENNReal.ofReal (∑ ω, f ω / 8) := by
  rw [← int_eq, ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (Filter.Eventually.of_forall hf)]

lemma exp_half_lt : Real.exp (1 / 2) < 2 := by
  have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
  norm_num at this ⊢
  linarith

lemma tail_of_bdd (V : Fin 8 → ℝ) : ∃ c : ℝ, 0 < c ∧ TailBound P8 V c := by
  set M : ℝ := ∑ ω, |V ω| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hVM : ∀ ω, |V ω| ≤ M := fun ω =>
    Finset.single_le_sum (f := fun ω => |V ω|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ω)
  refine ⟨1 / (2 * (M ^ 2 + 1)), by positivity, ?_⟩
  intro t ht
  by_cases htM : t ≤ M
  · calc P8 {ω | t ≤ |V ω|} ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(1 / (2 * (M ^ 2 + 1)) * t ^ 2))) := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have h1 : 1 / (2 * (M ^ 2 + 1)) * t ^ 2 ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
          nlinarith
        have h2 : Real.exp (1 / (2 * (M ^ 2 + 1)) * t ^ 2) < 2 :=
          lt_of_le_of_lt (Real.exp_le_exp.2 h1) exp_half_lt
        rw [Real.exp_neg]
        have h3 := Real.exp_pos (1 / (2 * (M ^ 2 + 1)) * t ^ 2)
        rw [← div_eq_mul_inv, le_div_iff₀ h3]
        linarith
  · have : {ω | t ≤ |V ω|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      push Not at htM
      exact lt_of_le_of_lt (hVM ω) htM
    rw [this, measure_empty]
    simp

lemma psi2_ge (V : Fin 8 → ℝ) (h : 1 ≤ V 2 ^ 2) : 1 / 4 ≤ psi2 P8 V := by
  set M : ℝ := ∑ ω, |V ω| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hVM : ∀ ω, |V ω| ≤ M := fun ω =>
    Finset.single_le_sum (f := fun ω => |V ω|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ω)
  unfold psi2
  apply le_csInf
  · refine ⟨2 * (M + 1), by positivity, ?_⟩
    rw [lint_eq _ (fun _ => (Real.exp_pos _).le)]
    rw [← ENNReal.ofReal_ofNat 2]
    apply ENNReal.ofReal_le_ofReal
    have : ∀ ω, Real.exp (V ω ^ 2 / (2 * (M + 1)) ^ 2) / 8 ≤ 2 / 8 := by
      intro ω
      apply div_le_div_of_nonneg_right _ (by norm_num)
      have h1 : V ω ^ 2 / (2 * (M + 1)) ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have := hVM ω
        have h4 : V ω ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
        nlinarith
      exact le_trans (Real.exp_le_exp.2 h1) exp_half_lt.le
    calc ∑ ω, Real.exp (V ω ^ 2 / (2 * (M + 1)) ^ 2) / 8 ≤ ∑ ω : Fin 8, (2 : ℝ) / 8 :=
          Finset.sum_le_sum (fun ω _ => this ω)
      _ = 2 := by simp; norm_num
  · rintro t ⟨ht, hint⟩
    by_contra hlt
    push Not at hlt
    rw [lint_eq _ (fun _ => (Real.exp_pos _).le)] at hint
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hint
    have hs := Finset.single_le_sum (f := fun ω => Real.exp (V ω ^ 2 / t ^ 2) / 8)
      (fun _ _ => by positivity) (Finset.mem_univ 2)
    have ht2 : t ^ 2 < 1 / 16 := by nlinarith
    have h16 : 16 < V 2 ^ 2 / t ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have := Real.add_one_le_exp (V 2 ^ 2 / t ^ 2)
    linarith

lemma norm_XX (n : ℕ) (ω : Fin 8) : euclNorm (XX n ω) = Real.sqrt n * |xi ω| := by
  unfold euclNorm XX
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs]

lemma E_norm (n : ℕ) : ∫ ω, euclNorm (XX n ω) ∂P8 = Real.sqrt n / 2 := by
  simp only [norm_XX]
  rw [int_eq]
  simp [Fin.sum_univ_eight, xi]
  ring

lemma adm : Admissible P8 XX := by
  refine ⟨fun n => measurable_of_finite _, fun n i => ⟨Integrable.of_finite, ?_⟩,
    fun n i => ⟨Integrable.of_finite, ?_⟩, ?_, ?_⟩
  · rw [int_eq]; simp [XX, Fin.sum_univ_eight, xi]; norm_num
  · rw [int_eq]; simp [XX, Fin.sum_univ_eight, xi]; norm_num
  · obtain ⟨c, hc, hb⟩ := tail_of_bdd xi
    exact ⟨c, hc, fun n i => hb⟩
  · intro n x
    exact tail_of_bdd _

end OMA.D_mo_357484

open OMA.D_mo_357484 OMA.S_mo_357484 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357484.main) := by
  intro h
  rcases h with h | h | h | h
  · have hT := h (Fin 8) P8 XX adm
    simp only [E_norm] at hT
    have hev := hT.eventually (Ioo_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num))
    obtain ⟨n, hn, hn1⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
    have : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.one_le_sqrt]; exact_mod_cast hn1
    linarith [hn.1]
  · have hT := h (Fin 8) P8 XX adm
    simp only [E_norm] at hT
    have h2 : Filter.Tendsto (fun n : ℕ => Real.sqrt n / 2 / Real.sqrt n) Filter.atTop
        (nhds (1 / 2)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      field_simp
    have := tendsto_nhds_unique hT h2
    norm_num at this
  · have hT := h (Fin 8) P8 XX adm
    have hev := hT.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
    obtain ⟨n, hn, hn1⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
    have := psi2_ge (fun ω => euclNorm (XX n ω) - Real.sqrt n) (by
      simp only [norm_XX, xi]
      simp
      exact hn1)
    linarith
  · have hT := h (Fin 8) P8 XX adm
    have hev := hT.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
    obtain ⟨n, hn⟩ := hev.exists
    have := psi2_ge (fun ω => euclNorm (XX n ω) / Real.sqrt n - 1) (by
      simp only [norm_XX, xi]
      simp)
    linarith
