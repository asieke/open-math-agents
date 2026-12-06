import OMAStatements.S_mo_492357

open MeasureTheory ProbabilityTheory

namespace OMAProof492357

noncomputable def ν : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false

instance : IsProbabilityMeasure ν := by
  constructor
  simp [ν]
  rw [← two_mul, ENNReal.mul_inv_cancel] <;> norm_num

noncomputable def μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => ν)

instance : IsProbabilityMeasure μ := by
  unfold μ; infer_instance

def b (x : Bool) : ℝ := if x then 2 else 0

noncomputable def X (n : ℕ) (ω : ℕ → Bool) : ℝ := ∑ i ∈ Finset.range n, b (ω i)

def mc (i : ℕ) : MeasurableSpace (ℕ → Bool) :=
  MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance

lemma mc_le (i : ℕ) : mc i ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  (measurable_pi_apply i).comap_le

noncomputable def F : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq n := ⨆ i ∈ Set.Iio n, mc i
  mono' := by
    intro a c hac
    exact biSup_mono (fun i hi => lt_of_lt_of_le hi hac)
  le' n := iSup₂_le (fun i _ => mc_le i)

lemma mc_le_F {i n : ℕ} (h : i < n) : mc i ≤ F n :=
  le_iSup₂ (f := fun j (_ : j ∈ Set.Iio n) => mc j) i h

lemma meas_b_mc (i : ℕ) : Measurable[mc i] (fun ω : ℕ → Bool => b (ω i)) :=
  (measurable_of_finite b).comp (Measurable.of_comap_le le_rfl)

lemma indep_n (n : ℕ) : Indep (mc n) (F n) μ := by
  have hi : iIndep mc μ := by
    have := iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ (x : Bool) => x)
      (fun _ => measurable_id)
    exact (iIndepFun_iff_iIndep _ _ _).1 this
  have h := indep_iSup_of_disjoint mc_le hi (S := {n}) (T := Set.Iio n)
    (by simp)
  refine indep_of_indep_of_le_left h ?_
  exact le_iSup₂ (f := fun j (_ : j ∈ ({n} : Set ℕ)) => mc j) n rfl

lemma integral_b (n : ℕ) : ∫ ω, b (ω n) ∂μ = 1 := by
  have : ∫ ω, b (ω n) ∂μ = ∫ x, b x ∂(μ.map (fun ω => ω n)) := by
    rw [integral_map (measurable_pi_apply n).aemeasurable
      (measurable_of_finite b).aestronglyMeasurable]
  rw [this, μ, Measure.infinitePi_map_eval]
  have hi : ∀ c : Bool, Integrable b (Measure.dirac c) := fun _ => Integrable.of_finite
  rw [ν, integral_add_measure ((hi true).smul_measure (by simp))
    ((hi false).smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num [b]

lemma condExp_b (n : ℕ) : μ[fun ω => b (ω n) | F n] =ᵐ[μ] fun _ => (1 : ℝ) := by
  have := condExp_indep_eq (mc_le n) (F.le n) (meas_b_mc n).stronglyMeasurable (indep_n n)
  rwa [integral_b] at this

lemma X_succ (n : ℕ) : X (n + 1) - X n = fun ω => b (ω n) := by
  funext ω; simp [X, Finset.sum_range_succ]

lemma b_nonneg (x : Bool) : 0 ≤ b x := by cases x <;> simp [b]

lemma b_abs (x : Bool) : |b x| ≤ 2 := by cases x <;> simp [b]

lemma b_sq (x : Bool) : (b x - 1) ^ 2 = 1 := by cases x <;> norm_num [b]

lemma X_meas (n : ℕ) : Measurable[F n] (X n) := by
  unfold X
  refine Finset.measurable_sum _ (fun i hi => ?_)
  exact (meas_b_mc i).mono (mc_le_F (Finset.mem_range.1 hi)) le_rfl

lemma X_int (n : ℕ) : Integrable (X n) μ := by
  refine Integrable.of_bound ((X_meas n).mono (F.le n) le_rfl).aestronglyMeasurable
    (2 * n) (Filter.Eventually.of_forall (fun ω => ?_))
  unfold X
  rw [Real.norm_eq_abs]
  calc |∑ i ∈ Finset.range n, b (ω i)| ≤ ∑ i ∈ Finset.range n, |b (ω i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n, (2 : ℝ) := Finset.sum_le_sum (fun i _ => b_abs _)
    _ = 2 * n := by simp; ring

lemma submart : Submartingale X F μ := by
  refine submartingale_of_condExp_sub_nonneg_nat
    (fun n => (X_meas n).stronglyMeasurable) X_int (fun n => ?_)
  rw [X_succ]
  filter_upwards [condExp_b n] with ω h
  rw [h]; simp

lemma condVar_X (n : ℕ) : ∀ᵐ ω ∂μ, (1 : ℝ) ≤ condVar (F n) (X (n + 1) - X n) μ ω := by
  rw [X_succ]
  have h1 : (fun ω => b (ω n) - μ[fun ω => b (ω n) | F n] ω) ^ 2 =ᵐ[μ] fun _ => (1 : ℝ) := by
    filter_upwards [condExp_b n] with ω h
    simp only [Pi.pow_apply, h, b_sq]
  have h2 := condExp_congr_ae (m := F n) h1
  rw [condExp_const (F.le n)] at h2
  filter_upwards [h2] with ω h
  unfold condVar
  have : ((fun ω => b (ω n)) - μ[fun ω => b (ω n) | F n]) ^ 2
      = (fun ω => b (ω n) - μ[fun ω => b (ω n) | F n] ω) ^ 2 := rfl
  rw [this, h]

lemma prob_false : μ.real {ω | ω 0 = false} = 1 / 2 := by
  have : μ {ω | ω 0 = false} = (μ.map (fun ω => ω 0)) {false} := by
    rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _)]
    rfl
  rw [measureReal_def, this, μ, Measure.infinitePi_map_eval]
  simp [ν]

end OMAProof492357

open OMAProof492357 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492357.main) := by
  intro h
  obtain ⟨C, hC, hb⟩ := h μ F X submart
    (fun n => Filter.Eventually.of_forall (fun ω => Finset.sum_nonneg
      (fun i _ => b_nonneg _)))
    ⟨2, fun n => Filter.Eventually.of_forall (fun ω => by
      have := congrFun (X_succ n) ω
      simp only [Pi.sub_apply] at this
      rw [this]; exact b_abs _)⟩
    ⟨1, one_pos, condVar_X⟩
  have h1 := hb 1 one_pos (1 / (2 * C)) (by positivity)
  have hsub : {ω : ℕ → Bool | ω 0 = false} ⊆ {ω | X 1 ω < 1 / (2 * C)} := by
    intro ω hω
    change ω 0 = false at hω
    change X 1 ω < 1 / (2 * C)
    simp [X, b, hω]
    positivity
  have h2 := measureReal_mono (μ := μ) hsub
  rw [prob_false] at h2
  have : C * (1 / (2 * C)) / Real.sqrt (1 : ℕ) = 1 / 2 := by
    simp; field_simp
  linarith
