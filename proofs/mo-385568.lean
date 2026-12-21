import OMAStatements.S_mo_385568
import Mathlib

namespace OMA.P_mo_385568
open MeasureTheory Filter Topology OMA.S_mo_385568

abbrev Sp := (ℝ → Bool) × UnitAddCircle

noncomputable def bern : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure bern := by unfold bern; infer_instance

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

noncomputable def β : Measure (ℝ → Bool) := Measure.infinitePi (fun _ : ℝ => bern)

instance : IsProbabilityMeasure β := by unfold β; infer_instance

noncomputable def μ : Measure Sp := β.prod volume

def T (t : ℝ) (x : Sp) : Sp := (fun r => x.1 (r + t), x.2 + (t : UnitAddCircle))

lemma bern_singleton (b : Bool) : bern {b} = 2⁻¹ := by
  simp [bern, PMF.uniformOfFintype_apply]

lemma shift_mp (t : ℝ) : MeasurePreserving (fun ω : ℝ → Bool => fun r => ω (r + t)) β β := by
  refine ⟨by fun_prop, ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℝ => Bool) (fun _ : ℝ => bern)
    (Equiv.subRight t)
  unfold β
  convert h using 2
  funext ω r
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

lemma T_mp (t : ℝ) : MeasurePreserving (T t) μ μ :=
  (shift_mp t).prod (measurePreserving_add_right volume (t : UnitAddCircle))

instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

lemma iter_fst (x : Sp) (i : ℕ) : ((T 1)^[i] x).1 = fun r => x.1 (r + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', T, ih]
    funext r
    show x.1 (r + 1 + (i : ℝ)) = x.1 (r + ((i + 1 : ℕ) : ℝ))
    push_cast; ring_nf

lemma cyl (n : ℕ) (w : Fin n → Bool) :
    μ.real {x : Sp | ∀ i : Fin n, (fun x : Sp => x.1 0) ((T 1)^[(i : ℕ)] x) = w i} = (2⁻¹ : ℝ) ^ n := by
  set S : Finset ℝ := Finset.univ.image (fun i : Fin n => ((i : ℕ) : ℝ)) with hS
  set tt : ℝ → Set Bool := fun r => {b | ∀ i : Fin n, ((i : ℕ) : ℝ) = r → b = w i} with htt
  have hset : {x : Sp | ∀ i : Fin n, (fun x : Sp => x.1 0) ((T 1)^[(i : ℕ)] x) = w i}
      = (Set.pi (S : Set ℝ) tt) ×ˢ Set.univ := by
    ext x
    simp only [iter_fst, zero_add, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_pi, hS, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, htt]
    constructor
    · rintro h r ⟨i, rfl⟩ j hj
      have : j = i := Fin.ext (by exact_mod_cast hj)
      subst this; exact h j
    · intro h i
      exact h _ ⟨i, rfl⟩ i rfl
  have htt' : ∀ r ∈ S, bern (tt r) = 2⁻¹ := by
    intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
    have : tt ((i : ℕ) : ℝ) = {w i} := by
      ext b
      simp only [htt, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h; exact h i rfl
      · rintro rfl j hj
        have : j = i := Fin.ext (by exact_mod_cast hj)
        subst this; rfl
    rw [this, bern_singleton]
  have hcard : S.card = n := by
    rw [hS, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by exact_mod_cast h))]
    simp
  rw [hset, measureReal_def, μ, Measure.prod_prod, measure_univ, mul_one, β,
    Measure.infinitePi_pi]
  · rw [Finset.prod_congr rfl htt', Finset.prod_const,
      hcard]
    simp
  · intro r _
    exact Set.toFinite _ |>.measurableSet

lemma joinEnt (n : ℕ) : joinEntropy μ (T 1) (fun x : Sp => x.1 0) n = n * Real.log 2 := by
  unfold joinEntropy
  simp only [cyl, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Real.negMulLog, Real.log_pow, Real.log_inv]
  push_cast
  have : (2 : ℝ) ^ n * (2⁻¹) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (n * Real.log 2) * this

noncomputable def ph (θ : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 θ : ℝ)

lemma ph_meas : Measurable ph :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

def A : Set Sp := {x | ph x.2 < 1 / 2}

lemma A_meas : MeasurableSet A := measurableSet_lt (ph_meas.comp measurable_snd) measurable_const

lemma ph_coe (y : ℝ) : ph (y : UnitAddCircle) = Int.fract y := by
  simp [ph]

lemma key (n : ℕ) (x : Sp) : x ∈ T ((n : ℝ) + 1 / 2) ⁻¹' A ↔ x ∉ A := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective x.2
  simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, T]
  rw [← hy]
  change ph ((y + ((n : ℝ) + 1 / 2) : ℝ) : UnitAddCircle) < 1 / 2 ↔ ¬ ph (y : UnitAddCircle) < 1 / 2
  rw [ph_coe, ph_coe]
  have e1 : Int.fract (y + ((n : ℝ) + 1 / 2)) = Int.fract (Int.fract y + 1 / 2) := by
    rw [show y + ((n : ℝ) + 1 / 2) = (Int.fract y + 1 / 2) + ((⌊y⌋ + n : ℤ) : ℝ) by
      push_cast; have := Int.fract_add_floor y; linarith]
    exact Int.fract_add_intCast _ _
  rw [e1]
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  by_cases hf : Int.fract y < 1 / 2
  · rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
    constructor
    · intro h; linarith
    · intro h; exact absurd hf h
  · rw [show Int.fract y + 1 / 2 = (Int.fract y - 1 / 2) + ((1 : ℤ) : ℝ) by push_cast; ring,
      Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
    constructor
    · intro _; exact hf
    · intro _; linarith

lemma not_mixing (ν : Measure Sp) [IsProbabilityMeasure ν] : ¬ IsMixing ν T := by
  intro h
  have seq : Tendsto (fun n : ℕ => (n : ℝ) + 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have e1 : ∀ n : ℕ, ν.real (A ∩ T ((n : ℝ) + 1 / 2) ⁻¹' A) = 0 := by
    intro n
    have : A ∩ T ((n : ℝ) + 1 / 2) ⁻¹' A = ∅ := by
      ext x; simp only [Set.mem_inter_iff, key n x, Set.mem_empty_iff_false, iff_false]; tauto
    rw [this]; simp
  have e2 : ∀ n : ℕ, ν.real (Aᶜ ∩ T ((n : ℝ) + 1 / 2) ⁻¹' Aᶜ) = 0 := by
    intro n
    have : Aᶜ ∩ T ((n : ℝ) + 1 / 2) ⁻¹' Aᶜ = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.preimage_compl, Set.mem_compl_iff, key n x,
        Set.mem_empty_iff_false, iff_false]
      tauto
    rw [this]; simp
  have l1 := tendsto_nhds_unique ((h A A A_meas A_meas).comp seq)
    (by simp only [Function.comp_def, e1]; exact tendsto_const_nhds)
  have l2 := tendsto_nhds_unique ((h Aᶜ Aᶜ A_meas.compl A_meas.compl).comp seq)
    (by simp only [Function.comp_def, e2]; exact tendsto_const_nhds)
  have hsum : ν.real A + ν.real Aᶜ = 1 := by
    rw [measureReal_compl A_meas]; simp
  have a1 : ν.real A = 0 := by simpa using l1
  have a2 : ν.real Aᶜ = 0 := by simpa using l2
  linarith

end OMA.P_mo_385568

open MeasureTheory Filter OMA.P_mo_385568 in
theorem OMA.solution : type_of% @OMA.S_mo_385568.main := by
  refine ⟨Sp, inferInstance, μ, T, inferInstance, ⟨?_, ?_, T_mp⟩,
    ⟨fun x => x.1 0, by fun_prop, ?_⟩, fun ν _ _ => not_mixing ν, ?_⟩
  · funext x
    simp [T]
  · intro s t
    funext x
    refine Prod.ext (funext fun r => ?_) ?_
    · simp only [T, Function.comp_apply]; ring_nf
    · simp only [T, Function.comp_apply]
      rw [AddCircle.coe_add, add_assoc, add_comm (t : UnitAddCircle)]
  · refine (tendsto_const_nhds (x := Real.log 2)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [joinEnt]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  · intro S hS _ hS0
    have : IsProbabilityMeasure ((μ S)⁻¹ • μ.restrict S) :=
      ⟨by rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel hS0 (measure_ne_top _ _)]⟩
    exact not_mixing _
