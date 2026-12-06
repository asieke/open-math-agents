import OMAStatements.S_mo_464624
import Mathlib

open MeasureTheory intervalIntegral

namespace OMA.S_mo_464624

lemma kernel_cont : Continuous kernel := by
  unfold kernel
  have h1 : Continuous fun x : ℝ => x * Real.log x := Real.continuous_mul_log
  have h2 : Continuous fun x : ℝ => (1-x) * Real.log (1-x) :=
    h1.comp (continuous_const.sub continuous_id)
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_exp.comp (h1.add h2))

lemma kernel_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ kernel x := by
  unfold kernel
  apply mul_nonneg _ (Real.exp_pos _).le
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · positivity
  · nlinarith [Real.pi_pos]

noncomputable def gq (q : ℕ) (t : ℝ) : ℝ := t^q * kernel t
noncomputable def Fq (q : ℕ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, gq q t

lemma gq_cont (q : ℕ) : Continuous (gq q) := (continuous_pow q).mul kernel_cont

lemma gq_nonneg (q : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ gq q x :=
  mul_nonneg (pow_nonneg h0 _) (kernel_nonneg h0 h1)

lemma Fq_nonneg (q : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ Fq q x := by
  unfold Fq
  apply intervalIntegral.integral_nonneg h0
  intro t ht
  exact gq_nonneg q ht.1 (ht.2.trans h1)

lemma Fq_zero (q : ℕ) : Fq q 0 = 0 := by simp [Fq]

lemma Fq_cont (q : ℕ) : Continuous (Fq q) :=
  intervalIntegral.continuous_primitive (fun a b => (gq_cont q).intervalIntegrable a b) 0

lemma Fq_deriv (q : ℕ) (x : ℝ) : HasDerivAt (Fq q) (gq q x) x :=
  ((gq_cont q).integral_hasStrictDerivAt 0 x).hasDerivAt

lemma Fq_one (q : ℕ) : Fq q 1 = moment q := by
  simp [Fq, gq, moment]

lemma inner_eq (q d : ℕ) (hp : 0 < q + d) (x : ℝ) :
    ∫ y in (0:ℝ)..1, x^(q+d) * y^q * kernel (x*y) = x^d * x⁻¹ * Fq q x := by
  by_cases hx : x = 0
  · subst hx
    have h0 : (0:ℝ)^(q+d) = 0 := zero_pow hp.ne'
    simp [Fq_zero, h0]
  · have : ∀ y : ℝ, x^(q+d) * y^q * kernel (x*y) = x^d * gq q (x*y) := by
      intro y; unfold gq; ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (gq q) hx]
    simp [Fq, mul_assoc]

lemma mixed_eq (q d : ℕ) (hp : 0 < q + d) :
    mixed (q+d) q = ∫ x in (0:ℝ)..1, x^d * x⁻¹ * Fq q x := by
  unfold mixed
  exact intervalIntegral.integral_congr (fun x _ => inner_eq q d hp x)

lemma mixed_gt (q e : ℕ) (hp : 0 < q + (e+1)) :
    mixed (q+(e+1)) q = divided (q+(e+1)) q := by
  rw [mixed_eq q (e+1) hp]
  have h1 : ∫ x in (0:ℝ)..1, x^(e+1) * x⁻¹ * Fq q x = ∫ x in (0:ℝ)..1, Fq q x * x^e := by
    apply intervalIntegral.integral_congr
    intro x _
    by_cases hx : x = 0
    · subst hx; simp [Fq_zero]
    · field_simp
      ring
  rw [h1]
  have hu : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (Fq q) (gq q x) x := fun x _ => Fq_deriv q x
  have hv : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun x : ℝ => x^(e+1) / ((e:ℝ)+1)) (x^e) x := by
    intro x _
    have := (hasDerivAt_pow (e+1) x).div_const ((e:ℝ)+1)
    refine this.congr_deriv ?_
    push_cast
    field_simp
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((gq_cont q).intervalIntegrable 0 1) ((continuous_pow e).intervalIntegrable 0 1)
  rw [this, Fq_one, Fq_zero]
  have h2 : ∫ x in (0:ℝ)..1, gq q x * (x^(e+1) / ((e:ℝ)+1)) = moment (q+(e+1)) / ((e:ℝ)+1) := by
    unfold moment
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [gq]
    ring
  rw [h2]
  unfold divided
  push_cast
  have : ((q:ℝ) + ((e:ℝ)+1) - q) = (e:ℝ)+1 := by ring
  rw [this]
  simp
  field_simp

lemma mixed_swap (p q : ℕ) : mixed p q = mixed q p := by
  unfold mixed
  have hc : Continuous (Function.uncurry fun (x y : ℝ) => x^p * y^q * kernel (x*y)) := by
    have := kernel_cont
    fun_prop
  have hint : Integrable (Function.uncurry fun (x y : ℝ) => x^p * y^q * kernel (x*y))
      ((volume.restrict (Set.Ioc (0:ℝ) 1)).prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    have : IntegrableOn (Function.uncurry fun (x y : ℝ) => x^p * y^q * kernel (x*y))
        (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) (volume.prod volume) :=
      hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact this.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  rw [integral_integral_swap hint]
  congr 1
  funext y
  congr 1
  funext x
  rw [mul_comm x y]
  ring

lemma part1 (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) : mixed p q = divided p q := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨e, he⟩ : ∃ e, q = p + (e+1) := ⟨q - p - 1, by omega⟩
    rw [mixed_swap, he, mixed_gt p e (by omega)]
    unfold divided
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  · obtain ⟨e, he⟩ : ∃ e, p = q + (e+1) := ⟨p - q - 1, by omega⟩
    rw [he]
    exact mixed_gt q e (by omega)

/-! Part 2 -/

noncomputable def Psi (j i : ℕ) (t : ℝ) : ℝ := ∫ x in t..1, x^i * (1-x)^j

lemma Psi_cont (j i : ℕ) : Continuous (Psi j i) := by
  have h : ∀ t, Psi j i t = -∫ x in (1:ℝ)..t, x^i * (1-x)^j := by
    intro t; unfold Psi; rw [intervalIntegral.integral_symm]
  have hc : Continuous fun x : ℝ => x^i * (1-x)^j := by fun_prop
  have := (intervalIntegral.continuous_primitive (μ := volume) (fun a b => hc.intervalIntegrable a b) 1).neg
  rw [show Psi j i = fun t => -∫ x in (1:ℝ)..t, x^i * (1-x)^j from funext h]
  exact this

lemma Psi_succ (j i : ℕ) (t : ℝ) : Psi j i t - Psi j (i+1) t = Psi (j+1) i t := by
  unfold Psi
  have hc : ∀ i j : ℕ, Continuous fun x : ℝ => x^i * (1-x)^j := by intro i j; fun_prop
  rw [← intervalIntegral.integral_sub ((hc i j).intervalIntegrable _ _)
    ((hc _ j).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only
  ring

lemma Psi_zero_i (i : ℕ) (t : ℝ) : Psi 0 i t = (1 - t^(i+1)) / ((i:ℝ)+1) := by
  simp [Psi, integral_pow]

lemma Psi_j_zero (j : ℕ) (t : ℝ) : Psi j 0 t = (1-t)^(j+1) / ((j:ℝ)+1) := by
  unfold Psi
  simp only [pow_zero, one_mul]
  have := intervalIntegral.integral_comp_sub_left (a := t) (b := 1) (fun x : ℝ => x^j) 1
  rw [this]
  simp [integral_pow]

lemma divided_eq (p i : ℕ) :
    divided (p+1+i) p = ∫ t in (0:ℝ)..1, gq p t * Psi 0 i t := by
  have hc : ∀ n : ℕ, Continuous fun t : ℝ => t^n * kernel t := fun n =>
    (continuous_pow n).mul kernel_cont
  have h1 : ∀ t : ℝ, gq p t * Psi 0 i t
      = (t^p * kernel t - t^(p+1+i) * kernel t) / ((i:ℝ)+1) := by
    intro t
    rw [Psi_zero_i]
    unfold gq
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    ((hc p).intervalIntegrable 0 1) ((hc (p+1+i)).intervalIntegrable 0 1)]
  unfold divided moment
  push_cast
  have : ((p:ℝ) + 1 + i - p) = (i:ℝ)+1 := by ring
  rw [this]

lemma difference_eq (p : ℕ) : ∀ j i : ℕ,
    difference (fun i => divided (p+1+i) p) j i = ∫ t in (0:ℝ)..1, gq p t * Psi j i t := by
  intro j
  induction j with
  | zero => intro i; simpa [difference] using divided_eq p i
  | succ j ih =>
    intro i
    simp only [difference]
    rw [ih, ih]
    have hi1 : IntervalIntegrable (fun t => gq p t * Psi j i t) volume 0 1 :=
      ((gq_cont p).mul (Psi_cont j i)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => gq p t * Psi j (i+1) t) volume 0 1 :=
      ((gq_cont p).mul (Psi_cont j (i+1))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi1 hi2]
    apply intervalIntegral.integral_congr
    intro t _
    simp only
    rw [← mul_sub, Psi_succ]

lemma byparts (q j : ℕ) :
    ∫ x in (0:ℝ)..1, (1-x)^j * Fq q x = ∫ t in (0:ℝ)..1, gq q t * ((1-t)^(j+1) / ((j:ℝ)+1)) := by
  have hu : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (Fq q) (gq q x) x := fun x _ => Fq_deriv q x
  have hv : ∀ x ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun x : ℝ => -((1-x)^(j+1) / ((j:ℝ)+1))) ((1-x)^j) x := by
    intro x _
    have := (((hasDerivAt_id x).const_sub 1).pow (j+1)).div_const ((j:ℝ)+1) |>.neg
    refine this.congr_deriv ?_
    push_cast
    field_simp
    simp
  have hc : Continuous fun x : ℝ => (1-x)^j := by fun_prop
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((gq_cont q).intervalIntegrable 0 1) (hc.intervalIntegrable 0 1)
  rw [show (∫ x in (0:ℝ)..1, (1-x)^j * Fq q x) = ∫ x in (0:ℝ)..1, Fq q x * (1-x)^j from
    intervalIntegral.integral_congr (fun x _ => by ring)]
  rw [this, Fq_zero]
  simp only [sub_self, pow_succ, zero_mul, mul_zero, mul_neg, intervalIntegral.integral_neg]
  simp

lemma series (p : ℕ) (hp : 0 < p) :
    HasSum (fun j : ℕ => ∫ x in (0:ℝ)..1, (1-x)^j * Fq p x) (mixed p p) := by
  have hH : ∀ x : ℝ, x⁻¹ * Fq p x = ∫ y in (0:ℝ)..1, x^(p+0) * y^p * kernel (x*y) := by
    intro x; rw [inner_eq p 0 (by omega)]; simp
  have hHc : Continuous fun x : ℝ => x⁻¹ * Fq p x := by
    have h : Continuous fun x : ℝ => ∫ y in (0:ℝ)..1, x^(p+0) * y^p * kernel (x*y) := by
      have := kernel_cont
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      fun_prop
    rw [show (fun x : ℝ => x⁻¹ * Fq p x) = fun x : ℝ => ∫ y in (0:ℝ)..1, x^(p+0) * y^p * kernel (x*y)
      from funext hH]
    exact h
  have hm : mixed p p = ∫ x in (0:ℝ)..1, x⁻¹ * Fq p x := by
    have := mixed_eq p 0 (by omega)
    simpa using this
  rw [hm]
  have hI : Set.uIoc (0:ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le zero_le_one
  have hgeo : ∀ t ∈ Set.Ioc (0:ℝ) 1, HasSum (fun n : ℕ => (1-t)^n) t⁻¹ := by
    intro t ht
    have := hasSum_geometric_of_lt_one (r := 1 - t) (by linarith [ht.2]) (by linarith [ht.1])
    simpa using this
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n x => (1-x)^n * Fq p x) ?_ ?_ ?_ ?_ ?_
  · intro n
    exact (((continuous_const.sub continuous_id).pow n).mul (Fq_cont p)).aestronglyMeasurable
  · intro n
    filter_upwards with t ht
    rw [hI] at ht
    rw [Real.norm_of_nonneg]
    exact mul_nonneg (pow_nonneg (by linarith [ht.2]) _) (Fq_nonneg p ht.1.le ht.2)
  · filter_upwards with t ht
    rw [hI] at ht
    exact (hgeo t ht).summable.mul_right _
  · have heq : Set.EqOn (fun t : ℝ => ∑' n : ℕ, (1-t)^n * Fq p t) (fun t : ℝ => t⁻¹ * Fq p t)
        (Set.uIoc 0 1) := by
      intro t ht
      rw [hI] at ht
      simp only
      rw [tsum_mul_right, (hgeo t ht).tsum_eq]
    exact (intervalIntegrable_congr heq).mpr (hHc.intervalIntegrable 0 1)
  · filter_upwards with t ht
    rw [hI] at ht
    exact (hgeo t ht).mul_right _

lemma part2 (p : ℕ) (hp : 0 < p) :
    HasSum (fun j => difference (fun i => divided (p+1+i) p) j 0) (mixed p p) := by
  have h := series p hp
  convert h using 2 with j
  rw [difference_eq, byparts]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Psi_j_zero]

end OMA.S_mo_464624

theorem OMA.solution : type_of% @OMA.S_mo_464624.main := by
  exact ⟨fun p q hp hq hne => OMA.S_mo_464624.part1 p q hp hq hne,
    fun p hp => OMA.S_mo_464624.part2 p hp⟩
