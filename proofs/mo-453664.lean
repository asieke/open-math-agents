import OMAStatements.S_mo_453664

/-!
We use the Gaussian quadratic program described, for instance, by
Hashorva and Hüsler in *On multivariate Gaussian tails* (Ann. Inst.
Statist. Math. 55, 507–522), cited in the question. We derive the
minimizer equations here. For the estimates we exploit independent
increments twice. The first use gives a freely weighted diagonal
minorant of the energy by a sum of squares. The second gives a
diagonal majorant on the positive orthant since the cross terms
between successive overshoots have the right sign.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace OMA.S_mo_453664

section

variable {n : ℕ}

noncomputable def back (x : Vec n) (i : Fin n) :=
  ∑ j, if i.val = j.val + 1 then x j else 0

noncomputable def inc (x : Vec n) (i : Fin n) := x i - back x i

lemma back_zero (x : Vec (n+1)) : back x 0 = 0 := by simp [back]

lemma back_succ (x : Vec (n+1)) (i : Fin n) : back x i.succ = x i.castSucc := by
  have he (j : Fin (n+1)) : i.succ.val = j.val + 1 ↔ i.castSucc = j := by
    rw [Fin.ext_iff]
    simp
  simp only [back, he, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma cum_zero (x : Vec (n+1)) : cum x 0 = x 0 := by
  simp [cum]

lemma cum_succ (x : Vec (n+1)) (i : Fin n) : cum x i.succ = cum x i.castSucc + x i.succ := by
  have he (j : Fin (n+1)) :
      (if j ≤ i.succ then x j else 0) =
        (if j ≤ i.castSucc then x j else 0) + (if j = i.succ then x j else 0) := by
    simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | omega | simp
  simp [cum, he, Finset.sum_add_distrib]

lemma cum_inc (x : Vec n) : cum (inc x) = x := by
  funext i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => rw [cum_zero, inc, back_zero, sub_zero]
    | succ i ih => rw [cum_succ, ih, inc, back_succ]; ring

lemma inc_cum (x : Vec n) : inc (cum x) = x := by
  funext i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases i using Fin.cases with
    | zero => rw [inc, cum_zero, back_zero, sub_zero]
    | succ i => rw [inc, back_succ, cum_succ]; ring

lemma inc_add (x y : Vec n) (i : Fin n) : inc (x+y) i = inc x i + inc y i := by
  have hb : back (x+y) i = back x i + back y i := by
    unfold back
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]
    split <;> simp
  rw [inc, hb, Pi.add_apply, inc, inc]
  ring

lemma tails_cum (x y : Vec n) : (∑ i, tails x i * y i) = ∑ j, x j * cum y j := by
  simp only [tails, cum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

lemma cov_symm (δ x y : Vec n) :
    (∑ i, x i * cov δ y i) = ∑ i, tails x i * δ i * tails y i := by
  unfold cov
  rw [← tails_cum]
  simp only [mul_assoc]

lemma cov_comm (δ x y : Vec n) :
    (∑ i, x i * cov δ y i) = ∑ i, y i * cov δ x i := by
  rw [cov_symm, cov_symm]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma cum_pos {δ : Vec n} (hd : ∀ i, 0 < δ i) (i : Fin n) : 0 < cum δ i := by
  exact Finset.sum_pos' (fun j _ => by split; exact (hd j).le; exact le_rfl)
    ⟨i, Finset.mem_univ _, by simp [hd]⟩

lemma tails_pos {w : Vec n} (hw : ∀ i, 0 < w i) (i : Fin n) : 0 < tails w i := by
  exact Finset.sum_pos' (fun j _ => by split; exact (hw j).le; exact le_rfl)
    ⟨i, Finset.mem_univ _, by simp [hw]⟩

lemma cov_pos {δ w : Vec n} (hd : ∀ i, 0 < δ i) (hw : ∀ i, 0 < w i) (i : Fin n) :
    0 < cov δ w i := cum_pos (fun j => mul_pos (hd j) (tails_pos hw j)) _

end

section

variable {n : ℕ}

noncomputable def spike (i : Fin n) (a : ℝ) (j : Fin n) : ℝ := if i = j then a else 0

noncomputable def dualObj (δ g u : Vec n) : ℝ :=
  ∑ i, u i * (cov δ u i - 2 * g i)

lemma dualObj_add (δ g u v : Vec n) :
    dualObj δ g (u+v) = dualObj δ g u + ∑ i, v i * (2 * (cov δ u i - g i) + cov δ v i) := by
  have hadd (i : Fin n) : tails (u+v) i = tails u i + tails v i := by
    unfold tails
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp
  have ha (i : Fin n) : cov δ (u+v) i = cov δ u i + cov δ v i := by
    unfold cov cum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> simp [hadd, mul_add]
  have he := cov_comm δ u v
  apply sub_eq_zero.mp
  have hz := sub_eq_zero.mpr he
  conv_lhs => rw [← sub_zero (dualObj δ g (u+v)), ← hz]
  unfold dualObj
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ha, Pi.add_apply]
  ring

lemma dualObj_change (δ g u : Vec n) (i : Fin n) (a : ℝ) :
    dualObj δ g (u + spike i a) =
      dualObj δ g u + a * (2 * (cov δ u i - g i) + a * cum δ i) := by
  have ht (j : Fin n) : tails (spike i a) j = if j ≤ i then a else 0 := by
    unfold tails
    rw [Finset.sum_eq_single i]
    · simp [spike]
    · intro k _ hk
      simp [spike, Ne.symm hk]
    · simp
  have hc : cov δ (spike i a) i = a * cum δ i := by
    unfold cov cum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ≤ i <;> simp [ht, hj, mul_comm]
  rw [dualObj_add]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [hc]
    simp [spike]
  · intro j _ hj
    simp [spike, Ne.symm hj]
  · simp

lemma diagonal_le_cov {δ u : Vec n} (hd : ∀ i, 0 < δ i) (hu : 0 ≤ u) (i : Fin n) :
    u i * cum δ i ≤ cov δ u i := by
  unfold cov cum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : j ≤ i
  · rw [if_pos h, if_pos h, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (hd _).le
    unfold tails
    apply le_trans _ (Finset.single_le_sum (a := i) _ (Finset.mem_univ _))
    · simp [h]
    · intro k _
      split
      · exact hu _
      · exact le_rfl
  · simp [h]

end

section

variable {n : ℕ}

lemma contact_exists {δ : Vec n} (hd : ∀ i, 0 < δ i) (g : Vec n) :
    ∃ u : Vec n, Contact δ g u := by
  let b : Vec n := fun i => max 0 (g i / cum δ i)
  have hb : 0 ≤ b := fun _ => le_max_left _ _
  have hc : Continuous (dualObj δ g) := by
    unfold dualObj cov cum tails
    simp only [← Finset.sum_filter]
    fun_prop
  obtain ⟨u, hu, hmin⟩ := (isCompact_Icc (a := (0:Vec n)) (b := b)).exists_isMinOn
    (nonempty_Icc.mpr hb) hc.continuousOn
  refine ⟨u, ?_⟩
  intro i
  have ht := cum_pos hd i
  have hu0 : 0 ≤ u i := hu.1 i
  have hdiag := diagonal_le_cov hd hu.1 i
  have hs (a : ℝ) (ha : 0 ≤ u i + a) (htop : u i + a ≤ b i) :
      0 ≤ a * (2 * (cov δ u i - g i) + a * cum δ i) := by
    have hz : u + spike i a ∈ Icc (0 : Vec n) b := by
      constructor
      · intro j
        by_cases h : i = j
        · subst j
          simpa [spike] using ha
        · simpa [spike, h] using hu.1 j
      · intro j
        by_cases h : i = j
        · subst j
          simpa [spike] using htop
        · simpa [spike, h] using hu.2 j
    have he : dualObj δ g u ≤ dualObj δ g (u + spike i a) := hmin hz
    rw [dualObj_change] at he
    linarith
  have hmajor : g i ≤ cov δ u i := by
    by_contra! h
    let a := (g i - cov δ u i) / cum δ i
    have ha : 0 < a := div_pos (sub_pos.mpr h) ht
    have hat : a * cum δ i = g i - cov δ u i := div_mul_cancel₀ _ ht.ne'
    have hm : u i + a ≤ b i := by
      refine le_trans ((le_div_iff₀ ht).mpr ?_) (le_max_right _ _)
      rw [add_mul, hat]
      linarith
    exact (mul_neg_of_pos_of_neg ha (by linarith : 2 * (cov δ u i - g i) + a * cum δ i < 0)).not_ge
      (hs a (by linarith) hm)
  refine ⟨hu0, hmajor, ?_⟩
  by_cases h : g i = cov δ u i
  · simp [h]
  by_cases hz : u i = 0
  · simp [hz]
  have he : 0 < cov δ u i - g i := sub_pos.mpr (lt_of_le_of_ne hmajor h)
  let q := min (u i) ((cov δ u i - g i) / cum δ i)
  have hq : 0 < q := lt_min (lt_of_le_of_ne hu0 (Ne.symm hz)) (div_pos he ht)
  have hq1 : q ≤ u i := min_le_left _ _
  have hq2 : q * cum δ i ≤ cov δ u i - g i := (le_div_iff₀ ht).mp (min_le_right _ _)
  have hi : u i ≤ b i := hu.2 i
  have hpos : 0 < 2 * (cov δ u i - g i) + -q * cum δ i := by linarith
  exact False.elim ((mul_neg_of_neg_of_pos (neg_neg_of_pos hq) hpos).not_ge
    (hs (-q) (by linarith) (by linarith)))

end

section

variable {n : ℕ}

noncomputable def energy (δ z : Vec n) := ∑ i, (inc z i)^2 / δ i

lemma energy_add {δ : Vec n} (hd : ∀ i, 0 < δ i) (u z : Vec n) :
    energy δ (cov δ u + z) = (∑ i, u i * cov δ u i) + 2 * (∑ i, u i * z i) + energy δ z := by
  have he : (∑ i, u i * z i) = ∑ i, tails u i * inc z i := by rw [tails_cum, cum_inc]
  rw [he, cov_symm, energy, energy]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inc_add]
  unfold cov
  rw [inc_cum]
  have := hd i
  field_simp
  ring

lemma back_sq (z : Vec n) (i : Fin n) :
    (back z i)^2 = ∑ j, if i.val = j.val + 1 then (z j)^2 else 0 := by
  change (back z i)^2 = back (fun j => (z j)^2) i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases i using Fin.cases with
    | zero => rw [back_zero, back_zero]; norm_num
    | succ i => rw [back_succ, back_succ]

lemma diagonal_pos {δ : Vec n} (hd : ∀ i, 0 < δ i) (i : Fin n) : 0 < diagonal δ i := by
  unfold diagonal
  refine add_pos_of_pos_of_nonneg (inv_pos.mpr (hd i)) (Finset.sum_nonneg fun j _ => ?_)
  split
  · exact (inv_pos.mpr (hd j)).le
  · exact le_rfl

lemma energy_le {δ z : Vec n} (hd : ∀ i, 0 < δ i) (hz : ∀ i, 0 ≤ z i) :
    energy δ z ≤ ∑ i, diagonal δ i * (z i)^2 := by
  have hb (i) : 0 ≤ back z i := by
    unfold back
    refine Finset.sum_nonneg fun j _ => ?_
    split
    · exact hz j
    · exact le_rfl
  calc
    energy δ z ≤ ∑ i, ((z i)^2 / δ i + (back z i)^2 / δ i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← add_div, inc]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (hz i) (hb i)]) (hd i).le
    _ = _ := by
      simp only [diagonal, add_mul, Finset.sum_add_distrib, back_sq, Finset.sum_div, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split <;> ring

lemma weighted_energy {δ w : Vec n} (hd : ∀ i, 0 < δ i) (hw : ∀ i, 0 < w i) (z : Vec n) :
    (∑ i, w i / cov δ w i * (z i)^2) ≤ energy δ z := by
  let t : Vec n := fun j => δ j * tails w j
  have ht (j) : 0 < t j := mul_pos (hd j) (tails_pos hw j)
  let e : Vec n := fun j => (inc z j)^2 / t j
  have he (i) : (z i)^2 / cum t i ≤ cum e i := by
    have hi := cum_pos ht i
    let a := z i / cum t i
    have hsum : 0 ≤ cum e i - 2*a * cum (inc z) i + a^2 * cum t i := by
      unfold cum
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun j _ => ?_
      by_cases h : j ≤ i
      · simp only [if_pos h, e]
        have := ht j
        field_simp
        nlinarith [sq_nonneg (inc z j - a * t j)]
      · simp [h]
    rw [cum_inc] at hsum
    unfold a at hsum
    field_simp at hsum ⊢
    nlinarith
  calc
    _ ≤ ∑ i, w i * cum e i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (he i) (hw i).le
    _ = _ := by
      rw [← tails_cum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := tails_pos hw i
      unfold e t
      field_simp

end

section

variable {n : ℕ}

noncomputable def jointPDF (δ x : Vec n) := ∏ i, gaussianPDFReal 0 (δ i).toNNReal (x i)

lemma jointPDF_nonneg (δ x : Vec n) : 0 ≤ jointPDF δ x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

lemma jointPDF_integrable (δ : Vec n) : Integrable (jointPDF δ) := by
  exact Integrable.fintype_prod (μ := fun _ : Fin n => volume)
    (f := fun i => gaussianPDFReal 0 (δ i).toNNReal) fun _ => integrable_gaussianPDFReal _ _

lemma increment_law {δ : Vec n} (hd : ∀ i, 0 < δ i) :
    Measure.pi (fun i => gaussianReal 0 (δ i).toNNReal) =
      volume.withDensity (fun x => ENNReal.ofReal (jointPDF δ x)) := by
  refine Measure.pi_eq fun s _ => ?_
  rw [withDensity_apply', ← ofReal_integral_eq_lintegral_ofReal
    (jointPDF_integrable δ).restrict (Filter.Eventually.of_forall (jointPDF_nonneg δ))]
  change ENNReal.ofReal (∫ x : Vec n, ∏ i, gaussianPDFReal 0 (δ i).toNNReal (x i)
    ∂(Measure.pi (fun _ => volume)).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (fun i => gaussianPDFReal 0 (δ i).toNNReal), ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ =>
      (gaussianReal_apply_eq_integral 0 (Real.toNNReal_pos.mpr (hd i)).ne' _).symm
  · exact fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

lemma cum_cont : Continuous (@cum n) := by
  unfold cum
  simp only [← Finset.sum_filter]
  fun_prop

lemma inc_cont : Continuous (@inc n) := by
  unfold inc back
  simp only [← Finset.sum_filter]
  fun_prop

lemma cum_integral (F : Vec n → ℝ) : (∫ x, F (cum x)) = ∫ x, F x := by
  let e : Vec n ≃ᵐ Vec n :=
    { toFun := cum
      invFun := inc
      left_inv := inc_cum
      right_inv := cum_inc
      measurable_toFun := cum_cont.measurable
      measurable_invFun := inc_cont.measurable }
  have hm : MeasurePreserving e volume volume := by
    let T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if j ≤ i then 1 else 0
    have he : (⇑e) = T.toLin' := by
      funext x i
      change cum x i = T.toLin' x i
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, T, cum, ite_mul]
    have ht : T.IsLowerTriangular := by
      intro i j h
      change i < j at h
      simp [T, not_le.mpr h]
    have hd : LinearMap.det T.toLin' = 1 := by
      rw [LinearMap.det_toLin', Matrix.det_of_isLowerTriangular _ ht]
      simp [T]
    refine ⟨e.measurable, ?_⟩
    rw [he, Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hd]; exact one_ne_zero)]
    simp [hd]
  exact hm.integral_comp e.measurableEmbedding F

lemma prob_integral {δ : Vec n} (hd : ∀ i, 0 < δ i) (g : Vec n) :
    tail δ g = ∫ x : Vec n, if ∀ i, g i < x i then jointPDF δ (inc x) else 0 := by
  let S : Set (Vec n) := {x | ∀ i, g i < cum x i}
  have hs : MeasurableSet S := by
    simp only [S, ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp cum_cont.measurable)
  have hn : 0 ≤ ∫ x in S, jointPDF δ x := integral_nonneg (jointPDF_nonneg δ)
  rw [tail, Measure.real, increment_law hd, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal (jointPDF_integrable δ).restrict
      (Filter.Eventually.of_forall (jointPDF_nonneg δ)), ENNReal.toReal_ofReal hn,
    ← integral_indicator hs, ← cum_integral (fun x => if ∀ i, g i < x i then jointPDF δ (inc x) else 0)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : ∀ i, g i < cum z i <;> simp [S, h, inc_cum]

end

section

variable {n : ℕ}

noncomputable def profile (q : Vec n → ℝ) (u s z : Vec n) : ℝ :=
  if ∀ i, s i < z i then Real.exp (-(∑ i, u i * z i) - q z / 2) else 0

noncomputable def sqsum (b z : Vec n) := ∑ i, b i * (z i)^2

lemma profile_nonneg (q : Vec n → ℝ) (u s z : Vec n) : 0 ≤ profile q u s z := by
  unfold profile
  split <;> positivity

lemma profile_mono {q r : Vec n → ℝ} (u : Vec n) {s t : Vec n} (hst : t ≤ s)
    (hq : ∀ z : Vec n, (∀ i, s i < z i) → r z ≤ q z) (z : Vec n) :
    profile q u s z ≤ profile r u t z := by
  by_cases h : ∀ i, s i < z i
  · have ht := fun i => lt_of_le_of_lt (hst i) (h i)
    rw [profile, if_pos h, profile, if_pos ht, Real.exp_le_exp]
    linarith [hq z h]
  · rw [profile, if_neg h]
    exact profile_nonneg _ _ _ _

lemma factor_pos {δ : Vec n} (hd : ∀ i, 0 < δ i) (u : Vec n) : 0 < factor δ u := by
  unfold factor
  exact mul_pos (Finset.prod_pos fun _ _ => inv_pos.mpr (Real.sqrt_pos.mpr
    (mul_pos (by positivity) (hd _)))) (Real.exp_pos _)

lemma joint_energy {δ : Vec n} (hd : ∀ i, 0 < δ i) (z : Vec n) :
    jointPDF δ (inc z) =
      (∏ i, (Real.sqrt (2 * Real.pi * δ i))⁻¹) * Real.exp (-energy δ z/2) := by
  simp only [jointPDF, gaussianPDFReal, sub_zero, Real.coe_toNNReal _ (hd _).le,
    Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  unfold energy
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma tail_profile {δ : Vec n} (hd : ∀ i, 0 < δ i) (u g : Vec n) :
    tail δ g = factor δ u * ∫ z, profile (energy δ) u (g - cov δ u) z := by
  rw [prob_integral hd, ← integral_add_left_eq_self _ (cov δ u), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have hiff : (∀ i, g i < (cov δ u + z) i) ↔ ∀ i, (g - cov δ u) i < z i := by
    simp only [Pi.add_apply, Pi.sub_apply, sub_lt_iff_lt_add', add_comm]
  simp only [profile, ← hiff]
  split
  · rw [joint_energy hd, energy_add hd, factor, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rw [mul_zero]

lemma scalar_integrable {b u s : ℝ} (hb : 0 < b) (h : ∀ x : ℝ, s < x → 0 ≤ u*x) :
    IntegrableOn (fun x : ℝ => Real.exp (-(u*x) - b*x^2/2)) (Ioi s) := by
  refine (integrable_exp_neg_mul_sq (by positivity : 0 < b/2)).restrict.mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  linarith [h x hx]

lemma diagonal_profile {b u s : Vec n} (hb : ∀ i, 0 < b i)
    (h : ∀ i (x : ℝ), s i < x → 0 ≤ u i*x) :
    Integrable (profile (sqsum b) u s) ∧
    (∫ z, profile (sqsum b) u s z) = ∏ i, mills (b i) (u i) (s i) := by
  let S := fun i => Ioi (s i)
  let F := fun i => fun x : ℝ => Real.exp (-(u i*x) - b i*x^2/2)
  have he : profile (sqsum b) u s =
      (univ.pi S).indicator (fun z : Vec n => ∏ i, F i (z i)) := by
    funext z
    simp only [profile, sqsum, ← Finset.sum_neg_distrib, Finset.sum_div,
      ← Finset.sum_sub_distrib, Real.exp_sum, indicator, mem_pi, mem_univ,
      forall_const, S, mem_Ioi, F]
  have hs : MeasurableSet (univ.pi S) := MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)
  rw [he, integrable_indicator_iff hs, integral_indicator hs]
  change Integrable _ ((Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict (univ.pi S)) ∧
    (∫ z : Vec n, ∏ i, F i (z i) ∂(Measure.pi (fun _ => volume)).restrict (univ.pi S)) = _
  rw [Measure.restrict_pi_pi]
  exact ⟨Integrable.fintype_prod (f := F) fun i => scalar_integrable (hb i) (h i),
    integral_fintype_prod_eq_prod (E := fun _ => ℝ) F⟩

end

section

lemma mills_nonneg (b u s : ℝ) : 0 ≤ mills b u s :=
  integral_nonneg fun _ => (Real.exp_pos _).le

lemma scalar_exp {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun x : ℝ => Real.exp (-(u*x))) (Ioi 0) ∧
      (∫ x : ℝ in Ioi 0, Real.exp (-(u*x))) = u⁻¹ := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi one_pos hu
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one,
    one_div] at he
  refine ⟨?_, he⟩
  by_contra h
  rw [integral_undef h] at he
  exact (inv_pos.mpr hu).ne he

lemma scalar_exp_sq {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun x : ℝ => x^2 * Real.exp (-(u*x))) (Ioi 0) ∧
      (∫ x : ℝ in Ioi 0, x^2 * Real.exp (-(u*x))) = 2/u^3 := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 3) hu
  have hg : Real.Gamma 3 = 2 := by
    simp
  rw [hg, show (3:ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast] at he
  norm_num [Real.rpow_two] at he
  have hx : (∫ x : ℝ in Ioi 0, x^2 * Real.exp (-(u*x))) = 2/u^3 := by
    rw [he]
    ring
  refine ⟨?_, hx⟩
  by_contra h
  rw [integral_undef h] at hx
  exact (show 0 < 2/u^3 by positivity).ne hx

lemma mills_lower {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    max 0 (1 - b/u^2) / u ≤ mills b u 0 := by
  rw [div_le_iff₀ hu, max_le_iff]
  refine ⟨mul_nonneg (mills_nonneg _ _ _) hu.le, ?_⟩
  obtain ⟨hi, he⟩ := scalar_exp hu
  obtain ⟨hi2, he2⟩ := scalar_exp_sq hu
  have hm := scalar_integrable hb (u := u) (s := 0)
    (fun _ hx => (mul_pos hu hx).le)
  have h : u⁻¹ - b/2 * (2/u^3) ≤ mills b u 0 := by
    rw [← he, ← he2, ← integral_const_mul, ← integral_sub hi (hi2.const_mul (b/2))]
    refine setIntegral_mono_on (hi.sub (hi2.const_mul (b/2))) hm measurableSet_Ioi ?_
    intro x _
    rw [sub_eq_add_neg (-(u*x)), Real.exp_add]
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(b*x^2/2)))
      (Real.exp_pos (-(u*x))).le
    linarith
  have heq : 1 - b/u^2 = (u⁻¹ - b/2 * (2/u^3)) * u := by field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_right h hu.le

lemma mills_upper {b u : ℝ} (hb : 0 < b) (hu : 0 < u) : mills b u 0 ≤ u⁻¹ := by
  obtain ⟨hi, he⟩ := scalar_exp hu
  rw [← he]
  refine setIntegral_mono_on (scalar_integrable hb (fun _ hx => (mul_pos hu hx).le))
    hi measurableSet_Ioi fun x _ => ?_
  exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))

end

section

variable {n : ℕ}

lemma profile_meas (δ u s : Vec n) : Measurable (profile (energy δ) u s) := by
  unfold profile
  apply Measurable.ite
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply _)
  · unfold energy
    have := @inc_cont n
    fun_prop
  · exact measurable_const

lemma both_bounds {δ u g w : Vec n} (hd : ∀ i, 0 < δ i) (hu : Contact δ g u)
    (hw : ∀ i, 0 < w i) :
    factor δ u * (∏ i, mills (diagonal δ i) (u i) 0) ≤ tail δ g ∧
    tail δ g ≤ factor δ u * ∏ i, mills (w i / cov δ w i) (u i) (g i - cov δ u i) := by
  let s := g - cov δ u
  let b : Vec n := fun i => w i / cov δ w i
  have hb (i) : 0 < b i := div_pos (hw i) (cov_pos hd hw i)
  have hs : s ≤ 0 := fun i => sub_nonpos.mpr (hu i).2.1
  have hp (i) (x : ℝ) (hx : s i < x) : 0 ≤ u i*x := by
    have hz : u i * s i = 0 := by
      change u i * (g i - cov δ u i) = 0
      rw [← neg_sub, mul_neg, (hu i).2.2, neg_zero]
    exact hz ▸ mul_le_mul_of_nonneg_left hx.le (hu i).1
  obtain ⟨hil, hel⟩ := diagonal_profile (diagonal_pos hd) (s := 0) (u := u)
    (fun i _ hx => mul_nonneg (hu i).1 hx.le)
  obtain ⟨hir, her⟩ := diagonal_profile hb hp
  have hl := profile_mono (q := sqsum (diagonal δ)) (r := energy δ) u hs
    (fun _ hz => energy_le hd (fun i => (hz i).le))
  have hr := profile_mono (q := energy δ) (r := sqsum b) u (le_refl s)
    (fun z _ => weighted_energy hd hw z)
  have hi : Integrable (profile (energy δ) u s) := by
    refine hir.mono' (profile_meas δ u s).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (profile_nonneg _ _ _ _)]
      exact hr z
  have hf := (factor_pos hd u).le
  rw [tail_profile hd u]
  constructor
  · exact mul_le_mul_of_nonneg_left ((le_of_eq hel.symm).trans (integral_mono hil hi hl)) hf
  · exact mul_le_mul_of_nonneg_left ((integral_mono hi hir hr).trans (le_of_eq her)) hf

end

end OMA.S_mo_453664

open OMA.S_mo_453664

theorem OMA.solution : type_of% @OMA.S_mo_453664.main := by
  intro n δ g hd
  refine ⟨contact_exists hd g, ?_⟩
  intro u hu
  have hw : ∀ i, 0 < (1 : Vec n) i := fun _ => one_pos
  obtain ⟨hl, hr⟩ := both_bounds hd hu hw
  refine ⟨hl, fun w h => (both_bounds hd hu h).2, ?_⟩
  intro hp
  have hf := (factor_pos hd u).le
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod ?_ ?_) hf) hl
    · intro i _
      exact div_nonneg (le_max_left _ _) (hp i).le
    · intro i _
      exact mills_lower (diagonal_pos hd i) (hp i)
  · refine le_trans hr (mul_le_mul_of_nonneg_left (Finset.prod_le_prod ?_ ?_) hf)
    · exact fun _ _ => mills_nonneg _ _ _
    · intro i _
      have he := (mul_eq_zero.mp (hu i).2.2).resolve_left (hp i).ne'
      rw [sub_eq_zero.mp he, sub_self]
      exact mills_upper (div_pos (hw _) (cov_pos hd hw _)) (hp i)
