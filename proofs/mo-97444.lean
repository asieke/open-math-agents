import OMAStatements.S_mo_97444

/-!
# Concentration of bilinear forms in Haar unitary matrices (MO 97444)

Proof outline.  Only two properties of the measures are used: they are carried by unitary
matrices and are invariant under left multiplication by unitary matrices.

* Abstract part (exchangeable pairs).  Let `T w` be a finite family of measure preserving maps,
  closed under inverses, and let `F` satisfy `∑ w, (F x - F (T w x)) = α F x + error` with
  `∑ w, ‖F x - F (T w x)‖ ^ 2 ≤ β`.  Symmetrising over the family gives the moment recursion
  `α E‖F‖^(2k+2) ≤ ((2k+1) β + ε A) E‖F‖^(2k)`, hence `E‖F‖^(2k) ≤ (2γ)^k k!`, and Markov's
  inequality gives a sub-Gaussian tail.
* Concrete part.  The family consists of the plane rotations by a small angle in the
  coordinates `p, q`, twisted by the phases `1, i, -1, -i`.  For them `α` is of order
  `n (1 - cos θ)` while `β` is of order `(1 - cos θ) A ^ 2`, which is the source of the factor `n`.
* The second inequality follows from the first one and from `E‖F‖^2 ≤ C A^2 / n`.
-/

open MeasureTheory Matrix

namespace MO97444

open OMA.S_mo_97444

/-! ## Abstract part -/

theorem cplx_lip (a b : ℂ) (k : ℕ) :
    ‖(starRingEnd ℂ a) * ((‖a‖ ^ (2 * k) : ℝ) : ℂ) - (starRingEnd ℂ b) * ((‖b‖ ^ (2 * k) : ℝ) : ℂ)‖
      ≤ (2 * k + 1) * ‖a - b‖ * (‖a‖ ^ (2 * k) + ‖b‖ ^ (2 * k)) := by
  have e : (starRingEnd ℂ a) * ((‖a‖ ^ (2 * k) : ℝ) : ℂ) - (starRingEnd ℂ b) * ((‖b‖ ^ (2 * k) : ℝ) : ℂ)
      = (starRingEnd ℂ (a - b)) * ((‖a‖ ^ (2 * k) : ℝ) : ℂ)
        + (starRingEnd ℂ b) * (((‖a‖ ^ (2 * k) - ‖b‖ ^ (2 * k) : ℝ)) : ℂ) := by
    push_cast; simp only [map_sub]; ring
  rw [e]
  have hM : ‖a‖ ≤ max ‖a‖ ‖b‖ := le_max_left _ _
  have hM' : ‖b‖ ≤ max ‖a‖ ‖b‖ := le_max_right _ _
  have hM0 : 0 ≤ max ‖a‖ ‖b‖ := le_trans (norm_nonneg a) hM
  have h1 : |‖a‖ ^ (2 * k) - ‖b‖ ^ (2 * k)| ≤ |‖a‖ - ‖b‖| * (2 * k : ℕ) * max |‖a‖| |‖b‖| ^ (2 * k - 1) :=
    abs_pow_sub_pow_le (a := ‖a‖) (b := ‖b‖) (n := 2 * k)
  rw [abs_of_nonneg (norm_nonneg a), abs_of_nonneg (norm_nonneg b)] at h1
  have h2 : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
  have h3 : ‖b‖ * (max ‖a‖ ‖b‖ ^ (2 * k - 1)) * (2 * k : ℕ) ≤ (2 * k : ℕ) * (‖a‖ ^ (2 * k) + ‖b‖ ^ (2 * k)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : max ‖a‖ ‖b‖ ^ (2 * k) = max ‖a‖ ‖b‖ ^ (2 * k - 1) * max ‖a‖ ‖b‖ := by
        rw [← pow_succ]; congr 1; omega
      have h4 : max ‖a‖ ‖b‖ ^ (2 * k) ≤ ‖a‖ ^ (2 * k) + ‖b‖ ^ (2 * k) := by
        rcases le_total ‖a‖ ‖b‖ with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg a) (2 * k)]
        · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg b) (2 * k)]
      have h5 : ‖b‖ * (max ‖a‖ ‖b‖ ^ (2 * k - 1)) ≤ max ‖a‖ ‖b‖ ^ (2 * k) := by
        rw [this, mul_comm]
        exact mul_le_mul_of_nonneg_left hM' (pow_nonneg hM0 _)
      have hk0 : (0:ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
  calc ‖(starRingEnd ℂ (a - b)) * ((‖a‖ ^ (2 * k) : ℝ) : ℂ)
        + (starRingEnd ℂ b) * (((‖a‖ ^ (2 * k) - ‖b‖ ^ (2 * k) : ℝ)) : ℂ)‖
      ≤ ‖(starRingEnd ℂ (a - b)) * ((‖a‖ ^ (2 * k) : ℝ) : ℂ)‖
        + ‖(starRingEnd ℂ b) * (((‖a‖ ^ (2 * k) - ‖b‖ ^ (2 * k) : ℝ)) : ℂ)‖ := norm_add_le _ _
    _ = ‖a - b‖ * ‖a‖ ^ (2 * k) + ‖b‖ * |‖a‖ ^ (2 * k) - ‖b‖ ^ (2 * k)| := by
        rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg a) _)]
    _ ≤ ‖a - b‖ * ‖a‖ ^ (2 * k) + ‖b‖ * (‖a - b‖ * (2 * k : ℕ) * max ‖a‖ ‖b‖ ^ (2 * k - 1)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ ≤ (2 * k + 1) * ‖a - b‖ * (‖a‖ ^ (2 * k) + ‖b‖ ^ (2 * k)) := by
        have hab : 0 ≤ ‖a - b‖ := norm_nonneg _
        have hb : 0 ≤ ‖b‖ ^ (2 * k) := pow_nonneg (norm_nonneg b) _
        have h6 := mul_le_mul_of_nonneg_left h3 hab
        push_cast at h6 ⊢
        nlinarith [mul_nonneg hab hb]

theorem cplx_ineq (a b : ℂ) (k : ℕ) :
    ((a - b) * ((starRingEnd ℂ a) * ((‖a‖ ^ (2 * k) : ℝ) : ℂ))).re
      + ((b - a) * ((starRingEnd ℂ b) * ((‖b‖ ^ (2 * k) : ℝ) : ℂ))).re
      ≤ (2 * k + 1) * (‖a - b‖ ^ 2 * ‖a‖ ^ (2 * k) + ‖b - a‖ ^ 2 * ‖b‖ ^ (2 * k)) := by
  have e : ((a - b) * ((starRingEnd ℂ a) * ((‖a‖ ^ (2 * k) : ℝ) : ℂ))).re
      + ((b - a) * ((starRingEnd ℂ b) * ((‖b‖ ^ (2 * k) : ℝ) : ℂ))).re
      = ((a - b) * ((starRingEnd ℂ a) * ((‖a‖ ^ (2 * k) : ℝ) : ℂ)
          - (starRingEnd ℂ b) * ((‖b‖ ^ (2 * k) : ℝ) : ℂ))).re := by
    rw [← Complex.add_re]; congr 1; ring
  rw [e]
  have h1 := Complex.re_le_norm ((a - b) * ((starRingEnd ℂ a) * ((‖a‖ ^ (2 * k) : ℝ) : ℂ)
          - (starRingEnd ℂ b) * ((‖b‖ ^ (2 * k) : ℝ) : ℂ)))
  rw [norm_mul] at h1
  have h2 := cplx_lip a b k
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (a - b))
  rw [norm_sub_rev b a]
  nlinarith

section pre_part

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {ι : Type*} (T : ι → Ω → Ω) (F : Ω → ℂ) (S : Set Ω)

theorem integrable_comp (hF : Measurable F) (hT : ∀ w, Measurable (T w))
    (hS : ∀ᵐ x ∂P, x ∈ S) (hTS : ∀ w, ∀ x ∈ S, T w x ∈ S) (A : ℝ) (hA : ∀ x ∈ S, ‖F x‖ ≤ A)
    (H : ℂ × ℂ → ℝ) (hH : Continuous H) (w : ι) :
    Integrable (fun x => H (F x, F (T w x))) P := by
  have hK : IsCompact (Metric.closedBall (0:ℂ) A ×ˢ Metric.closedBall (0:ℂ) A) :=
    (isCompact_closedBall 0 A).prod (isCompact_closedBall 0 A)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hH.continuousOn
  refine Integrable.of_bound ?_ C ?_
  · exact (hH.measurable.comp (hF.prodMk (hF.comp (hT w)))).aestronglyMeasurable
  · filter_upwards [hS] with x hx
    apply hC
    exact ⟨by simpa using hA x hx, by simpa using hA _ (hTS w x hx)⟩

end pre_part

section swap_part

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  {ι : Type*} [Fintype ι] (T : ι → Ω → Ω) (inv : ι → ι) (F : Ω → ℂ)

theorem swap_sum (hF : Measurable F) (hT : ∀ w, Measurable (T w)) (hTP : ∀ w, P.map (T w) = P)
    (hinv : Function.Involutive inv) (hTinv : ∀ w x, T w (T (inv w) x) = x)
    (H : ℂ × ℂ → ℝ) (hH : Measurable H) :
    ∑ w, ∫ x, H (F x, F (T w x)) ∂P = ∑ w, ∫ x, H (F (T w x), F x) ∂P := by
  have key : ∀ w, ∫ x, H (F x, F (T w x)) ∂P = ∫ x, H (F (T (inv w) x), F x) ∂P := by
    intro w
    have h1 : ∫ y, H (F y, F (T w y)) ∂(P.map (T (inv w)))
        = ∫ x, H (F (T (inv w) x), F (T w (T (inv w) x))) ∂P :=
      integral_map (hT (inv w)).aemeasurable
        (hH.comp (hF.prodMk (hF.comp (hT w)))).aestronglyMeasurable
    rw [hTP] at h1
    rw [h1]; simp only [hTinv]
  simp_rw [key]
  exact Equiv.sum_comp (hinv.toPerm) (fun w => ∫ x, H (F (T w x), F x) ∂P)

end swap_part

section abstract_part

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {ι : Type*} [Fintype ι] (T : ι → Ω → Ω) (inv : ι → ι) (F : Ω → ℂ) (S : Set Ω)


theorem moment_step (hF : Measurable F) (hT : ∀ w, Measurable (T w)) (hTP : ∀ w, P.map (T w) = P)
    (hS : ∀ᵐ x ∂P, x ∈ S) (hTS : ∀ w, ∀ x ∈ S, T w x ∈ S)
    (hinv : Function.Involutive inv) (hTinv : ∀ w x, T w (T (inv w) x) = x)
    (A α β ε : ℝ) (hε : 0 ≤ ε)
    (hA : ∀ x ∈ S, ‖F x‖ ≤ A)
    (h1 : ∀ x ∈ S, ‖(∑ w, (F x - F (T w x))) - α * F x‖ ≤ ε)
    (h2 : ∀ x ∈ S, ∑ w, ‖F x - F (T w x)‖ ^ 2 ≤ β) (k : ℕ) :
    α * ∫ x, ‖F x‖ ^ (2 * (k + 1)) ∂P ≤ ((2 * k + 1) * β + ε * A) * ∫ x, ‖F x‖ ^ (2 * k) ∂P := by
  -- test functions
  set g : ℂ → ℂ := fun z => (starRingEnd ℂ z) * ((‖z‖ ^ (2 * k) : ℝ) : ℂ) with hg
  set H1 : ℂ × ℂ → ℝ := fun z => ((z.1 - z.2) * g z.1).re with hH1
  set H2 : ℂ × ℂ → ℝ := fun z => ‖z.1 - z.2‖ ^ 2 * ‖z.1‖ ^ (2 * k) with hH2
  have hgc : Continuous g := by
    simp only [hg]; fun_prop
  have hH1c : Continuous H1 := by
    simp only [hH1]; fun_prop
  have hH2c : Continuous H2 := by
    simp only [hH2]; fun_prop
  have hH1s : Continuous (fun z : ℂ × ℂ => H1 (z.2, z.1)) := hH1c.comp (by fun_prop)
  have hH2s : Continuous (fun z : ℂ × ℂ => H2 (z.2, z.1)) := hH2c.comp (by fun_prop)
  have I1 : ∀ w, Integrable (fun x => H1 (F x, F (T w x))) P :=
    fun w => integrable_comp P T F S hF hT hS hTS A hA H1 hH1c w
  have I1s : ∀ w, Integrable (fun x => H1 (F (T w x), F x)) P :=
    fun w => integrable_comp P T F S hF hT hS hTS A hA _ hH1s w
  have I2 : ∀ w, Integrable (fun x => H2 (F x, F (T w x))) P :=
    fun w => integrable_comp P T F S hF hT hS hTS A hA H2 hH2c w
  have I2s : ∀ w, Integrable (fun x => H2 (F (T w x), F x)) P :=
    fun w => integrable_comp P T F S hF hT hS hTS A hA _ hH2s w
  have Ipow : ∀ j : ℕ, Integrable (fun x => ‖F x‖ ^ j) P := by
    intro j
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨w⟩⟩
    · -- no transformations: use boundedness directly
      refine Integrable.of_bound (hF.norm.pow_const j).aestronglyMeasurable (|A| ^ j) ?_
      filter_upwards [hS] with x hx
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (norm_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hA x hx).trans (le_abs_self A)) j
    · exact integrable_comp P T F S hF hT hS hTS A hA (fun z => ‖z.1‖ ^ j) (by fun_prop) w
  -- symmetrisation
  have sw1 := swap_sum P T inv F hF hT hTP hinv hTinv H1 hH1c.measurable
  have sw2 := swap_sum P T inv F hF hT hTP hinv hTinv H2 hH2c.measurable
  have hsym : ∑ w, ∫ x, H1 (F x, F (T w x)) ∂P
      ≤ (2 * k + 1) * ∑ w, ∫ x, H2 (F x, F (T w x)) ∂P := by
    have hpt : ∀ w, ∫ x, H1 (F x, F (T w x)) ∂P + ∫ x, H1 (F (T w x), F x) ∂P
        ≤ (2 * k + 1) * (∫ x, H2 (F x, F (T w x)) ∂P + ∫ x, H2 (F (T w x), F x) ∂P) := by
      intro w
      rw [← integral_add (I1 w) (I1s w), ← integral_add (I2 w) (I2s w), ← integral_const_mul]
      refine integral_mono ((I1 w).add (I1s w)) (((I2 w).add (I2s w)).const_mul _) ?_
      intro x
      exact cplx_ineq (F x) (F (T w x)) k
    have hsum := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hpt w)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← sw1, ← sw2] at hsum
    linarith
  -- bound for the H2 sum
  have hH2b : ∑ w, ∫ x, H2 (F x, F (T w x)) ∂P ≤ β * ∫ x, ‖F x‖ ^ (2 * k) ∂P := by
    rw [← integral_finsetSum _ (fun w _ => I2 w), ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ (fun w _ => I2 w)) ((Ipow _).const_mul _) ?_
    filter_upwards [hS] with x hx
    simp only [hH2]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h2 x hx) (pow_nonneg (norm_nonneg _) _)
  -- the pointwise inequality
  have hmain : α * ∫ x, ‖F x‖ ^ (2 * (k + 1)) ∂P
      ≤ ε * A * ∫ x, ‖F x‖ ^ (2 * k) ∂P + ∑ w, ∫ x, H1 (F x, F (T w x)) ∂P := by
    rw [← integral_finsetSum _ (fun w _ => I1 w), ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((Ipow _).const_mul _) (integrable_finsetSum _ (fun w _ => I1 w))]
    refine integral_mono_ae ((Ipow _).const_mul _)
      (((Ipow _).const_mul _).add (integrable_finsetSum _ (fun w _ => I1 w))) ?_
    filter_upwards [hS] with x hx
    simp only [hH1]
    have e1 : ∑ w, ((F x - F (T w x)) * g (F x)).re = ((∑ w, (F x - F (T w x))) * g (F x)).re := by
      rw [Finset.sum_mul, Complex.re_sum]
    have e2 : α * ‖F x‖ ^ (2 * (k + 1)) = ((α * F x) * g (F x)).re := by
      have : (α * F x) * g (F x) = ((α * ‖F x‖ ^ (2 * (k + 1)) : ℝ) : ℂ) := by
        simp only [hg]
        rw [mul_assoc, ← mul_assoc (F x), Complex.mul_conj']
        push_cast; ring
      rw [this, Complex.ofReal_re]
    have e3 : ‖g (F x)‖ = ‖F x‖ ^ (2 * k + 1) := by
      simp only [hg]
      rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_succ]; ring
    have e4 : ((α * F x) * g (F x)).re - ((∑ w, (F x - F (T w x))) * g (F x)).re
        ≤ ε * A * ‖F x‖ ^ (2 * k) := by
      rw [← Complex.sub_re, ← sub_mul]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, e3, norm_sub_rev, pow_succ]
      have hA' := hA x hx
      have h1' := h1 x hx
      have hp : 0 ≤ ‖F x‖ ^ (2 * k) := pow_nonneg (norm_nonneg _) _
      calc ‖(∑ w, (F x - F (T w x))) - α * F x‖ * (‖F x‖ ^ (2 * k) * ‖F x‖)
          ≤ ε * (‖F x‖ ^ (2 * k) * A) := by gcongr
        _ = ε * A * ‖F x‖ ^ (2 * k) := by ring
    rw [e1, e2]
    linarith
  have hM0 : 0 ≤ ∫ x, ‖F x‖ ^ (2 * k) ∂P :=
    integral_nonneg (fun x => pow_nonneg (norm_nonneg _) _)
  nlinarith


theorem moment_bound (hF : Measurable F) (hT : ∀ w, Measurable (T w)) (hTP : ∀ w, P.map (T w) = P)
    (hS : ∀ᵐ x ∂P, x ∈ S) (hTS : ∀ w, ∀ x ∈ S, T w x ∈ S)
    (hinv : Function.Involutive inv) (hTinv : ∀ w x, T w (T (inv w) x) = x)
    (A α β ε γ : ℝ) (hε : 0 ≤ ε) (hα : 0 < α) (hγ : 0 ≤ γ)
    (hβγ : β ≤ γ * α) (hεγ : ε * A ≤ γ * α)
    (hA : ∀ x ∈ S, ‖F x‖ ≤ A)
    (h1 : ∀ x ∈ S, ‖(∑ w, (F x - F (T w x))) - α * F x‖ ≤ ε)
    (h2 : ∀ x ∈ S, ∑ w, ‖F x - F (T w x)‖ ^ 2 ≤ β) (k : ℕ) :
    ∫ x, ‖F x‖ ^ (2 * k) ∂P ≤ (2 * γ) ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := moment_step P T inv F S hF hT hTP hS hTS hinv hTinv A α β ε hε hA h1 h2 k
    have hM0 : 0 ≤ ∫ x, ‖F x‖ ^ (2 * k) ∂P :=
      integral_nonneg (fun x => pow_nonneg (norm_nonneg _) _)
    have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    have hc : (2 * (k:ℝ) + 1) * β + ε * A ≤ α * (2 * γ * (k + 1)) := by
      have : (2 * (k:ℝ) + 1) * β ≤ (2 * (k:ℝ) + 1) * (γ * α) :=
        mul_le_mul_of_nonneg_left hβγ (by linarith)
      nlinarith
    have h3 : α * ∫ x, ‖F x‖ ^ (2 * (k + 1)) ∂P
        ≤ α * ((2 * γ * (k + 1)) * ∫ x, ‖F x‖ ^ (2 * k) ∂P) := by
      refine hstep.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc hM0
    have h4 := le_of_mul_le_mul_left h3 hα
    refine h4.trans ?_
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have h5 : (2 * γ * ((k:ℝ) + 1)) * ∫ x, ‖F x‖ ^ (2 * k) ∂P
        ≤ (2 * γ * ((k:ℝ) + 1)) * ((2 * γ) ^ k * (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    refine h5.trans (le_of_eq ?_)
    ring

end abstract_part

section tail_part

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → ℂ)

theorem tail_of_moments (hF : Measurable F) (A γ : ℝ) (hγ : 0 < γ)
    (hb : ∀ᵐ x ∂P, ‖F x‖ ≤ A)
    (hmom : ∀ k : ℕ, ∫ x, ‖F x‖ ^ (2 * k) ∂P ≤ (2 * γ) ^ k * (k.factorial : ℝ))
    (t : ℝ) (ht : 0 < t) :
    (P {x | t < ‖F x‖}).toReal ≤ Real.exp (1 / 2 - t ^ 2 / (8 * γ)) := by
  set k : ℕ := ⌊t ^ 2 / (4 * γ)⌋₊ with hk
  have hk1 : (k : ℝ) ≤ t ^ 2 / (4 * γ) := Nat.floor_le (by positivity)
  have hk2 : t ^ 2 / (4 * γ) < k + 1 := Nat.lt_floor_add_one _
  have hk3 : 4 * γ * k ≤ t ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hk1; linarith
  have hint : Integrable (fun x => ‖F x‖ ^ (2 * k)) P := by
    refine Integrable.of_bound (hF.norm.pow_const _).aestronglyMeasurable (|A| ^ (2 * k)) ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (norm_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx.trans (le_abs_self A)) _
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => pow_nonneg (norm_nonneg (F x)) (2 * k))) hint (t ^ (2 * k))
  have hsub : {x | t < ‖F x‖} ⊆ {x | t ^ (2 * k) ≤ ‖F x‖ ^ (2 * k)} := by
    intro x hx
    exact pow_le_pow_left₀ ht.le (le_of_lt hx) _
  have hmono : (P {x | t < ‖F x‖}).toReal ≤ P.real {x | t ^ (2 * k) ≤ ‖F x‖ ^ (2 * k)} := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hfac : (k.factorial : ℝ) ≤ (k:ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have h1 : t ^ (2 * k) * P.real {x | t ^ (2 * k) ≤ ‖F x‖ ^ (2 * k)} ≤ (t ^ 2 / 2) ^ k := by
    refine hmk.trans ((hmom k).trans ?_)
    calc (2 * γ) ^ k * (k.factorial : ℝ) ≤ (2 * γ) ^ k * (k:ℝ) ^ k := by gcongr
      _ = (2 * γ * k) ^ k := by ring
      _ ≤ (t ^ 2 / 2) ^ k := by
          apply pow_le_pow_left₀ (by positivity)
          linarith
  have h2 : P.real {x | t ^ (2 * k) ≤ ‖F x‖ ^ (2 * k)} ≤ (1 / 2 : ℝ) ^ k := by
    have ht2 : 0 < t ^ (2 * k) := by positivity
    have e : (t ^ 2 / 2) ^ k = t ^ (2 * k) * (1 / 2 : ℝ) ^ k := by
      rw [pow_mul, div_eq_mul_one_div, mul_pow]
    rw [e] at h1
    exact le_of_mul_le_mul_left h1 ht2
  have h3 : (1 / 2 : ℝ) ^ k ≤ Real.exp (1 / 2 - t ^ 2 / (8 * γ)) := by
    have h4 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    calc (1 / 2 : ℝ) ^ k ≤ (Real.exp (-(1 / 2))) ^ k := by gcongr
      _ = Real.exp (-(1 / 2) * k) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (1 / 2 - t ^ 2 / (8 * γ)) := by
          apply Real.exp_le_exp.mpr
          have : t ^ 2 / (8 * γ) = (t ^ 2 / (4 * γ)) / 2 := by field_simp; ring
          rw [this]; linarith
  exact hmono.trans (h2.trans h3)

/-- From the tail bound and the second-moment bound to the two claimed inequalities. -/
theorem claims_of_tail (A : ℝ) (hA : 0 < A) (n : ℕ) (hn : 0 < n)
    (hb : ∀ᵐ x ∂P, ‖F x‖ ≤ A) (h0 : ∫ x, F x ∂P = 0) (K : ℝ) (hK : 1 ≤ K)
    (htail : ∀ t : ℝ, 0 < t →
      (P {x | t < ‖F x‖}).toReal ≤ Real.exp (1 / 2 - n * t ^ 2 / (K * A ^ 2)))
    (hvar : ∫ x, ‖F x‖ ^ 2 ∂P ≤ K * A ^ 2 / n) (t : ℝ) (ht : 0 < t) :
    (P {x | t < ‖F x - ∫ y, F y ∂P‖}).toReal
        ≤ 4 * Real.exp (-(1 / (2 * K ^ 2)) * (n : ℝ) * t ^ 2 / A ^ 2) ∧
    (P {x | t < |‖F x‖ ^ 2 - ∫ y, ‖F y‖ ^ 2 ∂P|}).toReal
        ≤ 2 * Real.exp (-(1 / (2 * K ^ 2)) * (n : ℝ) * t ^ 2 / A ^ 4) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hK0 : 0 < K := by linarith
  have hcK : 1 / (2 * K ^ 2) ≤ 1 / K := by
    rw [div_le_div_iff₀ (by positivity) hK0]; nlinarith
  have he2 : Real.exp (1 / 2) ≤ 2 := by
    have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 := Real.exp_one_lt_d9
    have h3 : 0 < Real.exp (1 / 2) := Real.exp_pos _
    nlinarith
  constructor
  · rw [h0]
    simp only [sub_zero]
    refine (htail t ht).trans ?_
    rw [sub_eq_add_neg, Real.exp_add]
    have h5 : Real.exp (-(n * t ^ 2 / (K * A ^ 2)))
        ≤ Real.exp (-(1 / (2 * K ^ 2)) * (n : ℝ) * t ^ 2 / A ^ 2) := by
      apply Real.exp_le_exp.mpr
      have e1 : (n:ℝ) * t ^ 2 / (K * A ^ 2) = (1 / K) * (n * t ^ 2 / A ^ 2) := by
        field_simp
      have e2 : -(1 / (2 * K ^ 2)) * (n : ℝ) * t ^ 2 / A ^ 2
          = -((1 / (2 * K ^ 2)) * (n * t ^ 2 / A ^ 2)) := by ring
      rw [e1, e2]
      have : 0 ≤ (n:ℝ) * t ^ 2 / A ^ 2 := by positivity
      nlinarith
    have h6 : 0 < Real.exp (-(n * t ^ 2 / (K * A ^ 2))) := Real.exp_pos _
    nlinarith
  · set EG := ∫ y, ‖F y‖ ^ 2 ∂P with hEG
    have hEG0 : 0 ≤ EG := integral_nonneg (fun x => pow_nonneg (norm_nonneg _) _)
    have hle1 : (P {x | t < |‖F x‖ ^ 2 - EG|}).toReal ≤ 1 := by
      have : P {x | t < |‖F x‖ ^ 2 - EG|} ≤ 1 := prob_le_one
      exact ENNReal.toReal_mono ENNReal.one_ne_top this
    rcases le_or_gt t EG with hcase | hcase
    · -- small t : trivial bound
      refine hle1.trans ?_
      have h7 : -(1 / 2 : ℝ) ≤ -(1 / (2 * K ^ 2)) * (n : ℝ) * t ^ 2 / A ^ 4 := by
        have ht1 : t ≤ K * A ^ 2 / n := hcase.trans hvar
        have ht2 : t ^ 2 ≤ (K * A ^ 2 / n) ^ 2 := pow_le_pow_left₀ ht.le ht1 2
        have e : (1 / (2 * K ^ 2)) * (n : ℝ) * (K * A ^ 2 / n) ^ 2 / A ^ 4 = 1 / (2 * n) := by
          field_simp
        have h8 : (1 / (2 * K ^ 2)) * (n : ℝ) * t ^ 2 / A ^ 4
            ≤ (1 / (2 * K ^ 2)) * (n : ℝ) * (K * A ^ 2 / n) ^ 2 / A ^ 4 := by
          gcongr
        have h9 : 1 / (2 * (n:ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have e' : -(1 / (2 * K ^ 2)) * (n : ℝ) * t ^ 2 / A ^ 4
            = -((1 / (2 * K ^ 2)) * (n : ℝ) * t ^ 2 / A ^ 4) := by ring
        rw [e']; linarith
      have h10 := Real.exp_le_exp.mpr h7
      have h11 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
      linarith
    · -- t > EG : the event forces ‖F‖^2 > t
      have hsub : {x | t < |‖F x‖ ^ 2 - EG|} ⊆ {x | Real.sqrt t < ‖F x‖} := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        have hG : 0 ≤ ‖F x‖ ^ 2 := pow_nonneg (norm_nonneg _) _
        have h12 : t < ‖F x‖ ^ 2 := by
          rcases lt_abs.mp hx with h | h
          · linarith
          · linarith
        have := Real.sqrt_lt_sqrt ht.le h12
        rwa [Real.sqrt_sq (norm_nonneg _)] at this
      have hmono : (P {x | t < |‖F x‖ ^ 2 - EG|}).toReal ≤ (P {x | Real.sqrt t < ‖F x‖}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      rcases le_or_gt t (A ^ 2) with hcase2 | hcase2
      · refine hmono.trans ((htail (Real.sqrt t) (Real.sqrt_pos.mpr ht)).trans ?_)
        rw [Real.sq_sqrt ht.le, sub_eq_add_neg, Real.exp_add]
        have h5 : Real.exp (-(n * t / (K * A ^ 2)))
            ≤ Real.exp (-(1 / (2 * K ^ 2)) * (n : ℝ) * t ^ 2 / A ^ 4) := by
          apply Real.exp_le_exp.mpr
          have e1 : (n:ℝ) * t / (K * A ^ 2) = (1 / K) * (n * (t / A ^ 2)) := by
            field_simp
          have e2 : -(1 / (2 * K ^ 2)) * (n : ℝ) * t ^ 2 / A ^ 4
              = -((1 / (2 * K ^ 2)) * (n * (t / A ^ 2) ^ 2)) := by
            field_simp
          rw [e1, e2]
          have hs0 : 0 ≤ t / A ^ 2 := by positivity
          have hs1 : t / A ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]; exact hcase2
          have hs2 : (t / A ^ 2) ^ 2 ≤ t / A ^ 2 := by nlinarith
          have h13 : (1 / (2 * K ^ 2)) * (n * (t / A ^ 2) ^ 2) ≤ (1 / K) * (n * (t / A ^ 2)) := by
            apply mul_le_mul hcK _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hs2 hn'.le
          linarith
        have h6 : 0 < Real.exp (-(n * t / (K * A ^ 2))) := Real.exp_pos _
        nlinarith
      · -- t > A^2 : the event is null
        have hnull : P {x | Real.sqrt t < ‖F x‖} = 0 := by
          have hsub2 : {x | Real.sqrt t < ‖F x‖} ⊆ {x | ¬ ‖F x‖ ≤ A} := by
            intro x hx
            simp only [Set.mem_ofPred_eq] at hx ⊢
            have h14 : A < Real.sqrt t := by
              have := Real.sqrt_lt_sqrt (by positivity) hcase2
              rwa [Real.sqrt_sq hA.le] at this
            linarith
          exact measure_mono_null hsub2 (by simpa [ae_iff] using hb)
        rw [hnull] at hmono
        refine hmono.trans ?_
        simp only [ENNReal.toReal_zero]
        positivity

end tail_part

section zero_part

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → ℂ)

theorem integral_eq_zero_of_neg (T0 : Ω → Ω) (hF : Measurable F) (hT0 : Measurable T0)
    (hP : P.map T0 = P) (hneg : ∀ x, F (T0 x) = - F x) : ∫ x, F x ∂P = 0 := by
  have h1 : ∫ y, F y ∂(P.map T0) = ∫ x, F (T0 x) ∂P :=
    integral_map hT0.aemeasurable hF.aestronglyMeasurable
  rw [hP] at h1
  simp only [hneg, integral_neg] at h1
  have h2 : (2:ℂ) * ∫ x, F x ∂P = 0 := by linear_combination h1
  simpa using h2

end zero_part

section abstract_main_part

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {ι : Type*} [Fintype ι] (T : ι → Ω → Ω) (inv : ι → ι) (F : Ω → ℂ) (S : Set Ω)

/-- The abstract statement: a symmetric finite family of measure preserving maps for which `F`
is an approximate eigenfunction with small quadratic variation gives both claims. -/
theorem abstract_main (hF : Measurable F) (hT : ∀ w, Measurable (T w))
    (hTP : ∀ w, P.map (T w) = P)
    (hS : ∀ᵐ x ∂P, x ∈ S) (hTS : ∀ w, ∀ x ∈ S, T w x ∈ S)
    (hinv : Function.Involutive inv) (hTinv : ∀ w x, T w (T (inv w) x) = x)
    (A : ℝ) (hA0 : 0 < A) (n : ℕ) (hn : 0 < n) (hA : ∀ x ∈ S, ‖F x‖ ≤ A)
    (h0 : ∫ x, F x ∂P = 0)
    (hfam : 2 ≤ n → ∃ α β ε : ℝ, 0 ≤ ε ∧ 0 < α ∧ β ≤ (96 * A ^ 2 / n) * α
        ∧ ε * A ≤ (96 * A ^ 2 / n) * α
        ∧ (∀ x ∈ S, ‖(∑ w, (F x - F (T w x))) - α * F x‖ ≤ ε)
        ∧ (∀ x ∈ S, ∑ w, ‖F x - F (T w x)‖ ^ 2 ≤ β))
    (t : ℝ) (ht : 0 < t) :
    (P {x | t < ‖F x - ∫ y, F y ∂P‖}).toReal
        ≤ 4 * Real.exp (-(1 / (2 * 768 ^ 2)) * (n : ℝ) * t ^ 2 / A ^ 2) ∧
    (P {x | t < |‖F x‖ ^ 2 - ∫ y, ‖F y‖ ^ 2 ∂P|}).toReal
        ≤ 2 * Real.exp (-(1 / (2 * 768 ^ 2)) * (n : ℝ) * t ^ 2 / A ^ 4) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hb : ∀ᵐ x ∂P, ‖F x‖ ≤ A := by
    filter_upwards [hS] with x hx using hA x hx
  have key : (∀ t : ℝ, 0 < t →
        (P {x | t < ‖F x‖}).toReal ≤ Real.exp (1 / 2 - n * t ^ 2 / (768 * A ^ 2)))
      ∧ ∫ x, ‖F x‖ ^ 2 ∂P ≤ 768 * A ^ 2 / n := by
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · -- n = 1 : everything follows from boundedness
      have hn1 : n = 1 := by omega
      subst hn1
      constructor
      · intro t ht
        rcases le_or_gt t A with hc | hc
        · have hle1 : (P {x | t < ‖F x‖}).toReal ≤ 1 :=
            ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
          refine hle1.trans ?_
          have h3 : ((1:ℕ):ℝ) * t ^ 2 / (768 * A ^ 2) ≤ 1 / 768 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            push_cast
            nlinarith [pow_le_pow_left₀ ht.le hc 2]
          have h3' : (0:ℝ) ≤ 1 / 2 - ((1:ℕ):ℝ) * t ^ 2 / (768 * A ^ 2) := by linarith
          calc (1:ℝ) = Real.exp 0 := Real.exp_zero.symm
            _ ≤ Real.exp (1 / 2 - ((1:ℕ):ℝ) * t ^ 2 / (768 * A ^ 2)) := Real.exp_le_exp.mpr h3'
        · have hnull : P {x | t < ‖F x‖} = 0 := by
            have h4 : P {x | ¬ ‖F x‖ ≤ A} = 0 := by simpa [ae_iff] using hb
            refine measure_mono_null (fun x hx => ?_) h4
            simp only [Set.mem_ofPred_eq] at hx ⊢
            linarith
          rw [hnull]
          simp only [ENNReal.toReal_zero]
          positivity
      · have h5 : ∫ x, ‖F x‖ ^ 2 ∂P ≤ ∫ x, A ^ 2 ∂P := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
            (integrable_const _) ?_
          filter_upwards [hb] with x hx
          exact pow_le_pow_left₀ (norm_nonneg _) hx 2
        have h5c : ∫ _x : Ω, A ^ 2 ∂P = A ^ 2 := by simp
        rw [h5c] at h5
        refine h5.trans ?_
        push_cast
        nlinarith [sq_nonneg A]
    · obtain ⟨α, β, ε, hε, hα, hβ, hεA, hh1, hh2⟩ := hfam h2
      have hγ : 0 < 96 * A ^ 2 / n := by positivity
      have hmom := moment_bound P T inv F S hF hT hTP hS hTS hinv hTinv A α β ε (96 * A ^ 2 / n)
        hε hα hγ.le hβ hεA hA hh1 hh2
      constructor
      · intro t ht
        have h6 := tail_of_moments P F hF A (96 * A ^ 2 / n) hγ hb hmom t ht
        have e : t ^ 2 / (8 * (96 * A ^ 2 / n)) = n * t ^ 2 / (768 * A ^ 2) := by
          field_simp; ring
        rwa [e] at h6
      · have h7 := hmom 1
        simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one] at h7
        refine h7.trans ?_
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have h8 : 0 ≤ A ^ 2 * (n:ℝ)⁻¹ := by positivity
        nlinarith
  exact claims_of_tail P F A hA0 n hn hb h0 768 (by norm_num) key.1 key.2 t ht

end abstract_main_part


/-! ## Matrix part -/

/-- entrywise bilinear pairing of two matrices -/
def pr {n : ℕ} (X Z : Square n) : ℂ := ∑ i, ∑ k, X i k * Z i k

/-- squared Frobenius norm -/
noncomputable def fsq {n : ℕ} (X : Square n) : ℝ := ∑ i, ∑ j, ‖X i j‖ ^ 2

theorem fsq_nonneg {n : ℕ} (X : Square n) : 0 ≤ fsq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _

theorem frobenius_eq {n : ℕ} (X : Square n) : frobenius X = Real.sqrt (fsq X) := rfl

theorem bilinear_eq {n : ℕ} (X Y U V : Square n) :
    bilinear X Y U V = pr X (U * Y * Vᵀ) := by
  simp only [bilinear, pr, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

theorem pr_add_left {n : ℕ} (M M' Q : Square n) : pr (M + M') Q = pr M Q + pr M' Q := by
  simp only [pr, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem pr_sub_left {n : ℕ} (M M' Q : Square n) : pr (M - M') Q = pr M Q - pr M' Q := by
  simp only [pr, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem pr_smul_left {n : ℕ} (z : ℂ) (M Q : Square n) : pr (z • M) Q = z * pr M Q := by
  simp only [pr, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem pr_add_right {n : ℕ} (X M M' : Square n) : pr X (M + M') = pr X M + pr X M' := by
  simp only [pr, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem pr_sub_right {n : ℕ} (X M M' : Square n) : pr X (M - M') = pr X M - pr X M' := by
  simp only [pr, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem pr_smul_right {n : ℕ} (z : ℂ) (X M : Square n) : pr X (z • M) = z * pr X M := by
  simp only [pr, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem pr_single {n : ℕ} (a b : Fin n) (Q : Square n) : pr (single a b (1:ℂ)) Q = Q a b := by
  simp only [pr, Matrix.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro k _; simp [Ne.symm hi]
  · simp

theorem pr_one {n : ℕ} (Q : Square n) : pr (1 : Square n) Q = ∑ a, Q a a := by
  simp only [pr, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

/-- moving a left factor across the pairing -/
theorem pr_mul_left {n : ℕ} (X M Z : Square n) : pr X (M * Z) = pr M (X * Zᵀ) := by
  simp only [pr, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring

/-- moving a right (transposed) factor across the pairing -/
theorem pr_mul_right {n : ℕ} (X M Z : Square n) : pr X (Z * Mᵀ) = pr M (Xᵀ * Z) := by
  simp only [pr, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring

theorem pr_single_mul_single {n : ℕ} (X Z : Square n) (u a v b : Fin n) :
    pr X (single u a (1:ℂ) * Z * (single v b (1:ℂ))ᵀ) = X u v * Z a b := by
  rw [pr_mul_right, pr_single]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single u]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

theorem fsq_transpose {n : ℕ} (M : Square n) : fsq Mᵀ = fsq M := by
  simp only [fsq, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem fsq_eq_trace {n : ℕ} (M : Square n) : fsq M = (Matrix.trace (Mᴴ * M)).re := by
  simp only [fsq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem fsq_unitary_mul {n : ℕ} (U Y : Square n) (hU : IsUnitary U) : fsq (U * Y) = fsq Y := by
  have hU' : Uᴴ * U = 1 := hU
  rw [fsq_eq_trace, fsq_eq_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ,
    hU', Matrix.one_mul]

theorem fsq_mul_unitary_transpose {n : ℕ} (V Y : Square n) (hV : IsUnitary V) :
    fsq (Y * Vᵀ) = fsq Y := by
  have e : Y * Vᵀ = (V * Yᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [e, fsq_transpose, fsq_unitary_mul _ _ hV, fsq_transpose]

theorem entry_le_fsq {n : ℕ} (M : Square n) (a b : Fin n) : ‖M a b‖ ^ 2 ≤ fsq M := by
  have h1 : ‖M a b‖ ^ 2 ≤ ∑ j, ‖M a j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖M a j‖ ^ 2) (fun _ _ => pow_nonneg (norm_nonneg _) _)
      (Finset.mem_univ b)
  have h2 : ∑ j, ‖M a j‖ ^ 2 ≤ fsq M :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _) (Finset.mem_univ a)
  exact h1.trans h2

theorem entry_le_sqrt {n : ℕ} (M : Square n) (a b : Fin n) : ‖M a b‖ ≤ Real.sqrt (fsq M) :=
  Real.le_sqrt_of_sq_le (entry_le_fsq M a b)

/-- Cauchy-Schwarz for absolute values of entries -/
theorem cs_abs {n : ℕ} (X Z : Square n) :
    ∑ i, ∑ k, ‖X i k‖ * ‖Z i k‖ ≤ Real.sqrt (fsq X) * Real.sqrt (fsq Z) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n × Fin n))
    (fun p => ‖X p.1 p.2‖) (fun p => ‖Z p.1 p.2‖)
  simp only [Fintype.sum_prod_type] at h
  exact h

theorem cs_pr {n : ℕ} (X Z : Square n) : ‖pr X Z‖ ≤ Real.sqrt (fsq X) * Real.sqrt (fsq Z) := by
  refine le_trans ?_ (cs_abs X Z)
  unfold pr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]

theorem fsq_mul_le {n : ℕ} (M M' : Square n) : fsq (M * M') ≤ fsq M * fsq M' := by
  have key : ∀ i j, ‖(M * M') i j‖ ^ 2 ≤ (∑ k, ‖M i k‖ ^ 2) * (∑ k, ‖M' k j‖ ^ 2) := by
    intro i j
    rw [Matrix.mul_apply]
    have h1 : ‖∑ k, M i k * M' k j‖ ≤ ∑ k, ‖M i k‖ * ‖M' k j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun k => ‖M i k‖) (fun k => ‖M' k j‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  calc fsq (M * M') = ∑ i, ∑ j, ‖(M * M') i j‖ ^ 2 := rfl
    _ ≤ ∑ i, ∑ j, (∑ k, ‖M i k‖ ^ 2) * (∑ k, ‖M' k j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = fsq M * fsq M' := by
        rw [← Finset.sum_mul_sum]
        change fsq M * (∑ j, ∑ k, ‖M' k j‖ ^ 2) = fsq M * fsq M'
        rw [Finset.sum_comm]
        rfl

theorem sqrt_fsq_mul_le {n : ℕ} (M M' : Square n) :
    Real.sqrt (fsq (M * M')) ≤ Real.sqrt (fsq M) * Real.sqrt (fsq M') := by
  rw [← Real.sqrt_mul (fsq_nonneg M)]
  exact Real.sqrt_le_sqrt (fsq_mul_le M M')

/-! ## The rotation family -/

section family
variable {n : ℕ}

/-- `1 + Nm c s p q ω` is a plane rotation (with a phase `ω`) in the coordinates `p, q` -/
noncomputable def Nm (c s : ℝ) (p q : Fin n) (ω : ℂ) : Square n :=
  ((c : ℂ) - 1) • (single p p (1:ℂ) + single q q (1:ℂ))
    + (s : ℂ) • (ω • single p q (1:ℂ) - (starRingEnd ℂ ω) • single q p (1:ℂ))

theorem Nm_conjTranspose (c s : ℝ) (p q : Fin n) (ω : ℂ) :
    (Nm c s p q ω)ᴴ = ((c : ℂ) - 1) • (single p p (1:ℂ) + single q q (1:ℂ))
    - (s : ℂ) • (ω • single p q (1:ℂ) - (starRingEnd ℂ ω) • single q p (1:ℂ)) := by
  simp only [Nm, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_single, star_one, star_sub, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_conj]
  module

theorem Nm_neg (c s : ℝ) (p q : Fin n) (ω : ℂ) :
    Nm c s p q (-ω) = (Nm c s p q ω)ᴴ := by
  rw [Nm_conjTranspose]
  simp only [Nm, map_neg]
  module

theorem Nm_conj_mul_self (c s : ℝ) (p q : Fin n) (hpq : p ≠ q) (ω : ℂ)
    (hω : ω * starRingEnd ℂ ω = 1) :
    (Nm c s p q ω)ᴴ * Nm c s p q ω
      = (((c : ℂ) - 1) ^ 2 + (s : ℂ) ^ 2) • (single p p (1:ℂ) + single q q (1:ℂ)) := by
  rw [Nm_conjTranspose]
  have hN : Nm c s p q ω = ((c : ℂ) - 1) • (single p p (1:ℂ) + single q q (1:ℂ))
    + (s : ℂ) • (ω • single p q (1:ℂ) - (starRingEnd ℂ ω) • single q p (1:ℂ)) := rfl
  rw [hN]
  set P : Square n := single p p (1:ℂ) + single q q (1:ℂ) with hP
  set K : Square n := ω • single p q (1:ℂ) - (starRingEnd ℂ ω) • single q p (1:ℂ) with hK
  have hqp : q ≠ p := hpq.symm
  have hPP : P * P = P := by
    simp [hP, Matrix.add_mul, Matrix.mul_add, hpq, hqp]
  have hAA : single p q (1:ℂ) * single p q (1:ℂ) = 0 := by simp [hqp]
  have hBB : single q p (1:ℂ) * single q p (1:ℂ) = 0 := by simp [hpq]
  have hAB : single p q (1:ℂ) * single q p (1:ℂ) = single p p (1:ℂ) := by simp
  have hBA : single q p (1:ℂ) * single p q (1:ℂ) = single q q (1:ℂ) := by simp
  have hPA : P * single p q (1:ℂ) = single p q (1:ℂ) := by
    simp [hP, Matrix.add_mul, hqp]
  have hPB : P * single q p (1:ℂ) = single q p (1:ℂ) := by
    simp [hP, Matrix.add_mul, hpq]
  have hAP : single p q (1:ℂ) * P = single p q (1:ℂ) := by
    simp [hP, Matrix.mul_add, hqp]
  have hBP : single q p (1:ℂ) * P = single q p (1:ℂ) := by
    simp [hP, Matrix.mul_add, hpq]
  have hPK : P * K = K := by
    simp only [hK, Matrix.mul_sub, Matrix.mul_smul, hPA, hPB]
  have hKP : K * P = K := by
    simp only [hK, Matrix.sub_mul, Matrix.smul_mul, hAP, hBP]
  have hω' : starRingEnd ℂ ω * ω = 1 := by rw [mul_comm]; exact hω
  have hKK : K * K = -P := by
    simp only [hP, hK, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hAA, hBB,
      hAB, hBA, smul_zero, sub_zero, zero_sub, smul_smul, smul_neg, hω, hω', one_smul]
    abel
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    hPP, hPK, hKP, hKK, smul_neg]
  module

theorem Nm_add_conj (c s : ℝ) (p q : Fin n) (ω : ℂ) :
    Nm c s p q ω + (Nm c s p q ω)ᴴ
      = (2 * ((c : ℂ) - 1)) • (single p p (1:ℂ) + single q q (1:ℂ)) := by
  rw [Nm_conjTranspose]
  simp only [Nm]
  module

theorem Nm_unitary (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p q : Fin n) (hpq : p ≠ q) (ω : ℂ)
    (hω : ω * starRingEnd ℂ ω = 1) :
    (1 + Nm c s p q ω)ᴴ * (1 + Nm c s p q ω) = 1 := by
  have hcoef : ((c : ℂ) - 1) ^ 2 + (s : ℂ) ^ 2 + 2 * ((c : ℂ) - 1) = 0 := by
    have h : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    linear_combination h
  have e : (1 + Nm c s p q ω)ᴴ * (1 + Nm c s p q ω)
      = 1 + (Nm c s p q ω + (Nm c s p q ω)ᴴ) + (Nm c s p q ω)ᴴ * Nm c s p q ω := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one]
    noncomm_ring
  rw [e, Nm_add_conj, Nm_conj_mul_self c s p q hpq ω hω, add_assoc, ← add_smul]
  have : (2 * ((c : ℂ) - 1) + (((c : ℂ) - 1) ^ 2 + (s : ℂ) ^ 2)) = 0 := by
    linear_combination hcoef
  rw [this, zero_smul, add_zero]

theorem fsq_Nm (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p q : Fin n) (hpq : p ≠ q) (ω : ℂ)
    (hω : ω * starRingEnd ℂ ω = 1) : fsq (Nm c s p q ω) = 4 * (1 - c) := by
  rw [fsq_eq_trace, Nm_conj_mul_self c s p q hpq ω hω, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_single_eq_same, Matrix.trace_single_eq_same]
  have : (((c : ℂ) - 1) ^ 2 + (s : ℂ) ^ 2) • ((1:ℂ) + 1) = ((2 * ((c - 1) ^ 2 + s ^ 2) : ℝ) : ℂ) := by
    push_cast; simp only [smul_eq_mul]; ring
  rw [this, Complex.ofReal_re]
  nlinarith

theorem pr_Nm (c s : ℝ) (p q : Fin n) (ω : ℂ) (Q : Square n) :
    pr (Nm c s p q ω) Q
      = ((c : ℂ) - 1) * (Q p p + Q q q) + (s : ℂ) * (ω * Q p q - (starRingEnd ℂ ω) * Q q p) := by
  simp only [Nm, pr_add_left, pr_smul_left, pr_sub_left, pr_single]

/-- the four phases -/
noncomputable def om : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

theorem om_unit (m : Fin 4) : om m * starRingEnd ℂ (om m) = 1 := by
  fin_cases m <;> simp [om]

theorem om_add_two (m : Fin 4) : om (m + 2) = - om m := by
  fin_cases m <;> simp [om]

theorem norm_om (m : Fin 4) : ‖om m‖ = 1 := by
  fin_cases m <;> simp [om]

theorem sum_om : ∑ m, om m = 0 := by
  simp [Fin.sum_univ_four, om]

theorem sum_om_conj : ∑ m, starRingEnd ℂ (om m) = 0 := by
  simp [Fin.sum_univ_four, om]

theorem sum_om_sq : ∑ m, om m ^ 2 = 0 := by
  simp [Fin.sum_univ_four, om]

theorem sum_om_conj_sq : ∑ m, (starRingEnd ℂ (om m)) ^ 2 = 0 := by
  simp [Fin.sum_univ_four, om]

/-- the family of unitaries -/
noncomputable def Wm (c s : ℝ) (w : Fin n × Fin n × Fin 4) : Square n :=
  if w.1 = w.2.1 then 1 else 1 + Nm c s w.1 w.2.1 (om w.2.2)

/-- index of the inverse matrix -/
def invw (w : Fin n × Fin n × Fin 4) : Fin n × Fin n × Fin 4 := (w.1, w.2.1, w.2.2 + 2)

theorem invw_invol : Function.Involutive (invw (n := n)) := by
  rintro ⟨p, q, m⟩
  simp only [invw, Prod.mk.injEq, true_and]
  fin_cases m <;> rfl

theorem Wm_unitary (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (w : Fin n × Fin n × Fin 4) :
    IsUnitary (Wm c s w) := by
  unfold IsUnitary Wm
  split_ifs with h
  · simp
  · exact Nm_unitary c s hcs _ _ h _ (om_unit _)

theorem Wm_mul_inv (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (w : Fin n × Fin n × Fin 4) :
    Wm c s w * Wm c s (invw w) = 1 := by
  by_cases h : w.1 = w.2.1
  · have h' : (invw w).1 = (invw w).2.1 := h
    unfold Wm
    rw [if_pos h, if_pos h', Matrix.one_mul]
  · have h' : ¬ (invw w).1 = (invw w).2.1 := h
    unfold Wm
    rw [if_neg h, if_neg h']
    change (1 + Nm c s w.1 w.2.1 (om w.2.2)) * (1 + Nm c s w.1 w.2.1 (om (w.2.2 + 2))) = 1
    rw [om_add_two]
    have h1 := Nm_unitary c s hcs _ _ h (-om w.2.2) (by simpa using om_unit w.2.2)
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Nm_neg, Matrix.conjTranspose_conjTranspose,
      ← Nm_neg] at h1
    exact h1

end family

/-! ## Sums over the family -/

section sums
variable {n : ℕ}

theorem sum_offdiag (g : Fin n → Fin n → ℂ) :
    ∑ p, ∑ q, (if p = q then 0 else g p q) = ∑ p, ∑ q, g p q - ∑ p, g p p := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : ∀ q, (if p = q then (0:ℂ) else g p q) = g p q - (if p = q then g p q else 0) := by
    intro q; split_ifs <;> simp
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem sum_m_pr_Nm (c s : ℝ) (p q : Fin n) (Q : Square n) :
    ∑ m, pr (Nm c s p q (om m)) Q = 4 * (((c:ℂ) - 1) * (Q p p + Q q q)) := by
  simp only [pr_Nm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_om, sum_om_conj]
  simp

theorem sum_w_pr_Nm (c s : ℝ) (Q : Square n) :
    ∑ w : Fin n × Fin n × Fin 4,
        (if w.1 = w.2.1 then (0:ℂ) else pr (Nm c s w.1 w.2.1 (om w.2.2)) Q)
      = -(8 * ((n:ℂ) - 1) * (1 - (c:ℂ))) * ∑ a, Q a a := by
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ p q : Fin n, ∑ m, (if p = q then (0:ℂ) else pr (Nm c s p q (om m)) Q)
      = if p = q then 0 else 4 * (((c:ℂ) - 1) * (Q p p + Q q q)) := by
    intro p q
    split_ifs
    · simp
    · exact sum_m_pr_Nm c s p q Q
  simp only [h1]
  rw [sum_offdiag]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem four_sq (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]

theorem three_sq (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

theorem norm_c_sub_one (c : ℝ) : ‖(c:ℂ) - 1‖ = |1 - c| := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

theorem sum_w_norm_pr_Nm (c s : ℝ) (Q : Square n) :
    ∑ w : Fin n × Fin n × Fin 4,
        ‖if w.1 = w.2.1 then (0:ℂ) else pr (Nm c s w.1 w.2.1 (om w.2.2)) Q‖ ^ 2
      ≤ 32 * ((1 - c) ^ 2 * (n:ℝ) ^ 2 + s ^ 2) * fsq Q := by
  have hQ := fsq_nonneg Q
  have hterm : ∀ (p q : Fin n) (m : Fin 4),
      ‖if p = q then (0:ℂ) else pr (Nm c s p q (om m)) Q‖ ^ 2
      ≤ 4 * (2 * (1 - c) ^ 2 * fsq Q + s ^ 2 * ‖Q p q‖ ^ 2 + s ^ 2 * ‖Q q p‖ ^ 2) := by
    intro p q m
    split_ifs
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [pr_Nm]
      have e2 : ‖(s:ℂ)‖ = |s| := by rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖((c:ℂ) - 1) * (Q p p + Q q q)
            + (s:ℂ) * (om m * Q p q - starRingEnd ℂ (om m) * Q q p)‖
          ≤ |1 - c| * ‖Q p p‖ + |1 - c| * ‖Q q q‖ + |s| * ‖Q p q‖ + |s| * ‖Q q p‖ := by
        calc ‖((c:ℂ) - 1) * (Q p p + Q q q)
              + (s:ℂ) * (om m * Q p q - starRingEnd ℂ (om m) * Q q p)‖
            ≤ ‖((c:ℂ) - 1) * (Q p p + Q q q)‖
              + ‖(s:ℂ) * (om m * Q p q - starRingEnd ℂ (om m) * Q q p)‖ := norm_add_le _ _
          _ ≤ |1 - c| * (‖Q p p‖ + ‖Q q q‖) + |s| * (‖Q p q‖ + ‖Q q p‖) := by
              rw [norm_mul, norm_mul, norm_c_sub_one, e2]
              gcongr
              · exact norm_add_le _ _
              · refine (norm_sub_le _ _).trans ?_
                rw [norm_mul, norm_mul, RCLike.norm_conj, norm_om, one_mul, one_mul]
          _ = _ := by ring
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine h2.trans ((four_sq _ _ _ _).trans ?_)
      rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
      have ha := entry_le_fsq Q p p
      have hb := entry_le_fsq Q q q
      have hc0 : 0 ≤ (1 - c) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left ha hc0, mul_le_mul_of_nonneg_left hb hc0]
  have hsum1 : ∑ p : Fin n, ∑ q : Fin n, ‖Q p q‖ ^ 2 = fsq Q := rfl
  have hsum2 : ∑ p : Fin n, ∑ q : Fin n, ‖Q q p‖ ^ 2 = fsq Q := Finset.sum_comm
  calc ∑ w : Fin n × Fin n × Fin 4,
        ‖if w.1 = w.2.1 then (0:ℂ) else pr (Nm c s w.1 w.2.1 (om w.2.2)) Q‖ ^ 2
      ≤ ∑ w : Fin n × Fin n × Fin 4,
          4 * (2 * (1 - c) ^ 2 * fsq Q + s ^ 2 * ‖Q w.1 w.2.1‖ ^ 2 + s ^ 2 * ‖Q w.2.1 w.1‖ ^ 2) :=
        Finset.sum_le_sum fun w _ => hterm w.1 w.2.1 w.2.2
    _ = ∑ p : Fin n, ∑ q : Fin n,
          16 * (2 * (1 - c) ^ 2 * fsq Q + s ^ 2 * ‖Q p q‖ ^ 2 + s ^ 2 * ‖Q q p‖ ^ 2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ = 16 * ((n:ℝ) * ((n:ℝ) * (2 * (1 - c) ^ 2 * fsq Q)) + s ^ 2 * fsq Q + s ^ 2 * fsq Q) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, hsum1, hsum2, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = 32 * ((1 - c) ^ 2 * (n:ℝ) ^ 2 + s ^ 2) * fsq Q := by ring

theorem pr_Nm_quad (c s : ℝ) (p q : Fin n) (ω : ℂ) (X Z : Square n) :
    pr X (Nm c s p q ω * Z * (Nm c s p q ω)ᵀ)
      = ((c:ℂ) - 1) ^ 2 * (X p p * Z p p + X p q * Z p q + X q p * Z q p + X q q * Z q q)
        + ω * (((c:ℂ) - 1) * s
            * (X p p * Z p q + X q p * Z q q + X p p * Z q p + X p q * Z q q))
        - starRingEnd ℂ ω * (((c:ℂ) - 1) * s
            * (X p q * Z p p + X q q * Z q p + X q p * Z p p + X q q * Z p q))
        + ω ^ 2 * ((s:ℂ) ^ 2 * (X p p * Z q q))
        + (starRingEnd ℂ ω) ^ 2 * ((s:ℂ) ^ 2 * (X q q * Z p p))
        - (ω * starRingEnd ℂ ω) * ((s:ℂ) ^ 2 * (X p q * Z q p + X q p * Z p q)) := by
  simp only [Nm, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    pr_add_right, pr_sub_right, pr_smul_right, pr_single_mul_single]
  ring

theorem sum_m_pr_Nm_quad (c s : ℝ) (p q : Fin n) (X Z : Square n) :
    ∑ m, pr X (Nm c s p q (om m) * Z * (Nm c s p q (om m))ᵀ)
      = 4 * (((c:ℂ) - 1) ^ 2 * (X p p * Z p p + X p q * Z p q + X q p * Z q p + X q q * Z q q))
        - 4 * ((s:ℂ) ^ 2 * (X p q * Z q p + X q p * Z p q)) := by
  simp only [pr_Nm_quad, om_unit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_om, sum_om_conj, sum_om_sq, sum_om_conj_sq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  simp
  ring

end sums

/-! ## Bounds for the quadratic term and the hypotheses of the abstract lemma -/

section quad
variable {n : ℕ}

theorem norm_pr_quad_le (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p q : Fin n) (hpq : p ≠ q) (ω : ℂ)
    (hω : ω * starRingEnd ℂ ω = 1) (X Z : Square n) :
    ‖pr X (Nm c s p q ω * Z * (Nm c s p q ω)ᵀ)‖
      ≤ 4 * (1 - c) * (Real.sqrt (fsq X) * Real.sqrt (fsq Z)) := by
  have hN := fsq_Nm c s hcs p q hpq ω hω
  have hN0 : 0 ≤ 4 * (1 - c) := by rw [← hN]; exact fsq_nonneg _
  have h1 := cs_pr X (Nm c s p q ω * Z * (Nm c s p q ω)ᵀ)
  have h2 : Real.sqrt (fsq (Nm c s p q ω * Z * (Nm c s p q ω)ᵀ))
      ≤ Real.sqrt (fsq (Nm c s p q ω)) * Real.sqrt (fsq Z) * Real.sqrt (fsq (Nm c s p q ω)ᵀ) :=
    (sqrt_fsq_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (sqrt_fsq_mul_le _ _) (Real.sqrt_nonneg _))
  rw [fsq_transpose, hN] at h2
  have h3 : Real.sqrt (4 * (1 - c)) * Real.sqrt (fsq Z) * Real.sqrt (4 * (1 - c))
      = 4 * (1 - c) * Real.sqrt (fsq Z) := by
    have h4 := Real.mul_self_sqrt hN0
    calc Real.sqrt (4 * (1 - c)) * Real.sqrt (fsq Z) * Real.sqrt (4 * (1 - c))
        = (Real.sqrt (4 * (1 - c)) * Real.sqrt (4 * (1 - c))) * Real.sqrt (fsq Z) := by ring
      _ = 4 * (1 - c) * Real.sqrt (fsq Z) := by rw [h4]
  rw [h3] at h2
  calc ‖pr X (Nm c s p q ω * Z * (Nm c s p q ω)ᵀ)‖
      ≤ Real.sqrt (fsq X) * Real.sqrt (fsq (Nm c s p q ω * Z * (Nm c s p q ω)ᵀ)) := h1
    _ ≤ Real.sqrt (fsq X) * (4 * (1 - c) * Real.sqrt (fsq Z)) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = 4 * (1 - c) * (Real.sqrt (fsq X) * Real.sqrt (fsq Z)) := by ring

theorem sum_w_quad_bound (c s : ℝ) (X Z : Square n) :
    ‖∑ w : Fin n × Fin n × Fin 4, (if w.1 = w.2.1 then (0:ℂ)
        else pr X (Nm c s w.1 w.2.1 (om w.2.2) * Z * (Nm c s w.1 w.2.1 (om w.2.2))ᵀ))‖
      ≤ (16 * (1 - c) ^ 2 * (n:ℝ) ^ 2 + 8 * s ^ 2)
          * (Real.sqrt (fsq X) * Real.sqrt (fsq Z)) := by
  set A := Real.sqrt (fsq X) * Real.sqrt (fsq Z) with hA
  have hA0 : 0 ≤ A := by positivity
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ p q : Fin n,
      ∑ m, (if p = q then (0:ℂ) else pr X (Nm c s p q (om m) * Z * (Nm c s p q (om m))ᵀ))
      = if p = q then 0 else
        (4 * (((c:ℂ) - 1) ^ 2 * (X p p * Z p p + X p q * Z p q + X q p * Z q p + X q q * Z q q))
        - 4 * ((s:ℂ) ^ 2 * (X p q * Z q p + X q p * Z p q))) := by
    intro p q
    split_ifs
    · simp
    · exact sum_m_pr_Nm_quad c s p q X Z
  simp only [h1]
  have hent : ∀ a b a' b' : Fin n, ‖X a b * Z a' b'‖ ≤ A := by
    intro a b a' b'
    rw [norm_mul]
    exact mul_le_mul (entry_le_sqrt X a b) (entry_le_sqrt Z a' b') (norm_nonneg _)
      (Real.sqrt_nonneg _)
  have hterm : ∀ p q : Fin n,
      ‖if p = q then (0:ℂ) else
        (4 * (((c:ℂ) - 1) ^ 2 * (X p p * Z p p + X p q * Z p q + X q p * Z q p + X q q * Z q q))
        - 4 * ((s:ℂ) ^ 2 * (X p q * Z q p + X q p * Z p q)))‖
      ≤ 16 * (1 - c) ^ 2 * A + 4 * s ^ 2 * (‖X p q‖ * ‖Z q p‖ + ‖X q p‖ * ‖Z p q‖) := by
    intro p q
    split_ifs
    · rw [norm_zero]; positivity
    · have e1 : ‖((c:ℂ) - 1) ^ 2‖ = (1 - c) ^ 2 := by rw [norm_pow, norm_c_sub_one, sq_abs]
      have e2 : ‖(s:ℂ) ^ 2‖ = s ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have e4 : ‖(4:ℂ)‖ = 4 := by simp
      have ha : ‖X p p * Z p p + X p q * Z p q + X q p * Z q p + X q q * Z q q‖ ≤ A + A + A + A :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (hent _ _ _ _) (hent _ _ _ _))) (hent _ _ _ _)))
          (hent _ _ _ _))
      have hb : ‖X p q * Z q p + X q p * Z p q‖ ≤ ‖X p q‖ * ‖Z q p‖ + ‖X q p‖ * ‖Z p q‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
      calc ‖4 * (((c:ℂ) - 1) ^ 2 * (X p p * Z p p + X p q * Z p q + X q p * Z q p + X q q * Z q q))
            - 4 * ((s:ℂ) ^ 2 * (X p q * Z q p + X q p * Z p q))‖
          ≤ ‖4 * (((c:ℂ) - 1) ^ 2
                * (X p p * Z p p + X p q * Z p q + X q p * Z q p + X q q * Z q q))‖
            + ‖4 * ((s:ℂ) ^ 2 * (X p q * Z q p + X q p * Z p q))‖ := norm_sub_le _ _
        _ ≤ 4 * ((1 - c) ^ 2 * (A + A + A + A))
            + 4 * (s ^ 2 * (‖X p q‖ * ‖Z q p‖ + ‖X q p‖ * ‖Z p q‖)) := by
            rw [norm_mul, norm_mul, norm_mul, norm_mul, e1, e2, e4]
            gcongr
        _ = 16 * (1 - c) ^ 2 * A + 4 * s ^ 2 * (‖X p q‖ * ‖Z q p‖ + ‖X q p‖ * ‖Z p q‖) := by ring
  have hcs1 : ∑ p : Fin n, ∑ q : Fin n, ‖X p q‖ * ‖Z q p‖ ≤ A := by
    have h := cs_abs X Zᵀ
    rw [fsq_transpose] at h
    exact h
  have hcs2 : ∑ p : Fin n, ∑ q : Fin n, ‖X q p‖ * ‖Z p q‖ ≤ A := by
    rw [Finset.sum_comm]; exact hcs1
  calc ‖∑ p : Fin n, ∑ q : Fin n, if p = q then (0:ℂ) else
        (4 * (((c:ℂ) - 1) ^ 2 * (X p p * Z p p + X p q * Z p q + X q p * Z q p + X q q * Z q q))
        - 4 * ((s:ℂ) ^ 2 * (X p q * Z q p + X q p * Z p q)))‖
      ≤ ∑ p : Fin n, ∑ q : Fin n, ‖if p = q then (0:ℂ) else
        (4 * (((c:ℂ) - 1) ^ 2 * (X p p * Z p p + X p q * Z p q + X q p * Z q p + X q q * Z q q))
        - 4 * ((s:ℂ) ^ 2 * (X p q * Z q p + X q p * Z p q)))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
    _ ≤ ∑ p : Fin n, ∑ q : Fin n,
          (16 * (1 - c) ^ 2 * A + 4 * s ^ 2 * (‖X p q‖ * ‖Z q p‖ + ‖X q p‖ * ‖Z p q‖)) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hterm p q
    _ = (n:ℝ) * ((n:ℝ) * (16 * (1 - c) ^ 2 * A))
          + 4 * s ^ 2 * (∑ p : Fin n, ∑ q : Fin n, ‖X p q‖ * ‖Z q p‖
            + ∑ p : Fin n, ∑ q : Fin n, ‖X q p‖ * ‖Z p q‖) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (n:ℝ) * ((n:ℝ) * (16 * (1 - c) ^ 2 * A)) + 4 * s ^ 2 * (A + A) := by gcongr
    _ = (16 * (1 - c) ^ 2 * (n:ℝ) ^ 2 + 8 * s ^ 2) * A := by ring

theorem pr_eq_trace (X Z : Square n) : pr X Z = ∑ a, (X * Zᵀ) a a := by
  simp only [pr, Matrix.mul_apply, Matrix.transpose_apply]

theorem pr_eq_trace' (X Z : Square n) : pr X Z = ∑ a, (Xᵀ * Z) a a := by
  simp only [pr, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem coef_bound (c s N : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hN : N ^ 2 * (1 - c) ≤ 1) :
    0 ≤ 1 - c ∧ (1 - c) ^ 2 * N ^ 2 + s ^ 2 ≤ 3 * (1 - c) := by
  have h0 : 0 ≤ 1 - c := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
  refine ⟨h0, ?_⟩
  have h1 : (1 - c) ^ 2 * N ^ 2 ≤ 1 - c := by
    have := mul_le_mul_of_nonneg_left hN h0
    nlinarith
  have h2 : s ^ 2 ≤ 2 * (1 - c) := by nlinarith
  linarith

/-- linear case: the difference `F x - F (T w x)` -/
theorem lin_diff (c s : ℝ) (w : Fin n × Fin n × Fin 4) (X Z : Square n) :
    pr X Z - pr X (Wm c s w * Z)
      = -(if w.1 = w.2.1 then (0:ℂ) else pr (Nm c s w.1 w.2.1 (om w.2.2)) (X * Zᵀ)) := by
  unfold Wm
  split_ifs with h
  · simp
  · rw [Matrix.add_mul, Matrix.one_mul, pr_add_right, pr_mul_left]; ring

theorem lin_h1 (c s : ℝ) (X Z : Square n) :
    ∑ w : Fin n × Fin n × Fin 4, (pr X Z - pr X (Wm c s w * Z))
      - ((8 * ((n:ℝ) - 1) * (1 - c) : ℝ) : ℂ) * pr X Z = 0 := by
  simp only [lin_diff, Finset.sum_neg_distrib, sum_w_pr_Nm, ← pr_eq_trace]
  push_cast; ring

theorem lin_h2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hn2 : (n:ℝ) ^ 2 * (1 - c) ≤ 1)
    (X Z : Square n) :
    ∑ w : Fin n × Fin n × Fin 4, ‖pr X Z - pr X (Wm c s w * Z)‖ ^ 2
      ≤ 96 * (1 - c) * (fsq X * fsq Z) := by
  simp only [lin_diff, norm_neg]
  refine (sum_w_norm_pr_Nm c s (X * Zᵀ)).trans ?_
  have h1 : fsq (X * Zᵀ) ≤ fsq X * fsq Z := by
    have := fsq_mul_le X Zᵀ; rwa [fsq_transpose] at this
  obtain ⟨h0, h2⟩ := coef_bound c s n hcs hn2
  have h3 : 0 ≤ fsq (X * Zᵀ) := fsq_nonneg _
  calc 32 * ((1 - c) ^ 2 * (n:ℝ) ^ 2 + s ^ 2) * fsq (X * Zᵀ)
      ≤ 32 * (3 * (1 - c)) * fsq (X * Zᵀ) := by gcongr
    _ ≤ 32 * (3 * (1 - c)) * (fsq X * fsq Z) := by gcongr
    _ = 96 * (1 - c) * (fsq X * fsq Z) := by ring

/-- quadratic case: the difference `F x - F (T w x)` -/
theorem quad_diff (c s : ℝ) (w : Fin n × Fin n × Fin 4) (X Z : Square n) :
    pr X Z - pr X (Wm c s w * Z * (Wm c s w)ᵀ)
      = -((if w.1 = w.2.1 then (0:ℂ) else pr (Nm c s w.1 w.2.1 (om w.2.2)) (X * Zᵀ))
        + (if w.1 = w.2.1 then (0:ℂ) else pr (Nm c s w.1 w.2.1 (om w.2.2)) (Xᵀ * Z))
        + (if w.1 = w.2.1 then (0:ℂ) else
            pr X (Nm c s w.1 w.2.1 (om w.2.2) * Z * (Nm c s w.1 w.2.1 (om w.2.2))ᵀ))) := by
  unfold Wm
  split_ifs with h
  · simp
  · have e : (1 + Nm c s w.1 w.2.1 (om w.2.2)) * Z * (1 + Nm c s w.1 w.2.1 (om w.2.2))ᵀ
        = Z + Nm c s w.1 w.2.1 (om w.2.2) * Z + Z * (Nm c s w.1 w.2.1 (om w.2.2))ᵀ
          + Nm c s w.1 w.2.1 (om w.2.2) * Z * (Nm c s w.1 w.2.1 (om w.2.2))ᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_one]
      noncomm_ring
    rw [e, pr_add_right, pr_add_right, pr_add_right,
      pr_mul_left X (Nm c s w.1 w.2.1 (om w.2.2)) Z, pr_mul_right X (Nm c s w.1 w.2.1 (om w.2.2)) Z]
    ring

theorem quad_h1 (c s : ℝ) (X Z : Square n) :
    ‖∑ w : Fin n × Fin n × Fin 4, (pr X Z - pr X (Wm c s w * Z * (Wm c s w)ᵀ))
      - ((16 * ((n:ℝ) - 1) * (1 - c) : ℝ) : ℂ) * pr X Z‖
      ≤ (16 * (1 - c) ^ 2 * (n:ℝ) ^ 2 + 8 * s ^ 2)
          * (Real.sqrt (fsq X) * Real.sqrt (fsq Z)) := by
  have e : ∑ w : Fin n × Fin n × Fin 4, (pr X Z - pr X (Wm c s w * Z * (Wm c s w)ᵀ))
      - ((16 * ((n:ℝ) - 1) * (1 - c) : ℝ) : ℂ) * pr X Z
      = -∑ w : Fin n × Fin n × Fin 4, (if w.1 = w.2.1 then (0:ℂ)
        else pr X (Nm c s w.1 w.2.1 (om w.2.2) * Z * (Nm c s w.1 w.2.1 (om w.2.2))ᵀ)) := by
    simp only [quad_diff, Finset.sum_neg_distrib, Finset.sum_add_distrib, sum_w_pr_Nm,
      ← pr_eq_trace, ← pr_eq_trace']
    push_cast; ring
  rw [e, norm_neg]
  exact sum_w_quad_bound c s X Z

theorem quad_h2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hn2 : (n:ℝ) ^ 2 * (1 - c) ≤ 1)
    (X Z : Square n) :
    ∑ w : Fin n × Fin n × Fin 4, ‖pr X Z - pr X (Wm c s w * Z * (Wm c s w)ᵀ)‖ ^ 2
      ≤ 768 * (1 - c) * (fsq X * fsq Z) := by
  simp only [quad_diff, norm_neg]
  obtain ⟨h0, hco⟩ := coef_bound c s n hcs hn2
  have hX := fsq_nonneg X
  have hZ := fsq_nonneg Z
  have hXZ : 0 ≤ fsq X * fsq Z := mul_nonneg hX hZ
  have hpt : ∀ a b d : ℂ, ‖a + b + d‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2) := fun a b d =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le) 2).trans (three_sq _ _ _)
  refine (Finset.sum_le_sum fun w _ => hpt _ _ _).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have ha := sum_w_norm_pr_Nm c s (X * Zᵀ)
  have hb := sum_w_norm_pr_Nm c s (Xᵀ * Z)
  have h1 : fsq (X * Zᵀ) ≤ fsq X * fsq Z := by
    have := fsq_mul_le X Zᵀ; rwa [fsq_transpose] at this
  have h1' : fsq (Xᵀ * Z) ≤ fsq X * fsq Z := by
    have := fsq_mul_le Xᵀ Z; rwa [fsq_transpose] at this
  have ha' : 32 * ((1 - c) ^ 2 * (n:ℝ) ^ 2 + s ^ 2) * fsq (X * Zᵀ)
      ≤ 96 * (1 - c) * (fsq X * fsq Z) := by
    calc 32 * ((1 - c) ^ 2 * (n:ℝ) ^ 2 + s ^ 2) * fsq (X * Zᵀ)
        ≤ 32 * (3 * (1 - c)) * fsq (X * Zᵀ) := by
          have := fsq_nonneg (X * Zᵀ); gcongr
      _ ≤ 32 * (3 * (1 - c)) * (fsq X * fsq Z) := by gcongr
      _ = 96 * (1 - c) * (fsq X * fsq Z) := by ring
  have hb' : 32 * ((1 - c) ^ 2 * (n:ℝ) ^ 2 + s ^ 2) * fsq (Xᵀ * Z)
      ≤ 96 * (1 - c) * (fsq X * fsq Z) := by
    calc 32 * ((1 - c) ^ 2 * (n:ℝ) ^ 2 + s ^ 2) * fsq (Xᵀ * Z)
        ≤ 32 * (3 * (1 - c)) * fsq (Xᵀ * Z) := by
          have := fsq_nonneg (Xᵀ * Z); gcongr
      _ ≤ 32 * (3 * (1 - c)) * (fsq X * fsq Z) := by gcongr
      _ = 96 * (1 - c) * (fsq X * fsq Z) := by ring
  have hc : ∑ w : Fin n × Fin n × Fin 4, ‖if w.1 = w.2.1 then (0:ℂ) else
        pr X (Nm c s w.1 w.2.1 (om w.2.2) * Z * (Nm c s w.1 w.2.1 (om w.2.2))ᵀ)‖ ^ 2
      ≤ 64 * (1 - c) * (fsq X * fsq Z) := by
    have hw : ∀ w : Fin n × Fin n × Fin 4, ‖if w.1 = w.2.1 then (0:ℂ) else
        pr X (Nm c s w.1 w.2.1 (om w.2.2) * Z * (Nm c s w.1 w.2.1 (om w.2.2))ᵀ)‖ ^ 2
        ≤ 16 * (1 - c) ^ 2 * (fsq X * fsq Z) := by
      intro w
      split_ifs with h
      · rw [norm_zero]
        have h7 : 0 ≤ 16 * (1 - c) ^ 2 * (fsq X * fsq Z) := mul_nonneg (by positivity) hXZ
        simpa using h7
      · have h5 := norm_pr_quad_le c s hcs _ _ h _ (om_unit w.2.2) X Z
        refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans (le_of_eq ?_)
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hX, Real.sq_sqrt hZ]; ring
    refine (Finset.sum_le_sum fun w _ => hw w).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h6 : (n:ℝ) ^ 2 * (1 - c) * ((1 - c) * (fsq X * fsq Z)) ≤ 1 * ((1 - c) * (fsq X * fsq Z)) :=
      mul_le_mul_of_nonneg_right hn2 (mul_nonneg h0 hXZ)
    nlinarith
  linarith

end quad

/-! ## Measure-theoretic assembly -/

section final
variable {n : ℕ}

noncomputable instance instMS (n : ℕ) : MeasurableSpace (Square n) := matrixMeasurable n

theorem meas_entry (i j : Fin n) : Measurable (fun U : Square n => U i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

theorem meas_mul_left (W : Square n) : Measurable (fun U : Square n => W * U) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (meas_entry k j).const_mul _

theorem meas_bilinear (X Y : Square n) :
    Measurable (fun x : Square n × Square n => bilinear X Y x.1 x.2) := by
  unfold bilinear
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ => ?_
  exact ((((meas_entry i j).comp measurable_fst).mul
    ((meas_entry k l).comp measurable_snd)).mul_const _).mul_const _

theorem isUnitary_mul (W U : Square n) (hW : IsUnitary W) (hU : IsUnitary U) :
    IsUnitary (W * U) := by
  have hW' : Wᴴ * W = 1 := hW
  have hU' : Uᴴ * U = 1 := hU
  change (W * U)ᴴ * (W * U) = 1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW', Matrix.one_mul, hU']

theorem isUnitary_smul_one (z : ℂ) (hz : starRingEnd ℂ z * z = 1) :
    IsUnitary (z • (1 : Square n)) := by
  change (z • (1 : Square n))ᴴ * (z • (1 : Square n)) = 1
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, Complex.star_def, hz, one_smul]

theorem bilinear_smul_left (z : ℂ) (X Y U V : Square n) :
    bilinear X Y (z • U) V = z * bilinear X Y U V := by
  simp only [bilinear, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem bilinear_smul_both (z : ℂ) (X Y U V : Square n) :
    bilinear X Y (z • U) (z • V) = z ^ 2 * bilinear X Y U V := by
  simp only [bilinear, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem bilinear_mul_left (X Y W U V : Square n) :
    bilinear X Y (W * U) V = pr X (W * (U * Y * Vᵀ)) := by
  simp only [bilinear_eq, Matrix.mul_assoc]

theorem bilinear_mul_both (X Y W U : Square n) :
    bilinear X Y (W * U) (W * U) = pr X (W * (U * Y * Uᵀ) * Wᵀ) := by
  simp only [bilinear_eq, Matrix.transpose_mul, Matrix.mul_assoc]

theorem fsq_Z (Y U V : Square n) (hU : IsUnitary U) (hV : IsUnitary V) :
    fsq (U * Y * Vᵀ) = fsq Y := by
  rw [fsq_mul_unitary_transpose V _ hV, fsq_unitary_mul U Y hU]

theorem frob_mul_sq (X Y : Square n) : (frobenius X * frobenius Y) ^ 2 = fsq X * fsq Y := by
  rw [mul_pow, frobenius_eq, frobenius_eq, Real.sq_sqrt (fsq_nonneg _), Real.sq_sqrt (fsq_nonneg _)]

theorem part1 (X Y U V : Square n) (hU : IsUnitary U) (hV : IsUnitary V) :
    ‖bilinear X Y U V‖ ≤ frobenius X * frobenius Y := by
  rw [bilinear_eq]
  have h := cs_pr X (U * Y * Vᵀ)
  rw [fsq_Z Y U V hU hV] at h
  exact h

theorem exists_cs (n : ℕ) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ 0 < 1 - c ∧ (n:ℝ) ^ 2 * (1 - c) ≤ 1 := by
  have h : (0:ℝ) < 4 * (n:ℝ) ^ 2 + 1 := by positivity
  have e : 1 - (4 * (n:ℝ) ^ 2 - 1) / (4 * (n:ℝ) ^ 2 + 1) = 2 / (4 * (n:ℝ) ^ 2 + 1) := by
    field_simp; ring
  refine ⟨(4 * (n:ℝ) ^ 2 - 1) / (4 * (n:ℝ) ^ 2 + 1), 4 * (n:ℝ) / (4 * (n:ℝ) ^ 2 + 1), ?_, ?_, ?_⟩
  · field_simp; ring
  · rw [e]; positivity
  · rw [e, ← mul_div_assoc, div_le_one h]
    nlinarith [sq_nonneg (n:ℝ)]

theorem gamma_ineq (A δ N k K : ℝ) (hN : 2 ≤ N) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hk : k ≤ 48 * K) :
    k * δ * A ^ 2 ≤ (96 * A ^ 2 / N) * (K * (N - 1) * δ) := by
  have hN0 : 0 < N := by linarith
  have e : (96 * A ^ 2 / N) * (K * (N - 1) * δ) = (δ * A ^ 2) * (96 * K * ((N - 1) / N)) := by
    field_simp
  have h1 : 1 / 2 ≤ (N - 1) / N := by
    rw [div_le_div_iff₀ (by norm_num) hN0]; linarith
  have h2 : 0 ≤ δ * A ^ 2 := mul_nonneg hδ (sq_nonneg A)
  have h3 : 48 * K ≤ 96 * K * ((N - 1) / N) := by nlinarith
  rw [e]
  nlinarith

theorem prod_map_left (μ ν : Measure (Square n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsHaar μ) (W : Square n) (hW : IsUnitary W) :
    (μ.prod ν).map (fun x : Square n × Square n => (W * x.1, x.2)) = μ.prod ν := by
  have h := Measure.map_prod_map μ ν (meas_mul_left W) measurable_id
  rw [hμ.2 W hW, Measure.map_id] at h
  exact h.symm

theorem indep_final (hn : 0 < n) (μ ν : Measure (Square n)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : IsHaar μ) (hν : IsHaar ν) (X Y : Square n)
    (hA : 0 < frobenius X * frobenius Y) (t : ℝ) (ht : 0 < t) :
    ((μ.prod ν) {U : Square n × Square n |
        t < ‖bilinear X Y U.1 U.2 - ∫ W, bilinear X Y W.1 W.2 ∂(μ.prod ν)‖}).toReal
      ≤ 4 * Real.exp (-(1 / (2 * 768 ^ 2)) * (n : ℝ) * t ^ 2 / (frobenius X * frobenius Y) ^ 2) ∧
    ((μ.prod ν) {U : Square n × Square n |
        t < |‖bilinear X Y U.1 U.2‖ ^ 2 - ∫ W, ‖bilinear X Y W.1 W.2‖ ^ 2 ∂(μ.prod ν)|}).toReal
      ≤ 2 * Real.exp (-(1 / (2 * 768 ^ 2)) * (n : ℝ) * t ^ 2 / (frobenius X * frobenius Y) ^ 4) := by
  obtain ⟨c, s, hcs, hc0, hcn⟩ := exists_cs n
  have hA2 : (frobenius X * frobenius Y) ^ 2 = fsq X * fsq Y := frob_mul_sq X Y
  refine abstract_main (μ.prod ν)
    (fun (w : Fin n × Fin n × Fin 4) (x : Square n × Square n) => (Wm c s w * x.1, x.2)) invw
    (fun x => bilinear X Y x.1 x.2) {x | IsUnitary x.1 ∧ IsUnitary x.2}
    (meas_bilinear X Y) ?_ ?_ ?_ ?_ invw_invol ?_ (frobenius X * frobenius Y) hA n hn ?_ ?_ ?_ t ht
  · intro w
    exact ((meas_mul_left _).comp measurable_fst).prodMk measurable_snd
  · intro w
    exact prod_map_left μ ν hμ _ (Wm_unitary c s hcs w)
  · have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hμ.1
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae hν.1
    filter_upwards [h1, h2] with x hx1 hx2 using ⟨hx1, hx2⟩
  · intro w x hx
    exact ⟨isUnitary_mul _ _ (Wm_unitary c s hcs w) hx.1, hx.2⟩
  · intro w x
    change (Wm c s w * (Wm c s (invw w) * x.1), x.2) = x
    rw [← Matrix.mul_assoc, Wm_mul_inv c s hcs, Matrix.one_mul]
  · intro x hx
    exact part1 X Y x.1 x.2 hx.1 hx.2
  · refine integral_eq_zero_of_neg (μ.prod ν) (fun x => bilinear X Y x.1 x.2)
      (fun x => (((-1:ℂ) • (1 : Square n)) * x.1, x.2)) (meas_bilinear X Y)
      (((meas_mul_left _).comp measurable_fst).prodMk measurable_snd)
      (prod_map_left μ ν hμ _ (isUnitary_smul_one (-1) (by simp))) ?_
    intro x
    change bilinear X Y (((-1:ℂ) • (1 : Square n)) * x.1) x.2 = - bilinear X Y x.1 x.2
    rw [Matrix.smul_mul, Matrix.one_mul, bilinear_smul_left]
    ring
  · intro hn2
    have hn2r : (2:ℝ) ≤ n := by exact_mod_cast hn2
    refine ⟨8 * ((n:ℝ) - 1) * (1 - c), 96 * (1 - c) * (fsq X * fsq Y), 0, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · have : (0:ℝ) < (n:ℝ) - 1 := by linarith
      positivity
    · have h := gamma_ineq (frobenius X * frobenius Y) (1 - c) n 96 8 hn2r hc0.le (by norm_num)
        (by norm_num)
      rw [hA2] at h ⊢
      linarith
    · have h := gamma_ineq (frobenius X * frobenius Y) (1 - c) n 0 8 hn2r hc0.le (by norm_num)
        (by norm_num)
      linarith
    · intro x hx
      change ‖∑ w : Fin n × Fin n × Fin 4, (bilinear X Y x.1 x.2 - bilinear X Y (Wm c s w * x.1) x.2)
        - ((8 * ((n:ℝ) - 1) * (1 - c) : ℝ) : ℂ) * bilinear X Y x.1 x.2‖ ≤ 0
      simp only [bilinear_mul_left, bilinear_eq X Y x.1 x.2]
      rw [lin_h1, norm_zero]
    · intro x hx
      change ∑ w : Fin n × Fin n × Fin 4,
        ‖bilinear X Y x.1 x.2 - bilinear X Y (Wm c s w * x.1) x.2‖ ^ 2
          ≤ 96 * (1 - c) * (fsq X * fsq Y)
      simp only [bilinear_mul_left, bilinear_eq X Y x.1 x.2]
      have h := lin_h2 c s hcs hcn X (x.1 * Y * x.2ᵀ)
      rw [fsq_Z Y x.1 x.2 hx.1 hx.2] at h
      exact h

theorem same_hyp1 (c s : ℝ) (X Y U : Square n) (hU : IsUnitary U) :
    ‖∑ w : Fin n × Fin n × Fin 4,
          (bilinear X Y U U - bilinear X Y (Wm c s w * U) (Wm c s w * U))
        - ((16 * ((n:ℝ) - 1) * (1 - c) : ℝ) : ℂ) * bilinear X Y U U‖
      ≤ (16 * (1 - c) ^ 2 * (n:ℝ) ^ 2 + 8 * s ^ 2) * (frobenius X * frobenius Y) := by
  simp only [bilinear_mul_both, bilinear_eq X Y U U]
  have h := quad_h1 c s X (U * Y * Uᵀ)
  rw [fsq_Z Y U U hU hU] at h
  exact h

theorem same_hyp2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hcn : (n:ℝ) ^ 2 * (1 - c) ≤ 1)
    (X Y U : Square n) (hU : IsUnitary U) :
    ∑ w : Fin n × Fin n × Fin 4,
        ‖bilinear X Y U U - bilinear X Y (Wm c s w * U) (Wm c s w * U)‖ ^ 2
      ≤ 768 * (1 - c) * (fsq X * fsq Y) := by
  simp only [bilinear_mul_both, bilinear_eq X Y U U]
  have h := quad_h2 c s hcs hcn X (U * Y * Uᵀ)
  rw [fsq_Z Y U U hU hU] at h
  exact h

theorem meas_bilinear_diag (X Y : Square n) :
    Measurable (fun U : Square n => bilinear X Y U U) := by
  unfold bilinear
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ => ?_
  exact (((meas_entry i j).mul (meas_entry k l)).mul_const _).mul_const _

theorem same_zero_mean (μ : Measure (Square n)) [IsProbabilityMeasure μ]
    (hμ : IsHaar μ) (X Y : Square n) : ∫ U, bilinear X Y U U ∂μ = 0 := by
  have hFm : Measurable (fun U : Square n => bilinear X Y U U) := meas_bilinear_diag X Y
  refine integral_eq_zero_of_neg μ (fun U => bilinear X Y U U)
    (fun U => ((Complex.I) • (1 : Square n)) * U) hFm (meas_mul_left _)
    (hμ.2 _ (isUnitary_smul_one Complex.I (by simp))) ?_
  intro U
  rw [Matrix.smul_mul, Matrix.one_mul, bilinear_smul_both, Complex.I_sq]
  ring

theorem same_fam (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hc0 : 0 < 1 - c)
    (hcn : (n:ℝ) ^ 2 * (1 - c) ≤ 1) (X Y : Square n) (hA : 0 < frobenius X * frobenius Y)
    (hn2 : 2 ≤ n) :
    ∃ α β ε : ℝ, 0 ≤ ε ∧ 0 < α ∧ β ≤ (96 * (frobenius X * frobenius Y) ^ 2 / n) * α
      ∧ ε * (frobenius X * frobenius Y) ≤ (96 * (frobenius X * frobenius Y) ^ 2 / n) * α
      ∧ (∀ U ∈ {U : Square n | IsUnitary U},
          ‖(∑ w : Fin n × Fin n × Fin 4,
              (bilinear X Y U U - bilinear X Y (Wm c s w * U) (Wm c s w * U)))
            - (α : ℂ) * bilinear X Y U U‖ ≤ ε)
      ∧ (∀ U ∈ {U : Square n | IsUnitary U},
          ∑ w : Fin n × Fin n × Fin 4,
            ‖bilinear X Y U U - bilinear X Y (Wm c s w * U) (Wm c s w * U)‖ ^ 2 ≤ β) := by
  have hA2 : (frobenius X * frobenius Y) ^ 2 = fsq X * fsq Y := frob_mul_sq X Y
  have hn2r : (2:ℝ) ≤ n := by exact_mod_cast hn2
  obtain ⟨h0, hco⟩ := coef_bound c s n hcs hcn
  have hAA : 0 ≤ frobenius X * frobenius Y := hA.le
  refine ⟨16 * ((n:ℝ) - 1) * (1 - c), 768 * (1 - c) * (fsq X * fsq Y),
    (16 * (1 - c) ^ 2 * (n:ℝ) ^ 2 + 8 * s ^ 2) * (frobenius X * frobenius Y),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 0 ≤ 16 * (1 - c) ^ 2 * (n:ℝ) ^ 2 + 8 * s ^ 2 := by positivity
    exact mul_nonneg h1 hAA
  · have h1 : (0:ℝ) < (n:ℝ) - 1 := by linarith
    positivity
  · have h := gamma_ineq (frobenius X * frobenius Y) (1 - c) n 768 16 hn2r hc0.le (by norm_num)
      (by norm_num)
    rw [hA2] at h ⊢
    linarith
  · have h := gamma_ineq (frobenius X * frobenius Y) (1 - c) n 48 16 hn2r hc0.le (by norm_num)
      (by norm_num)
    have h5 : 16 * (1 - c) ^ 2 * (n:ℝ) ^ 2 + 8 * s ^ 2 ≤ 48 * (1 - c) := by
      have h7 : 0 ≤ s ^ 2 := sq_nonneg s
      have h8 : 0 ≤ (1 - c) ^ 2 * (n:ℝ) ^ 2 := by positivity
      linarith
    have h6 : (16 * (1 - c) ^ 2 * (n:ℝ) ^ 2 + 8 * s ^ 2) * (frobenius X * frobenius Y) ^ 2
        ≤ 48 * (1 - c) * (frobenius X * frobenius Y) ^ 2 :=
      mul_le_mul_of_nonneg_right h5 (sq_nonneg (frobenius X * frobenius Y))
    calc (16 * (1 - c) ^ 2 * (n:ℝ) ^ 2 + 8 * s ^ 2) * (frobenius X * frobenius Y)
          * (frobenius X * frobenius Y)
        = (16 * (1 - c) ^ 2 * (n:ℝ) ^ 2 + 8 * s ^ 2) * (frobenius X * frobenius Y) ^ 2 := by ring
      _ ≤ 48 * (1 - c) * (frobenius X * frobenius Y) ^ 2 := h6
      _ ≤ 96 * (frobenius X * frobenius Y) ^ 2 / n * (16 * ((n:ℝ) - 1) * (1 - c)) := h
  · intro U hU
    exact same_hyp1 c s X Y U hU
  · intro U hU
    exact same_hyp2 c s hcs hcn X Y U hU

theorem same_core (hn : 0 < n) (μ : Measure (Square n)) [IsProbabilityMeasure μ]
    (hμ : IsHaar μ) (X Y : Square n)
    (hA : 0 < frobenius X * frobenius Y) (t : ℝ) (ht : 0 < t) :
    (μ {U : Square n | t < ‖bilinear X Y U U - ∫ W, bilinear X Y W W ∂μ‖}).toReal
      ≤ 4 * Real.exp (-(1 / (2 * 768 ^ 2)) * (n : ℝ) * t ^ 2 / (frobenius X * frobenius Y) ^ 2) ∧
    (μ {U : Square n | t < |‖bilinear X Y U U‖ ^ 2 - ∫ W, ‖bilinear X Y W W‖ ^ 2 ∂μ|}).toReal
      ≤ 2 * Real.exp (-(1 / (2 * 768 ^ 2)) * (n : ℝ) * t ^ 2 / (frobenius X * frobenius Y) ^ 4) := by
  obtain ⟨c, s, hcs, hc0, hcn⟩ := exists_cs n
  have hFm : Measurable (fun U : Square n => bilinear X Y U U) := meas_bilinear_diag X Y
  have hT : ∀ w : Fin n × Fin n × Fin 4, Measurable (fun U : Square n => Wm c s w * U) :=
    fun w => meas_mul_left _
  have hTP : ∀ w : Fin n × Fin n × Fin 4, μ.map (fun U : Square n => Wm c s w * U) = μ :=
    fun w => hμ.2 _ (Wm_unitary c s hcs w)
  have hS : ∀ᵐ U ∂μ, U ∈ {U : Square n | IsUnitary U} := hμ.1
  have hTS : ∀ w : Fin n × Fin n × Fin 4, ∀ U ∈ {U : Square n | IsUnitary U},
      Wm c s w * U ∈ {U : Square n | IsUnitary U} :=
    fun w U hU => isUnitary_mul _ _ (Wm_unitary c s hcs w) hU
  have hTinv : ∀ (w : Fin n × Fin n × Fin 4) (U : Square n),
      Wm c s w * (Wm c s (invw w) * U) = U := by
    intro w U
    rw [← Matrix.mul_assoc, Wm_mul_inv c s hcs, Matrix.one_mul]
  have hAb : ∀ U ∈ {U : Square n | IsUnitary U}, ‖bilinear X Y U U‖ ≤ frobenius X * frobenius Y :=
    fun U hU => part1 X Y U U hU hU
  exact abstract_main μ
    (fun (w : Fin n × Fin n × Fin 4) (U : Square n) => Wm c s w * U) invw
    (fun U => bilinear X Y U U) {U | IsUnitary U}
    hFm hT hTP hS hTS invw_invol hTinv (frobenius X * frobenius Y) hA n hn hAb
    (same_zero_mean μ hμ X Y) (same_fam c s hcs hc0 hcn X Y hA) t ht

theorem same_final (hn : 0 < n) (μ ν : Measure (Square n)) [IsProbabilityMeasure μ]
    (hμ : IsHaar μ) (X Y : Square n)
    (hA : 0 < frobenius X * frobenius Y) (t : ℝ) (ht : 0 < t) :
    ((couple μ ν true) {U : Square n × Square n |
        t < ‖bilinear X Y U.1 U.2 - ∫ W, bilinear X Y W.1 W.2 ∂(couple μ ν true)‖}).toReal
      ≤ 4 * Real.exp (-(1 / (2 * 768 ^ 2)) * (n : ℝ) * t ^ 2 / (frobenius X * frobenius Y) ^ 2) ∧
    ((couple μ ν true) {U : Square n × Square n |
        t < |‖bilinear X Y U.1 U.2‖ ^ 2 - ∫ W, ‖bilinear X Y W.1 W.2‖ ^ 2 ∂(couple μ ν true)|}).toReal
      ≤ 2 * Real.exp (-(1 / (2 * 768 ^ 2)) * (n : ℝ) * t ^ 2 / (frobenius X * frobenius Y) ^ 4) := by
  have hd : Measurable (fun U : Square n => (U, U)) := measurable_id.prodMk measurable_id
  have hlaw : couple μ ν true = μ.map (fun U => (U, U)) := by simp [couple]
  rw [hlaw]
  have hF := meas_bilinear X Y
  have e1 : ∫ W, bilinear X Y W.1 W.2 ∂(μ.map (fun U => (U, U))) = ∫ U, bilinear X Y U U ∂μ :=
    integral_map hd.aemeasurable hF.aestronglyMeasurable
  have e2 : ∫ W, ‖bilinear X Y W.1 W.2‖ ^ 2 ∂(μ.map (fun U => (U, U)))
      = ∫ U, ‖bilinear X Y U U‖ ^ 2 ∂μ :=
    integral_map hd.aemeasurable (hF.norm.pow_const 2).aestronglyMeasurable
  have m1 : MeasurableSet {U : Square n × Square n |
      t < ‖bilinear X Y U.1 U.2 - ∫ W, bilinear X Y W W ∂μ‖} :=
    measurableSet_lt measurable_const (hF.sub measurable_const).norm
  have m2 : MeasurableSet {U : Square n × Square n |
      t < |‖bilinear X Y U.1 U.2‖ ^ 2 - ∫ W, ‖bilinear X Y W W‖ ^ 2 ∂μ|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hF.norm.pow_const 2).sub measurable_const))
  rw [e1, e2, Measure.map_apply hd m1, Measure.map_apply hd m2]
  exact same_core hn μ hμ X Y hA t ht

end final

end MO97444

theorem OMA.solution : type_of% @OMA.S_mo_97444.main := by
  refine ⟨1 / (2 * 768 ^ 2), by norm_num, ?_⟩
  intro n μ ν _ _ hn hμ hν X Y same A law F
  refine ⟨fun U V hU hV => MO97444.part1 X Y U V hU hV, ?_⟩
  intro hA t ht
  cases same with
  | false =>
    have hlaw : law = μ.prod ν := by simp [law, OMA.S_mo_97444.couple]
    rw [hlaw]
    exact MO97444.indep_final hn μ ν hμ hν X Y hA t ht
  | true => exact MO97444.same_final hn μ ν hμ X Y hA t ht
