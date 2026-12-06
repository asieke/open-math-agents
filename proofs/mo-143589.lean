import OMAStatements.S_mo_143589

namespace MO143589

section
open OMA.S_mo_143589 ProbabilityTheory


lemma gamma_cdf_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => 1 - Real.exp (-x) * ∑ j ∈ Finset.range (k+1), x ^ j / (j.factorial : ℝ))
      (Real.exp (-x) * (x ^ k / (k.factorial : ℝ))) x := by
  induction k with
  | zero =>
    simp
    have := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    simpa using (this.const_sub 1).neg.neg
  | succ k ih =>
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x) * (x ^ (k+1) / ((k+1).factorial : ℝ)))
        (-Real.exp (-x) * (x ^ (k+1) / ((k+1).factorial : ℝ)) +
          Real.exp (-x) * (((k+1 : ℕ) : ℝ) * x ^ k / ((k+1).factorial : ℝ))) x := by
      have e := (hasDerivAt_neg x).exp
      have p := ((hasDerivAt_pow (k+1) x).div_const ((k+1).factorial : ℝ))
      refine (e.mul p).congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun x : ℝ => (1 - Real.exp (-x) * ∑ j ∈ Finset.range (k+1), x ^ j / (j.factorial : ℝ)) -
        Real.exp (-x) * (x ^ (k+1) / ((k+1).factorial : ℝ))) _ x := ih.sub h1
    have : ∀ y : ℝ, (1 - Real.exp (-y) * ∑ j ∈ Finset.range (k+1), y ^ j / (j.factorial : ℝ)) -
        Real.exp (-y) * (y ^ (k+1) / ((k+1).factorial : ℝ)) =
        1 - Real.exp (-y) * ∑ j ∈ Finset.range (k+1+1), y ^ j / (j.factorial : ℝ) := by
      intro y
      rw [Finset.sum_range_succ _ (k+1)]; ring
    have h3 : (fun x : ℝ => 1 - Real.exp (-x) * ∑ j ∈ Finset.range (k+1+1), x ^ j / (j.factorial : ℝ)) = 
      (fun x : ℝ => (1 - Real.exp (-x) * ∑ j ∈ Finset.range (k+1), x ^ j / (j.factorial : ℝ)) -
        Real.exp (-x) * (x ^ (k+1) / ((k+1).factorial : ℝ))) := by
      funext y; exact (this y).symm
    rw [h3]
    refine h2.congr_deriv ?_
    rw [Nat.factorial_succ]
    push_cast
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : ((k:ℝ)+1) ≠ 0 := by positivity
    field_simp
    ring

lemma gamma_cdf (k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∫ x in (0:ℝ)..a, gammaPDFReal ((k+1 : ℕ) : ℝ) 1 x =
      1 - Real.exp (-a) * ∑ j ∈ Finset.range (k+1), a ^ j / (j.factorial : ℝ) := by
  have hc : Continuous fun x : ℝ => Real.exp (-x) * (x ^ k / (k.factorial : ℝ)) := by fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a)
    (fun x _ => gamma_cdf_deriv k x) (hc.intervalIntegrable _ _)
  have h2 : ∫ x in (0:ℝ)..a, gammaPDFReal ((k+1 : ℕ) : ℝ) 1 x =
      ∫ x in (0:ℝ)..a, Real.exp (-x) * (x ^ k / (k.factorial : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le ha] at hx
    simp only [gammaPDFReal, if_pos hx.1]
    have : ((k+1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast, one_pow, one_mul]
    rw [show ((k+1:ℕ):ℝ) = (k:ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
    simp
    ring
  rw [h2, this]
  simp [Finset.sum_range_succ']

lemma gamma_add_nat (s : ℝ) (hs : 0 < s) (n : ℕ) :
    Real.Gamma (s + n) = (∏ i ∈ Finset.range n, (s + (i : ℝ))) * Real.Gamma s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_assoc, mul_comm _ (Real.Gamma s), ← mul_assoc, ← ih]
    have : s + ((n+1 : ℕ) : ℝ) = (s + n) + 1 := by push_cast; ring
    rw [this, Real.Gamma_add_one (by positivity)]
    ring

lemma beta_cdf_deriv (s : ℝ) (k : ℕ) (x : ℝ) (hx : x < 1) :
    HasDerivAt (fun x : ℝ => 1 - (1 - x) ^ s *
        ∑ j ∈ Finset.range (k+1), (∏ i ∈ Finset.range j, (s + (i : ℝ))) * x ^ j / (j.factorial : ℝ))
      ((∏ i ∈ Finset.range (k+1), (s + (i : ℝ))) / (k.factorial : ℝ) * x ^ k * (1 - x) ^ (s - 1)) x := by
  have h1x : (1 - x) ≠ 0 := by linarith
  have hd : HasDerivAt (fun x : ℝ => (1 - x) ^ s) (-1 * s * (1 - x) ^ (s - 1)) x := by
    have := ((hasDerivAt_id x).const_sub 1).rpow_const (p := s) (Or.inl (by simpa using h1x))
    simpa using this
  induction k with
  | zero =>
    simp
    have := hd.const_sub 1
    exact this.congr_deriv (by ring)
  | succ k ih =>
    have hT : HasDerivAt (fun x : ℝ => (1 - x) ^ s * (x ^ (k+1))) 
        ((-1 * s * (1 - x) ^ (s - 1)) * x ^ (k+1) + (1 - x) ^ s * (((k+1 : ℕ) : ℝ) * x ^ k)) x := by
      have := hd.mul (hasDerivAt_pow (k+1) x)
      exact this.congr_deriv (by simp)
    have hT2 := hT.const_mul ((∏ i ∈ Finset.range (k+1), (s + (i : ℝ))) / ((k+1).factorial : ℝ))
    have h2 : HasDerivAt (fun x : ℝ => (1 - (1 - x) ^ s *
        ∑ j ∈ Finset.range (k+1), (∏ i ∈ Finset.range j, (s + (i : ℝ))) * x ^ j / (j.factorial : ℝ)) -
        (∏ i ∈ Finset.range (k+1), (s + (i : ℝ))) / ((k+1).factorial : ℝ) * ((1 - x) ^ s * (x ^ (k+1)))) _ x := 
      ih.sub hT2
    have h3 : (fun x : ℝ => 1 - (1 - x) ^ s *
        ∑ j ∈ Finset.range (k+1+1), (∏ i ∈ Finset.range j, (s + (i : ℝ))) * x ^ j / (j.factorial : ℝ)) = 
        (fun x : ℝ => (1 - (1 - x) ^ s *
        ∑ j ∈ Finset.range (k+1), (∏ i ∈ Finset.range j, (s + (i : ℝ))) * x ^ j / (j.factorial : ℝ)) -
        (∏ i ∈ Finset.range (k+1), (s + (i : ℝ))) / ((k+1).factorial : ℝ) * ((1 - x) ^ s * (x ^ (k+1)))) := by
      funext y
      rw [Finset.sum_range_succ _ (k+1)]; ring
    rw [h3]
    refine h2.congr_deriv ?_
    rw [Finset.prod_range_succ _ (k+1), Real.rpow_sub_one h1x, Nat.factorial_succ]
    push_cast
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : ((k:ℝ)+1) ≠ 0 := by positivity
    field_simp
    ring


lemma beta_cdf (k : ℕ) (s p : ℝ) (hs : 0 < s) (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ x in (0:ℝ)..p, betaPDFReal ((k+1 : ℕ) : ℝ) s x =
      1 - (1 - p) ^ s *
        ∑ j ∈ Finset.range (k+1), (∏ i ∈ Finset.range j, (s + (i : ℝ))) * p ^ j / (j.factorial : ℝ) := by
  have hcont : ContinuousOn (fun x : ℝ => (∏ i ∈ Finset.range (k+1), (s + (i : ℝ))) / (k.factorial : ℝ) *
      x ^ k * (1 - x) ^ (s - 1)) (Set.uIcc 0 p) := by
    apply ContinuousOn.mul
    · fun_prop
    · apply ContinuousOn.rpow_const (by fun_prop)
      intro x hx
      rw [Set.uIcc_of_le hp0.le] at hx
      left; linarith [hx.2]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := p)
    (fun x hx => beta_cdf_deriv s k x (by rw [Set.uIcc_of_le hp0.le] at hx; linarith [hx.2]))
    (hcont.intervalIntegrable)
  have h2 : ∫ x in (0:ℝ)..p, betaPDFReal ((k+1 : ℕ) : ℝ) s x =
      ∫ x in (0:ℝ)..p, (∏ i ∈ Finset.range (k+1), (s + (i : ℝ))) / (k.factorial : ℝ) *
      x ^ k * (1 - x) ^ (s - 1) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [Set.uIoc_of_le hp0.le] at hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hp1
    simp only [betaPDFReal, if_pos (And.intro hx.1 hx1), beta]
    have e1 : ((k+1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    have e2 : ((k+1 : ℕ) : ℝ) + s = s + ((k+1 : ℕ) : ℝ) := by ring
    have hg : Real.Gamma ((k+1:ℕ):ℝ) = k.factorial := by
      rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
    rw [e1, Real.rpow_natCast, e2, gamma_add_nat s hs, hg]
    have hP : (∏ i ∈ Finset.range (k+1), (s + (i : ℝ))) ≠ 0 :=
      (Finset.prod_pos (fun i _ => by positivity)).ne'
    have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [h2, this]
  simp [Finset.sum_range_succ']


end

section
open OMA.S_mo_143589 ProbabilityTheory


lemma binom_deriv (r : ℕ) : ∀ (u : ℕ) (p : ℝ),
    HasDerivAt (fun p : ℝ => ∑ i ∈ Finset.range (r+1),
        ((r+u+1).choose i : ℝ) * p ^ i * (1 - p) ^ (r+u+1-i))
      (-(((r+u+1 : ℕ) : ℝ) * ((r+u).choose r : ℝ) * p ^ r * (1 - p) ^ u)) p := by
  induction r with
  | zero =>
    intro u p
    simp only [zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      mul_one, one_mul, Nat.sub_zero]
    have := (((hasDerivAt_id p).const_sub 1).pow (u+1))
    refine this.congr_deriv ?_
    simp
  | succ r ih =>
    intro u p
    have h0 := ih (u+1) p
    have e : r + 1 + u + 1 = r + (u+1) + 1 := by omega
    have hT : HasDerivAt (fun p : ℝ => ((r+(u+1)+1).choose (r+1) : ℝ) * p ^ (r+1) * (1 - p) ^ (u+1))
        (((r+(u+1)+1).choose (r+1) : ℝ) * (((r+1 : ℕ) : ℝ) * p ^ r * (1 - p) ^ (u+1) +
          p ^ (r+1) * (((u+1 : ℕ) : ℝ) * (1 - p) ^ u * (-1)))) p := by
      have h1 := (hasDerivAt_pow (r+1) p)
      have h2 := (((hasDerivAt_id p).const_sub 1).pow (u+1))
      have := (h1.mul h2).const_mul ((((r+(u+1)+1).choose (r+1) : ℕ) : ℝ))
      refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp
      · filter_upwards with q
        simp [mul_assoc]
    have h3 := h0.add hT
    have e2 : r + (u+1) + 1 - (r+1) = u + 1 := by omega
    simp only [e, Finset.sum_range_succ _ (r+1), e2]
    refine h3.congr_deriv ?_
    have n1 := Nat.add_one_mul_choose_eq (r+(u+1)) r
    have n2 := Nat.choose_mul_succ_eq (r+(u+1)) (r+1)
    have e3 : r + (u+1) + 1 - (r+1) = u + 1 := by omega
    rw [e3] at n2
    have n1' : (((r+(u+1)+1 : ℕ) : ℝ)) * ((r+(u+1)).choose r : ℝ) =
        ((r+(u+1)+1).choose (r+1) : ℝ) * ((r+1 : ℕ) : ℝ) := by exact_mod_cast n1
    have n2' : ((r+(u+1)).choose (r+1) : ℝ) * ((r+(u+1)+1 : ℕ) : ℝ) =
        ((r+(u+1)+1).choose (r+1) : ℝ) * ((u+1 : ℕ) : ℝ) := by exact_mod_cast n2
    have e4 : r + 1 + u = r + (u+1) := by omega
    rw [e4]
    linear_combination (-(p ^ r * (1 - p) ^ (u+1))) * n1' + (p ^ (r+1) * (1 - p) ^ u) * n2'

lemma binomCDF_self (r : ℕ) (p : ℝ) : binomialCDF r r p = 1 := by
  have := add_pow p (1 - p) r
  simp only [add_sub_cancel, one_pow] at this
  unfold binomialCDF
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this.symm
  ring

lemma binomCDF_strictAnti (r u : ℕ) :
    StrictAntiOn (fun p : ℝ => binomialCDF (r+u+1) r p) (Set.Icc 0 1) := by
  have hd : ∀ p : ℝ, HasDerivAt (fun p : ℝ => binomialCDF (r+u+1) r p)
      (-(((r+u+1 : ℕ) : ℝ) * ((r+u).choose r : ℝ) * p ^ r * (1 - p) ^ u)) p :=
    fun p => binom_deriv r u p
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
  · exact (continuous_iff_continuousAt.2 fun p => (hd p).continuousAt).continuousOn
  · intro p hp
    rw [interior_Icc] at hp
    rw [(hd p).deriv]
    have h1 : (0:ℝ) < ((r+u).choose r : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have h2 : (0:ℝ) < 1 - p := by linarith [hp.2]
    have h3 : (0:ℝ) < p := hp.1
    have h4 : (0:ℝ) < ((r+u+1 : ℕ) : ℝ) := by positivity
    have : 0 < ((r+u+1 : ℕ) : ℝ) * ((r+u).choose r : ℝ) * p ^ r * (1 - p) ^ u := by positivity
    linarith

lemma binomCDF_antitoneOn (r n : ℕ) (h : r ≤ n) :
    AntitoneOn (fun p : ℝ => binomialCDF n r p) (Set.Icc 0 1) := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · intro x _ y _ _
    simp [binomCDF_self]
  · obtain ⟨u, rfl⟩ : ∃ u, n = r + u + 1 := ⟨n - r - 1, by omega⟩
    exact (binomCDF_strictAnti r u).antitoneOn

lemma binomCDF_cont (n r : ℕ) : Continuous (fun p : ℝ => binomialCDF n r p) := by
  unfold binomialCDF
  fun_prop

lemma poisson_pos (a : ℝ) (r : ℕ) (ha : 0 < a) : 0 < poissonCDF a r := by
  unfold poissonCDF
  positivity

lemma poisson_lt_one (a : ℝ) (r : ℕ) (ha : 0 < a) : poissonCDF a r < 1 := by
  unfold poissonCDF
  have h1 : ∑ j ∈ Finset.range (r+1), a ^ j / (j.factorial : ℝ) < Real.exp a := by
    have := Real.sum_le_exp_of_nonneg ha.le (r+2)
    rw [Finset.sum_range_succ _ (r+1)] at this
    have : 0 < a ^ (r+1) / ((r+1).factorial : ℝ) := by positivity
    linarith
  have := Real.exp_pos (-a)
  calc Real.exp (-a) * ∑ j ∈ Finset.range (r+1), a ^ j / (j.factorial : ℝ)
      < Real.exp (-a) * Real.exp a := by gcongr
    _ = 1 := by rw [← Real.exp_add]; simp


lemma ceil_iff (a d p : ℝ) (n : ℕ) (hp0 : 0 < p) :
    ⌈a / p - d⌉ = (n : ℤ) ↔ a ≤ p * ((n : ℝ) + d) ∧ ((n : ℝ) + d - 1) * p < a := by
  rw [Int.ceil_eq_iff]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : a / p ≤ (n : ℝ) + d := by linarith
      rw [div_le_iff₀ hp0] at this
      linarith
    · have : (n : ℝ) - 1 + d < a / p := by linarith
      rw [lt_div_iff₀ hp0] at this
      linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have : (n : ℝ) - 1 + d < a / p := by
        rw [lt_div_iff₀ hp0]; linarith
      linarith
    · have : a / p ≤ (n : ℝ) + d := by
        rw [div_le_iff₀ hp0]; linarith
      linarith

lemma right_facts (a m : ℝ) (ha : 0 < a) (hlt : a < m) :
    a / m < (if m - 1 ≤ a then 1 else a / (m - 1)) ∧
    (if m - 1 ≤ a then (1:ℝ) else a / (m - 1)) ≤ 1 ∧
    ∀ p : ℝ, 0 < p → p < 1 → (p < (if m - 1 ≤ a then (1:ℝ) else a / (m - 1)) ↔ (m - 1) * p < a) := by
  have hm : 0 < m := by linarith
  by_cases h : m - 1 ≤ a
  · simp only [if_pos h]
    refine ⟨(div_lt_one hm).2 hlt, le_refl _, ?_⟩
    intro p hp0 hp1
    constructor
    · intro _
      rcases le_or_gt (m - 1) 0 with h0 | h0
      · nlinarith
      · nlinarith
    · intro _; exact hp1
  · simp only [if_neg h]
    push_neg at h
    have hm1 : 0 < m - 1 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · exact div_lt_div_of_pos_left ha hm1 (by linarith)
    · rw [div_le_one hm1]; exact h.le
    · intro p hp0 hp1
      rw [lt_div_iff₀ hm1]
      constructor <;> intro h <;> linarith

theorem part2 (r : ℕ) (a d : ℝ) (ha : 0 < a) :
    let B := fun n p => binomialCDF n r p
    let F := poissonCDF a r
    let left := fun n : ℕ => a / ((n : ℝ) + d)
    let right := fun n : ℕ =>
      if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1)
    ((∀ n ≥ r, ∀ p ∈ Set.Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) → B n p < F) ↔
      ∀ n ≥ r, a < (n : ℝ) + d → B n (left n) < F) ∧
    ((∀ n ≥ r, ∀ p ∈ Set.Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) → F < B n p) ↔
      ∀ n ≥ r, a < (n : ℝ) + d → F ≤ B n (right n)) := by
  intro B F left right
  simp only [B, F, left, right]
  constructor
  · constructor
    · intro H n hn hlt
      have hpos : 0 < (n : ℝ) + d := by linarith
      have hq0 : 0 < a / ((n : ℝ) + d) := by positivity
      have hq1 : a / ((n : ℝ) + d) < 1 := (div_lt_one hpos).2 hlt
      apply H n hn _ ⟨hq0, hq1⟩
      rw [ceil_iff _ _ _ _ hq0]
      have e : a / ((n : ℝ) + d) * ((n : ℝ) + d) = a := div_mul_cancel₀ _ hpos.ne'
      constructor
      · exact e.ge
      · nlinarith
    · intro H n hn p hp hceil
      rw [ceil_iff _ _ _ _ hp.1] at hceil
      obtain ⟨h1, h2⟩ := hceil
      have hpos : 0 < (n : ℝ) + d := by
        by_contra hneg
        push_neg at hneg
        nlinarith [hp.1]
      have hlt : a < (n : ℝ) + d := by nlinarith [hp.2]
      have hq0 : 0 < a / ((n : ℝ) + d) := by positivity
      have hq1 : a / ((n : ℝ) + d) < 1 := (div_lt_one hpos).2 hlt
      have hqp : a / ((n : ℝ) + d) ≤ p := by
        rw [div_le_iff₀ hpos]; linarith
      have := binomCDF_antitoneOn r n hn ⟨hq0.le, hq1.le⟩ ⟨hp.1.le, hp.2.le⟩ hqp
      exact lt_of_le_of_lt this (H n hn hlt)
  · constructor
    · intro H n hn hlt
      have hpos : 0 < (n : ℝ) + d := by linarith
      have hq0 : 0 < a / ((n : ℝ) + d) := by positivity
      obtain ⟨hqρ, hρ1, hρiff⟩ := right_facts a ((n : ℝ) + d) ha hlt
      set ρ := (if (n : ℝ) + d - 1 ≤ a then (1:ℝ) else a / ((n : ℝ) + d - 1)) with hρ
      have hlim : Filter.Tendsto (fun p : ℝ => binomialCDF n r p) (nhdsWithin ρ (Set.Iio ρ))
          (nhds (binomialCDF n r ρ)) :=
        ((binomCDF_cont n r).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hqρ] with p hp
      have hp0 : 0 < p := lt_trans hq0 hp.1
      have hp1 : p < 1 := lt_of_lt_of_le hp.2 hρ1
      refine (H n hn p ⟨hp0, hp1⟩ ?_).le
      rw [ceil_iff _ _ _ _ hp0]
      refine ⟨?_, (hρiff p hp0 hp1).1 hp.2⟩
      have := hp.1.le
      rw [div_le_iff₀ hpos] at this
      linarith
    · intro H n hn p hp hceil
      rw [ceil_iff _ _ _ _ hp.1] at hceil
      obtain ⟨h1, h2⟩ := hceil
      have hpos : 0 < (n : ℝ) + d := by
        by_contra hneg
        push_neg at hneg
        nlinarith [hp.1]
      have hlt : a < (n : ℝ) + d := by nlinarith [hp.2]
      obtain ⟨hqρ, hρ1, hρiff⟩ := right_facts a ((n : ℝ) + d) ha hlt
      have hH := H n hn hlt
      set ρ := (if (n : ℝ) + d - 1 ≤ a then (1:ℝ) else a / ((n : ℝ) + d - 1)) with hρ
      have hpρ : p < ρ := (hρiff p hp.1 hp.2).2 h2
      have hρ0 : 0 < ρ := lt_trans hp.1 hpρ
      rcases Nat.eq_or_lt_of_le hn with rfl | hn'
      · rw [binomCDF_self]
        exact poisson_lt_one a _ ha
      · obtain ⟨u, rfl⟩ : ∃ u, n = r + u + 1 := ⟨n - r - 1, by omega⟩
        have := binomCDF_strictAnti r u ⟨hp.1.le, hp.2.le⟩ ⟨hρ0.le, hρ1⟩ hpρ
        exact lt_of_le_of_lt hH this


end

section
open OMA.S_mo_143589 ProbabilityTheory Polynomial


lemma tail_eval (r : ℕ) (a b p : ℝ) :
    (tailPoly r a b).eval p =
      ∑ j ∈ Finset.range r, (1 / (j.factorial : ℝ)) * ∏ i ∈ Finset.range j, (a + ((i : ℝ) - b) * p) := by
  simp [tailPoly, eval_finset_sum, eval_prod]

lemma tail_eval_zero (r : ℕ) (a b : ℝ) :
    (tailPoly r a b).eval 0 = ∑ j ∈ Finset.range r, a ^ j / (j.factorial : ℝ) := by
  rw [tail_eval]
  apply Finset.sum_congr rfl
  intro j _
  simp [div_eq_inv_mul]

lemma tail_eval_rising (r : ℕ) (a b p : ℝ) (hp : 0 < p) :
    (tailPoly r a b).eval p =
      ∑ j ∈ Finset.range r, (∏ i ∈ Finset.range j, ((a / p - b) + (i : ℝ))) * p ^ j / (j.factorial : ℝ) := by
  rw [tail_eval]
  apply Finset.sum_congr rfl
  intro j _
  have : ∏ i ∈ Finset.range j, (a + ((i : ℝ) - b) * p) =
      p ^ j * ∏ i ∈ Finset.range j, ((a / p - b) + (i : ℝ)) := by
    rw [show p ^ j = ∏ _i ∈ Finset.range j, p by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    field_simp
    ring
  rw [this]
  ring

lemma tail_pos (r : ℕ) (hr : 0 < r) (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p)
    (hpa : b * p < a) : 0 < (tailPoly r a b).eval p := by
  rw [tail_eval]
  apply Finset.sum_pos
  · intro j _
    apply mul_pos (by positivity)
    apply Finset.prod_pos
    intro i _
    have : (0:ℝ) ≤ (i : ℝ) * p := by positivity
    nlinarith
  · exact ⟨0, Finset.mem_range.2 hr⟩

lemma tail_eval_root (r : ℕ) (hr : 0 < r) (a b p : ℝ) (hp : b * p = a) :
    (tailPoly r a b).eval p = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [tail_eval, Finset.sum_range_succ']
  have : ∀ j ∈ Finset.range k, (1 / (((j+1).factorial : ℕ) : ℝ)) *
      ∏ i ∈ Finset.range (j+1), (a + ((i : ℝ) - b) * p) = 0 := by
    intro j _
    rw [Finset.prod_range_succ']
    have : a + (((0:ℕ) : ℝ) - b) * p = 0 := by simp; linarith
    rw [this]; simp
  rw [Finset.sum_eq_zero this]
  simp


end

section
open OMA.S_mo_143589 ProbabilityTheory Polynomial Filter Topology Set


lemma extremum (f : ℝ → ℝ) (m L M : ℝ) (hdiff : ∀ p ∈ Ioo 0 m, DifferentiableAt ℝ f p)
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) (hM : Tendsto f (𝓝[<] m) (𝓝 M)) (hML : M < L)
    (p0 : ℝ) (hp0 : p0 ∈ Ioo 0 m) (h0 : L ≤ f p0) :
    ∃ p ∈ Ioo 0 m, deriv f p = 0 ∧ L ≤ f p := by
  by_cases hA : ∃ p1 ∈ Ioo 0 m, L < f p1
  · obtain ⟨p1, hp1, hlt⟩ := hA
    have e1 : ∀ᶠ p in 𝓝[>] 0, f p < f p1 := hL.eventually_lt_const hlt
    have e2 : ∀ᶠ p in 𝓝[<] m, f p < f p1 := hM.eventually_lt_const (lt_trans hML hlt)
    obtain ⟨δ1, hδ1, hs1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 e1
    obtain ⟨δ2, hδ2, hs2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 e2
    have hδ1' : 0 < δ1 := hδ1
    have hδ2' : δ2 < m := hδ2
    have h1 : δ1 ≤ p1 := by
      by_contra h
      push_neg at h
      have := hs1 ⟨hp1.1, h⟩
      exact lt_irrefl (f p1) (show f p1 < f p1 from this)
    have h2 : p1 ≤ δ2 := by
      by_contra h
      push_neg at h
      have := hs2 ⟨h, hp1.2⟩
      exact lt_irrefl (f p1) (show f p1 < f p1 from this)
    set u := δ1 / 2 with hu
    set v := (δ2 + m) / 2 with hv
    have hu0 : 0 < u := by positivity
    have huδ : u < δ1 := by linarith
    have hvδ : δ2 < v := by linarith
    have hvm : v < m := by linarith
    have hfu : f u < f p1 := hs1 ⟨hu0, huδ⟩
    have hfv : f v < f p1 := hs2 ⟨hvδ, hvm⟩
    have hp1K : p1 ∈ Icc u v := ⟨by linarith, by linarith⟩
    have hcont : ContinuousOn f (Icc u v) := by
      intro x hx
      exact (hdiff x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
    obtain ⟨x, hxK, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨p1, hp1K⟩ hcont
    have hx : f p1 ≤ f x := hmax hp1K
    have hxu : u < x := by
      rcases hxK.1.lt_or_eq with h | h
      · exact h
      · rw [← h] at hx; linarith
    have hxv : x < v := by
      rcases hxK.2.lt_or_eq with h | h
      · exact h
      · rw [h] at hx; linarith
    have hloc : IsLocalMax f x := hmax.isLocalMax (Icc_mem_nhds hxu hxv)
    exact ⟨x, ⟨by linarith, by linarith⟩, hloc.deriv_eq_zero, by linarith⟩
  · push_neg at hA
    have hloc : IsLocalMax f p0 := by
      filter_upwards [Ioo_mem_nhds hp0.1 hp0.2] with y hy
      have := hA y hy
      have := hA p0 hp0
      linarith [hA y hy]
    exact ⟨p0, hp0, hloc.deriv_eq_zero, h0⟩


end

section
open OMA.S_mo_143589 ProbabilityTheory Polynomial Filter Topology Set

noncomputable def Ef (r : ℕ) (a b p : ℝ) : ℝ := (1 - p) ^ (a / p - b) * (tailPoly r a b).eval p

noncomputable def Gf (r : ℕ) (a b p : ℝ) : ℝ :=
  p ^ 2 * (tailPoly r a b).derivative.eval p / (tailPoly r a b).eval p - a * Real.log (1 - p) +
      (b * p ^ 2 - a * p) / (1 - p)

lemma Ef_deriv (r : ℕ) (a b p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hQ : (tailPoly r a b).eval p ≠ 0) :
    HasDerivAt (Ef r a b) (Ef r a b p * Gf r a b p / p ^ 2) p := by
  have h1p : (1 - p) ≠ 0 := by linarith
  have hh : HasDerivAt (fun q : ℝ => (a / q - b) * Real.log (1 - q))
      ((-a / p ^ 2) * Real.log (1 - p) + (a / p - b) * ((-1) / (1 - p))) p := by
    have h1 : HasDerivAt (fun q : ℝ => a / q - b) (-a / p ^ 2) p := by
      have := ((hasDerivAt_const p a).div (hasDerivAt_id p) hp0.ne').sub_const b
      refine this.congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun q : ℝ => Real.log (1 - q)) ((-1) / (1 - p)) p := by
      have := ((hasDerivAt_id p).const_sub 1).log (by simpa using h1p)
      simpa using this
    exact h1.mul h2
  have hE := (hh.exp).mul (Polynomial.hasDerivAt (tailPoly r a b) p)
  have heq : Ef r a b =ᶠ[𝓝 p] fun q => Real.exp ((a / q - b) * Real.log (1 - q)) *
      (tailPoly r a b).eval q := by
    filter_upwards [Iio_mem_nhds hp1] with q hq
    have : (0:ℝ) < 1 - q := by simpa using hq
    simp only [Ef]
    rw [Real.rpow_def_of_pos this, mul_comm (Real.log _)]
  refine (hE.congr_of_eventuallyEq heq).congr_deriv ?_
  have hEp : Ef r a b p = Real.exp ((a / p - b) * Real.log (1 - p)) * (tailPoly r a b).eval p := by
    have : (0:ℝ) < 1 - p := by linarith
    simp only [Ef]
    rw [Real.rpow_def_of_pos this, mul_comm (Real.log _)]
  rw [hEp]
  simp only [Gf]
  field_simp
  ring

end

section
open OMA.S_mo_143589 ProbabilityTheory Polynomial Filter Topology Set

lemma Ef_eq_exp (r : ℕ) (a b p : ℝ) (hp1 : p < 1) :
    Ef r a b p = Real.exp ((a / p - b) * Real.log (1 - p)) * (tailPoly r a b).eval p := by
  have : (0:ℝ) < 1 - p := by linarith
  simp only [Ef]
  rw [Real.rpow_def_of_pos this, mul_comm (Real.log _)]

lemma Q_cont (r : ℕ) (a b : ℝ) : Continuous fun p : ℝ => (tailPoly r a b).eval p :=
  Polynomial.continuous _

lemma Ef_tendsto_zero (r : ℕ) (a b : ℝ) :
    Tendsto (Ef r a b) (𝓝[>] 0) (𝓝 (Real.exp (-a) * (tailPoly r a b).eval 0)) := by
  have hlog : HasDerivAt (fun p : ℝ => Real.log (1 - p)) (-1) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_sub 1).log (by simp)
    simpa using this
  have hs := hlog.tendsto_slope_zero
  have hs' : Tendsto (fun t : ℝ => Real.log (1 - t) / t) (𝓝[>] 0) (𝓝 (-1)) := by
    refine (hs.mono_left (nhdsGT_le_nhdsNE 0)).congr ?_
    intro t
    simp [div_eq_inv_mul]
  have hl0 : Tendsto (fun t : ℝ => Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun t : ℝ => Real.log (1 - t)) 0 := by
      apply ContinuousAt.log (by fun_prop) (by simp)
    have := this.tendsto
    simp only [sub_zero, Real.log_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun t : ℝ => (a / t - b) * Real.log (1 - t)) (𝓝[>] 0) (𝓝 (-a)) := by
    have := (hs'.const_mul a).sub (hl0.const_mul b)
    simp only [mul_zero, sub_zero] at this
    refine (this.congr' ?_).trans_eq (by ring_nf)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : t ≠ 0 := ne_of_gt ht
    field_simp
  have h2 := (Real.continuous_exp.continuousAt.tendsto.comp h1).mul
    (((Q_cont r a b).tendsto 0).mono_left nhdsWithin_le_nhds)
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  simp only [Function.comp]
  rw [Ef_eq_exp r a b t ht.2]

lemma Ef_tendsto_end_le (r : ℕ) (hr : 0 < r) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    Tendsto (Ef r a b) (𝓝[<] (a / b)) (𝓝 1) := by
  set m := a / b with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 1 := (div_le_one hb).2 hab
  have hbm : b * m = a := by rw [hm]; field_simp
  -- (a/p - b) * log(1-p) → 0
  have hlim : Tendsto (fun p : ℝ => (a / p - b) * Real.log (1 - p)) (𝓝[<] m) (𝓝 0) := by
    have hkey : Tendsto (fun p : ℝ => (m - p) * Real.log (1 - p)) (𝓝[<] m) (𝓝 0) := by
      rcases hm1.lt_or_eq with h | h
      · have : ContinuousAt (fun p : ℝ => (m - p) * Real.log (1 - p)) m := by
          apply ContinuousAt.mul (by fun_prop)
          apply ContinuousAt.log (by fun_prop) (by linarith)
        have := this.tendsto
        simp only [sub_self, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · have hc : Continuous (fun p : ℝ => (1 - p) * Real.log (1 - p)) :=
          Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
        have := hc.continuousAt (x := m) |>.tendsto
        rw [h] at this ⊢
        simp only [sub_self, zero_mul, Real.log_zero, mul_zero] at this
        exact (by simpa [h] using this.mono_left nhdsWithin_le_nhds)
    have hb' : Tendsto (fun p : ℝ => b / p) (𝓝[<] m) (𝓝 (b / m)) :=
      (Tendsto.div tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds) hm0.ne')
    have := hb'.mul hkey
    simp only [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hm0] with p hp
    have hp0 : p ≠ 0 := hp.1.ne'
    rw [hm] at *
    field_simp
  have h2 := (Real.continuous_exp.continuousAt.tendsto.comp hlim).mul
    (((Q_cont r a b).tendsto m).mono_left nhdsWithin_le_nhds)
  rw [tail_eval_root r hr a b m hbm] at h2
  simp only [Function.comp, Real.exp_zero, one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hm0] with p hp
  have hp1 : p < 1 := lt_of_lt_of_le hp.2 hm1
  rw [Ef_eq_exp r a b p hp1]

lemma Ef_tendsto_end_gt (r : ℕ) (a b : ℝ) (hab : b < a) :
    Tendsto (Ef r a b) (𝓝[<] 1) (𝓝 0) := by
  have hs : Tendsto (fun p : ℝ => a / p - b) (𝓝[<] 1) (𝓝 (a - b)) := by
    have : ContinuousAt (fun p : ℝ => a / p - b) 1 := by
      apply ContinuousAt.sub _ continuousAt_const
      exact ContinuousAt.div continuousAt_const continuousAt_id (by norm_num)
    have := this.tendsto
    simp only [div_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun p : ℝ => Real.log (1 - p)) (𝓝[<] 1) atBot := by
    have h1 : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun p : ℝ => 1 - p) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_const.sub continuous_id).tendsto 1
        simp only [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with p hp
        have : p < 1 := hp
        simp only [mem_Ioi]; linarith
    exact Real.tendsto_log_nhdsGT_zero.comp h1
  have hprod : Tendsto (fun p : ℝ => (a / p - b) * Real.log (1 - p)) (𝓝[<] 1) atBot :=
    hs.pos_mul_atBot (by linarith) hlog
  have h2 := (Real.tendsto_exp_atBot.comp hprod).mul
    (((Q_cont r a b).tendsto 1).mono_left nhdsWithin_le_nhds)
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with p hp
  simp only [Function.comp]
  rw [Ef_eq_exp r a b p hp.2]

end

section
open OMA.S_mo_143589 ProbabilityTheory Polynomial Filter Topology Set

lemma tendsto_one_sub_gt : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] 1) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have : Tendsto (fun p : ℝ => 1 - p) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_const.sub continuous_id).tendsto 1
    simp only [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have : p < 1 := hp
    simp only [mem_Ioi]; linarith

lemma Q_one_ne (r : ℕ) (hr : 0 < r) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    (tailPoly r a b).eval 1 ≠ 0 := by
  rcases hba.lt_or_eq with h | h
  · exact (tail_pos r hr a b 1 ha hb zero_le_one (by linarith)).ne'
  · rw [tail_eval_root r hr a b 1 (by rw [h]; ring)]
    exact one_ne_zero

lemma Gf_ne_zero_near_one (r : ℕ) (hr : 0 < r) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    ∀ᶠ p in 𝓝[<] (1:ℝ), Gf r a b p ≠ 0 := by
  have hQ1 := Q_one_ne r hr a b ha hb hba
  have hA : ContinuousAt (fun p : ℝ => p ^ 2 * (tailPoly r a b).derivative.eval p /
      (tailPoly r a b).eval p) 1 := by
    apply ContinuousAt.div
    · exact (continuous_pow 2).continuousAt.mul (Polynomial.continuous _).continuousAt
    · exact (Polynomial.continuous _).continuousAt
    · exact hQ1
  have hmul : Continuous (fun p : ℝ => (1 - p) * Real.log (1 - p)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  rcases hba.lt_or_eq with h | h
  · -- b < a
    have hK : ContinuousAt (fun p : ℝ => (1 - p) * (p ^ 2 * (tailPoly r a b).derivative.eval p /
        (tailPoly r a b).eval p) - a * ((1 - p) * Real.log (1 - p)) + (b * p ^ 2 - a * p)) 1 := by
      apply ContinuousAt.add
      · apply ContinuousAt.sub
        · exact (continuousAt_const.sub continuousAt_id).mul hA
        · exact continuousAt_const.mul hmul.continuousAt
      · fun_prop
    have hT := hK.tendsto
    have hval : (1 - (1:ℝ)) * ((1:ℝ) ^ 2 * (tailPoly r a b).derivative.eval 1 /
        (tailPoly r a b).eval 1) - a * ((1 - (1:ℝ)) * Real.log (1 - 1)) + (b * (1:ℝ) ^ 2 - a * 1)
        = b - a := by simp
    rw [hval] at hT
    have hT' := hT.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    have hev := hT'.eventually_lt_const (show b - a < 0 by linarith)
    filter_upwards [hev, self_mem_nhdsWithin] with p hp hp1
    have hp1 : p < 1 := hp1
    intro hG
    have h1p : (1 - p) ≠ 0 := by linarith
    have : (1 - p) * (p ^ 2 * (tailPoly r a b).derivative.eval p /
        (tailPoly r a b).eval p) - a * ((1 - p) * Real.log (1 - p)) + (b * p ^ 2 - a * p) =
        (1 - p) * Gf r a b p := by
      simp only [Gf]
      field_simp
    rw [this, hG] at hp
    simp at hp
  · -- b = a
    subst h
    have hT : ContinuousAt (fun p : ℝ => p ^ 2 * (tailPoly r b b).derivative.eval p /
        (tailPoly r b b).eval p - b * p) 1 :=
      hA.sub (continuousAt_const.mul continuousAt_id)
    have hT' := (hT.tendsto).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    have hU : Tendsto (fun p : ℝ => b * (-Real.log (1 - p))) (𝓝[<] 1) atTop := by
      have h1 : Tendsto (fun p : ℝ => Real.log (1 - p)) (𝓝[<] 1) atBot :=
        Real.tendsto_log_nhdsGT_zero.comp tendsto_one_sub_gt
      exact (tendsto_neg_atBot_atTop.comp h1).const_mul_atTop ha
    have hsum := hU.atTop_add hT'
    have hev := hsum.eventually_gt_atTop 0
    filter_upwards [hev, self_mem_nhdsWithin] with p hp hp1
    have hp1 : p < 1 := hp1
    intro hG
    have h1p : (1 - p) ≠ 0 := by linarith
    have : Gf r b b p = b * (-Real.log (1 - p)) + (p ^ 2 * (tailPoly r b b).derivative.eval p /
        (tailPoly r b b).eval p - b * p) := by
      simp only [Gf]
      field_simp
      ring
    rw [this] at hG
    linarith

end

section
open OMA.S_mo_143589 ProbabilityTheory Polynomial Filter Topology Set

lemma not_const (f : ℝ → ℝ) (m L M : ℝ) (hm : 0 < m)
    (hdiff : ∀ p ∈ Ioo 0 m, DifferentiableAt ℝ f p)
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) (hM : Tendsto f (𝓝[<] m) (𝓝 M)) (hne : L ≠ M) :
    ∃ z ∈ Ioo 0 m, deriv f z ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hdiff x hx).differentiableWithinAt) (fun x hx => hcon x hx)
  have h1 : Tendsto f (𝓝[>] 0) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hm] with x hx using (hc x hx).symm
  have h2 : Tendsto f (𝓝[<] m) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hm] with x hx using (hc x hx).symm
  exact hne ((tendsto_nhds_unique hL h1).trans (tendsto_nhds_unique hM h2).symm)

lemma Gf_analytic (r : ℕ) (a b x : ℝ) (hx1 : x < 1) (hQx : (tailPoly r a b).eval x ≠ 0) :
    AnalyticAt ℝ (Gf r a b) x := by
  have hQa : AnalyticAt ℝ (fun p => (tailPoly r a b).eval p) x :=
    (AnalyticOnNhd.eval_polynomial (tailPoly r a b)) x (mem_univ x)
  have hQa' : AnalyticAt ℝ (fun p => (tailPoly r a b).derivative.eval p) x :=
    (AnalyticOnNhd.eval_polynomial (tailPoly r a b).derivative) x (mem_univ x)
  have hid : AnalyticAt ℝ (fun p : ℝ => p) x := analyticAt_id
  have h1p : AnalyticAt ℝ (fun p : ℝ => (1 - p)) x := analyticAt_const.sub hid
  have hlog : AnalyticAt ℝ (fun p : ℝ => Real.log (1 - p)) x :=
    h1p.log (by show (0:ℝ) < 1 - x; linarith)
  unfold Gf
  exact ((((hid.pow 2).mul hQa').div hQa hQx).sub (analyticAt_const.mul hlog)).add
    (((analyticAt_const.mul (hid.pow 2)).sub (analyticAt_const.mul hid)).div h1p
      (by show (1:ℝ) - x ≠ 0; exact (sub_pos.2 hx1).ne'))

lemma crit_finite_aux (r : ℕ) (hr : 0 < r) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (m L M : ℝ)
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hmab : m ≤ a / b) (hmeq : m < 1 → m = a / b)
    (hL : Tendsto (Ef r a b) (𝓝[>] 0) (𝓝 L))
    (hM : Tendsto (Ef r a b) (𝓝[<] m) (𝓝 M)) (hne : L ≠ M) :
    {p ∈ Ioo 0 m | Gf r a b p = 0}.Finite := by
  have hQ : ∀ x ∈ Icc 0 m, x < 1 → (tailPoly r a b).eval x ≠ 0 := by
    intro x hx hx1
    rcases hx.2.lt_or_eq with h | h
    · apply (tail_pos r hr a b x ha hb hx.1 _).ne'
      have : x < a / b := lt_of_lt_of_le h hmab
      rw [lt_div_iff₀ hb] at this; linarith
    · rw [h] at hx1 ⊢
      have := hmeq hx1
      rw [tail_eval_root r hr a b m (by rw [this]; field_simp)]
      exact one_ne_zero
  have hAn : ∀ x ∈ Ioo 0 m, AnalyticAt ℝ (Gf r a b) x := fun z hz =>
    Gf_analytic r a b z (lt_of_lt_of_le hz.2 hm1)
      (hQ z ⟨hz.1.le, hz.2.le⟩ (lt_of_lt_of_le hz.2 hm1))
  have hdiff : ∀ p ∈ Ioo 0 m, DifferentiableAt ℝ (Ef r a b) p := fun z hz =>
    (Ef_deriv r a b z hz.1 (lt_of_lt_of_le hz.2 hm1)
      (hQ z ⟨hz.1.le, hz.2.le⟩ (lt_of_lt_of_le hz.2 hm1))).differentiableAt
  have hnz : ¬ EqOn (Gf r a b) 0 (Ioo 0 m) := by
    intro h
    obtain ⟨z, hz, hz0⟩ := not_const (Ef r a b) m L M hm0 hdiff hL hM hne
    apply hz0
    have hd := Ef_deriv r a b z hz.1 (lt_of_lt_of_le hz.2 hm1)
      (hQ z ⟨hz.1.le, hz.2.le⟩ (lt_of_lt_of_le hz.2 hm1))
    rw [hd.deriv, h hz]
    simp
  by_contra hinf
  obtain ⟨x, hxK, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_Icc (a := 0) (b := m)) (fun p hp => ⟨hp.1.1.le, hp.1.2.le⟩)
  rw [accPt_iff_frequently] at hacc
  by_cases hx1 : x < 1
  · have hQx := hQ x hxK hx1
    have han := Gf_analytic r a b x hx1 hQx
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h0 | hne0
    · obtain ⟨y, ⟨hy1, hyS⟩, hyev⟩ := (hacc.and_eventually h0.eventually_nhds).exists
      apply hnz
      exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hAn isPreconnected_Ioo
        hyS.1 hyev
    · rw [eventually_nhdsWithin_iff] at hne0
      obtain ⟨y, ⟨hy1, hyS⟩, hy2⟩ := (hacc.and_eventually hne0).exists
      exact hy2 hy1 hyS.2
  · have hx1' : x = 1 := le_antisymm (le_trans hxK.2 hm1) (not_lt.1 hx1)
    have hm1' : m = 1 := le_antisymm hm1 (hx1' ▸ hxK.2)
    have hba : b ≤ a := by
      have := hmab
      rw [hm1', le_div_iff₀ hb] at this
      linarith
    have hev := Gf_ne_zero_near_one r hr a b ha hb hba
    rw [eventually_nhdsWithin_iff] at hev
    rw [hx1'] at hacc
    obtain ⟨y, ⟨hy1, hyS⟩, hy2⟩ := (hacc.and_eventually hev).exists
    have hy3 := hyS.1.2
    rw [hm1'] at hy3
    exact hy2 hy3 hyS.2

end

section
open OMA.S_mo_143589 ProbabilityTheory Polynomial Filter Topology Set

lemma diff_eq (k : ℕ) (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 < p) (hp1 : p < 1)
    (hpa : p < a / b) :
    integralDifference (k+1) a b p =
      Real.exp (-a) * (tailPoly (k+1) a b).eval 0 - Ef (k+1) a b p := by
  have hs : 0 < a / p - b := by
    have : b < a / p := by
      rw [lt_div_iff₀ hp0]
      rw [lt_div_iff₀ hb] at hpa
      linarith
    linarith
  unfold integralDifference
  rw [beta_cdf k (a / p - b) p hs hp0 hp1, gamma_cdf k a ha.le, tail_eval_zero]
  unfold Ef
  rw [tail_eval_rising (k+1) a b p hp0]
  ring

theorem part1 (r : ℕ) (a b : ℝ) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    (criticalPoints (tailPoly r a b) a b).Finite ∧
    ((∀ p ∈ Ioo 0 (min 1 (a / b)), 0 < integralDifference r a b p) ↔
      b < a ∧ ∀ p ∈ criticalPoints (tailPoly r a b) a b,
        Ef r a b p < Real.exp (-a) * (tailPoly r a b).eval 0) ∧
    ((∀ p ∈ Ioo 0 (min 1 (a / b)), integralDifference r a b p < 0) ↔
      a ≤ b ∧ ∀ p ∈ criticalPoints (tailPoly r a b) a b,
        Real.exp (-a) * (tailPoly r a b).eval 0 < Ef r a b p) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hab0 : 0 < a / b := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = min 1 (a / b) := ⟨_, rfl⟩
  have hC : criticalPoints (tailPoly (k+1) a b) a b = {p ∈ Ioo 0 m | Gf (k+1) a b p = 0} := by
    rw [hm]; rfl
  rw [← hm, hC]
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.exp (-a) * (tailPoly (k+1) a b).eval 0 := ⟨_, rfl⟩
  rw [← hLdef]
  have hm0 : 0 < m := by rw [hm]; exact lt_min one_pos hab0
  have hm1 : m ≤ 1 := by rw [hm]; exact min_le_left _ _
  have hmab : m ≤ a / b := by rw [hm]; exact min_le_right _ _
  have hmeq : m < 1 → m = a / b := by
    intro h
    rcases le_total 1 (a / b) with h1 | h1
    · rw [hm, min_eq_left h1] at h; exact absurd h (lt_irrefl _)
    · rw [hm, min_eq_right h1]
  -- value of L
  have hLpos : 0 < L := by
    rw [hLdef, tail_eval_zero]; positivity
  have hL1 : L < 1 := by
    have := poisson_lt_one a k ha
    rw [hLdef, tail_eval_zero]
    unfold poissonCDF at this
    exact this
  have hLlim := Ef_tendsto_zero (k+1) a b
  rw [← hLdef] at hLlim
  have hdich : (b < a ∧ Tendsto (Ef (k+1) a b) (𝓝[<] m) (𝓝 0)) ∨
      (a ≤ b ∧ Tendsto (Ef (k+1) a b) (𝓝[<] m) (𝓝 1)) := by
    rcases lt_or_ge b a with h | h
    · left
      refine ⟨h, ?_⟩
      have h1 : 1 ≤ a / b := by rw [le_div_iff₀ hb]; linarith
      have : m = 1 := by rw [hm]; exact min_eq_left h1
      rw [this]
      exact Ef_tendsto_end_gt (k+1) a b h
    · right
      refine ⟨h, ?_⟩
      have h1 : a / b ≤ 1 := (div_le_one hb).2 h
      have : m = a / b := by rw [hm]; exact min_eq_right h1
      rw [this]
      exact Ef_tendsto_end_le (k+1) hr a b ha hb h
  have hQpos : ∀ p ∈ Ioo 0 m, 0 < (tailPoly (k+1) a b).eval p := by
    intro p hp
    apply tail_pos (k+1) hr a b p ha hb hp.1.le
    have : p < a / b := lt_of_lt_of_le hp.2 hmab
    rw [lt_div_iff₀ hb] at this; linarith
  have hD : ∀ p ∈ Ioo 0 m, HasDerivAt (Ef (k+1) a b) (Ef (k+1) a b p * Gf (k+1) a b p / p ^ 2) p :=
    fun p hp => Ef_deriv (k+1) a b p hp.1 (lt_of_lt_of_le hp.2 hm1) (hQpos p hp).ne'
  have hEpos : ∀ p ∈ Ioo 0 m, 0 < Ef (k+1) a b p := by
    intro p hp
    unfold Ef
    have : (0:ℝ) < 1 - p := by linarith [hp.2]
    exact mul_pos (Real.rpow_pos_of_pos this _) (hQpos p hp)
  have hdiff : ∀ p ∈ Ioo 0 m, DifferentiableAt ℝ (Ef (k+1) a b) p :=
    fun p hp => (hD p hp).differentiableAt
  have hcrit : ∀ p ∈ Ioo 0 m, deriv (Ef (k+1) a b) p = 0 ↔ Gf (k+1) a b p = 0 := by
    intro p hp
    rw [(hD p hp).deriv]
    have h1 := (hEpos p hp).ne'
    have h2 : p ^ 2 ≠ 0 := (pow_pos hp.1 2).ne'
    constructor
    · intro h
      rcases div_eq_zero_iff.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h h1
        · exact h
      · exact absurd h h2
    · intro h; rw [h]; simp
  have hdE : ∀ p ∈ Ioo 0 m, integralDifference (k+1) a b p = L - Ef (k+1) a b p := by
    intro p hp
    rw [hLdef]
    exact diff_eq k a b p ha hb hp.1 (lt_of_lt_of_le hp.2 hm1) (lt_of_lt_of_le hp.2 hmab)
  refine ⟨?_, ?_, ?_⟩
  · -- finiteness
    rcases hdich with ⟨_, hM⟩ | ⟨_, hM⟩
    · exact crit_finite_aux (k+1) hr a b ha hb m L 0 hm0 hm1 hmab hmeq hLlim hM hLpos.ne'
    · exact crit_finite_aux (k+1) hr a b ha hb m L 1 hm0 hm1 hmab hmeq hLlim hM hL1.ne
  · constructor
    · intro H
      have hba : b < a := by
        rcases hdich with ⟨h, _⟩ | ⟨h, hM⟩
        · exact h
        · exfalso
          have hev := hM.eventually_const_lt hL1
          obtain ⟨p, hp1, hp2⟩ := (hev.and (Ioo_mem_nhdsLT hm0)).exists
          have := H p hp2
          rw [hdE p hp2] at this
          linarith
      refine ⟨hba, ?_⟩
      intro p hp
      have := H p hp.1
      rw [hdE p hp.1] at this
      linarith
    · rintro ⟨hba, hCr⟩ p hp
      rw [hdE p hp]
      by_contra hcon
      have hle : L ≤ Ef (k+1) a b p := by linarith [not_lt.1 hcon]
      rcases hdich with ⟨_, hM⟩ | ⟨h, _⟩
      · obtain ⟨q, hq, hq1, hq2⟩ := extremum (Ef (k+1) a b) m L 0 hdiff hLlim hM hLpos p hp hle
        have := hCr q ⟨hq, (hcrit q hq).1 hq1⟩
        linarith
      · linarith
  · constructor
    · intro H
      have hab : a ≤ b := by
        rcases hdich with ⟨h, hM⟩ | ⟨h, _⟩
        · exfalso
          have hev := hM.eventually_lt_const hLpos
          obtain ⟨p, hp1, hp2⟩ := (hev.and (Ioo_mem_nhdsLT hm0)).exists
          have := H p hp2
          rw [hdE p hp2] at this
          linarith
        · exact h
      refine ⟨hab, ?_⟩
      intro p hp
      have := H p hp.1
      rw [hdE p hp.1] at this
      linarith
    · rintro ⟨hab, hCr⟩ p hp
      rw [hdE p hp]
      by_contra hcon
      have hle : Ef (k+1) a b p ≤ L := by linarith [not_lt.1 hcon]
      rcases hdich with ⟨h, _⟩ | ⟨_, hM⟩
      · linarith
      · have hdn : ∀ q ∈ Ioo 0 m, DifferentiableAt ℝ (fun x => -Ef (k+1) a b x) q :=
          fun q hq => (hdiff q hq).neg
        obtain ⟨q, hq, hq1, hq2⟩ := extremum (fun x => -Ef (k+1) a b x) m (-L) (-1) hdn
          hLlim.neg hM.neg (by linarith) p hp (by linarith)
        have hq1' : deriv (Ef (k+1) a b) q = 0 := by
          rw [deriv.fun_neg] at hq1
          linarith
        have := hCr q ⟨hq, (hcrit q hq).1 hq1'⟩
        linarith

end

end MO143589

theorem OMA.solution : type_of% @OMA.S_mo_143589.main := by
  refine ⟨fun r a b hr ha hb => ?_, fun r a d ha => ?_⟩
  · exact MO143589.part1 r a b hr ha hb
  · exact MO143589.part2 r a d ha
