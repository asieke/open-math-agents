import OMAStatements.S_oeis_a172470

namespace A172470P
open OMA.S_oeis_a172470 Real

lemma eqn_iff (u v : ℝ) :
    ((u : ℂ) + (v : ℂ) * Complex.I) * Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) =
        (-(Real.log 2) / 2 : ℂ) ↔
      (Real.exp u * (u * Real.cos v - v * Real.sin v) = -(Real.log 2) / 2 ∧
       u * Real.sin v + v * Real.cos v = 0) := by
  rw [Complex.ext_iff]
  simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im, Complex.log_re,
    Complex.log_im]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    have hE := Real.exp_pos u
    have h3 : Real.exp u * (u * Real.sin v + v * Real.cos v) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    have h3 : u * (Real.exp u * Real.sin v) + v * (Real.exp u * Real.cos v) =
      Real.exp u * (u * Real.sin v + v * Real.cos v) := by ring
    rw [h3, h2, mul_zero]

lemma trig_pos (m : ℕ) (v : ℝ) (h1 : 2 * π * m < v) (h2 : v < 2 * π * m + π / 2) :
    0 < Real.cos v ∧ 0 < Real.sin v ∧ Real.sin (2 * π * m + π / 2 - v) = Real.cos v := by
  have hc : Real.cos v = Real.cos (v - m * (2 * π)) := (Real.cos_sub_nat_mul_two_pi v m).symm
  have hs : Real.sin v = Real.sin (v - m * (2 * π)) := (Real.sin_sub_nat_mul_two_pi v m).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]; apply Real.cos_pos_of_mem_Ioo; constructor <;> nlinarith [Real.pi_pos]
  · rw [hs]; apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith [Real.pi_pos]
  · rw [hc, show 2 * π * m + π / 2 - v = π / 2 - (v - m * (2 * π)) by ring,
      Real.sin_pi_div_two_sub]

lemma exp5 : (148 : ℝ) < Real.exp 5 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h0 : (0:ℝ) ≤ 2.7182818283 := by norm_num
  calc (148 : ℝ) < 2.7182818283 ^ 5 := by norm_num
    _ ≤ Real.exp 1 ^ 5 := by gcongr

/-- the key bound for any solution -/
lemma elem_bound (m : ℕ) (hm : 1 ≤ m) (v u : ℝ) (h1 : 2 * π * m < v)
    (h2 : v < 2 * π * m + π / 2)
    (he : Real.exp u * (u * Real.cos v - v * Real.sin v) = -(Real.log 2) / 2)
    (hi : u * Real.sin v + v * Real.cos v = 0) :
    v * Real.cos v ≤ 4 + 0.0195 * v := by
  obtain ⟨hcpos, hspos, -⟩ := trig_pos m v h1 h2
  set s := Real.cos v
  set k := Real.sin v
  have hp : s ^ 2 + k ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq v
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hpi := Real.pi_gt_three
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hv6 : 6 < v := by nlinarith
  set E := Real.exp u
  have hEpos : 0 < E := Real.exp_pos u
  have hEv : E * v = Real.log 2 / 2 * k := by
    linear_combination (-k) * he + (E * s) * hi - (E * v) * hp
  -- x = -u
  have hk1 : k ≤ 1 := Real.sin_le_one v
  have hxk : (-u) * k = v * s := by linarith
  have hEx : Real.exp (-u) * E = 1 := by rw [← Real.exp_add]; simp
  -- exp(v s) ≤ v / c, i.e. exp (v s) * log 2 ≤ 2 v
  have key : Real.exp (v * s) * Real.log 2 ≤ 2 * v := by
    by_cases hvs : 1 ≤ v * s
    · have hxu : Real.exp (-u) = Real.exp (v * s) * Real.exp (-u - v * s) := by
        rw [← Real.exp_add]; ring_nf
      have hb : -u - v * s + 1 ≤ Real.exp (-u - v * s) := Real.add_one_le_exp _
      have hxpos : 0 < -u := by nlinarith
      have hfac : 1 ≤ (-u - v * s + 1) * k := by nlinarith
      have hexpvs := Real.exp_pos (v * s)
      have : Real.exp (v * s) ≤ k * Real.exp (-u) := by
        rw [hxu]
        have := mul_le_mul_of_nonneg_left hb (le_of_lt (mul_pos hexpvs hspos))
        nlinarith
      -- k * exp(-u) * log 2 = 2 v
      have h3 : k * Real.exp (-u) * Real.log 2 = 2 * v := by
        have : Real.exp (-u) * (E * v) = v := by rw [← mul_assoc, hEx, one_mul]
        rw [hEv] at this; linarith
      nlinarith
    · push Not at hvs
      have : Real.exp (v * s) < Real.exp 1 := Real.exp_lt_exp.mpr hvs
      have := Real.exp_one_lt_d9
      nlinarith
  have h5 : Real.exp 5 * (v * s - 4) ≤ Real.exp (v * s) := by
    have : Real.exp (v * s) = Real.exp 5 * Real.exp (v * s - 5) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    have := Real.add_one_le_exp (v * s - 5)
    have := Real.exp_pos 5
    nlinarith
  have h148 := exp5
  by_contra hcon
  push Not at hcon
  have hL0 : 0 < Real.log 2 := by linarith
  have A : Real.exp 5 * (v * s - 4) * Real.log 2 ≤ 2 * v := by nlinarith
  have B : 148 * (0.0195 * v) < Real.exp 5 * (v * s - 4) := by
    have : 0.0195 * v < v * s - 4 := by linarith
    have h0 : 0 < 0.0195 * v := by positivity
    nlinarith
  have C : 148 * (0.0195 * v) * 0.6931471803 < Real.exp 5 * (v * s - 4) * Real.log 2 := by
    have h0 : 0 < 148 * (0.0195 * v) := by positivity
    nlinarith
  nlinarith


lemma exists_sol (m : ℕ) (hm : 1 ≤ m) : ∃ v : ℝ, 2 * π * m < v ∧ v < 2 * π * m + π / 2 ∧
    ∃ u : ℝ, ((u : ℂ) + (v : ℂ) * Complex.I) * Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) =
        (-(Real.log 2) / 2 : ℂ) := by
  have hpi := Real.pi_gt_three
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  set a := 2 * π * m + π / 4 with ha
  set b := 2 * π * m + π / 2 with hb
  set h : ℝ → ℝ := fun v => v * Real.exp (-(v * Real.cos v / Real.sin v)) -
    Real.log 2 / 2 * Real.sin v with hh
  have hsin : ∀ x ∈ Set.Icc a b, 0 < Real.sin x := by
    intro x hx
    rw [← Real.sin_sub_nat_mul_two_pi x m]
    apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith [hx.1, hx.2]
  have hcont : ContinuousOn h (Set.Icc a b) := by
    apply ContinuousOn.sub
    · apply ContinuousOn.mul continuousOn_id
      apply ContinuousOn.rexp
      apply ContinuousOn.neg
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro x hx; exact (hsin x hx).ne'
    · fun_prop
  have hab : a ≤ b := by linarith
  have hcb : Real.cos b = 0 := by
    rw [hb, show 2 * π * m + π / 2 = π / 2 + m * (2 * π) by ring, Real.cos_add_nat_mul_two_pi,
      Real.cos_pi_div_two]
  have hsb : Real.sin b = 1 := by
    rw [hb, show 2 * π * m + π / 2 = π / 2 + m * (2 * π) by ring, Real.sin_add_nat_mul_two_pi,
      Real.sin_pi_div_two]
  have hca : Real.cos a = √2 / 2 := by
    rw [ha, show 2 * π * m + π / 4 = π / 4 + m * (2 * π) by ring, Real.cos_add_nat_mul_two_pi,
      Real.cos_pi_div_four]
  have hsa : Real.sin a = √2 / 2 := by
    rw [ha, show 2 * π * m + π / 4 = π / 4 + m * (2 * π) by ring, Real.sin_add_nat_mul_two_pi,
      Real.sin_pi_div_four]
  have hhb : 0 < h b := by
    simp only [hh, hcb, hsb]; simp; nlinarith
  have hha : h a < 0 := by
    have hs2 : (1.41 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2p : 0 < √2 / 2 := by positivity
    simp only [hh, hca, hsa]
    rw [mul_div_assoc, div_self hs2p.ne', mul_one]
    have hpi2 := Real.pi_gt_d2
    have ha7 : 7 < a := by nlinarith
    have he := Real.pow_div_factorial_le_exp a (le_of_lt (by linarith : (0:ℝ) < a)) 3
    have hea : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    have hep := Real.exp_pos (-a)
    norm_num [Nat.factorial] at he
    have h6 : Real.exp (-a) * (a ^ 3 / 6) ≤ 1 := by
      calc Real.exp (-a) * (a ^ 3 / 6) ≤ Real.exp (-a) * Real.exp a := by gcongr
        _ = 1 := hea
    have h7 : a * Real.exp (-a) * a ^ 2 ≤ 6 := by nlinarith
    have h8 : a * Real.exp (-a) * 49 < 6 := by
      have : 0 < a * Real.exp (-a) := by positivity
      nlinarith
    nlinarith
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hab hcont ⟨le_of_lt hha, le_of_lt hhb⟩
  have hvb : v ≠ b := by rintro rfl; linarith
  have hsv := hsin v hv
  refine ⟨v, by linarith [hv.1], lt_of_le_of_ne hv.2 hvb, -(v * Real.cos v / Real.sin v), ?_⟩
  rw [eqn_iff]
  simp only [hh] at hv0
  set E := Real.exp (-(v * Real.cos v / Real.sin v))
  have hp : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  constructor
  · have h1 : (-(v * Real.cos v / Real.sin v)) * Real.cos v - v * Real.sin v =
        -v / Real.sin v := by
      field_simp
      linear_combination (-v) * hp
    rw [h1]
    have h2 : E * (-v / Real.sin v) = -(v * E) / Real.sin v := by ring
    rw [h2, show v * E = Real.log 2 / 2 * Real.sin v by linarith]
    field_simp
  · field_simp; ring

lemma eta_le (m m0 : ℕ) (hm0 : m0 ≤ m) (hm0' : 1 ≤ m0) (σ J ηmax : ℝ)
    (hσ : 0.0195 * (2 * 3.14159 * m0) + 4 ≤ σ * (2 * 3.14159 * m0))
    (hJ : 3.1416 / 2 * σ ≤ J) (hη : σ ≤ ηmax * (1 - J ^ 2 / 6)) (hJ6 : J ^ 2 < 6)
    (v u : ℝ) (h1 : 2 * π * m < v) (h2 : v < 2 * π * m + π / 2)
    (he : Real.exp u * (u * Real.cos v - v * Real.sin v) = -(Real.log 2) / 2)
    (hi : u * Real.sin v + v * Real.cos v = 0) :
    2 * π * m + π / 2 - v ≤ ηmax := by
  have hm : 1 ≤ m := le_trans hm0' hm0
  have hb := elem_bound m hm v u h1 h2 he hi
  obtain ⟨hc, -, hsη⟩ := trig_pos m v h1 h2
  set η := 2 * π * m + π / 2 - v with hηdef
  set s := Real.cos v
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have hm0r : (m0 : ℝ) ≤ m := by exact_mod_cast hm0
  have hm0r' : (1 : ℝ) ≤ m0 := by exact_mod_cast hm0'
  have hW : 2 * 3.14159 * (m0 : ℝ) < v := by nlinarith
  have hη0 : 0 < η := by linarith
  have hη1 : η < π / 2 := by nlinarith
  have hsσ : s ≤ σ := by
    by_contra hcon
    push Not at hcon
    have h3 : (s - 0.0195) * v ≤ 4 := by nlinarith
    have h4 : 4 ≤ (σ - 0.0195) * (2 * 3.14159 * m0) := by nlinarith
    have h5 : 0 ≤ σ - 0.0195 := by
      by_contra h6; push Not at h6; nlinarith
    nlinarith
  have hjor := Real.mul_le_sin (le_of_lt hη0) (le_of_lt hη1)
  rw [hsη] at hjor
  have hηJ : η ≤ J := by
    have : η ≤ π / 2 * σ := by
      have h7 : 2 / π * η * (π / 2) = η := by field_simp
      nlinarith [Real.pi_pos]
    have : 0 ≤ σ := le_trans (le_of_lt hc) hsσ
    nlinarith
  have href := Real.sin_gt_sub_cube hη0
  rw [hsη] at href
  by_contra hcon
  push Not at hcon
  have hJ0 : 0 < 1 - J ^ 2 / 6 := by linarith
  have h8 : η ^ 2 ≤ J ^ 2 := pow_le_pow_left₀ (le_of_lt hη0) hηJ 2
  have h9 : η * η ^ 2 ≤ η * J ^ 2 := mul_le_mul_of_nonneg_left h8 (le_of_lt hη0)
  have h10 : ηmax * (1 - J ^ 2 / 6) < η * (1 - J ^ 2 / 6) :=
    mul_lt_mul_of_pos_right hcon hJ0
  have h11 : η ^ 3 = η * η ^ 2 := by ring
  linarith

lemma branch_bounds (m : ℕ) (hm : 1 ≤ m) (ηmax : ℝ)
    (H : ∀ v u : ℝ, 2 * π * m < v → v < 2 * π * m + π / 2 →
      Real.exp u * (u * Real.cos v - v * Real.sin v) = -(Real.log 2) / 2 →
      u * Real.sin v + v * Real.cos v = 0 → 2 * π * m + π / 2 - v ≤ ηmax) :
    2 * π * m + π / 2 - ηmax ≤ branchImag m ∧ branchImag m < 2 * π * m + π / 2 := by
  obtain ⟨v0, h1, h2, hu⟩ := exists_sol m hm
  unfold branchImag
  constructor
  · apply le_csInf
    · exact ⟨v0, h1, h2, hu⟩
    rintro v ⟨hv1, hv2, u, hu⟩
    rw [eqn_iff] at hu
    have := H v u hv1 hv2 hu.1 hu.2
    linarith
  · apply lt_of_le_of_lt _ h2
    apply csInf_le
    · refine ⟨2 * π * m, ?_⟩
      rintro v ⟨hv1, -, -⟩
      exact le_of_lt hv1
    · exact ⟨h1, h2, hu⟩


lemma zeta_bounds (m m0 : ℕ) (hm0 : m0 ≤ m) (hm0' : 1 ≤ m0) (σ J ηmax Z : ℝ)
    (hσ : 0.0195 * (2 * 3.14159 * m0) + 4 ≤ σ * (2 * 3.14159 * m0))
    (hJ : 3.1416 / 2 * σ ≤ J) (hη : σ ≤ ηmax * (1 - J ^ 2 / 6)) (hJ6 : J ^ 2 < 6)
    (hZ : ηmax ≤ Z * (2 * 3.14159)) :
    0 < ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) ∧ ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) ≤ Z := by
  have hm : 1 ≤ m := le_trans hm0' hm0
  obtain ⟨b1, b2⟩ := branch_bounds m hm ηmax
    (fun v u h1 h2 he hi => eta_le m m0 hm0 hm0' σ J ηmax hσ hJ hη hJ6 v u h1 h2 he hi)
  have hpi1 := Real.pi_gt_d6
  constructor
  · apply div_pos <;> linarith
  · rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ Z := by nlinarith
    nlinarith

lemma zetaA (m : ℕ) (hm : 32 ≤ m) : 0 < ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) ∧ ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) ≤ 0.0063 :=
  zeta_bounds m 32 hm (by norm_num) 0.03941 0.0620 0.0395 0.0063
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma zetaB (m : ℕ) (hm : 5 ≤ m) : 0 < ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) ∧ ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) ≤ 0.0237 :=
  zeta_bounds m 5 hm (by norm_num) 0.1469 0.2308 0.1483 0.0237
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma zetaC (m : ℕ) (hm : 3 ≤ m) : 0 < ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) ∧ ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) ≤ 0.0378 :=
  zeta_bounds m 3 hm (by norm_num) 0.2318 0.3642 0.2371 0.0378
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma zetaD (m : ℕ) (hm : 1 ≤ m) : 0 < ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) ∧ ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) ≤ 0.128 :=
  zeta_bounds m 1 hm (by norm_num) 0.6562 1.0308 0.8 0.128
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma bI_eq (m : ℕ) : branchImag m / (2 * π * Real.log 2) + 1 / 2 =
    ((m : ℝ) + 1 / 4 - ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π))) / Real.log 2 + 1 / 2 := by
  have hpi := Real.pi_pos
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  ring

lemma Q_iff (m : ℕ) (hm : 1 ≤ m) (hz0 : 0 < ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π))) (hz1 : ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) ≤ 0.2) :
    qualifyingIndex m ↔ ∃ M : ℤ, 0 ≤ (m : ℝ) + 2 - M * Real.log 2 ∧
      (m : ℝ) + 2 - M * Real.log 2 < 7 / 4 - 5 / 2 * Real.log 2 + ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) := by
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hL : 0 < Real.log 2 := by linarith
  unfold qualifyingIndex
  rw [bI_eq]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨⌊((m : ℝ) + 2) / Real.log 2⌋, ?_, ?_⟩
    · have := Int.floor_le (((m : ℝ) + 2) / Real.log 2)
      rw [le_div_iff₀ hL] at this
      linarith
    · have h3 := Int.lt_floor_add_one (((m : ℝ) + 1 / 4 - ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π))) / Real.log 2 + 1 / 2)
      have h4 : ⌊((m : ℝ) + 1 / 4 - ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π))) / Real.log 2 + 1 / 2⌋ =
        ⌊((m : ℝ) + 2) / Real.log 2⌋ - 3 := by omega
      rw [h4] at h3
      push_cast at h3
      have h5 : ((m : ℝ) + 1 / 4 - ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π))) / Real.log 2 <
          (⌊((m : ℝ) + 2) / Real.log 2⌋ - 5 / 2 : ℝ) := by linarith
      rw [div_lt_iff₀ hL] at h5
      linarith
  · rintro ⟨M, h1, h2⟩
    refine ⟨hm, ?_⟩
    have e1 : ⌊((m : ℝ) + 2) / Real.log 2⌋ = M := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hL]; linarith
      · rw [div_lt_iff₀ hL]; linarith
    have e2 : ⌊((m : ℝ) + 1 / 4 - ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π))) / Real.log 2 + 1 / 2⌋ = M - 3 := by
      rw [Int.floor_eq_iff]
      push_cast
      have h6 : ((M : ℝ) - 7 / 2) * Real.log 2 ≤ (m : ℝ) + 1 / 4 - ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) := by linarith
      have h7 : (m : ℝ) + 1 / 4 - ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) < ((M : ℝ) - 5 / 2) * Real.log 2 := by linarith
      constructor
      · have : (M : ℝ) - 7 / 2 ≤ ((m : ℝ) + 1 / 4 - ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π))) / Real.log 2 := by
          rw [le_div_iff₀ hL]; linarith
        linarith
      · have : ((m : ℝ) + 1 / 4 - ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π))) / Real.log 2 < (M : ℝ) - 5 / 2 := by
          rw [div_lt_iff₀ hL]; linarith
        linarith
    rw [e1, e2]; ring

lemma notQ (m : ℕ) (hm : 1 ≤ m) (hz0 : 0 < ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π))) (hz1 : ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) ≤ 0.2) (M : ℤ)
    (h1 : 7 / 4 - 5 / 2 * Real.log 2 + ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π)) ≤ (m : ℝ) + 2 - M * Real.log 2)
    (h2 : (m : ℝ) + 2 - M * Real.log 2 < Real.log 2) : ¬ qualifyingIndex m := by
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hL : 0 < Real.log 2 := by linarith
  unfold qualifyingIndex
  rw [bI_eq]
  rintro ⟨-, h⟩
  have e1 : ⌊((m : ℝ) + 2) / Real.log 2⌋ = M := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hL]; linarith
    · rw [div_lt_iff₀ hL]; linarith
  have e2 : ⌊((m : ℝ) + 1 / 4 - ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π))) / Real.log 2 + 1 / 2⌋ = M - 2 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · have : (M : ℝ) - 5 / 2 ≤ ((m : ℝ) + 1 / 4 - ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π))) / Real.log 2 := by
        rw [le_div_iff₀ hL]; linarith
      linarith
    · have : ((m : ℝ) + 1 / 4 - ((2 * π * (m : ℝ) + π / 2 - branchImag m) / (2 * π))) / Real.log 2 < (M : ℝ) - 3 / 2 := by
        rw [div_lt_iff₀ hL]; linarith
      linarith
  rw [e1, e2] at h
  omega

lemma notQ_sh (n : ℕ) (hn : 32 ≤ n) (k : ℕ) (M j : ℤ) (rlo rhi : ℝ)
    (hr1 : rlo ≤ (n : ℝ) + 2 - M * Real.log 2) (hr2 : (n : ℝ) + 2 - M * Real.log 2 < rhi)
    (h1 : 7 / 4 - 5 / 2 * Real.log 2 + 0.0063 ≤ rlo + k - j * Real.log 2)
    (h2 : rhi + k - j * Real.log 2 ≤ Real.log 2) : ¬ qualifyingIndex (n + k) := by
  obtain ⟨z0, z1⟩ := zetaA (n + k) (by omega)
  have hL1 := Real.log_two_gt_d9
  refine notQ (n + k) (by omega) z0 (by linarith) (M + j) ?_ ?_ <;>
    push_cast at z0 z1 ⊢ <;> linarith

set_option maxHeartbeats 1000000 in
lemma small_notQ (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 31) : ¬ qualifyingIndex m := by
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  interval_cases m
  · obtain ⟨z0, z1⟩ := zetaD 1 (by norm_num)
    exact notQ 1 (by norm_num) z0 (by linarith) 4 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaD 2 (by norm_num)
    exact notQ 2 (by norm_num) z0 (by linarith) 5 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaC 3 (by norm_num)
    exact notQ 3 (by norm_num) z0 (by linarith) 7 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaC 4 (by norm_num)
    exact notQ 4 (by norm_num) z0 (by linarith) 8 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 5 (by norm_num)
    exact notQ 5 (by norm_num) z0 (by linarith) 10 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 6 (by norm_num)
    exact notQ 6 (by norm_num) z0 (by linarith) 11 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 7 (by norm_num)
    exact notQ 7 (by norm_num) z0 (by linarith) 12 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 8 (by norm_num)
    exact notQ 8 (by norm_num) z0 (by linarith) 14 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 9 (by norm_num)
    exact notQ 9 (by norm_num) z0 (by linarith) 15 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 10 (by norm_num)
    exact notQ 10 (by norm_num) z0 (by linarith) 17 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 11 (by norm_num)
    exact notQ 11 (by norm_num) z0 (by linarith) 18 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 12 (by norm_num)
    exact notQ 12 (by norm_num) z0 (by linarith) 20 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 13 (by norm_num)
    exact notQ 13 (by norm_num) z0 (by linarith) 21 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 14 (by norm_num)
    exact notQ 14 (by norm_num) z0 (by linarith) 23 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 15 (by norm_num)
    exact notQ 15 (by norm_num) z0 (by linarith) 24 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 16 (by norm_num)
    exact notQ 16 (by norm_num) z0 (by linarith) 25 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 17 (by norm_num)
    exact notQ 17 (by norm_num) z0 (by linarith) 27 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 18 (by norm_num)
    exact notQ 18 (by norm_num) z0 (by linarith) 28 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 19 (by norm_num)
    exact notQ 19 (by norm_num) z0 (by linarith) 30 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 20 (by norm_num)
    exact notQ 20 (by norm_num) z0 (by linarith) 31 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 21 (by norm_num)
    exact notQ 21 (by norm_num) z0 (by linarith) 33 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 22 (by norm_num)
    exact notQ 22 (by norm_num) z0 (by linarith) 34 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 23 (by norm_num)
    exact notQ 23 (by norm_num) z0 (by linarith) 36 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 24 (by norm_num)
    exact notQ 24 (by norm_num) z0 (by linarith) 37 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 25 (by norm_num)
    exact notQ 25 (by norm_num) z0 (by linarith) 38 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 26 (by norm_num)
    exact notQ 26 (by norm_num) z0 (by linarith) 40 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 27 (by norm_num)
    exact notQ 27 (by norm_num) z0 (by linarith) 41 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 28 (by norm_num)
    exact notQ 28 (by norm_num) z0 (by linarith) 43 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 29 (by norm_num)
    exact notQ 29 (by norm_num) z0 (by linarith) 44 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 30 (by norm_num)
    exact notQ 30 (by norm_num) z0 (by linarith) 46 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨z0, z1⟩ := zetaB 31 (by norm_num)
    exact notQ 31 (by norm_num) z0 (by linarith) 47 (by push_cast; linarith) (by push_cast; linarith)

set_option maxHeartbeats 1000000 in
lemma gap (n : ℕ) (hn : 32 ≤ n) (hQ : qualifyingIndex n) :
    ∃ g : ℕ, (g = 9 ∨ g = 52 ∨ g = 61) ∧ qualifyingIndex (n + g) ∧
      ∀ k, 0 < k → k < g → ¬ qualifyingIndex (n + k) := by
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  obtain ⟨zn0, zn1⟩ := zetaA n hn
  obtain ⟨M, hM1, hM2⟩ := (Q_iff n (by omega) zn0 (by linarith)).mp hQ
  have hM2z : (n : ℝ) + 2 - M * Real.log 2 < 7 / 4 - 5 / 2 * Real.log 2 + 0.0063 := by linarith
  by_cases hc : 13 * Real.log 2 - 9 ≤ (n : ℝ) + 2 - M * Real.log 2
  · have hM1' := hc
    have hM2' := hM2z
    refine ⟨9, Or.inl rfl, ?_, ?_⟩
    · obtain ⟨z0, z1⟩ := zetaA (n + 9) (by omega)
      refine (Q_iff (n + 9) (by omega) z0 (by linarith)).mpr ⟨M + 13, ?_, ?_⟩ <;> push_cast at z0 z1 ⊢ <;> linarith
    have q1 : ¬ qualifyingIndex (n + 1) :=
      notQ_sh n hn 1 M 1 (13 * Real.log 2 - 9) (7 / 4 - 5 / 2 * Real.log 2 + 0.0063) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q2 : ¬ qualifyingIndex (n + 2) :=
      notQ_sh n hn 2 M 2 (13 * Real.log 2 - 9) (7 / 4 - 5 / 2 * Real.log 2 + 0.0063) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q3 : ¬ qualifyingIndex (n + 3) :=
      notQ_sh n hn 3 M 4 (13 * Real.log 2 - 9) (7 / 4 - 5 / 2 * Real.log 2 + 0.0063) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q4 : ¬ qualifyingIndex (n + 4) :=
      notQ_sh n hn 4 M 5 (13 * Real.log 2 - 9) (7 / 4 - 5 / 2 * Real.log 2 + 0.0063) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q5 : ¬ qualifyingIndex (n + 5) :=
      notQ_sh n hn 5 M 7 (13 * Real.log 2 - 9) (7 / 4 - 5 / 2 * Real.log 2 + 0.0063) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q6 : ¬ qualifyingIndex (n + 6) :=
      notQ_sh n hn 6 M 8 (13 * Real.log 2 - 9) (7 / 4 - 5 / 2 * Real.log 2 + 0.0063) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q7 : ¬ qualifyingIndex (n + 7) :=
      notQ_sh n hn 7 M 10 (13 * Real.log 2 - 9) (7 / 4 - 5 / 2 * Real.log 2 + 0.0063) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q8 : ¬ qualifyingIndex (n + 8) :=
      notQ_sh n hn 8 M 11 (13 * Real.log 2 - 9) (7 / 4 - 5 / 2 * Real.log 2 + 0.0063) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    intro k hk0 hk
    interval_cases k <;> assumption
  · push Not at hc
    have hM1' := hM1
    have hM2' := hc
    have q1 : ¬ qualifyingIndex (n + 1) :=
      notQ_sh n hn 1 M 1 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q2 : ¬ qualifyingIndex (n + 2) :=
      notQ_sh n hn 2 M 2 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q3 : ¬ qualifyingIndex (n + 3) :=
      notQ_sh n hn 3 M 4 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q4 : ¬ qualifyingIndex (n + 4) :=
      notQ_sh n hn 4 M 5 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q5 : ¬ qualifyingIndex (n + 5) :=
      notQ_sh n hn 5 M 7 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q6 : ¬ qualifyingIndex (n + 6) :=
      notQ_sh n hn 6 M 8 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q7 : ¬ qualifyingIndex (n + 7) :=
      notQ_sh n hn 7 M 10 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q8 : ¬ qualifyingIndex (n + 8) :=
      notQ_sh n hn 8 M 11 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q9 : ¬ qualifyingIndex (n + 9) :=
      notQ_sh n hn 9 M 12 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q10 : ¬ qualifyingIndex (n + 10) :=
      notQ_sh n hn 10 M 14 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q11 : ¬ qualifyingIndex (n + 11) :=
      notQ_sh n hn 11 M 15 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q12 : ¬ qualifyingIndex (n + 12) :=
      notQ_sh n hn 12 M 17 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q13 : ¬ qualifyingIndex (n + 13) :=
      notQ_sh n hn 13 M 18 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q14 : ¬ qualifyingIndex (n + 14) :=
      notQ_sh n hn 14 M 20 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q15 : ¬ qualifyingIndex (n + 15) :=
      notQ_sh n hn 15 M 21 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q16 : ¬ qualifyingIndex (n + 16) :=
      notQ_sh n hn 16 M 23 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q17 : ¬ qualifyingIndex (n + 17) :=
      notQ_sh n hn 17 M 24 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q18 : ¬ qualifyingIndex (n + 18) :=
      notQ_sh n hn 18 M 25 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q19 : ¬ qualifyingIndex (n + 19) :=
      notQ_sh n hn 19 M 27 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q20 : ¬ qualifyingIndex (n + 20) :=
      notQ_sh n hn 20 M 28 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q21 : ¬ qualifyingIndex (n + 21) :=
      notQ_sh n hn 21 M 30 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q22 : ¬ qualifyingIndex (n + 22) :=
      notQ_sh n hn 22 M 31 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q23 : ¬ qualifyingIndex (n + 23) :=
      notQ_sh n hn 23 M 33 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q24 : ¬ qualifyingIndex (n + 24) :=
      notQ_sh n hn 24 M 34 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q25 : ¬ qualifyingIndex (n + 25) :=
      notQ_sh n hn 25 M 36 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q26 : ¬ qualifyingIndex (n + 26) :=
      notQ_sh n hn 26 M 37 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q27 : ¬ qualifyingIndex (n + 27) :=
      notQ_sh n hn 27 M 38 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q28 : ¬ qualifyingIndex (n + 28) :=
      notQ_sh n hn 28 M 40 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q29 : ¬ qualifyingIndex (n + 29) :=
      notQ_sh n hn 29 M 41 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q30 : ¬ qualifyingIndex (n + 30) :=
      notQ_sh n hn 30 M 43 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q31 : ¬ qualifyingIndex (n + 31) :=
      notQ_sh n hn 31 M 44 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q32 : ¬ qualifyingIndex (n + 32) :=
      notQ_sh n hn 32 M 46 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q33 : ¬ qualifyingIndex (n + 33) :=
      notQ_sh n hn 33 M 47 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q34 : ¬ qualifyingIndex (n + 34) :=
      notQ_sh n hn 34 M 49 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q35 : ¬ qualifyingIndex (n + 35) :=
      notQ_sh n hn 35 M 50 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q36 : ¬ qualifyingIndex (n + 36) :=
      notQ_sh n hn 36 M 51 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q37 : ¬ qualifyingIndex (n + 37) :=
      notQ_sh n hn 37 M 53 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q38 : ¬ qualifyingIndex (n + 38) :=
      notQ_sh n hn 38 M 54 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q39 : ¬ qualifyingIndex (n + 39) :=
      notQ_sh n hn 39 M 56 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q40 : ¬ qualifyingIndex (n + 40) :=
      notQ_sh n hn 40 M 57 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q41 : ¬ qualifyingIndex (n + 41) :=
      notQ_sh n hn 41 M 59 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q42 : ¬ qualifyingIndex (n + 42) :=
      notQ_sh n hn 42 M 60 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q43 : ¬ qualifyingIndex (n + 43) :=
      notQ_sh n hn 43 M 62 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q44 : ¬ qualifyingIndex (n + 44) :=
      notQ_sh n hn 44 M 63 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q45 : ¬ qualifyingIndex (n + 45) :=
      notQ_sh n hn 45 M 64 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q46 : ¬ qualifyingIndex (n + 46) :=
      notQ_sh n hn 46 M 66 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q47 : ¬ qualifyingIndex (n + 47) :=
      notQ_sh n hn 47 M 67 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q48 : ¬ qualifyingIndex (n + 48) :=
      notQ_sh n hn 48 M 69 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q49 : ¬ qualifyingIndex (n + 49) :=
      notQ_sh n hn 49 M 70 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q50 : ¬ qualifyingIndex (n + 50) :=
      notQ_sh n hn 50 M 72 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q51 : ¬ qualifyingIndex (n + 51) :=
      notQ_sh n hn 51 M 73 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q53 : ¬ qualifyingIndex (n + 53) :=
      notQ_sh n hn 53 M 76 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q54 : ¬ qualifyingIndex (n + 54) :=
      notQ_sh n hn 54 M 77 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q55 : ¬ qualifyingIndex (n + 55) :=
      notQ_sh n hn 55 M 79 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q56 : ¬ qualifyingIndex (n + 56) :=
      notQ_sh n hn 56 M 80 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q57 : ¬ qualifyingIndex (n + 57) :=
      notQ_sh n hn 57 M 82 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q58 : ¬ qualifyingIndex (n + 58) :=
      notQ_sh n hn 58 M 83 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q59 : ¬ qualifyingIndex (n + 59) :=
      notQ_sh n hn 59 M 85 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    have q60 : ¬ qualifyingIndex (n + 60) :=
      notQ_sh n hn 60 M 86 0 (13 * Real.log 2 - 9) hM1' hM2' (by norm_num; linarith only [hL1, hL2]) (by norm_num; linarith only [hL1, hL2])
    by_cases h52 : qualifyingIndex (n + 52)
    · refine ⟨52, Or.inr (Or.inl rfl), h52, ?_⟩
      intro k hk0 hk
      interval_cases k <;> assumption
    · refine ⟨61, Or.inr (Or.inr rfl), ?_, ?_⟩
      · obtain ⟨z0, z1⟩ := zetaA (n + 61) (by omega)
        refine (Q_iff (n + 61) (by omega) z0 (by linarith)).mpr ⟨M + 88, ?_, ?_⟩ <;> push_cast at z0 z1 ⊢ <;> linarith
      · intro k hk0 hk
        interval_cases k <;> assumption

lemma Q_ge (n : ℕ) (hQ : qualifyingIndex n) : 32 ≤ n := by
  by_contra h
  push Not at h
  have h1 : 1 ≤ n := hQ.1
  exact small_notQ n h1 (by omega) hQ

lemma Q50 : qualifyingIndex 50 := by
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  obtain ⟨z0, z1⟩ := zetaA 50 (by norm_num)
  refine (Q_iff 50 (by norm_num) z0 (by linarith)).mpr ⟨75, ?_, ?_⟩ <;> push_cast at z0 z1 ⊢ <;> linarith

lemma Q_inf : (Set.ofPred qualifyingIndex).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  induction a with
  | zero => exact ⟨50, Q50, by norm_num⟩
  | succ a ih =>
    obtain ⟨b, hb, hab⟩ := ih
    rcases Nat.lt_or_ge (a + 1) b with h | h
    · exact ⟨b, hb, h⟩
    · obtain ⟨g, hg, hQg, -⟩ := gap b (Q_ge b hb) hb
      refine ⟨b + g, hQg, ?_⟩
      rcases hg with rfl | rfl | rfl <;> omega

theorem main' : ∀ n : ℕ, 1 ≤ n →
    a172468 (n + 1) - a172468 n = 9 ∨
    a172468 (n + 1) - a172468 n = 52 ∨
    a172468 (n + 1) - a172468 n = 61 := by
  intro n hn
  unfold a172468
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set x := Nat.nth qualifyingIndex p
  have hx : qualifyingIndex x := Nat.nth_mem_of_infinite Q_inf p
  have hy : qualifyingIndex (Nat.nth qualifyingIndex (p + 1)) := Nat.nth_mem_of_infinite Q_inf _
  have hxy : x < Nat.nth qualifyingIndex (p + 1) := (Nat.nth_lt_nth Q_inf).mpr (by omega)
  obtain ⟨g, hg, hQg, hno⟩ := gap x (Q_ge x hx) hx
  have heq : Nat.nth qualifyingIndex (p + 1) = x + g := by
    rcases Nat.lt_trichotomy (Nat.nth qualifyingIndex (p + 1)) (x + g) with h | h | h
    · exfalso
      have := hno (Nat.nth qualifyingIndex (p + 1) - x) (by omega) (by omega)
      rw [show x + (Nat.nth qualifyingIndex (p + 1) - x) = Nat.nth qualifyingIndex (p + 1) by
        omega] at this
      exact this hy
    · exact h
    · exfalso
      have := Nat.le_nth_of_lt_nth_succ h hQg
      rcases hg with rfl | rfl | rfl <;> omega
  rw [heq]
  rcases hg with rfl | rfl | rfl <;> simp

end A172470P

theorem OMA.solution : type_of% @OMA.S_oeis_a172470.main := by
  exact A172470P.main'
