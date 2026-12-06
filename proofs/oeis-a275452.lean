import OMAStatements.S_oeis_a275452

namespace OMA.A275452Aux

section OneD

open PowerSeries

noncomputable def uu : ℚ⟦X⟧ := 3 - 3 * X + X ^ 2
noncomputable def ss : ℚ⟦X⟧ := X * uu

lemma cc_uu : constantCoeff uu = 3 := by
  simp [uu, map_ofNat]

lemma uu_mul_inv : uu * uu⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [cc_uu]; norm_num)

lemma d_ss : d⁄dX ℚ ss = uu + X * d⁄dX ℚ uu := by
  simp only [ss, Derivation.leibniz, derivative_X, smul_eq_mul]
  ring

lemma L1 (j : ℕ) : coeff j (d⁄dX ℚ ss * uu⁻¹ ^ (j + 1)) = if j = 0 then 1 else 0 := by
  rcases j with _ | k
  · simp only [zero_add, pow_one, if_true]
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, d_ss, map_add, map_mul, cc_uu,
      PowerSeries.constantCoeff_inv, cc_uu]
    simp
  · simp only [Nat.succ_ne_zero, if_false]
    have h1 : d⁄dX ℚ ss * uu⁻¹ ^ (k + 1 + 1) = uu⁻¹ ^ (k + 1) + X * (d⁄dX ℚ uu * uu⁻¹ ^ (k + 2)) := by
      rw [d_ss]
      have := uu_mul_inv
      calc (uu + X * d⁄dX ℚ uu) * uu⁻¹ ^ (k + 1 + 1)
          = (uu * uu⁻¹) * uu⁻¹ ^ (k + 1) + X * (d⁄dX ℚ uu * uu⁻¹ ^ (k + 2)) := by ring
        _ = _ := by rw [this, one_mul]
    have h2 : d⁄dX ℚ (uu⁻¹ ^ (k + 1)) = -((k : ℚ⟦X⟧) + 1) * (d⁄dX ℚ uu * uu⁻¹ ^ (k + 2)) := by
      rw [Derivation.leibniz_pow, derivative_inv']
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring
    rw [h1, map_add, coeff_succ_X_mul]
    have h3 := coeff_derivative (uu⁻¹ ^ (k + 1)) k
    rw [h2] at h3
    have h4 : coeff k (-((k : ℚ⟦X⟧) + 1) * (d⁄dX ℚ uu * uu⁻¹ ^ (k + 2))) =
        -((k : ℚ) + 1) * coeff k (d⁄dX ℚ uu * uu⁻¹ ^ (k + 2)) := by
      have : -((k : ℚ⟦X⟧) + 1) = C (-((k : ℚ) + 1)) := by simp
      rw [this, coeff_C_mul]
    rw [h4] at h3
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    have : coeff k (d⁄dX ℚ uu * uu⁻¹ ^ (k + 2)) = - coeff (k + 1) (uu⁻¹ ^ (k + 1)) := by
      apply mul_left_cancel₀ hk
      linear_combination -h3
    rw [this]; ring


lemma hs : HasSubst ss := HasSubst.of_constantCoeff_zero' (by simp [ss])

lemma ss_pow_mul (d m : ℕ) (h : d ≤ m) :
    ss ^ d * (d⁄dX ℚ ss * uu⁻¹ ^ (m + 1)) = X ^ d * (d⁄dX ℚ ss * uu⁻¹ ^ (m - d + 1)) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  nth_rw 1 [ss]
  rw [mul_pow]
  have : (uu * uu⁻¹) ^ d = 1 := by rw [uu_mul_inv, one_pow]
  calc X ^ d * uu ^ d * (d⁄dX ℚ ss * uu⁻¹ ^ (d + e + 1))
      = X ^ d * ((uu * uu⁻¹) ^ d * (d⁄dX ℚ ss * uu⁻¹ ^ (e + 1))) := by ring
    _ = _ := by rw [this, one_mul]

lemma L2 (F : ℚ⟦X⟧) (m : ℕ) :
    coeff m (F.subst ss * (d⁄dX ℚ ss * uu⁻¹ ^ (m + 1))) = coeff m F := by
  set W := d⁄dX ℚ ss * uu⁻¹ ^ (m + 1)
  have hF := eq_X_pow_mul_shift_add_trunc (m + 1) F
  set R := mk fun i ↦ coeff (i + (m + 1)) F
  conv_lhs => rw [hF]
  rw [subst_add hs, subst_mul hs, subst_pow hs, subst_X hs, subst_coe hs,
    Polynomial.aeval_eq_sum_range' (natDegree_trunc_lt F m), add_mul, map_add]
  have e1 : coeff m (ss ^ (m + 1) * R.subst ss * W) = 0 := by
    rw [ss, mul_pow, mul_assoc, mul_assoc, coeff_X_pow_mul']
    simp
  rw [e1, zero_add, Finset.sum_mul, map_sum]
  rw [Finset.sum_eq_single m]
  · rw [coeff_trunc, if_pos (by omega), smul_mul_assoc, coeff_smul, ss_pow_mul m m le_rfl,
      coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, L1 0, if_pos rfl, smul_eq_mul,
      mul_one]
  · intro b hb hbm
    have hb' : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [smul_mul_assoc, coeff_smul, ss_pow_mul b m hb', coeff_X_pow_mul', if_pos hb', L1,
      if_neg (by omega), smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h


noncomputable def fF (n : ℕ) : ℚ⟦X⟧ :=
  mk fun k => (ascPochhammer ℚ k).eval ((n : ℚ) + 1 / 3) / (k.factorial : ℚ)

lemma ode (n : ℕ) : (1 - X) * d⁄dX ℚ (fF n) = C ((n : ℚ) + 1 / 3) * fF n := by
  ext k
  rcases k with _ | k
  · simp only [sub_mul, one_mul, map_sub,
      coeff_zero_X_mul, sub_zero, coeff_derivative, coeff_C_mul, fF, coeff_mk]
    simp
  · rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_derivative, coeff_derivative,
      coeff_C_mul]
    simp only [fF, coeff_mk]
    rw [ascPochhammer_succ_eval (k + 1), Nat.factorial_succ (k + 1)]
    push_cast
    field_simp
    ring

lemma d_ss' : d⁄dX ℚ ss = 3 * (1 - X) ^ 2 := by
  rw [d_ss]
  have h3 : d⁄dX ℚ (3 : ℚ⟦X⟧) = 0 := by rw [← map_ofNat C 3]; exact derivative_C
  simp [uu, Derivation.leibniz_pow, h3]
  ring


lemma oneX_ne : (1 - X : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp at this

lemma cc_sub_ss (F : ℚ⟦X⟧) : constantCoeff (F.subst ss) = constantCoeff F := by
  have e : F = (F - C (constantCoeff F)) + C (constantCoeff F) := by ring
  conv_lhs => rw [e]
  have h0 : constantCoeff (subst ss (F - C (constantCoeff F))) = 0 :=
    constantCoeff_subst_eq_zero (by simp [ss]; left; exact MvPowerSeries.constantCoeff_X ()) _
      (by simp)
  rw [subst_add hs, map_add, h0, subst_C, zero_add]
  exact MvPowerSeries.constantCoeff_C _

lemma Gsub (n : ℕ) : (fF n).subst ss * (1 - X) ^ (3 * n + 1) = 1 := by
  set G := (fF n).subst ss with hG
  have h2 : (1 - ss) * (d⁄dX ℚ (fF n)).subst ss = C ((n : ℚ) + 1 / 3) * G := by
    have := congrArg (substAlgHom hs) (ode n)
    simp only [map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at this
    rw [this, subst_C]
    rfl
  have h1 : 1 - ss = (1 - X) ^ 3 := by simp only [ss, uu]; ring
  have h3 : d⁄dX ℚ G = (d⁄dX ℚ (fF n)).subst ss * (3 * (1 - X) ^ 2) := by
    rw [hG, derivative_subst hs, d_ss']
  have h4 : (1 - X) ^ 2 * ((1 - X) * d⁄dX ℚ G - C (3 * ((n : ℚ) + 1 / 3)) * G) = 0 := by
    rw [h1] at h2
    rw [h3, map_mul]
    have : C (3 : ℚ) = (3 : ℚ⟦X⟧) := map_ofNat C 3
    rw [this]
    linear_combination 3 * (1 - X) ^ 2 * h2
  have h5 : (1 - X) * d⁄dX ℚ G = C (3 * ((n : ℚ) + 1 / 3)) * G := by
    have := (mul_eq_zero.mp h4).resolve_left (pow_ne_zero _ oneX_ne)
    exact sub_eq_zero.mp this
  have h6 : C (3 * ((n : ℚ) + 1 / 3)) = ((3 * n + 1 : ℕ) : ℚ⟦X⟧) := by
    rw [← map_natCast C]; congr 1; push_cast; ring
  rw [h6] at h5
  set H := G * (1 - X) ^ (3 * n + 1) with hH
  have hd1 : d⁄dX ℚ (1 - X : ℚ⟦X⟧) = -1 := by simp
  have h7 : (1 - X) * d⁄dX ℚ H = 0 := by
    rw [hH, Derivation.leibniz, Derivation.leibniz_pow, hd1, Nat.add_sub_cancel]
    simp only [smul_eq_mul, nsmul_eq_mul]
    linear_combination (1 - X) ^ (3 * n + 1) * h5
  have h8 : d⁄dX ℚ H = 0 := (mul_eq_zero.mp h7).resolve_left oneX_ne
  ext k
  rcases k with _ | k
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hH, map_mul, hG,
      cc_sub_ss]
    simp [fF]
  · have := coeff_derivative H k
    rw [h8, map_zero] at this
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [coeff_one, if_neg (Nat.succ_ne_zero k)]
    exact (mul_eq_zero.mp this.symm).resolve_right hk


noncomputable def Pt : ℚ⟦X⟧ := 3 * (1 - X) ^ 4 * uu
noncomputable def At : ℚ⟦X⟧ := uu ^ 2 * (1 - X) ^ 3
noncomputable def Bt : ℚ⟦X⟧ := uu⁻¹ ^ 2 * (1 - X)⁻¹ ^ 3

lemma oneX_mul_inv : (1 - X : ℚ⟦X⟧) * (1 - X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

lemma At_mul_Bt : At * Bt = 1 := by
  have h1 := oneX_mul_inv
  have h2 := uu_mul_inv
  simp only [At, Bt]
  calc uu ^ 2 * (1 - X) ^ 3 * (uu⁻¹ ^ 2 * (1 - X)⁻¹ ^ 3)
      = (uu * uu⁻¹) ^ 2 * ((1 - X) * (1 - X)⁻¹) ^ 3 := by ring
    _ = 1 := by rw [h1, h2]; ring

lemma oneD (n : ℕ) : coeff (2 * n) (C ((27 : ℚ) ^ n) * (Pt * Bt ^ (n + 1))) =
    (27 : ℚ) ^ n * ((ascPochhammer ℚ (2 * n)).eval ((n : ℚ) + 1 / 3) / ((2 * n).factorial : ℚ)) := by
  rw [coeff_C_mul]
  congr 1
  have hA := oneX_mul_inv
  have hU := uu_mul_inv
  have hG : (fF n).subst ss = (1 - X)⁻¹ ^ (3 * n + 1) := by
    calc (fF n).subst ss = (fF n).subst ss * ((1 - X) * (1 - X)⁻¹) ^ (3 * n + 1) := by
          rw [hA, one_pow, mul_one]
      _ = ((fF n).subst ss * (1 - X) ^ (3 * n + 1)) * (1 - X)⁻¹ ^ (3 * n + 1) := by
          rw [mul_pow, mul_assoc]
      _ = _ := by rw [Gsub, one_mul]
  have key : Pt * Bt ^ (n + 1) = (fF n).subst ss * (d⁄dX ℚ ss * uu⁻¹ ^ (2 * n + 1)) := by
    rw [hG, d_ss']
    simp only [Pt, Bt]
    linear_combination (3 * (1 - X) ^ 2 * uu⁻¹ ^ (2 * n + 1) * (1 - X)⁻¹ ^ (3 * n + 1)) *
      (((1 - X) * (1 - X)⁻¹ + 1) * (uu * uu⁻¹) * hA + hU)
  rw [key, L2]
  simp [fF]


end OneD

section TwoD

open MvPowerSeries

lemma coeff_XX_pow (n d : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 => n)
      ((X 0 + X 1 : MvPowerSeries (Fin 2) ℚ) ^ d) =
      if d = 2 * n then ((2 * n).choose n : ℚ) else 0 := by
  rw [add_pow, map_sum]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 => n)
        ((X 0 : MvPowerSeries (Fin 2) ℚ) ^ k * X 1 ^ (d - k) * (d.choose k : MvPowerSeries (Fin 2) ℚ))
      = if k = n ∧ d - k = n then (d.choose k : ℚ) else 0 := by
    intro k _
    rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, ← map_natCast (C (σ := Fin 2) (R := ℚ)),
      coeff_mul_C, coeff_monomial]
    have : (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 => n) =
        Finsupp.single 0 k + Finsupp.single 1 (d - k) ↔ (k = n ∧ d - k = n) := by
      constructor
      · intro h
        have h0 := congrArg (fun f => f 0) h
        have h1 := congrArg (fun f => f 1) h
        simp at h0 h1
        omega
      · rintro ⟨rfl, h⟩
        ext i; fin_cases i <;> simp [h]
    by_cases hk : k = n ∧ d - k = n
    · rw [if_pos (this.mpr hk), if_pos hk]; simp
    · rw [if_neg (fun h => hk (this.mp h)), if_neg hk, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hd
  · rw [Finset.sum_eq_single n]
    · rw [if_pos ⟨rfl, by omega⟩, hd]
    · intro b _ hb; rw [if_neg (fun h => hb h.1)]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · apply Finset.sum_eq_zero
    intro k _
    rw [if_neg (fun h => hd (by omega))]

lemma hXX : PowerSeries.HasSubst (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by simp)

lemma C2 (g : PowerSeries ℚ) (n : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 => n)
      (g.subst (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ)) =
      ((2 * n).choose n : ℚ) * PowerSeries.coeff (2 * n) g := by
  rw [PowerSeries.coeff_subst hXX]
  simp_rw [coeff_XX_pow]
  rw [finsum_eq_single _ (2 * n)]
  · rw [if_pos rfl, smul_eq_mul, mul_comm]
  · intro d hd; rw [if_neg hd, smul_zero]


end TwoD

lemma asc3 (n : ℕ) : (ascPochhammer ℚ (3 * n)).eval (1 / 3 : ℚ) =
    27 ^ n * ((ascPochhammer ℚ n).eval (1 / 9 : ℚ) * (ascPochhammer ℚ n).eval (4 / 9 : ℚ) *
      (ascPochhammer ℚ n).eval (7 / 9 : ℚ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    ring

lemma asc_split (n : ℕ) : (ascPochhammer ℚ (3 * n)).eval (1 / 3 : ℚ) =
    (ascPochhammer ℚ n).eval (1 / 3 : ℚ) * (ascPochhammer ℚ (2 * n)).eval ((n : ℚ) + 1 / 3) := by
  rw [show 3 * n = n + 2 * n by ring, ← ascPochhammer_mul, Polynomial.eval_mul,
    Polynomial.eval_comp]
  simp [add_comm]

lemma final (n : ℕ) (a : ℕ → ℚ)
    (ha : a n = 729 ^ n * (ascPochhammer ℚ n).eval (1 / 9 : ℚ) * (ascPochhammer ℚ n).eval (4 / 9 : ℚ) *
    (ascPochhammer ℚ n).eval (7 / 9 : ℚ) /
    ((ascPochhammer ℚ n).eval (1 / 3 : ℚ) * (n.factorial : ℚ) ^ 2)) :
    ((2 * n).choose n : ℚ) * ((27 : ℚ) ^ n *
      ((ascPochhammer ℚ (2 * n)).eval ((n : ℚ) + 1 / 3) / ((2 * n).factorial : ℚ))) = a n := by
  rw [ha]
  have h3 : (ascPochhammer ℚ n).eval (1 / 3 : ℚ) ≠ 0 := (ascPochhammer_pos n _ (by norm_num)).ne'
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hf2 : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
  have hc : ((2 * n).choose n : ℚ) * (n.factorial : ℚ) ^ 2 = ((2 * n).factorial : ℚ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    rw [← this]; push_cast; ring
  have key := asc3 n
  rw [asc_split] at key
  rw [show (729 : ℚ) ^ n = 27 ^ n * 27 ^ n by rw [← mul_pow]; norm_num]
  rw [← hc]
  set E := (ascPochhammer ℚ (2 * n)).eval ((n : ℚ) + 1 / 3)
  set A3 := (ascPochhammer ℚ n).eval (1 / 3 : ℚ)
  set A1 := (ascPochhammer ℚ n).eval (1 / 9 : ℚ)
  set A4 := (ascPochhammer ℚ n).eval (4 / 9 : ℚ)
  set A7 := (ascPochhammer ℚ n).eval (7 / 9 : ℚ)
  set c := ((2 * n).choose n : ℚ)
  set F := (n.factorial : ℚ)
  have hc0 : c ≠ 0 := by rintro h; rw [h, zero_mul] at hc; exact hf2 hc.symm
  field_simp
  linear_combination key

section Main

open MvPowerSeries

noncomputable def Tm : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1 + MvPolynomial.X 2
noncomputable def Pm : MvPolynomial (Fin 3) ℚ := 3 * (1 - Tm) ^ 4 * (3 - 3 * Tm + Tm ^ 2)
noncomputable def Qm : MvPolynomial (Fin 3) ℚ :=
  (3 - 3 * Tm + Tm ^ 2) ^ 2 * (1 - Tm) ^ 3 - 27 * MvPolynomial.X 0

lemma Qm_cc : MvPolynomial.constantCoeff Qm ≠ 0 := by
  simp [Qm, Tm, map_ofNat]

lemma hexp (n : ℕ) : (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => n) =
    Finsupp.cons n (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 => n) := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp

lemma eX1 : finSuccEquiv ℚ 2 (X 1) = PowerSeries.C (X 0) := finSuccEquiv_X_succ (0 : Fin 2)
lemma eX2 : finSuccEquiv ℚ 2 (X 2) = PowerSeries.C (X 1) := finSuccEquiv_X_succ (1 : Fin 2)

lemma ψX : PowerSeries.substAlgHom hXX (PowerSeries.X : PowerSeries ℚ) = (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ) :=
  PowerSeries.substAlgHom_X hXX

noncomputable def φm : MvPolynomial (Fin 3) ℚ →+* PowerSeries (MvPowerSeries (Fin 2) ℚ) :=
  (finSuccEquiv ℚ 2 : MvPowerSeries (Fin 3) ℚ →+* PowerSeries (MvPowerSeries (Fin 2) ℚ)).comp
    MvPolynomial.coeToMvPowerSeries.ringHom

lemma φm_apply (p : MvPolynomial (Fin 3) ℚ) :
    finSuccEquiv ℚ 2 (p : MvPowerSeries (Fin 3) ℚ) = φm p := rfl

lemma φX0 : φm (MvPolynomial.X 0) = PowerSeries.X := by
  simp [φm, MvPolynomial.coe_X]
lemma φX1 : φm (MvPolynomial.X 1) = PowerSeries.C (X 0) := by
  simp only [φm, RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_X]
  exact eX1
lemma φX2 : φm (MvPolynomial.X 2) = PowerSeries.C (X 1) := by
  simp only [φm, RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_X]
  exact eX2

lemma hP : finSuccEquiv ℚ 2 (Pm : MvPowerSeries (Fin 3) ℚ) =
    PowerSeries.C (PowerSeries.substAlgHom hXX Pt) := by
  rw [φm_apply]
  simp [Pm, Tm, Pt, uu, φX1, φX2, ψX, map_ofNat]

lemma hQ : finSuccEquiv ℚ 2 (Qm : MvPowerSeries (Fin 3) ℚ) =
    PowerSeries.C (PowerSeries.substAlgHom hXX At) - 27 * PowerSeries.X := by
  rw [φm_apply]
  simp [Qm, Tm, At, uu, φX0, φX1, φX2, ψX, map_ofNat]


lemma ψAB : PowerSeries.substAlgHom hXX At * PowerSeries.substAlgHom hXX Bt = 1 := by
  rw [← map_mul, At_mul_Bt, map_one]

noncomputable def Kser : PowerSeries (MvPowerSeries (Fin 2) ℚ) :=
  PowerSeries.mk fun c => (27 : MvPowerSeries (Fin 2) ℚ) ^ c *
    (PowerSeries.substAlgHom hXX Bt) ^ (c + 1)

lemma hQK : finSuccEquiv ℚ 2 (Qm : MvPowerSeries (Fin 3) ℚ) * Kser = 1 := by
  rw [hQ]
  have hAB := ψAB
  set a := PowerSeries.substAlgHom hXX At
  set b := PowerSeries.substAlgHom hXX Bt
  have h27 : (27 : PowerSeries (MvPowerSeries (Fin 2) ℚ)) = PowerSeries.C 27 := (map_ofNat _ 27).symm
  refine PowerSeries.ext fun c => ?_
  rw [sub_mul, h27, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  rcases c with _ | c
  · rw [PowerSeries.coeff_zero_X_mul]
    simp [Kser]
    exact hAB
  · rw [PowerSeries.coeff_succ_X_mul]
    simp only [Kser, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false]
    linear_combination (27 : MvPowerSeries (Fin 2) ℚ) ^ (c + 1) * b ^ (c + 1) * hAB

lemma hQinv : finSuccEquiv ℚ 2 ((Qm : MvPowerSeries (Fin 3) ℚ)⁻¹) = Kser := by
  have hc : MvPowerSeries.constantCoeff (Qm : MvPowerSeries (Fin 3) ℚ) ≠ 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
    exact Qm_cc
  have h1 : (Qm : MvPowerSeries (Fin 3) ℚ)⁻¹ * (Qm : MvPowerSeries (Fin 3) ℚ) = 1 :=
    MvPowerSeries.inv_mul_cancel _ hc
  calc finSuccEquiv ℚ 2 ((Qm : MvPowerSeries (Fin 3) ℚ)⁻¹)
      = finSuccEquiv ℚ 2 ((Qm : MvPowerSeries (Fin 3) ℚ)⁻¹) *
          (finSuccEquiv ℚ 2 (Qm : MvPowerSeries (Fin 3) ℚ) * Kser) := by rw [hQK, mul_one]
    _ = finSuccEquiv ℚ 2 ((Qm : MvPowerSeries (Fin 3) ℚ)⁻¹ * (Qm : MvPowerSeries (Fin 3) ℚ)) *
          Kser := by rw [map_mul, mul_assoc]
    _ = Kser := by rw [h1, map_one, one_mul]

lemma diag (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => n)
      ((Pm : MvPowerSeries (Fin 3) ℚ) * (Qm : MvPowerSeries (Fin 3) ℚ)⁻¹) =
      OMA.S_oeis_a275452.a n := by
  rw [hexp, ← coeff_coeff_finSuccEquiv, map_mul, hP, hQinv, Kser, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk]
  have h : PowerSeries.substAlgHom hXX Pt *
      ((27 : MvPowerSeries (Fin 2) ℚ) ^ n * PowerSeries.substAlgHom hXX Bt ^ (n + 1)) =
      PowerSeries.substAlgHom hXX (PowerSeries.C ((27 : ℚ) ^ n) * (Pt * Bt ^ (n + 1))) := by
    have hC : PowerSeries.substAlgHom hXX (PowerSeries.C ((27 : ℚ) ^ n)) =
        (27 : MvPowerSeries (Fin 2) ℚ) ^ n := by
      rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_C]
      simp [map_ofNat]
    rw [map_mul, map_mul, hC, map_pow]
    ring
  rw [h, PowerSeries.coe_substAlgHom, C2, oneD]
  exact final n _ rfl

end Main

end OMA.A275452Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a275452.main := by
  exact ⟨3, OMA.A275452Aux.Pm, OMA.A275452Aux.Qm, OMA.A275452Aux.Qm_cc, OMA.A275452Aux.diag⟩
