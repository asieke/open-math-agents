import OMAStatements.S_mo_475828

/-!
We integrate individual complex monomials using rotation and the radial
gamma integral. Taking products gives the occupation-number rule. A second
change of variables by a complex Gram factor yields the Laplace transform.
We use the trace of each matrix power for the eigenvalue tail estimate.

For the two-matrix problem see Santosh Kumar, *Eigenvalue statistics for
the sum of two complex Wishart matrices* (https://arxiv.org/abs/1406.6638),
cited in the question. The argument here treats any number of rank-one
summands and does not use a joint eigenvalue density.
-/

open Matrix MeasureTheory Set
open scoped Matrix ENNReal ComplexOrder ComplexConjugate

namespace OMA.S_mo_475828

section

lemma complex_jacobian {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗ[ℂ] E)
    (hf : LinearMap.det f ≠ 0) {g : E → F} (hg : Continuous g) :
    (∫ x : E, g (f x)) = (‖LinearMap.det f‖^2)⁻¹ • ∫ x : E, g x := by
  let r := f.restrictScalars ℝ
  have hd : LinearMap.det r = ‖LinearMap.det f‖^2 := by
    rw [show r = f.restrictScalars ℝ from rfl, LinearMap.det_restrictScalars,
      Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  change (∫ x : E, g (r x)) = _
  rw [← integral_map r.continuous_of_finiteDimensional.aemeasurable hg.aestronglyMeasurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume (f := r)
      (by rw [hd]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)),
    hd, abs_of_nonneg (by positivity), integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

lemma rotate_integral {ω : ℂ} (hw : ‖ω‖ = 1) {g : ℂ → ℂ} (hg : Continuous g) :
    (∫ z : ℂ, g (ω*z)) = ∫ z : ℂ, g z := by
  let f := ω • (1 : ℂ →ₗ[ℂ] ℂ)
  have hd : LinearMap.det f = ω := by simp [f]
  have hn : LinearMap.det f ≠ 0 := by rw [hd, ← norm_ne_zero_iff, hw]; exact one_ne_zero
  have h := complex_jacobian f hn hg
  rw [hd, hw, one_pow, inv_one, one_smul] at h
  exact h

lemma radial (n : ℕ) :
    (∫ z : ℂ, ‖z‖^n * density z) = Real.Gamma (((n:ℝ)+2)/2) := by
  have he := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := n)
    (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  simp only [Real.rpow_natCast, Real.rpow_two] at he
  simp only [density, ← mul_div_assoc]
  rw [integral_div, he]
  field_simp

lemma radial_integrable (n : ℕ) : Integrable (fun z : ℂ => ‖z‖^n * density z) := by
  by_contra hn
  have h := radial n
  rw [integral_undef hn] at h
  exact (Real.Gamma_pos_of_pos (by positivity : 0 < ((n:ℝ)+2)/2)).ne h

lemma density_pos (z : ℂ) : 0 < density z := div_pos (Real.exp_pos _) Real.pi_pos

lemma density_integral : (∫ z : ℂ, density z) = 1 := by
  simpa using radial 0

lemma density_integrable : Integrable density := by
  simpa using radial_integrable 0

end

section

noncomputable def mixed (n r : ℕ) (z : ℂ) : ℂ := (density z : ℂ) * (z^n * (conj z)^r)

lemma mixed_integrable (n r : ℕ) : Integrable (mixed n r) := by
  refine (radial_integrable (n+r)).mono' (by unfold mixed density; fun_prop) ?_
  filter_upwards with z
  rw [mixed, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj,
    Complex.norm_of_nonneg (density_pos z).le, pow_add, mul_comm]

lemma half_turn {n r : ℕ} (hn : n ≠ r) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω^n * (conj ω)^r = -1 := by
  let θ := Real.pi / ((n:ℝ)-r)
  refine ⟨Complex.exp (θ*Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  have h : (n:ℂ)-r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  rw [show (n:ℂ)*(θ*Complex.I) + r*(θ * -Complex.I) = Real.pi*Complex.I by
    unfold θ; push_cast; field_simp; ring, Complex.exp_pi_mul_I]

lemma mixed_zero {n r : ℕ} (hn : n ≠ r) : (∫ z : ℂ, mixed n r z) = 0 := by
  obtain ⟨ω, hw, hp⟩ := half_turn hn
  have he (z : ℂ) : mixed n r (ω*z) = -mixed n r z := by
    have hd : density (ω*z) = density z := by simp [density, hw]
    rw [mixed, mixed, hd, map_mul, mul_pow, mul_pow, mul_mul_mul_comm, hp]
    ring
  have h := rotate_integral hw (g := mixed n r) (by unfold mixed density; fun_prop)
  simp only [he, integral_neg] at h
  exact neg_eq_self.mp h

lemma mixed_diagonal (n : ℕ) : (∫ z : ℂ, mixed n n z) = n.factorial := by
  have he (z : ℂ) : mixed n n z = ((‖z‖^(2*n) * density z : ℝ) : ℂ) := by
    rw [mixed, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
    push_cast
    ring
  simp only [he, integral_complex_ofReal, radial]
  push_cast
  rw [show (2 * (n:ℝ) + 2) / 2 = n+1 by ring,
    Real.Gamma_nat_eq_factorial, Complex.ofReal_natCast]

lemma mixed_integral (n r : ℕ) : (∫ z : ℂ, mixed n r z) = weight n r := by
  unfold weight
  split
  next he => subst r; exact mixed_diagonal _
  next hn => exact mixed_zero hn

end

section

variable {d m : ℕ}

noncomputable def joint (z : Fin d → ℂ) : ℝ := ∏ j, density (z j)

lemma joint_pos (z : Fin d → ℂ) : 0 < joint z :=
  Finset.prod_pos fun _ _ => density_pos _

lemma joint_continuous : Continuous (@joint d) := by unfold joint density; fun_prop

lemma joint_integral (d : ℕ) : (∫ z : Fin d → ℂ, joint z) = 1 := by
  change (∫ z : Fin d → ℂ, ∏ j, density (z j) ∂Measure.pi (fun _ => volume)) = _
  rw [integral_fintype_prod_eq_prod (E := fun _ => ℂ) (fun _ : Fin d => density)]
  simp [density_integral]

lemma gaussian_def (d : ℕ) : gaussian d = volume.withDensity (fun z => ENNReal.ofReal (joint z)) := rfl

lemma gaussian_prob (d : ℕ) : IsProbabilityMeasure (gaussian d) := by
  have hi : Integrable (@joint d) := Integrable.fintype_prod
    (μ := fun _ : Fin d => volume) (f := fun _ : Fin d => density) (fun _ => density_integrable)
  rw [isProbabilityMeasure_iff, gaussian, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ z : Fin d → ℂ, ENNReal.ofReal (joint z)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun z => (joint_pos z).le), joint_integral, ENNReal.ofReal_one]

lemma law_prob (d m : ℕ) : IsProbabilityMeasure (law d m) := by
  let _ := gaussian_prob d
  unfold law
  infer_instance

lemma gaussian_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (Fin d → ℂ) → F) :
    (∫ z, g z ∂gaussian d) = ∫ z, joint z • g z := by
  have hm : Measurable (fun z : Fin d → ℂ => ENNReal.ofReal (joint z)) :=
    joint_continuous.measurable.ennreal_ofReal
  rw [gaussian_def, integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp only [ENNReal.toReal_ofReal (joint_pos _).le]

noncomputable def colMonomial (n r : Fin d → ℕ) (z : Fin d → ℂ) : ℂ :=
  ∏ j, (z j)^(n j) * (conj (z j))^(r j)

lemma joint_monomial (n r : Fin d → ℕ) (z : Fin d → ℂ) :
    joint z • colMonomial n r z = ∏ j, mixed (n j) (r j) (z j) := by
  simp only [Complex.real_smul, joint, colMonomial, mixed, Complex.ofReal_prod,
    Finset.prod_mul_distrib]

lemma col_integrable (n r : Fin d → ℕ) : Integrable (colMonomial n r) (gaussian d) := by
  have hm : Measurable (fun z : Fin d → ℂ => ENNReal.ofReal (joint z)) :=
    joint_continuous.measurable.ennreal_ofReal
  rw [gaussian_def, integrable_withDensity_iff_integrable_smul' hm (by simp)]
  simp only [ENNReal.toReal_ofReal (joint_pos _).le, joint_monomial]
  exact Integrable.fintype_prod (μ := fun _ : Fin d => volume)
    (f := fun j => mixed (n j) (r j)) (fun _ => mixed_integrable _ _)

lemma col_integral (n r : Fin d → ℕ) :
    (∫ z, colMonomial n r z ∂gaussian d) = ∏ j, weight (n j) (r j) := by
  rw [gaussian_integral]
  simp only [joint_monomial]
  exact (integral_fintype_prod_eq_prod (μ := fun _ : Fin d => volume) (E := fun _ => ℂ)
    (fun j => mixed (n j) (r j))).trans (by simp only [mixed_integral])

lemma rectangular_monomial (n r : Fin m → Fin d → ℕ) :
    Integrable (fun z : Sample d m => ∏ i, colMonomial (n i) (r i) (z i)) (law d m) ∧
    (∫ z : Sample d m, ∏ i, colMonomial (n i) (r i) (z i) ∂law d m) =
      ∏ i, ∏ j, weight (n i j) (r i j) := by
  let _ := gaussian_prob d
  refine ⟨Integrable.fintype_prod (μ := fun _ : Fin m => gaussian d)
    (f := fun i => colMonomial (n i) (r i)) (fun _ => col_integrable _ _), ?_⟩
  rw [law, integral_fintype_prod_eq_prod (E := fun _ => Fin d → ℂ)
    (fun i => colMonomial (n i) (r i))]
  simp only [col_integral]

end

section

variable {d m k : ℕ}

lemma occupation_prod (a : Fin k → Fin m × Fin d) (z : Sample d m) :
    (∏ i, ∏ j, (z i j)^(count a i j)) = ∏ r, z (a r).1 (a r).2 := by
  rw [← Fintype.prod_prod_type (fun p : Fin m × Fin d => (z p.1 p.2)^(count a p.1 p.2))]
  simp only [count, ← Finset.prod_pow_eq_pow_sum, Prod.mk.eta]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun r _ => ?_
  refine Eq.trans ?_ (Fintype.prod_ite_eq (a r) (fun p => z p.1 p.2))
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : a r = p <;> simp [hp]

noncomputable def coeff (z : Sample d m) (e : Letter d m) : ℂ :=
  z e.1 e.2.1 * conj (z e.1 e.2.2)

noncomputable def mult (w : Fin k → Letter d m) : ℂ :=
  ∏ i, ∏ j, weight (count (fun r => ((w r).1, (w r).2.1)) i j)
    (count (fun r => ((w r).1, (w r).2.2)) i j)

lemma word_monomial (w : Fin k → Letter d m) :
    Integrable (fun z : Sample d m => ∏ r, coeff z (w r)) (law d m) ∧
    (∫ z : Sample d m, ∏ r, coeff z (w r) ∂law d m) = mult w := by
  let a := fun r => ((w r).1, (w r).2.1)
  let b := fun r => ((w r).1, (w r).2.2)
  have he : (fun z : Sample d m => ∏ r, coeff z (w r)) =
      fun z => ∏ i, colMonomial (count a i) (count b i) (z i) := by
    funext z
    simp only [coeff, colMonomial, Finset.prod_mul_distrib]
    rw [occupation_prod a z, occupation_prod b (fun i j => conj (z i j))]
  change Integrable (fun z : Sample d m => ∏ r, coeff z (w r)) (law d m) ∧
    (∫ z : Sample d m, (fun y => ∏ r, coeff y (w r)) z ∂law d m) = _
  rw [he]
  exact rectangular_monomial (count a) (count b)

lemma expand_column (z : Fin d → ℂ) (A : Mat d) :
    (A * column z) * (A * column z)ᴴ =
      ∑ a, ∑ b, (z a * conj (z b)) • (A * single a b 1 * Aᴴ) := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (column z),
    matrix_eq_sum_single (column z * (column z)ᴴ)]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← Matrix.mul_smul, ← Matrix.smul_mul, Matrix.smul_single]
  simp [Matrix.mul_apply, column]

lemma expand_W (L : Fin m → Mat d) (z : Sample d m) :
    W L z = ∑ e : Letter d m, coeff z e • atom L e := by
  simp only [W, expand_column, Fintype.sum_prod_type, coeff, atom]

end

section

variable {d m : ℕ}

lemma word_expansion {σ : Type} [Fintype σ] (c : σ → ℂ) (A : σ → Mat d) (k : ℕ) :
    (∑ e, c e • A e)^k =
      ∑ w : Fin k → σ, (∏ r, c (w r)) • (List.ofFn fun r => A (w r)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, ← (Fin.consEquiv (fun _ : Fin (k+1) => σ)).sum_comp,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [Fin.prod_univ_succ, List.ofFn_succ, smul_smul, mul_comm (c e)]

lemma power_entry (L : Fin m → Mat d) (k : ℕ) (a b : Fin d) :
    Integrable (fun z => (W L z ^ k) a b) (law d m) ∧
      (∫ z, (W L z ^ k) a b ∂law d m) = moment L k a b := by
  let p := fun (w : Fin k → Letter d m) => (List.ofFn fun r => atom L (w r)).prod a b
  let F := fun (w : Fin k → Letter d m) (z : Sample d m) => (∏ r, coeff z (w r)) * p w
  have he : (fun z => (W L z ^ k) a b) = fun z => ∑ w, F w z := by
    funext z
    rw [expand_W, word_expansion, Matrix.sum_apply]
    rfl
  have hi (w) (_ : w ∈ Finset.univ) : Integrable (F w) (law d m) :=
    (word_monomial w).1.mul_const _
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, moment, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold F
  rw [integral_mul_const, (word_monomial w).2]
  rfl

end

section

variable {d m : ℕ}

lemma mult_letter (i : Fin m) (a b : Fin d) :
    mult (fun _ : Fin 1 => (i,a,b)) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl, mult]
    refine Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun c _ => ?_
    simp [weight, count]
    split <;> norm_num
  · rw [if_neg hab, mult]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp [weight, count, Ne.symm hab]

lemma first_moment (L : Fin m → Mat d) : moment L 1 = ∑ i, L i * (L i)ᴴ := by
  change (∑ w : Fin 1 → Letter d m, mult w • (List.ofFn fun r => atom L (w r)).prod) = _
  rw [← (Equiv.funUnique (Fin 1) (Letter d m)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  change (∑ a : Fin d, ∑ b : Fin d, mult (fun _ : Fin 1 => (i,a,b)) •
    (List.ofFn fun _ : Fin 1 => atom L (i,a,b)).prod) = _
  simp only [mult_letter, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, atom]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.sum_single_one, Matrix.mul_one]

end

section

variable {d m : ℕ}

open scoped MatrixOrder in
lemma covariance_factor {Γ : Mat d} (hg : Γ.PosSemidef) :
    ∃ L : Mat d, L * Lᴴ = Γ ∧ Lᴴ * L = Γ := by
  let L := CFC.sqrt Γ
  have hn : 0 ≤ L := CFC.sqrt_nonneg Γ
  have he : Lᴴ = L := by rw [← star_eq_conjTranspose, (IsSelfAdjoint.of_nonneg hn).star_eq]
  have hs : L * L = Γ := CFC.sqrt_mul_sqrt_self Γ hg.nonneg
  exact ⟨L, by rw [he, hs], by rw [he, hs]⟩

lemma joint_formula (z : Fin d → ℂ) :
    joint z = Real.exp (-(trace ((column z)ᴴ * column z)).re) / Real.pi^d := by
  have h : (trace ((column z)ᴴ * column z)).re = ∑ j, ‖z j‖^2 := by
    simp only [trace, diag_apply, Fintype.sum_unique, Matrix.mul_apply, column,
      conjTranspose_apply, of_apply, Complex.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [joint, h, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp only [density, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma column_linear (B : Mat d) (z : Fin d → ℂ) :
    column (B *ᵥ z) = B * column z := by
  ext i j
  rfl

lemma joint_transform {B : Mat d} (L T : Mat d) (hB : Bᴴ * B = 1 + Lᴴ * T * L)
    (z : Fin d → ℂ) :
    joint z * Real.exp (-(trace (T * ((L * column z) * (L * column z)ᴴ))).re) =
      joint (B *ᵥ z) := by
  have he : trace ((column (B *ᵥ z))ᴴ * column (B *ᵥ z)) =
      trace ((column z)ᴴ * column z) + trace (T * ((L * column z) * (L * column z)ᴴ)) := by
    rw [column_linear, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ,
      hB, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, trace_add,
      trace_mul_cycle' T, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [joint_formula, joint_formula, he, Complex.add_re, neg_add, Real.exp_add]
  ring

lemma laplace_column {T : Mat d} (ht : T.PosSemidef) (L : Mat d) :
    (∫ z : Fin d → ℂ, Real.exp (-(trace (T * ((L * column z) * (L * column z)ᴴ))).re)
      ∂gaussian d) = ‖(1 + Lᴴ * T * L).det‖⁻¹ := by
  have hk : (1 + Lᴴ * T * L).PosDef :=
    PosDef.one.add_posSemidef (ht.conjTranspose_mul_mul_same L)
  obtain ⟨B, _, hB⟩ := covariance_factor hk.posSemidef
  have hd : ‖B.det‖ ^ 2 = ‖(1 + Lᴴ * T * L).det‖ := by
    rw [← hB, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, sq]
  have hn : LinearMap.det B.toLin' ≠ 0 := by
    rw [LinearMap.det_toLin']
    intro hz
    rw [hz, norm_zero, zero_pow (by decide)] at hd
    exact hk.det_pos.ne' (norm_eq_zero.mp hd.symm)
  rw [gaussian_integral]
  simp only [smul_eq_mul, joint_transform L T hB]
  change (∫ z : Fin d → ℂ, joint (B.toLin' z)) = _
  rw [complex_jacobian B.toLin' hn joint_continuous, LinearMap.det_toLin',
    hd, joint_integral, smul_eq_mul, mul_one]

lemma laplace (L : Fin m → Mat d) {T : Mat d} (ht : T.PosSemidef) :
    (∫ z, Real.exp (-(trace (T * W L z)).re) ∂law d m) =
      ∏ i, ‖(1 + (L i)ᴴ * T * L i).det‖⁻¹ := by
  let _ := gaussian_prob d
  simp only [W, Matrix.mul_sum, trace_sum, Complex.re_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [law, integral_fintype_prod_eq_prod (E := fun _ => Fin d → ℂ)
    (fun i : Fin m => fun z : Fin d → ℂ =>
      Real.exp (-(trace (T * ((L i * column z) * (L i * column z)ᴴ))).re))]
  simp only [laplace_column ht]

end

section

variable {d m : ℕ}

open scoped MatrixOrder in
lemma W_psd (L : Fin m → Mat d) (z : Sample d m) : (W L z).PosSemidef := by
  rw [← nonneg_iff_posSemidef]
  exact Finset.sum_nonneg fun _ _ => (posSemidef_self_mul_conjTranspose _).nonneg

lemma trace_real {A : Mat d} (ha : A.PosSemidef) :
    (trace A).re = ∑ j, ha.isHermitian.eigenvalues j := by
  rw [ha.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _

lemma spectrum_trace {A : Mat d} (ha : A.PosSemidef) {x : ℝ} (hx : x ∈ spectrum ℝ A)
    (k : ℕ) : x^k ≤ (trace (A^k)).re := by
  have hp := ha.pow k
  have hmem := spectrum.pow_mem_pow A k hx
  rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [trace_real hp, ← hi]
  exact Finset.single_le_sum (f := hp.isHermitian.eigenvalues)
    (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)

lemma trace_moment (L : Fin m → Mat d) (k : ℕ) :
    Integrable (fun z => trace (W L z ^ k)) (law d m) ∧
    (∫ z, trace (W L z ^ k) ∂law d m) = trace (moment L k) := by
  have hi (i : Fin d) (_ : i ∈ Finset.univ) :
      Integrable (fun z => (W L z ^ k) i i) (law d m) := (power_entry L k i i).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  simp only [trace, diag_apply]
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => (power_entry L k i i).2

lemma spectral_tail (L : Fin m → Mat d) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    t^k * (law d m).real {z | ∃ x ∈ spectrum ℝ (W L z), t ≤ x} ≤
      (trace (moment L k)).re := by
  let _ := law_prob d m
  have hn (z : Sample d m) : 0 ≤ RCLike.re (trace (W L z ^ k)) := by
    have hp := (W_psd L z).pow k
    change 0 ≤ (trace (W L z ^ k)).re
    rw [trace_real hp]
    exact Finset.sum_nonneg fun i _ => hp.eigenvalues_nonneg i
  obtain ⟨hi, he⟩ := trace_moment L k
  have hb := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hn) hi.re (t^k)
  rw [integral_re hi, he] at hb
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)) hb
  rintro z ⟨x, hx, htx⟩
  exact (pow_le_pow_left₀ ht.le htx k).trans (spectrum_trace (W_psd _ _) hx k)

end

end OMA.S_mo_475828

open OMA.S_mo_475828

theorem OMA.solution : type_of% @OMA.S_mo_475828.main := by
  intro d m Γ hΓ
  refine ⟨?_, law_prob d m, ?_⟩
  · choose L hL using fun i => covariance_factor (hΓ i)
    exact ⟨L, fun i => (hL i).1⟩
  intro L hl
  refine ⟨power_entry L, ?_, fun _ ht => laplace L ht, fun k _ _ ht => spectral_tail L k ht⟩
  intro a b
  simpa only [pow_one, first_moment, hl] using (power_entry L 1 a b).2
