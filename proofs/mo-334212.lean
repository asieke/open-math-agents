import OMAStatements.S_mo_334212

/-!
Expand exp(b |x|² - xᵀ C⁻¹ x / 2) and keep each total degree intact.
A second exponential series with a slightly larger argument controls
the entire tail. Regrouping is done before taking the infinite sum.
-/
open MeasureTheory Set Filter OMA.S_mo_334212
open scoped Topology Kronecker

namespace OrthantSeries
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private abbrev μ (I : Type) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi (fun _ : I => volume.restrict (Ici (0:ℝ)))

private def mono (m : I → ℕ) (x : I → ℝ) := ∏ i, x i ^ m i

private def G (b : ℝ) (x : I → ℝ) := Real.exp (-b * radial x)

private lemma mono_bump (x : I → ℝ) (m : I → ℕ) (i : I) :
    mono (bump m i) x = mono m x * x i := by
  simp only [mono,bump,pow_add,pow_ite,Finset.prod_mul_distrib]
  simp

omit [DecidableEq I] in
private lemma product_moment {b : ℝ} (hb : 0 < b) (m : I → ℕ) :
    Integrable (fun x => mono m x * G b x) (μ I) ∧
    (∫ x, mono m x * G b x ∂μ I) = ∏ i, moment b (m i) := by
  let f i (t : ℝ) := t ^ m i * Real.exp (-b * t^2)
  have he : (fun x => mono m x * G b x) = fun x => ∏ i, f i (x i) := by
    ext x
    simp only [mono, G, radial, f, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
  rw [he]
  constructor
  · apply Integrable.fintype_prod
    intro i
    have h := integrableOn_rpow_mul_exp_neg_mul_sq hb
      (show -1 < (m i:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (m i)])
    simp only [Real.rpow_natCast] at h
    exact h.congr_set_ae Ioi_ae_eq_Ici.symm
  · rw [μ, integral_fintype_prod_eq_prod (E := fun _ => ℝ) f]
    apply Finset.prod_congr rfl
    intro i _
    have h := integral_rpow_mul_exp_neg_mul_rpow (show 0 < (2:ℝ) by norm_num)
      (show -1 < (m i:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (m i)]) hb
    rw [show (∫ t in Ici (0:ℝ), f i t) = ∫ t in Ioi (0:ℝ), f i t from
      setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    simpa only [f,moment,Real.rpow_natCast,Real.rpow_two] using h

omit [DecidableEq I] in
private lemma gauss_int {b : ℝ} (hb : 0 < b) :
    Integrable (G (I := I) b) (μ I) ∧
    (∫ x, G b x ∂μ I) = moment b 0 ^ Fintype.card I := by
  simpa [mono] using product_moment hb (0 : I → ℕ)

private def Dens (B : Matrix I I ℝ) (b : ℝ) (n : ℕ) (m : I → ℕ) (x : I → ℝ) :=
  quadratic B x ^ n * (mono m x * G b x)

private lemma moments (B : Matrix I I ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ) (m : I → ℕ) :
    Integrable (Dens B b n m) (μ I) ∧
    (∫ x, Dens B b n m x ∂μ I) = poly B b n m := by
  induction n generalizing m with
  | zero =>
    unfold Dens
    simpa only [pow_zero,one_mul,poly] using product_moment hb m
  | succ n ih =>
    have he : Dens B b (n+1) m =
        fun x => ∑ i, ∑ j, B i j * Dens B b n (bump (bump m i) j) x := by
      ext x
      rw [Dens,pow_succ]
      conv_lhs =>
        arg 1
        arg 2
        unfold quadratic
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Dens,mono_bump,mono_bump]
      ring
    rw [he]
    have hi (i j : I) : Integrable
        (fun x => B i j * Dens B b n (bump (bump m i) j) x) (μ I) :=
      (ih _).1.const_mul _
    have hj (i : I) : Integrable
        (fun x => ∑ j, B i j * Dens B b n (bump (bump m i) j) x) (μ I) :=
      integrable_finsetSum _ fun j _ => hi i j
    refine ⟨integrable_finsetSum _ fun i _ => hj i, ?_⟩
    rw [integral_finsetSum _ fun i _ => hj i,poly]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => hi i j]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, (ih _).2]

private lemma complement (A : Matrix I I ℝ) (b : ℝ) (x : I → ℝ) :
    quadratic (b • (1:Matrix I I ℝ) - A) x = b * radial x - quadratic A x := by
  simp only [quadratic,radial,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
    smul_eq_mul,sub_mul,Finset.sum_sub_distrib,ite_mul,mul_ite,zero_mul,mul_zero,
    mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.mul_sum]
  simp [sq,mul_assoc]

private lemma exp_sum (x : ℝ) : HasSum (fun n : ℕ => x^n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial x).hasSum

private lemma exp_bound {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (hr' : r < 1) (h : x ≤ r*y) (N : ℕ) :
    (∑ n ∈ Finset.range N, x^n / n.factorial) ≤ Real.exp x ∧
    Real.exp x ≤ (∑ n ∈ Finset.range N, x^n / n.factorial) + r^N * Real.exp y := by
  have hs := Real.summable_pow_div_factorial x
  have ht := Real.summable_pow_div_factorial y
  constructor
  · exact (hs.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq (exp_sum x).tsum_eq
  · rw [← (exp_sum x).tsum_eq, ← hs.sum_add_tsum_nat_add N]
    apply add_le_add_right
    have h₁ (i : ℕ) : x^(i+N) / ((i+N).factorial : ℝ) ≤
        r^N * (y^(i+N) / ((i+N).factorial : ℝ)) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (pow_le_pow_left₀ hx h _).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr'.le (by omega)) (by positivity)
    have hx' := (summable_nat_add_iff N).mpr hs
    have hy' := (summable_nat_add_iff N).mpr ht
    refine (hx'.tsum_le_tsum h₁ (hy'.mul_left (r^N))).trans ?_
    rw [tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← (exp_sum y).tsum_eq, ← ht.sum_add_tsum_nat_add N]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity)

private lemma certify (I : Type) [Fintype I] [DecidableEq I] (C : Matrix I I ℝ) (a b : ℝ)
    (_hC : C.PosDef) (ha : 0 < a) (hab : a ≤ b)
    (he : ∀ x, a * radial x ≤ quadratic ((1/2:ℝ) • C⁻¹) x ∧
      quadratic ((1/2:ℝ) • C⁻¹) x ≤ b * radial x) :
    Certified C a b := by
  let A := (1/2:ℝ) • C⁻¹
  let B := b • (1:Matrix I I ℝ) - A
  let f x := Real.exp (-quadratic A x)
  let F (n : ℕ) (x : I → ℝ) := Dens B b n 0 x / n.factorial
  let r := ratio a b
  have hb : 0 < b := ha.trans_le hab
  have hp : 0 < b - a/2 := by linarith
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hab) hp.le
  have hr' : r < 1 := (div_lt_one hp).mpr (by linarith)
  have hnc : 0 ≤ normalizer C := by unfold normalizer; positivity
  have hm : ∀ x, 0 ≤ quadratic B x := by
    intro x
    rw [show B = b • (1:Matrix I I ℝ) - A by rfl, complement]
    exact sub_nonneg.mpr (he x).2
  have hfi : Integrable f (μ I) := by
    apply (gauss_int (I := I) ha).1.mono'
    · unfold f quadratic
      fun_prop
    · exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), G,
          Real.exp_le_exp,neg_mul, neg_le_neg_iff]
        exact (he x).1
  have hFi (n) : Integrable (F n) (μ I) := (moments B hb n 0).1.div_const _
  have hF (n) : term C b n = normalizer C * ∫ x, F n x ∂μ I := by
    unfold F
    rw [integral_div,(moments B hb n 0).2]
    rfl
  have hnn (n) : 0 ≤ term C b n := by
    rw [hF]
    apply mul_nonneg hnc (integral_nonneg _)
    intro x
    have hn := hm x
    simp only [F,Dens,mono,Pi.zero_apply,pow_zero,Finset.prod_const_one,G]
    positivity
  let partialSum (N : ℕ) x := ∑ n ∈ Finset.range N, F n x
  have hi (N : ℕ) : Integrable (partialSum N) (μ I) :=
    integrable_finsetSum _ (fun n _ => hFi n)
  have hpartial (N : ℕ) :
      ∑ n ∈ Finset.range N, term C b n = normalizer C * ∫ x, partialSum N x ∂μ I := by
    unfold partialSum
    rw [integral_finsetSum _ (fun n _ => hFi n),Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hF i
  have hloc (N : ℕ) (x : I → ℝ) :
      partialSum N x ≤ f x ∧ f x ≤ partialSum N x + r^N * G (a/2) x := by
    have hn : 0 ≤ radial x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ht : quadratic B x ≤ r * ((b-a/2) * radial x) := by
      have he' : a * radial x ≤ quadratic A x := (he x).1
      unfold r ratio B
      rw [complement, ← mul_assoc, div_mul_cancel₀ _ hp.ne']
      linarith
    obtain ⟨hl,hu⟩ := exp_bound (hm x) (mul_nonneg hp.le hn) hr hr' ht N
    have hgb : 0 ≤ G b x := (Real.exp_pos _).le
    have he₁ : Real.exp (quadratic B x) * G b x = f x := by
      unfold B G f
      rw [complement, ← Real.exp_add]
      congr 1
      ring
    have he₂ : Real.exp ((b-a/2)*radial x) * G b x = G (a/2) x := by
      unfold G
      rw [← Real.exp_add]
      congr 1
      ring
    have he₃ :
        (∑ n ∈ Finset.range N, quadratic B x ^ n / (n.factorial:ℝ)) * G b x =
          partialSum N x := by
      unfold partialSum
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      simp [F,Dens,mono,div_mul_eq_mul_div]
    have h₁ := mul_le_mul_of_nonneg_right hl hgb
    have h₂ := mul_le_mul_of_nonneg_right hu hgb
    rw [he₁,he₃] at h₁
    rw [he₁,add_mul,he₃,mul_assoc,he₂] at h₂
    exact ⟨h₁,h₂⟩
  have hbound (N : ℕ) :
      let p := ∑ n ∈ Finset.range N, term C b n
      p ≤ orthant C ∧ orthant C ≤ p +
        normalizer C * (r ^ N * moment (a/2) 0 ^ Fintype.card I) := by
    dsimp only
    rw [hpartial, ← mul_add]
    constructor
    · exact mul_le_mul_of_nonneg_left
        (integral_mono (hi N) hfi (fun x => (hloc N x).1)) hnc
    · obtain ⟨hg,hv⟩ := gauss_int (I := I) (half_pos ha)
      have h := integral_mono hfi ((hi N).add (hg.const_mul (r^N)))
        (fun x => (hloc N x).2)
      simp only [Pi.add_apply] at h
      rw [integral_add (hi N) (hg.const_mul (r^N)),integral_const_mul,hv] at h
      exact mul_le_mul_of_nonneg_left h hnc
  refine ⟨hr,hr',hnn,(hasSum_iff_tendsto_nat_of_nonneg hnn _).mpr ?_,hbound⟩
  have ht : Tendsto (fun N : ℕ => orthant C - normalizer C *
      (r ^ N * moment (a/2) 0 ^ Fintype.card I)) atTop (𝓝 (orthant C)) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const
      (moment (a/2) 0 ^ Fintype.card I)
    simpa using (tendsto_const_nhds (x := orthant C)).sub (h.const_mul (normalizer C))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun N => sub_le_iff_le_add.mpr (hbound N).2) (fun N => (hbound N).1)

private def A (u : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun i j => if i = j then 1 else u

private def Ainv (u : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun i j => (if i = j then 1 else -u) / (1-u^2)

private def H : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = j then 1 else 1/2

private def Hinv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = j then 3/2 else -1/2

private lemma kronecker (u : ℝ) : six u = A u ⊗ₖ H := rfl

private lemma precision_eq (u : ℝ) : precision u = Ainv u ⊗ₖ Hinv := by
  ext i j
  by_cases h : i.2 = j.2 <;> simp [precision,Ainv,Hinv,div_mul_eq_mul_div,h]

private lemma inverse {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    (six u)⁻¹ = precision u := by
  have hu₀ : 0 < 1-u^2 := by nlinarith
  have ha : A u * Ainv u = 1 := by
    ext i j
    cases i <;> cases j <;>
      simp [A,Ainv,Matrix.mul_apply] <;>
      field_simp <;> ring
  have hh : H * Hinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num +decide [H,Hinv,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]
  apply Matrix.inv_eq_right_inv
  rw [kronecker,precision_eq, ← Matrix.mul_kronecker_mul, ha, hh, Matrix.one_kronecker_one]

private lemma radial_pos {J : Type} [Fintype J] {x : J → ℝ} (hx : x ≠ 0) :
    0 < radial x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

private lemma positive {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) : (six u).PosDef := by
  have ha : (A u).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · apply Matrix.IsHermitian.ext
      intro i j
      simp [A,eq_comm]
    · intro x hx
      have he : star x ⬝ᵥ (A u).mulVec x = (1-u)*radial x + u*(x true+x false)^2 := by
        simp [A,dotProduct,Matrix.mulVec,radial]
        ring
      rw [he]
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (radial_pos hx))
        (mul_nonneg hu (sq_nonneg _))
  have hh : H.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · apply Matrix.IsHermitian.ext
      intro i j
      simp [H,eq_comm]
    · intro x hx
      have he : star x ⬝ᵥ H.mulVec x = radial x/2 + (x 0+x 1+x 2)^2/2 := by
        norm_num +decide [H,dotProduct,Matrix.mulVec,radial,Fin.sum_univ_three]
        ring
      rw [he]
      exact add_pos_of_pos_of_nonneg (half_pos (radial_pos hx)) (by positivity)
  exact ha.kronecker hh

private def form (x : Fin 3 → ℝ) := radial x - (x 0+x 1+x 2)^2/4

private lemma form_bounds (x : Fin 3 → ℝ) :
    radial x / 4 ≤ form x ∧ form x ≤ radial x := by
  simp only [form,radial,Fin.sum_univ_three]
  constructor
  · nlinarith [sq_nonneg (x 0 - x 1),sq_nonneg (x 1 - x 2),sq_nonneg (x 0 - x 2)]
  · exact sub_le_self _ (by positivity)

private lemma form_nn (x : Fin 3 → ℝ) : 0 ≤ form x :=
  le_trans (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)) (form_bounds x).1

private lemma sandwich {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (x : D → ℝ) :
    1/(4*(1+u)) * radial x ≤ quadratic ((1/2:ℝ) • precision u) x ∧
    quadratic ((1/2:ℝ) • precision u) x ≤ 1/(1-u) * radial x := by
  let y := fun j => x (true,j)
  let z := fun j => x (false,j)
  have hs : radial x = radial y + radial z := by
    simp only [radial,Fintype.sum_prod_type,Fintype.sum_bool,y,z]
  have he : quadratic ((1/2:ℝ) • precision u) x =
      ((1-u)*(form y+form z) + u * form (y-z)) / (1-u^2) := by
    norm_num +decide [quadratic,precision,form,radial,Fintype.sum_prod_type,Fintype.sum_bool,
      Fin.sum_univ_three,y,z]
    ring
  have he' : (1-u)*(form y+form z) + u * form (y-z) =
      (1+u)*(form y+form z) - u * form (y+z) := by
    simp only [form,radial,Fin.sum_univ_three,Pi.sub_apply,Pi.add_apply]
    ring
  have h1 : 0 < 1-u := by linarith
  have h2 : 0 < 1+u := by linarith
  have h3 : 0 < 1-u^2 := by nlinarith
  rw [he,hs]
  constructor
  · rw [le_div_iff₀ h3, show 1-u^2 = (1-u)*(1+u) by ring]
    calc
      _ = (1-u)*(radial y/4+radial z/4) := by field_simp
      _ ≤ (1-u)*(form y+form z) := mul_le_mul_of_nonneg_left
        (add_le_add (form_bounds y).1 (form_bounds z).1) h1.le
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hu (form_nn _))
  · rw [he',div_le_iff₀ h3,show 1-u^2 = (1-u)*(1+u) by ring]
    calc
      _ ≤ (1+u)*(form y+form z) := sub_le_self _ (mul_nonneg hu (form_nn _))
      _ ≤ (1+u)*(radial y+radial z) := mul_le_mul_of_nonneg_left
        (add_le_add (form_bounds y).2 (form_bounds z).2) h2.le
      _ = _ := by field_simp

end
end OrthantSeries

open OrthantSeries

theorem OMA.solution : type_of% @OMA.S_mo_334212.main := by
  refine ⟨certify,?_⟩
  intro u hu hu'
  have hp := positive hu hu'
  have hi := inverse hu hu'
  refine ⟨hp,hi,certify _ _ _ _ hp (by positivity) ?_ ?_⟩
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · rw [hi]
    exact sandwich hu hu'
