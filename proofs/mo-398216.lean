import OMAStatements.S_mo_398216

/-!
We reduce the scale-block integral to an inverse Wishart integral,
then evaluate that integral by induction. In each step the leading
diagonal variable is translated to its Schur complement. The new
off-diagonal coordinates give an ordinary Gaussian integral, leaving
one reciprocal gamma integral. The same calculation proves divergence
at and below the threshold.

For background on the inverse Wishart convention see Fox and West,
*Autoregressive Models for Variance Matrices. Stationary Inverse Wishart
Processes* (https://www2.stat.duke.edu/~mw/MWextrapubs/FoxWest2010.pdf). We compute the normalization directly below.
-/

open Matrix MeasureTheory Set
open scoped Matrix ENNReal

namespace OMA.S_mo_398216

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma unit_block_pos {t : ℝ} (ht : 0 < t) : (entry t).PosDef := by
  have he : entry t = diagonal (fun _ : Unit => t) := by
    ext i j
    simp [entry, Subsingleton.elim i j]
  rw [he, posDef_diagonal_iff]
  exact fun _ => ht

lemma det_block (t : ℝ) (A : Mat ι) :
    (fromBlocks (entry t) 0 0 A).det = t * A.det := by
  rw [det_fromBlocks_zero₁₂, det_unique]
  rfl

lemma pd_block (t : ℝ) (A : Mat ι) :
    (fromBlocks (entry t) 0 0 A).PosDef ↔ 0 < t ∧ A.PosDef := by
  constructor
  · intro h
    exact ⟨h.diag_pos (i := Sum.inl ()), h.submatrix Sum.inr_injective⟩
  rintro ⟨ht, hA⟩
  let _ := (unit_block_pos ht).isUnit.invertible
  have hs : (fromBlocks (entry t) 0 0 A).PosSemidef := by
    simpa using (PosDef.fromBlocks₁₁ (0 : Matrix Unit ι ℝ) A (unit_block_pos ht)).mpr
      (by simpa using hA.posSemidef)
  exact hs.posDef_iff_det_ne_zero.mpr (by rw [det_block]; exact mul_ne_zero ht.ne' hA.det_pos.ne')

lemma shear_reduction {V M : Mat (Unit ⊕ ι)} {t : ℝ} {A : Mat ι}
    (hd : M.det = 1) (he : M * V * Mᴴ = fromBlocks (entry t) 0 0 A) :
    (V.PosDef ↔ 0 < t ∧ A.PosDef) ∧ V.det = t * A.det := by
  have hm := (isUnit_iff_isUnit_det M).mpr (by rw [hd]; exact isUnit_one)
  refine ⟨?_, ?_⟩
  · rw [← Matrix.IsUnit.posDef_star_right_conjugate_iff (x := V) hm,
      star_eq_conjTranspose, he, pd_block]
  · have h := congrArg Matrix.det he
    rw [det_block] at h
    simpa [hd] using h

omit [DecidableEq ι] in
lemma trace_block (t : ℝ) (A : Mat ι) (W : Mat (Unit ⊕ ι)) :
    trace (fromBlocks (entry t) 0 0 A * W) =
      t * W.toBlocks₁₁ () () + trace (A * W.toBlocks₂₂) := by
  rw [← fromBlocks_toBlocks W, fromBlocks_multiply]
  simp [trace, Fintype.sum_sum_type, entry, mul_apply]

lemma shear_trace {V M : Mat (Unit ⊕ ι)} {t : ℝ} {A : Mat ι}
    (hd : M.det = 1) (he : M * V * Mᴴ = fromBlocks (entry t) 0 0 A)
    (ht : 0 < t) (hA : A.PosDef) (W : Mat (Unit ⊕ ι)) :
    trace (V⁻¹ * W) = t⁻¹ * (M * W * Mᴴ).toBlocks₁₁ () () +
      trace (A⁻¹ * (M * W * Mᴴ).toBlocks₂₂) := by
  let B : Mat (Unit ⊕ ι) := fromBlocks (entry t⁻¹) 0 0 A⁻¹
  have hB : B * (M * V * Mᴴ) = 1 := by
    rw [he]
    have hh : entry t⁻¹ * entry t = 1 := by
      ext i j
      simp [entry, Matrix.mul_apply, Subsingleton.elim i j, ht.ne']
    simp [B, fromBlocks_multiply, hh, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
  have hi : V⁻¹ = Mᴴ * B * M := by
    apply Matrix.inv_eq_left_inv
    have hc : IsUnit (Mᴴ).det := by simp [hd]
    calc
      _ = (Mᴴ * (B * (M * V * Mᴴ))) * (Mᴴ)⁻¹ := by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv Mᴴ hc, Matrix.mul_one]
      _ = 1 := by rw [hB, Matrix.mul_one, Matrix.mul_nonsing_inv Mᴴ hc]
  rw [hi, Matrix.mul_assoc, Matrix.trace_mul_comm (Mᴴ * B), ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ B]
  exact trace_block _ _ _

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def lower (B : Matrix ι Unit ℝ) : Mat (Unit ⊕ ι) := fromBlocks 1 0 B 1

lemma lower_det (B : Matrix ι Unit ℝ) : (lower B).det = 1 := by
  simp [lower]

lemma lower_clear {a : ℝ} (ha : 0 < a) (b : ι → ℝ) (A : Mat ι) :
    let B := (-a⁻¹) • vec b
    lower B * border a b (a⁻¹ • (vec b * (vec b)ᴴ) + A) * (lower B)ᴴ =
      fromBlocks (entry a) 0 0 A := by
  have hb : ((-a⁻¹) • vec b) * entry a = -vec b := by
    ext i j
    simp [entry, Matrix.mul_apply]
    field_simp
  have hc : entry a * (((-a⁻¹) • vec b)ᴴ) = -(vec b)ᴴ := by
    have hh : (entry a)ᴴ = entry a := by ext; simp [entry]
    simpa only [conjTranspose_mul, hh, conjTranspose_neg] using congrArg Matrix.conjTranspose hb
  dsimp only [lower, border]
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.zero_mul,
    Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero, hb, hc, neg_add_cancel]
  rw [Matrix.smul_mul, neg_smul, neg_add_cancel_left]

lemma lower_residual (a : ℝ) (b : ι → ℝ) (W : Mat (Unit ⊕ ι)) :
    let B := (-a⁻¹) • vec b
    (lower B * W * (lower B)ᴴ).toBlocks₁₁ = W.toBlocks₁₁ ∧
      (lower B * W * (lower B)ᴴ).toBlocks₂₂ = residual a b W := by
  let B := (-a⁻¹) • vec b
  have he : (Matrix.fromCols B (1 : Mat ι))ᴴ = Matrix.fromRows Bᴴ 1 := by
    ext i j
    cases i <;> simp [Matrix.one_apply, eq_comm]
  dsimp only [residual]
  rw [he]
  rw [← fromBlocks_toBlocks W]
  unfold lower
  rw [fromBlocks_conjTranspose]
  simp [fromBlocks_multiply, fromCols_mul_fromBlocks, fromCols_mul_fromRows, B]

lemma residual_pd {a : ℝ} {b : ι → ℝ} {W : Mat (Unit ⊕ ι)} (hw : W.PosDef) :
    (residual a b W).PosDef := by
  let M := lower ((-a⁻¹) • vec b)
  have hm : IsUnit M := (isUnit_iff_isUnit_det M).mpr (by rw [lower_det]; exact isUnit_one)
  have hp : (M * W * Mᴴ).PosDef := (Matrix.IsUnit.posDef_star_right_conjugate_iff hm).mpr hw
  rw [← (lower_residual a b W).2]
  exact hp.submatrix Sum.inr_injective

lemma initial_step {a : ℝ} (ha : 0 < a) (b : ι → ℝ) (W : Mat (Unit ⊕ ι))
    (α : ℝ) (A : Mat ι) :
    kernel α W (border a b (a⁻¹ • (vec b * (vec b)ᴴ) + A)) =
      ENNReal.ofReal (a ^ (-α) * Real.exp (-W.toBlocks₁₁ () () / (2*a))) *
      kernel α (residual a b W) A := by
  obtain ⟨pd, hd⟩ := shear_reduction (lower_det _) (lower_clear ha b A)
  unfold kernel
  by_cases hA : A.PosDef
  · rw [if_pos (pd.mpr ⟨ha, hA⟩), if_pos hA, hd,
      shear_trace (lower_det _) (lower_clear ha b A) ha hA W,
      (lower_residual _ _ _).1, (lower_residual _ _ _).2,
      Real.mul_rpow ha.le hA.det_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show ∀ x y : ℝ, -(a⁻¹*x+y)/2 = -x/(2*a) + -y/2 from
      fun _ _ => by field_simp; ring, Real.exp_add]
    ring
  · rw [if_neg (fun h => hA (pd.mp h).2), if_neg hA, mul_zero]

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def quad (A : Mat ι) (u : ι → ℝ) : ℝ := u ⬝ᵥ A *ᵥ u

omit [DecidableEq ι] in
lemma vec_prod (u : ι → ℝ) (A : Mat ι) :
    vec (A *ᵥ u) = A * vec u := by
  ext i j
  simp [Matrix.mul_apply, vec, Matrix.mulVec, dotProduct]

omit [DecidableEq ι] in
lemma quad_entry (u : ι → ℝ) (A : Mat ι) :
    (vec u)ᴴ * A * vec u = entry (quad A u) := by
  rw [Matrix.mul_assoc, ← vec_prod]
  ext i j
  simp [Matrix.mul_apply, entry, vec, quad, dotProduct]

def expanded (t : ℝ) (u : ι → ℝ) (A : Mat ι) : Mat (Unit ⊕ ι) :=
  fromBlocks (entry t + (vec u)ᴴ * A * vec u) ((vec u)ᴴ * A) (A * vec u) A

def upper (u : ι → ℝ) : Mat (Unit ⊕ ι) := fromBlocks 1 (-(vec u)ᴴ) 0 1

lemma upper_det (u : ι → ℝ) : (upper u).det = 1 := by
  simp [upper]

omit [DecidableEq ι] in
lemma expanded_border (t : ℝ) (u : ι → ℝ) {A : Mat ι} (hA : A.PosDef) :
    expanded t u A = border (quad A u + t) (A *ᵥ u) A := by
  have he : entry t + entry (quad A u) = entry (quad A u + t) := by
    ext i j
    simp [entry, add_comm]
  rw [expanded, border, quad_entry, he, vec_prod, conjTranspose_mul, hA.isHermitian.eq]

lemma upper_translate (u v : ι → ℝ) (A : Mat ι) (s : ℝ) :
    upper u * expanded s v A * (upper u)ᴴ = expanded s (v - u) A := by
  have he : vec (v - u) = vec v - vec u := by ext; rfl
  unfold upper expanded
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply, he]
  simp only [conjTranspose_one, conjTranspose_zero, conjTranspose_neg,
    conjTranspose_sub, conjTranspose_conjTranspose, Matrix.one_mul, Matrix.zero_mul,
    Matrix.mul_one, Matrix.mul_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
  congr 1
  abel

lemma upper_clear (t : ℝ) (u : ι → ℝ) (A : Mat ι) :
    upper u * expanded t u A * (upper u)ᴴ = fromBlocks (entry t) 0 0 A := by
  have hz : vec (0 : ι → ℝ) = 0 := by ext; rfl
  rw [upper_translate, sub_self]
  simp [expanded, hz]

lemma expanded_pd (t : ℝ) (u : ι → ℝ) (A : Mat ι) :
    (expanded t u A).PosDef ↔ 0 < t ∧ A.PosDef :=
  (shear_reduction (upper_det u) (upper_clear t u A)).1

lemma expanded_all {W : Mat (Unit ⊕ ι)} (hw : W.PosDef) :
    ∃ v, W = expanded (pivot W) v W.toBlocks₂₂ := by
  let A := W.toBlocks₂₂
  let Y := W.toBlocks₂₁
  have ha : A.PosDef := hw.submatrix Sum.inr_injective
  have hy : Yᴴ = W.toBlocks₁₂ := by
    ext i j
    exact congrFun (congrFun hw.isHermitian.eq (Sum.inl i)) (Sum.inr j)
  let v := A⁻¹ *ᵥ (fun i => Y i ())
  have hv : vec v = A⁻¹ * Y := by
    ext i j
    rfl
  have h1 : A * vec v = Y := by
    rw [hv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A
      (isUnit_iff_ne_zero.mpr ha.det_pos.ne'), Matrix.one_mul]
  have h2 : (vec v)ᴴ * A = W.toBlocks₁₂ := by
    rw [← hy, ← h1, conjTranspose_mul, ha.isHermitian.eq]
  refine ⟨v, ?_⟩
  unfold expanded
  change W = fromBlocks (entry (pivot W) + (vec v)ᴴ * A * vec v) ((vec v)ᴴ * A) (A * vec v) A
  rw [h2, h1, hv, ← Matrix.mul_assoc]
  have he : entry (pivot W) + W.toBlocks₁₂ * A⁻¹ * Y = W.toBlocks₁₁ := by
    ext i j
    cases i
    cases j
    exact sub_add_cancel _ _
  rw [he]
  exact (fromBlocks_toBlocks W).symm

lemma rec_step {A : Mat ι} (hA : A.PosDef) {s : ℝ}
    (v : ι → ℝ) (U : Mat ι) (α t : ℝ) (u : ι → ℝ) :
    kernel α (expanded s v U) (expanded t u A) =
      (kernel α U A * ENNReal.ofReal (t ^ (-α) *
        Real.exp (-(s + quad U (v-u)) / (2*t)))) * (if 0 < t then 1 else 0) := by
  unfold kernel
  rw [if_pos hA]
  by_cases ht : 0 < t
  · rw [if_pos ((expanded_pd _ _ _).mpr ⟨ht, hA⟩), if_pos ht, mul_one,
      (shear_reduction (upper_det u) (upper_clear t u A)).2,
      shear_trace (upper_det u) (upper_clear t u A) ht hA _, upper_translate,
      expanded, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂, quad_entry, Matrix.add_apply]
    simp only [entry, of_apply]
    rw [Real.mul_rpow ht.le hA.det_pos.le, ← ENNReal.ofReal_mul (by have := hA.det_pos; positivity)]
    congr 1
    rw [show ∀ x y : ℝ, -(t⁻¹*x+y)/2 = -y/2 + -x/(2*t) from
      fun _ _ => by field_simp; ring, Real.exp_add]
    ring
  · rw [if_neg (fun h => ht ((expanded_pd _ _ _).mp h).1), if_neg ht, mul_zero]

end

section

lemma shift_integral {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (μ : Measure G) [μ.IsAddLeftInvariant] (x : G) (F : G → ℝ≥0∞) :
    (∫⁻ y, F (x + y) ∂μ) = ∫⁻ y, F y ∂μ :=
  (measurePreserving_add_left μ x).lintegral_comp_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding F

lemma symInt_mono (q : ℕ) {F G : Mat (Ix q) → ℝ≥0∞}
    (h : ∀ C, F C ≤ G C) : symInt q F ≤ symInt q G := by
  induction q with
  | zero => exact h _
  | succ q ih =>
    rw [symInt, symInt]
    exact ih fun _ => lintegral_mono fun _ => lintegral_mono fun _ => h _

lemma symInt_mul (q : ℕ) (r : ℝ≥0∞) (hr : r ≠ ∞) (F : Mat (Ix q) → ℝ≥0∞) :
    symInt q (fun A => r * F A) = r * symInt q F := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [symInt, symInt]
    simp only [lintegral_const_mul' r _ hr]
    exact ih _

lemma border_of_hermitian {ι : Type} {Z : Mat (Unit ⊕ ι)} (hz : Z.IsHermitian) :
    ∃ a b C, C.IsHermitian ∧ Z = border a b C := by
  refine ⟨Z.toBlocks₁₁ () (), fun i => Z.toBlocks₂₁ i (), Z.toBlocks₂₂, ?_, ?_⟩
  · exact hz.submatrix Sum.inr
  · ext i j
    cases i <;> cases j
    · rfl
    · exact (congrFun (congrFun hz.eq _) _).symm
    · rfl
    · rfl

lemma border_add {ι : Type} (a d : ℝ) (b v : ι → ℝ) (C D : Mat ι) :
    border a b C + border d v D = border (a+d) (b+v) (C+D) := by
  have hv : vec (b+v) = vec b + vec v := by ext; rfl
  unfold border
  rw [hv, conjTranspose_add, fromBlocks_add]
  rfl

lemma symInt_translate (q : ℕ) (Z : Mat (Ix q)) (hz : Z.IsHermitian) (F : Mat (Ix q) → ℝ≥0∞) :
    symInt q (fun C => F (Z+C)) = symInt q F := by
  induction q with
  | zero =>
    have h : Z = 0 := by ext i; exact Empty.elim i
    rw [h]
    simp
  | succ q ih =>
    change (Matrix.IsHermitian (Z : Mat (Unit ⊕ Ix q))) at hz
    obtain ⟨a, b, C, hC, rfl⟩ := border_of_hermitian hz
    rw [symInt, symInt]
    let G : Mat (Unit ⊕ Ix q) → ℝ≥0∞ := F
    change symInt q (fun D => ∫⁻ v : Ix q → ℝ, ∫⁻ d : ℝ,
        G (border a b C + border d v D)) =
      symInt q (fun D => ∫⁻ v : Ix q → ℝ, ∫⁻ d : ℝ, G (border d v D))
    simp only [border_add]
    refine Eq.trans ?_ (ih C hC (fun D => ∫⁻ v : Ix q → ℝ, ∫⁻ d : ℝ, G (border d v D)))
    apply congrArg (symInt q)
    funext D
    refine Eq.trans ?_ (shift_integral volume b (fun v => ∫⁻ d : ℝ, G (border d v (C+D))))
    apply lintegral_congr
    intro v
    exact shift_integral volume a (fun d => G (border d (b+v) (C+D)))

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma matrix_integral {B : Mat ι} (hd : 0 < B.det) (F : (ι → ℝ) → ℝ≥0∞) :
    (∫⁻ u, F (B *ᵥ u)) = ENNReal.ofReal B.det⁻¹ * ∫⁻ u, F u := by
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
    { toFun := B.toLin'
      invFun := B⁻¹.toLin'
      left_inv := by
        intro u
        rw [toLin'_apply, toLin'_apply, mulVec_mulVec, Matrix.nonsing_inv_mul B
          (isUnit_iff_ne_zero.mpr hd.ne'), Matrix.one_mulVec]
      right_inv := by
        intro u
        rw [toLin'_apply, toLin'_apply, mulVec_mulVec, Matrix.mul_nonsing_inv B
          (isUnit_iff_ne_zero.mpr hd.ne'), Matrix.one_mulVec]
      measurable_toFun := B.toLin'.continuous_of_finiteDimensional.measurable
      measurable_invFun := B⁻¹.toLin'.continuous_of_finiteDimensional.measurable }
  change (∫⁻ u, F (e u)) = _
  rw [← lintegral_map_equiv F e]
  change (∫⁻ u, F u ∂Measure.map B.toLin' volume) = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (f := B.toLin')
    (by rw [LinearMap.det_toLin']; exact hd.ne'), LinearMap.det_toLin',
    abs_of_pos (inv_pos.mpr hd), lintegral_smul_measure, smul_eq_mul]

omit [DecidableEq ι] in
lemma gauss_pi {t : ℝ} (ht : 0 < t) :
    (∫⁻ u : ι → ℝ, ENNReal.ofReal (Real.exp (-(u ⬝ᵥ u)/(2*t)))) =
      ENNReal.ofReal ((2*Real.pi*t)^((Fintype.card ι : ℝ)/2)) := by
  let f := fun s : ℝ => Real.exp (-(1/(2*t))*s^2)
  have he (u : ι → ℝ) : Real.exp (-(u ⬝ᵥ u)/(2*t)) = ∏ i, f (u i) := by
    unfold f
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    simp only [sq, dotProduct]
    ring
  have hi := Integrable.fintype_prod (μ := fun _ : ι => volume) (f := fun _ : ι => f)
    (fun _ => integrable_exp_neg_mul_sq (by positivity))
  simp only [he]
  change (∫⁻ u : ι → ℝ, ENNReal.ofReal (∏ i, f (u i)) ∂Measure.pi (fun _ => volume)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun u => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le),
    integral_fintype_prod_eq_prod (E := fun _ => ℝ) (fun _ : ι => f)]
  simp only [f, integral_gaussian, Finset.prod_const, Finset.card_univ]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
  rw [one_div, div_inv_eq_mul]
  congr 2 <;> ring

open scoped MatrixOrder in
lemma gram_factor {U : Mat ι} (hU : U.PosDef) :
    ∃ B : Mat ι, 0 < B.det ∧ Bᴴ * B = U ∧ B.det⁻¹ = U.det^(-(1:ℝ)/2) := by
  let B := CFC.sqrt U
  have hn : 0 ≤ B := CFC.sqrt_nonneg U
  have he : Bᴴ * B = U := by
    rw [← star_eq_conjTranspose, (IsSelfAdjoint.of_nonneg hn).star_eq]
    exact CFC.sqrt_mul_sqrt_self U hU.posSemidef.nonneg
  have hs : B.det ^ 2 = U.det := by
    rw [← he, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, sq]
  have hp : 0 ≤ B.det := (nonneg_iff_posSemidef.mp hn).det_nonneg
  have hdp := hU.det_pos
  refine ⟨B, by nlinarith, he, ?_⟩
  rw [neg_div, Real.rpow_neg hdp.le, ← Real.sqrt_eq_rpow, ← hs, Real.sqrt_sq hp]

lemma gauss_quad {t : ℝ} (ht : 0 < t) {U : Mat ι} (hU : U.PosDef) (v : ι → ℝ) :
    (∫⁻ u : ι → ℝ, ENNReal.ofReal (Real.exp (-quad U (v-u)/(2*t)))) =
      ENNReal.ofReal (U.det^(-(1:ℝ)/2) * (2*Real.pi*t)^((Fintype.card ι : ℝ)/2)) := by
  obtain ⟨B, hd, hb, hid⟩ := gram_factor hU
  rw [← shift_integral volume v]
  have he (u : ι → ℝ) : quad U (v - (v + u)) = (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
    have hT : Bᴴ = Bᵀ := by ext; simp
    rw [show v - (v + u) = -u by abel, quad, mulVec_neg, neg_dotProduct, dotProduct_neg,
      neg_neg, ← hb, hT, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  simp only [he]
  rw [matrix_integral hd (fun y => ENNReal.ofReal (Real.exp (-(y ⬝ᵥ y)/(2*t)))), gauss_pi ht,
    ← ENNReal.ofReal_mul (inv_pos.mpr hd).le, hid]

end

section

noncomputable def tailInt (k b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t^(-k-1) * Real.exp (-b/t))

lemma tail_finite {k b : ℝ} (hk : 0 < k) (hb : 0 < b) :
    tailInt k b = ENNReal.ofReal (b^(-k) * Real.Gamma k) := by
  let f := fun x : ℝ => b * x⁻¹
  have hinv (x : ℝ) : f (f x) = x := by
    simp [f, mul_left_comm b, hb.ne']
  have hi : InjOn f (Ioi 0) := fun x _ y _ h => by
    rw [← hinv x, h, hinv]
  have him : f '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mul_pos hb (inv_pos.mpr hy)
    · intro hx
      exact ⟨f x, mul_pos hb (inv_pos.mpr hx), hinv _⟩
  have hd (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt f (b * -(x^2)⁻¹) (Ioi 0) x :=
    ((hasDerivAt_inv (ne_of_gt hx)).const_mul b).hasDerivWithinAt
  have hc := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi
    (fun t : ℝ => ENNReal.ofReal (t^(-k-1) * Real.exp (-b/t)))
  rw [him] at hc
  have hp : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun x => Real.exp (-x) * x^(k-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hx) _)
  rw [tailInt, hc, ENNReal.ofReal_mul (by positivity), Real.Gamma_eq_integral hk,
    ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hk) hp,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_mul, abs_neg, abs_of_pos hb, abs_of_pos (by positivity : 0 < (x^2)⁻¹),
    show -b/f x = -x by unfold f; field_simp, show f x = b * x⁻¹ from rfl,
    Real.mul_rpow hb.le (inv_pos.mpr hx).le, Real.inv_rpow hx.le,
    show (x^(-k-1))⁻¹ = x^(k+1) by rw [← Real.rpow_neg hx.le]; congr 1; ring,
    Real.rpow_add hx, Real.rpow_sub hb, Real.rpow_sub hx, Real.rpow_one, Real.rpow_one]
  field_simp

lemma tail_divergent {k b : ℝ} (hk : k ≤ 0) (hb : 0 < b) :
    tailInt k b = ∞ := by
  have hi : (∫⁻ t : ℝ in Ioi 1, ENNReal.ofReal (t^(-k-1))) = ∞ := by
    by_contra h
    have hp : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] fun t => t^(-k-1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact Real.rpow_nonneg (zero_le_one.trans (le_of_lt hx)) _
    have hf : IntegrableOn (fun t : ℝ => t^(-k-1)) (Ioi 1) :=
      ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hp).mpr (lt_top_iff_ne_top.mpr h)⟩
    have := (integrableOn_Ioi_rpow_iff one_pos).mp hf
    linarith
  have hc := (ENNReal.ofReal_pos.mpr (Real.exp_pos (-b))).ne'
  apply top_unique
  unfold tailInt
  refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
  rw [← ENNReal.mul_top hc, ← hi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 1 < t at ht
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (by linarith) _)
  rw [neg_div]
  exact neg_le_neg (div_le_self hb.le ht.le)

lemma tail_pos (k : ℝ) {b : ℝ} (hb : 0 < b) : 0 < tailInt k b := by
  rcases lt_or_ge 0 k with hk | hk
  · rw [tail_finite hk hb, ENNReal.ofReal_pos]
    exact mul_pos (by positivity) (Real.Gamma_pos_of_pos hk)
  · rw [tail_divergent hk hb]
    exact ENNReal.zero_lt_top

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def rowInt (s : ℝ) (v : ι → ℝ) (U : Mat ι) (α : ℝ) : ℝ≥0∞ :=
  ∫⁻ u : ι → ℝ, ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal
    (t ^ (-α) * Real.exp (-(s + quad U (v-u)) / (2*t)))

lemma rowInt_eval (s : ℝ) (v : ι → ℝ) {U : Mat ι} (hU : U.PosDef) (α : ℝ) :
    rowInt s v U α =
      ENNReal.ofReal ((2 * Real.pi)^((Fintype.card ι : ℝ)/2) * U.det^(-(1:ℝ)/2)) *
      tailInt (α - 1 - (Fintype.card ι : ℝ)/2) (s/2) := by
  have hm : Measurable (Function.uncurry (fun (u : ι → ℝ) (t : ℝ) => ENNReal.ofReal
      (t ^ (-α) * Real.exp (-(s + quad U (v-u)) / (2*t))))) := by
    simp only [quad, Matrix.mulVec, dotProduct, Pi.sub_apply]
    fun_prop
  rw [rowInt, lintegral_lintegral_swap hm.aemeasurable, tailInt,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  have he (u : ι → ℝ) :
      ENNReal.ofReal (t ^ (-α) * Real.exp (-(s + quad U (v-u)) / (2*t))) =
        ENNReal.ofReal (t ^ (-α) * Real.exp (-(s/2)/t)) *
          ENNReal.ofReal (Real.exp (-quad U (v-u)/(2*t))) := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    have he' : -(s + quad U (v-u)) / (2*t) = -(s/2)/t + -quad U (v-u)/(2*t) := by ring
    rw [he']
  simp only [he]
  have hd := hU.det_pos
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gauss_quad ht hU v,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) ht.le,
    show -(α-1-(Fintype.card ι : ℝ)/2) - 1 = -α + (Fintype.card ι : ℝ)/2 by ring,
    Real.rpow_add ht]
  ring

lemma rowInt_pos {s : ℝ} (hs : 0 < s) (v : ι → ℝ) {U : Mat ι} (hU : U.PosDef) (α : ℝ) :
    0 < rowInt s v U α := by
  rw [rowInt_eval s v hU]
  have hd := hU.det_pos
  exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by positivity), tail_pos _ (by positivity)⟩

lemma rowInt_finite {s : ℝ} (hs : 0 < s) (v : ι → ℝ) {U : Mat ι} (hU : U.PosDef)
    {α : ℝ} (hα : 0 < α - 1 - (Fintype.card ι : ℝ)/2) :
    rowInt s v U α = ENNReal.ofReal (factor (Fintype.card ι) α U.det s) := by
  have hd := hU.det_pos
  rw [rowInt_eval s v hU, tail_finite hα (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  unfold factor
  rw [mul_assoc _ ((s/2)^_)]

lemma rowInt_divergent {s : ℝ} (hs : 0 < s) (v : ι → ℝ) {U : Mat ι} (hU : U.PosDef)
    {α : ℝ} (hα : α - 1 - (Fintype.card ι : ℝ)/2 ≤ 0) : rowInt s v U α = ∞ := by
  have hd := hU.det_pos
  rw [rowInt_eval s v hU, tail_divergent hα (by positivity)]
  exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma kernel_finite (α : ℝ) (U A : Mat ι) : kernel α U A ≠ ∞ := by
  unfold kernel
  split <;> simp

lemma lower_power {A : Mat ι} (hA : A.PosDef) (U : Mat ι) (α : ℝ) :
    ENNReal.ofReal A.det * kernel α U A = kernel (α-1) U A := by
  have hd := hA.det_pos
  unfold kernel
  rw [if_pos hA, if_pos hA, ← ENNReal.ofReal_mul hd.le,
    show -(α-1) = 1 + -α by ring, Real.rpow_add hd, Real.rpow_one, mul_assoc]

lemma inner_block {A : Mat ι} (hA : A.PosDef) (s : ℝ) (v : ι → ℝ) (U : Mat ι)
    (α : ℝ) (u : ι → ℝ) :
    (∫⁻ c : ℝ, kernel α (expanded s v U) (border c (A *ᵥ u) A)) =
      kernel α U A * ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal
        (t ^ (-α) * Real.exp (-(s + quad U (v-u)) / (2*t))) := by
  rw [← shift_integral volume (quad A u), ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_const_mul' _ _ (kernel_finite _ _ _)]
  apply lintegral_congr
  intro t
  rw [← expanded_border t u hA, rec_step hA]
  by_cases ht : 0 < t
  · rw [if_pos ht, mul_one, indicator_of_mem (mem_Ioi.mpr ht)]
  · rw [if_neg ht, mul_zero, indicator_of_notMem (mt mem_Ioi.mp ht), mul_zero]

lemma block_integral (A : Mat ι) (s : ℝ) (v : ι → ℝ) (U : Mat ι) (α : ℝ) :
    (∫⁻ h : ι → ℝ, ∫⁻ c : ℝ, kernel α (expanded s v U) (border c h A)) =
      rowInt s v U α * kernel (α-1) U A := by
  by_cases hA : A.PosDef
  · have hd := hA.det_pos
    have hj (F : (ι → ℝ) → ℝ≥0∞) :
        (∫⁻ h, F h) = ENNReal.ofReal A.det * ∫⁻ u, F (A *ᵥ u) := by
      rw [matrix_integral hd, ← mul_assoc, ENNReal.ofReal_inv_of_pos hd,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top, one_mul]
    rw [hj]
    simp only [inner_block hA]
    rw [lintegral_const_mul' _ _ (kernel_finite _ _ _), ← mul_assoc, lower_power hA, mul_comm]
    rfl
  · have hn (c : ℝ) (h : ι → ℝ) : ¬(border c h A).PosDef :=
      fun he => hA (he.submatrix Sum.inr_injective)
    simp [kernel, hA, hn]

end

section

lemma card_ix (n : ℕ) : Fintype.card (Ix n) = n := by
  induction n with
  | zero =>
    change Fintype.card Empty = _
    simp
  | succ n ih =>
    change Fintype.card (Unit ⊕ Ix n) = _
    rw [Fintype.card_sum, ih, Fintype.card_unit, add_comm]

lemma empty_int (α : ℝ) (W : Mat (Ix 0)) : symInt 0 (kernel α W) = 1 := by
  let : IsEmpty (Ix 0) := inferInstanceAs (IsEmpty Empty)
  have hp : (0 : Mat (Ix 0)).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ (fun x hx => False.elim (hx (Subsingleton.elim _ _)))
    exact Subsingleton.elim _ _
  rw [symInt, kernel, if_pos hp, det_isEmpty, trace_eq_zero_of_isEmpty]
  simp

lemma symInt_succ (n : ℕ) {W : Mat (Unit ⊕ Ix n)} (hw : W.PosDef) (α : ℝ) :
    ∃ v : Ix n → ℝ, 0 < pivot W ∧
      symInt (n+1) (kernel α W) =
        symInt n (fun A => rowInt (pivot W) v W.toBlocks₂₂ α * kernel (α-1) W.toBlocks₂₂ A) := by
  obtain ⟨v, he⟩ := expanded_all hw
  have hp : (expanded (pivot W) v W.toBlocks₂₂).PosDef := he ▸ hw
  refine ⟨v, ((expanded_pd _ _ _).mp hp).1, ?_⟩
  rw [symInt]
  apply congrArg (symInt n)
  funext A
  conv_lhs => rw [he]
  exact block_integral _ _ _ _ _

lemma full_finite (n : ℕ) {W : Mat (Ix n)} (hw : W.PosDef) {α : ℝ} (hα : (n : ℝ) < α) :
    symInt n (kernel α W) = ENNReal.ofReal (closedForm n α W) := by
  induction n generalizing α with
  | zero => rw [empty_int, closedForm, ENNReal.ofReal_one]
  | succ n ih =>
    change Mat (Unit ⊕ Ix n) at W
    have hu : W.toBlocks₂₂.PosDef := hw.submatrix Sum.inr_injective
    obtain ⟨v, hp, he⟩ := symInt_succ n hw α
    push_cast at hα
    have hf := rowInt_finite hp v hu (α := α) (by rw [card_ix]; linarith)
    rw [card_ix] at hf
    have hfp := rowInt_pos hp v hu α
    rw [hf, ENNReal.ofReal_pos] at hfp
    rw [he, hf, symInt_mul _ _ ENNReal.ofReal_ne_top, ih hu (by linarith),
      ← ENNReal.ofReal_mul hfp.le]
    rfl

lemma full_divergent (n : ℕ) (hn : 0 < n) {W : Mat (Ix n)} (hw : W.PosDef)
    {α : ℝ} (hα : α ≤ (n : ℝ)) : symInt n (kernel α W) = ∞ := by
  induction n generalizing α with
  | zero => omega
  | succ n ih =>
    change Mat (Unit ⊕ Ix n) at W
    have hu : W.toBlocks₂₂.PosDef := hw.submatrix Sum.inr_injective
    obtain ⟨v, hp, he⟩ := symInt_succ n hw α
    rw [he]
    push_cast at hα
    rcases eq_or_lt_of_le (Nat.zero_le n) with hz | hpos
    · subst n
      have ht := rowInt_divergent hp v hu (α := α) (by rw [card_ix]; push_cast at *; linarith)
      change rowInt (pivot W) v W.toBlocks₂₂ α * symInt 0 (kernel (α-1) W.toBlocks₂₂) = ∞
      rw [ht, empty_int, mul_one]
    · let c := min (rowInt (pivot W) v W.toBlocks₂₂ α) 1
      have hc : 0 < c := lt_min (rowInt_pos hp v hu _) one_pos
      have ht : c ≠ ∞ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
      apply top_unique
      calc
        ∞ = symInt n (fun A => c * kernel (α-1) W.toBlocks₂₂ A) := by
          rw [symInt_mul n c ht, ih hpos hu (by linarith), ENNReal.mul_top hc.ne']
        _ ≤ _ := symInt_mono _ fun A => mul_le_mul_left (min_le_left _ _) _

end

end OMA.S_mo_398216

open OMA.S_mo_398216

theorem OMA.solution : type_of% @OMA.S_mo_398216.main := by
  intro q hq a ha b W hw α
  have hz : (a⁻¹ • (vec b * (vec b)ᴴ)).IsHermitian := by
    unfold Matrix.IsHermitian
    simp
  rw [← symInt_translate q _ hz]
  simp only [initial_step ha]
  rw [symInt_mul _ _ ENNReal.ofReal_ne_top]
  have hr : (residual a b W).PosDef := residual_pd hw
  have hp : 0 < a ^ (-α) * Real.exp (-W.toBlocks₁₁ () () / (2*a)) := by positivity
  split
  next h => rw [full_finite q hr h, ← ENNReal.ofReal_mul hp.le]
  next h => rw [full_divergent q hq hr (le_of_not_gt h), ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
