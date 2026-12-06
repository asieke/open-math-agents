import OMAStatements.S_mo_26152

open scoped BigOperators Matrix
open Matrix Finset

namespace MO26152

-- First half of Cauchy-Binet: expand the Gram-type determinant over row selections.
lemma cb1 {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    (Aᵀ * B).det = ∑ f : Fin d → Fin m, (A.submatrix f id).det * ∏ i, B (f i) i := by
  have h1 : ∀ f : Fin d → Fin m, (A.submatrix f id).det =
      ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (f i) (σ i) := by
    intro f
    rw [← det_transpose, det_apply']
    rfl
  simp only [h1, det_apply', mul_apply, transpose_apply, prod_univ_sum, Fintype.piFinset_univ,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [prod_mul_distrib]; ring

-- Cauchy-Binet over ordered row selections.
lemma cb2 {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    ∑ f : Fin d → Fin m, (A.submatrix f id).det * (B.submatrix f id).det =
      (d.factorial : ℝ) * (Aᵀ * B).det := by
  have h1 : ∀ f : Fin d → Fin m, (B.submatrix f id).det =
      ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, B (f (σ i)) i := by
    intro f
    rw [det_apply']
    rfl
  have h2 : ∀ (σ : Equiv.Perm (Fin d)) (f : Fin d → Fin m),
      (A.submatrix f id).det * ((Equiv.Perm.sign σ : ℤ) : ℝ) = (A.submatrix (f ∘ σ) id).det := by
    intro σ f
    have : A.submatrix (f ∘ σ) id = (A.submatrix f id).submatrix σ id := by
      ext i j; rfl
    rw [this, det_permute]; ring
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h3 : ∀ σ : Equiv.Perm (Fin d),
      ∑ f : Fin d → Fin m, (A.submatrix f id).det *
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, B (f (σ i)) i) = (Aᵀ * B).det := by
    intro σ
    rw [cb1]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ ?_
    intro f
    rw [← mul_assoc, h2]
    congr 1
  simp only [h3]
  simp [Fintype.card_perm]

-- Cramer's rule for one square subsystem, in a form valid for singular selections too.
lemma term_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ) (j : Fin d)
    (f : Fin d → Fin m) :
    (A.submatrix f id).det ^ 2 * ((A.submatrix f id)⁻¹ *ᵥ (y ∘ f)) j =
      (A.submatrix f id).det * ((A.updateCol j y).submatrix f id).det := by
  have hupd : (A.updateCol j y).submatrix f id = (A.submatrix f id).updateCol j (y ∘ f) := by
    ext i k
    simp [updateCol_apply]
  by_cases h0 : (A.submatrix f id).det = 0
  · rw [h0]; simp
  · have hu : IsUnit (A.submatrix f id).det := isUnit_iff_ne_zero.mpr h0
    have hc := det_smul_inv_mulVec_eq_cramer (A.submatrix f id) (y ∘ f) hu
    have hcj := congrFun hc j
    rw [cramer_apply] at hcj
    rw [hupd, ← hcj]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

lemma volume_sampling {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ)
    (hdet : (Aᵀ * A).det ≠ 0) (j : Fin d) :
    ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) j =
      (∑ f : Fin d → Fin m, (A.submatrix f id).det ^ 2 *
          ((A.submatrix f id)⁻¹ *ᵥ (y ∘ f)) j) /
        (∑ f : Fin d → Fin m, (A.submatrix f id).det ^ 2) := by
  have hD : (∑ f : Fin d → Fin m, (A.submatrix f id).det ^ 2) =
      (d.factorial : ℝ) * (Aᵀ * A).det := by
    rw [← cb2]
    exact Finset.sum_congr rfl fun f _ => by ring
  have hN : (∑ f : Fin d → Fin m, (A.submatrix f id).det ^ 2 *
      ((A.submatrix f id)⁻¹ *ᵥ (y ∘ f)) j) =
      (d.factorial : ℝ) * (Aᵀ * A.updateCol j y).det := by
    rw [← cb2]
    exact Finset.sum_congr rfl fun f _ => term_eq A y j f
  have hu : IsUnit (Aᵀ * A).det := isUnit_iff_ne_zero.mpr hdet
  have hc := congrFun (det_smul_inv_mulVec_eq_cramer (Aᵀ * A) (Aᵀ *ᵥ y) hu) j
  rw [cramer_apply, ← mul_updateCol] at hc
  simp only [Pi.smul_apply, smul_eq_mul] at hc
  have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
  rw [hN, hD, ← hc]
  field_simp

open OMA.S_mo_26152

lemma wedge_sum {m : ℕ} (a b u v : Fin m → ℝ) :
    ∑ i, ∑ j, wedge a b i j * wedge u v i j =
      2 * (dot a u * dot b v - dot a v * dot b u) := by
  have e : ∀ p q r s : Fin m → ℝ, dot p q * dot r s = ∑ i, ∑ j, p i * q i * (r j * s j) := by
    intro p q r s
    unfold dot
    rw [Finset.sum_mul_sum]
  have e' : ∀ p q r s : Fin m → ℝ, dot p q * dot r s = ∑ i, ∑ j, p j * q j * (r i * s i) := by
    intro p q r s
    rw [e, Finset.sum_comm]
  have e1 := e a u b v
  have e2 := e a v b u
  have e3 := e' a v b u
  have e4 := e' a u b v
  have h2 : (2 : ℝ) * (dot a u * dot b v - dot a v * dot b u) =
      (∑ i, ∑ j, a i * u i * (b j * v j)) - (∑ i, ∑ j, a i * v i * (b j * u j))
        - (∑ i, ∑ j, a j * v j * (b i * u i)) + (∑ i, ∑ j, a j * u j * (b i * v i)) := by
    linear_combination e1 + e4 - e2 - e3
  rw [h2]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold wedge
  ring

lemma average_eq {m : ℕ} (a b u v : Fin m → ℝ) :
    average a b u v =
      (dot a u * dot b v - dot a v * dot b u) / (dot a a * dot b b - dot a b * dot a b) := by
  have hm : mass a b = 2 * (dot a a * dot b b - dot a b * dot a b) := by
    have h := wedge_sum a b a b
    have hba : dot b a = dot a b := by
      unfold dot
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hba] at h
    rw [← h]
    unfold mass
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hn : (∑ i, ∑ j, (wedge a b i j) ^ 2 * (wedge u v i j / wedge a b i j)) =
      2 * (dot a u * dot b v - dot a v * dot b u) := by
    rw [← wedge_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : wedge a b i j = 0
    · rw [h0]; simp
    · field_simp
  unfold average
  rw [hn, hm]
  rw [mul_div_mul_left _ _ (two_ne_zero)]

lemma loss_expand {m : ℕ} (a b y : Fin m → ℝ) (s t : ℝ) :
    loss (fun i => a i * s + b i * t) y =
      s ^ 2 * dot a a + 2 * s * t * dot a b + t ^ 2 * dot b b
        - 2 * s * dot a y - 2 * t * dot b y + dot y y := by
  unfold loss dot
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma quad_nonneg {m : ℕ} (a b : Fin m → ℝ) (p q : ℝ) :
    0 ≤ p ^ 2 * dot a a + 2 * p * q * dot a b + q ^ 2 * dot b b := by
  have : p ^ 2 * dot a a + 2 * p * q * dot a b + q ^ 2 * dot b b =
      ∑ i, (a i * p + b i * q) ^ 2 := by
    unfold dot
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma part1 (m : ℕ) (a b y : Fin m → ℝ) (hmass : 0 < mass a b) (s t : ℝ) :
    loss (fun i => a i * average a b y b + b i * average a b a y) y ≤
      loss (fun i => a i * s + b i * t) y := by
  have hba : dot b a = dot a b := by
    unfold dot
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hm : mass a b = 2 * (dot a a * dot b b - dot a b * dot a b) := by
    have h := wedge_sum a b a b
    rw [hba] at h
    rw [← h]
    unfold mass
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hG : 0 < dot a a * dot b b - dot a b * dot a b := by
    rw [hm] at hmass
    linarith
  have hG0 : dot a a * dot b b - dot a b * dot a b ≠ 0 := ne_of_gt hG
  have hx1 : average a b y b =
      (dot a y * dot b b - dot a b * dot b y) / (dot a a * dot b b - dot a b * dot a b) := by
    rw [average_eq]
  have hx2 : average a b a y =
      (dot a a * dot b y - dot a y * dot a b) / (dot a a * dot b b - dot a b * dot a b) := by
    rw [average_eq, hba]
  have n1 : dot a a * average a b y b + dot a b * average a b a y = dot a y := by
    rw [hx1, hx2, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hG0]; ring
  have n2 : dot a b * average a b y b + dot b b * average a b a y = dot b y := by
    rw [hx1, hx2, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hG0]; ring
  have hq := quad_nonneg a b (s - average a b y b) (t - average a b a y)
  rw [loss_expand, loss_expand]
  generalize average a b y b = x1 at *
  generalize average a b a y = x2 at *
  have key : (s ^ 2 * dot a a + 2 * s * t * dot a b + t ^ 2 * dot b b
        - 2 * s * dot a y - 2 * t * dot b y + dot y y)
      - (x1 ^ 2 * dot a a + 2 * x1 * x2 * dot a b + x2 ^ 2 * dot b b
        - 2 * x1 * dot a y - 2 * x2 * dot b y + dot y y)
      = (s - x1) ^ 2 * dot a a + 2 * (s - x1) * (t - x2) * dot a b + (t - x2) ^ 2 * dot b b := by
    linear_combination 2 * (s - x1) * n1 + 2 * (t - x2) * n2
  linarith

lemma pred_add {m d : ℕ} (A : Fin m → Fin d → ℝ) (x h : Fin d → ℝ) (i : Fin m) :
    prediction A (x + h) i = prediction A x i + prediction A h i := by
  unfold prediction dot
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma part3a {m d : ℕ} (A : Fin m → Fin d → ℝ) (x : Fin d → ℝ) (y : Fin m → ℝ)
    (hne : ∀ j, (∑ i, (prediction A x i - y i) * A i j) = 0) (h : Fin d → ℝ) :
    loss (prediction A (x + h)) y =
      loss (prediction A x) y + dot (prediction A h) (prediction A h) := by
  have hcross : ∑ i, (prediction A x i - y i) * prediction A h i = 0 := by
    have : ∀ i, (prediction A x i - y i) * prediction A h i =
        ∑ j, (prediction A x i - y i) * A i j * h j := by
      intro i
      conv_lhs => rw [show prediction A h i = ∑ j, A i j * h j from rfl]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, hne j, zero_mul]
  have hexp : loss (prediction A (x + h)) y =
      loss (prediction A x) y + 2 * (∑ i, (prediction A x i - y i) * prediction A h i) +
        dot (prediction A h) (prediction A h) := by
    unfold loss dot
    simp only [pred_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, hcross]
  ring

end MO26152

theorem OMA.solution : type_of% @OMA.S_mo_26152.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m a b y hmass x₁ x₂ s t
    exact MO26152.part1 m a b y hmass s t
  · intro m d A y hdet j
    exact MO26152.volume_sampling A y hdet j
  · intro m d A x y hne h
    have h3 := MO26152.part3a A x y hne h
    refine ⟨h3, ?_⟩
    intro k E hk hkh hE
    rw [le_div_iff₀ hk]
    rw [h3] at hE
    linarith
