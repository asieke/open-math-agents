import OMAStatements.S_mo_122594

namespace OMA.S_mo_122594

open NormedSpace Matrix

lemma exp_mem_SO {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hX : X.transpose = -X) :
    exp X ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ := by
  have hneg : exp (-X) * exp X = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl X)), neg_add_cancel,
      NormedSpace.exp_zero]
  have hT : (exp X).transpose = exp (-X) := by
    rw [← Matrix.exp_transpose, hX]
  have hO : (exp X).transpose * exp X = 1 := by rw [hT, hneg]
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']; exact hO
  · have h1 : (exp X).det * (exp X).det = 1 := by
      have := congrArg Matrix.det hO
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    have h2 : exp X = exp ((1/2 : ℝ) • X) * exp ((1/2 : ℝ) • X) := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
      norm_num
    have h3 : (exp X).det = (exp ((1/2 : ℝ) • X)).det * (exp ((1/2 : ℝ) • X)).det := by
      conv_lhs => rw [h2]
      rw [Matrix.det_mul]
    have h4 : 0 ≤ (exp X).det := by rw [h3]; exact mul_self_nonneg _
    have h5 : (exp X).det = 1 := by nlinarith
    exact h5


noncomputable def Xmat (n : ℕ) (u : Fin (n + 1) → ℝ) (θ : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  θ • (Matrix.vecMulVec (Pi.single (Fin.last n) (1 : ℝ)) u -
    Matrix.vecMulVec u (Pi.single (Fin.last n) (1 : ℝ)))

lemma Xmat_mem {n : ℕ} (u : Fin (n + 1) → ℝ) (θ : ℝ) : Xmat n u θ ∈ hSet n := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Xmat, Matrix.vecMulVec_apply]
    ring
  · intro i j hi hj
    simp [Xmat, Matrix.vecMulVec_apply, hi, hj]

lemma Xmat_e {n : ℕ} (u : Fin (n + 1) → ℝ) (θ : ℝ) (hu : u (Fin.last n) = 0) (huu : u ⬝ᵥ u = 1) :
    Xmat n u θ *ᵥ Pi.single (Fin.last n) (1 : ℝ) = -θ • u := by
  rw [Xmat, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
    Matrix.vecMulVec_mulVec]
  simp [hu]

lemma Xmat_u {n : ℕ} (u : Fin (n + 1) → ℝ) (θ : ℝ) (hu : u (Fin.last n) = 0) (huu : u ⬝ᵥ u = 1) :
    Xmat n u θ *ᵥ u = θ • Pi.single (Fin.last n) (1 : ℝ) := by
  rw [Xmat, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
    Matrix.vecMulVec_mulVec]
  simp [hu, huu]


lemma Xmat_pow_even {n : ℕ} (u : Fin (n + 1) → ℝ) (θ : ℝ) (hu : u (Fin.last n) = 0)
    (huu : u ⬝ᵥ u = 1) (j : ℕ) :
    (Xmat n u θ ^ (2 * j)) *ᵥ Pi.single (Fin.last n) (1 : ℝ) =
      ((-1) ^ j * θ ^ (2 * j)) • Pi.single (Fin.last n) (1 : ℝ) := by
  induction j with
  | zero => rw [Nat.mul_zero, pow_zero, Matrix.one_mulVec]; simp
  | succ j ih =>
    have h2 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    rw [h2, pow_succ, pow_succ, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Xmat_e u θ hu huu, Matrix.mulVec_smul, Xmat_u u θ hu huu, Matrix.mulVec_smul,
      Matrix.mulVec_smul, ih, smul_smul, smul_smul]
    congr 1
    ring

lemma exp_Xmat_e {n : ℕ} (u : Fin (n + 1) → ℝ) (θ : ℝ) (hu : u (Fin.last n) = 0)
    (huu : u ⬝ᵥ u = 1) :
    exp (Xmat n u θ) *ᵥ Pi.single (Fin.last n) (1 : ℝ) =
      Real.cos θ • Pi.single (Fin.last n) (1 : ℝ) - Real.sin θ • u := by
  open scoped Matrix.Norms.Operator in
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Xmat n u θ)
  let φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →+ (Fin (n + 1) → ℝ) :=
    { toFun := fun A => A *ᵥ Pi.single (Fin.last n) (1 : ℝ)
      map_zero' := Matrix.zero_mulVec _
      map_add' := fun A B => Matrix.add_mulVec _ _ _ }
  have hφ : Continuous φ := by
    show Continuous (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ =>
      A *ᵥ Pi.single (Fin.last n) (1 : ℝ))
    exact Continuous.matrix_mulVec continuous_id continuous_const
  have h1 := hs.map φ hφ
  have hev : HasSum (fun j : ℕ => φ (((2 * j).factorial⁻¹ : ℝ) • Xmat n u θ ^ (2 * j)))
      (Real.cos θ • Pi.single (Fin.last n) (1 : ℝ)) := by
    have := (Real.hasSum_cos θ).smul_const (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ)
    have key : ∀ j : ℕ, φ (((2 * j).factorial⁻¹ : ℝ) • Xmat n u θ ^ (2 * j)) =
        ((-1) ^ j * θ ^ (2 * j) / ((2 * j).factorial : ℝ)) •
          (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) := by
      intro j
      show (((2 * j).factorial⁻¹ : ℝ) • Xmat n u θ ^ (2 * j)) *ᵥ _ = _
      rw [Matrix.smul_mulVec, Xmat_pow_even u θ hu huu, smul_smul]
      congr 1
      field_simp
    rw [show (fun j : ℕ => φ (((2 * j).factorial⁻¹ : ℝ) • Xmat n u θ ^ (2 * j))) = _ from funext key]
    exact this
  have hod : HasSum (fun j : ℕ => φ (((2 * j + 1).factorial⁻¹ : ℝ) • Xmat n u θ ^ (2 * j + 1)))
      (-(Real.sin θ • u)) := by
    have := ((Real.hasSum_sin θ).smul_const u).neg
    have key : ∀ j : ℕ, φ (((2 * j + 1).factorial⁻¹ : ℝ) • Xmat n u θ ^ (2 * j + 1)) =
        -(((-1) ^ j * θ ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) • u) := by
      intro j
      show (((2 * j + 1).factorial⁻¹ : ℝ) • Xmat n u θ ^ (2 * j + 1)) *ᵥ _ = _
      rw [Matrix.smul_mulVec, pow_succ', ← Matrix.mulVec_mulVec, Xmat_pow_even u θ hu huu,
        Matrix.mulVec_smul, Xmat_e u θ hu huu, smul_smul, smul_smul, ← neg_smul]
      congr 1
      field_simp
      ring
    rw [show (fun j : ℕ => φ (((2 * j + 1).factorial⁻¹ : ℝ) • Xmat n u θ ^ (2 * j + 1))) = _
      from funext key]
    exact this
  have h2 := HasSum.even_add_odd (f := fun k : ℕ => φ (((k.factorial)⁻¹ : ℝ) • Xmat n u θ ^ k))
    hev hod
  have h3 := h1.unique h2
  rw [sub_eq_add_neg]
  exact h3

lemma exists_X {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : v ⬝ᵥ v = 1)
    (hn : n = 0 → v = Pi.single (Fin.last n) (1 : ℝ)) :
    ∃ X ∈ hSet n, exp X *ᵥ Pi.single (Fin.last n) (1 : ℝ) = v := by
  set e : Fin (n + 1) → ℝ := Pi.single (Fin.last n) (1 : ℝ) with he
  set c : ℝ := v (Fin.last n) with hc
  set w : Fin (n + 1) → ℝ := v - c • e with hw
  have hwL : w (Fin.last n) = 0 := by simp [hw, he, hc]
  have hww : w ⬝ᵥ w = 1 - c ^ 2 := by
    have h1 : v ⬝ᵥ e = c := by simp [he, hc]
    have h2 : e ⬝ᵥ e = 1 := by simp [he]
    simp only [hw, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, h1, h2,
      dotProduct_comm e v, hv, smul_eq_mul]
    ring
  have hnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))
  have hvw : v = w + c • e := by simp [hw]
  by_cases hw0 : w = 0
  · have hc2 : c ^ 2 = 1 := by
      have : w ⬝ᵥ w = 0 := by rw [hw0]; simp
      linarith
    have hve : v = c • e := by rw [hvw, hw0]; simp
    have hc' : c = 1 ∨ c = -1 := by
      have : (c - 1) * (c + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases hc' with h | h
    · refine ⟨0, ⟨by simp, by simp⟩, ?_⟩
      rw [NormedSpace.exp_zero, Matrix.one_mulVec, hve, h, one_smul]
    · have hn0 : n ≠ 0 := by
        intro h0
        have := hn h0
        have h3 : c = 1 := by
          have := congrFun this (Fin.last n)
          simpa [hc, he] using this
        linarith
      have hL0 : Fin.last n ≠ (0 : Fin (n + 1)) := by
        intro h0
        apply hn0
        have := congrArg Fin.val h0
        simpa using this
      refine ⟨Xmat n (Pi.single 0 1) Real.pi, Xmat_mem _ _, ?_⟩
      rw [exp_Xmat_e _ _ (by simp [hL0]) (by simp)]
      rw [hve, h]
      simp [he]
  · have hpos : 0 < w ⬝ᵥ w := by
      rcases hnn.lt_or_eq with h | h
      · exact h
      · exfalso; apply hw0
        have := h.symm
        simpa using this
    have hs : 0 < Real.sqrt (w ⬝ᵥ w) := Real.sqrt_pos.mpr hpos
    have hss : Real.sqrt (w ⬝ᵥ w) * Real.sqrt (w ⬝ᵥ w) = w ⬝ᵥ w := Real.mul_self_sqrt hnn
    set s := Real.sqrt (w ⬝ᵥ w) with hsdef
    have hc1 : -1 ≤ c ∧ c ≤ 1 := by
      constructor <;> nlinarith
    refine ⟨Xmat n (-(1 / s) • w) (Real.arccos c), Xmat_mem _ _, ?_⟩
    have hu : (-(1 / s) • w) (Fin.last n) = 0 := by simp [hwL]
    have huu : (-(1 / s) • w) ⬝ᵥ (-(1 / s) • w) = 1 := by
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      field_simp
      linarith
    rw [exp_Xmat_e _ _ hu huu, Real.cos_arccos hc1.1 hc1.2, Real.sin_arccos]
    have : Real.sqrt (1 - c ^ 2) = s := by rw [← hww]
    rw [this, hvw, smul_smul]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring

lemma H_le_SO (n : ℕ) : H n ≤ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ := by
  unfold H
  rw [Submonoid.closure_le]
  rintro _ ⟨X, hX, rfl⟩
  exact exp_mem_SO X hX.1

lemma mulVec_e_dot {n : ℕ} (k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hk : k ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) :
    (k *ᵥ Pi.single (Fin.last n) (1 : ℝ)) ⬝ᵥ (k *ᵥ Pi.single (Fin.last n) (1 : ℝ)) = 1 := by
  have hO : kᵀ * k = 1 := by
    have h1 : k ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := hk.1
    rw [Matrix.mem_orthogonalGroup_iff'] at h1
    exact h1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO,
    Matrix.one_mulVec]
  simp

lemma mulVec_e_fin1 (k : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ)
    (hk : k ∈ Matrix.specialOrthogonalGroup (Fin (0 + 1)) ℝ) :
    k *ᵥ Pi.single (Fin.last 0) (1 : ℝ) = Pi.single (Fin.last 0) (1 : ℝ) := by
  have hd : k 0 0 = 1 := by
    have h1 : k.det = 1 := hk.2
    rw [Matrix.det_fin_one k] at h1
    exact h1
  ext i
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  simp [Matrix.mulVec, dotProduct, hd]

theorem main_proof : ∀ (n : ℕ) (k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
    k ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ ↔
      ∃ h ∈ H n, ∃ m ∈ M n, k = h * m := by
  intro n k
  constructor
  · intro hk
    obtain ⟨X, hX, hXe⟩ := exists_X (k *ᵥ Pi.single (Fin.last n) (1 : ℝ)) (mulVec_e_dot k hk)
      (by rintro rfl; exact mulVec_e_fin1 k hk)
    have hXneg : (-X).transpose = -(-X) := by rw [Matrix.transpose_neg, hX.1]
    have hneg : exp (-X) * exp X = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl X)), neg_add_cancel,
        NormedSpace.exp_zero]
    have hpos : exp X * exp (-X) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X)), add_neg_cancel,
        NormedSpace.exp_zero]
    refine ⟨exp X, Submonoid.subset_closure ⟨X, hX, rfl⟩, exp (-X) * k, ⟨?_, ?_⟩, ?_⟩
    · exact Submonoid.mul_mem _ (exp_mem_SO _ hXneg) hk
    · rw [← Matrix.mulVec_mulVec, ← hXe, Matrix.mulVec_mulVec, hneg, Matrix.one_mulVec]
    · rw [← Matrix.mul_assoc, hpos, Matrix.one_mul]
  · rintro ⟨h, hh, m, hm, rfl⟩
    exact Submonoid.mul_mem _ (H_le_SO n hh) hm.1

end OMA.S_mo_122594

theorem OMA.solution : type_of% @OMA.S_mo_122594.main := by
  exact OMA.S_mo_122594.main_proof
