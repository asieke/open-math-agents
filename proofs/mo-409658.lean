import OMAStatements.S_mo_409658

open Complex Real

namespace MOx

noncomputable def F (g h : Circle) : ℝ := ((g : ℂ).im * (h : ℂ).im * ((g * h : Circle) : ℂ).im) ^ 3

lemma F_one_left (h : Circle) : F 1 h = 0 := by simp [F]
lemma F_one_right (h : Circle) : F h 1 = 0 := by simp [F]
lemma im_inv (g : Circle) : ((g⁻¹ : Circle) : ℂ).im = -(g : ℂ).im := by
  rw [Circle.coe_inv_eq_conj, conj_im]
lemma F_inv_left (g h : Circle) : F g⁻¹ (g * h) = -F g h := by
  simp only [F, inv_mul_cancel_left, im_inv]; ring
lemma F_inv_right (g h : Circle) : F (g * h) h⁻¹ = -F g h := by
  simp only [F, mul_inv_cancel_right, im_inv, Circle.coe_mul]; ring

def L : Type := Circle × Circle

noncomputable def lmul (x y : Circle × Circle) : Circle × Circle :=
  (x.1 * y.1, x.2 * y.2 * Circle.exp (F x.1 y.1 / 10))

noncomputable def linv (x : Circle × Circle) : Circle × Circle := (x.1⁻¹, x.2⁻¹)

noncomputable instance : OMA.S_mo_409658.IPLoop L where
  mul := lmul
  one := ((1 : Circle), (1 : Circle))
  inv := linv
  one_mul := by
    intro a
    change lmul (1, 1) a = a
    simp [lmul, F_one_left]
    rfl
  mul_one := by
    intro a
    change lmul a (1, 1) = a
    simp [lmul, F_one_right]
    rfl
  mul_inv_cancel_left := by
    intro x y
    change lmul (linv x) (lmul x y) = y
    simp only [lmul, linv, inv_mul_cancel_left, F_inv_left, neg_div, Circle.exp_neg]
    ext1
    · rfl
    · simp only; group
  mul_inv_cancel_right := by
    intro x y
    change lmul (lmul x y) (linv y) = x
    simp only [lmul, linv, mul_inv_cancel_right, F_inv_right, neg_div, Circle.exp_neg]
    ext1
    · rfl
    · simp only
      rw [mul_right_comm (x.2 * y.2), mul_inv_cancel_right, mul_inv_cancel_right]

noncomputable instance : MetricSpace L := inferInstanceAs (MetricSpace (Circle × Circle))
noncomputable instance : CompactSpace L := inferInstanceAs (CompactSpace (Circle × Circle))
noncomputable instance : T2Space L := inferInstanceAs (T2Space (Circle × Circle))
noncomputable instance : MeasurableSpace L := borel L
noncomputable instance : BorelSpace L := ⟨rfl⟩

lemma contF : Continuous (fun p : Circle × Circle => F p.1 p.2) := by
  unfold F; fun_prop

noncomputable instance : ContinuousMul L := by
  constructor
  change Continuous (fun p : (Circle × Circle) × (Circle × Circle) => lmul p.1 p.2)
  unfold lmul
  have := contF
  fun_prop

noncomputable instance : ContinuousInv L := by
  constructor
  change Continuous (fun p : Circle × Circle => linv p)
  unfold linv
  fun_prop

-- The non-equicontinuous shear.

noncomputable def p : Circle := ⟨⟨3/5, 4/5⟩, mem_sphere_zero_iff_norm.2 (by
  rw [Complex.norm_def, Complex.normSq_mk]; norm_num)⟩

lemma p_re : (p : ℂ).re = 3/5 := rfl
lemma p_im : (p : ℂ).im = 4/5 := rfl

noncomputable def Dl (g : Circle) : ℝ := F p g + F p (p * g) + F (p * p)⁻¹ (p * (p * g))

lemma coe_exp_pi_div_two : ((Circle.exp (π / 2) : Circle) : ℂ) = I := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

lemma Dl_one : Dl 1 = 56623104 / 244140625 := by
  simp only [Dl, F, Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul, mul_im, mul_re, conj_re,
    conj_im, p_re, p_im, Circle.coe_one, one_re, one_im]
  norm_num

lemma Dl_I : Dl (Circle.exp (π / 2)) = 31148928 / 244140625 := by
  simp only [Dl, F, Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul, mul_im, mul_re, conj_re,
    conj_im, p_re, p_im, coe_exp_pi_div_two, I_re, I_im]
  norm_num

lemma chain (φ : ℝ → ℝ) (h : ℝ) (N : ℕ) (H : ∀ k : ℕ, k < N → φ (k * h) = φ ((k + 1) * h)) :
    φ 0 = φ (N * h) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [ih (fun k hk => H k (by omega))]
    have := H n (by omega)
    push_cast; exact this

lemma exists_far (δ : ℝ) (h0 : δ ≠ 0) (h1 : |δ| < 1) :
    ∃ n : ℕ, 1 ≤ ‖2 * Real.sin (n * δ / 2)‖ := by
  refine ⟨⌈(π / 3) / |δ|⌉₊, ?_⟩
  set n := ⌈(π / 3) / |δ|⌉₊
  have hpos : 0 < |δ| := abs_pos.2 h0
  have hn1 : (π / 3) / |δ| ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < (π / 3) / |δ| + 1 := Nat.ceil_lt_add_one (by positivity)
  have a1 : π / 3 ≤ n * |δ| := by rwa [div_le_iff₀ hpos] at hn1
  have a2 : n * |δ| < π / 3 + 1 := by
    have := mul_lt_mul_of_pos_right hn2 hpos
    rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at this; nlinarith
  have hpi := Real.pi_gt_three
  have hs : 1 / 2 ≤ Real.sin (n * |δ| / 2) := by
    rw [← Real.sin_pi_div_six]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith
  have habs : |Real.sin (n * δ / 2)| = |Real.sin (n * |δ| / 2)| := by
    rcases abs_cases δ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, mul_neg, neg_div, Real.sin_neg, abs_neg]
  rw [Real.norm_eq_abs, abs_mul, abs_two, habs, abs_of_nonneg (by linarith)]
  linarith

lemma dist_exp (a b : ℝ) : dist (Circle.exp a) (Circle.exp b) = ‖2 * Real.sin ((a - b) / 2)‖ := by
  change dist ((Circle.exp a : Circle) : ℂ) ((Circle.exp b : Circle) : ℂ) = _
  rw [Complex.dist_eq, Circle.coe_exp, Circle.coe_exp]
  have : cexp (a * I) = cexp (b * I) * cexp (I * ((a - b : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this, ← mul_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one]

lemma abs_im_le (g : Circle) : |(g : ℂ).im| ≤ 1 := by
  have := Complex.abs_im_le_norm (g : ℂ); rwa [Circle.norm_coe] at this

lemma F_abs (g h : Circle) : |F g h| ≤ 1 := by
  unfold F
  rw [abs_pow]
  apply pow_le_one₀ (abs_nonneg _)
  rw [abs_mul, abs_mul]
  have h1 := abs_im_le g; have h2 := abs_im_le h; have h3 := abs_im_le (g * h)
  exact mul_le_one₀ (mul_le_one₀ h1 (abs_nonneg _) h2) (abs_nonneg _) h3

lemma Dl_abs (g : Circle) : |Dl g| ≤ 3 := by
  unfold Dl
  have := F_abs p g; have := F_abs p (p * g); have := F_abs (p * p)⁻¹ (p * (p * g))
  calc _ ≤ |F p g| + |F p (p * g)| + |F (p * p)⁻¹ (p * (p * g))| := abs_add_three _ _ _
    _ ≤ 3 := by linarith

noncomputable def A1 : L := ((p, 1) : Circle × Circle)
noncomputable def A3 : L := (((p * p)⁻¹, 1) : Circle × Circle)

noncomputable def T (x : L) : L := A3 * (A1 * (A1 * x))

noncomputable def mk (g u : Circle) : L := ((g, u) : Circle × Circle)

lemma T_eq (g u : Circle) :
    T (mk g u) = mk g (u * Circle.exp (Dl g / 10)) := by
  change lmul A3 (lmul A1 (lmul A1 (g, u))) = ((g, u * Circle.exp (Dl g / 10)) : Circle × Circle)
  simp only [lmul, A1, A3, Dl, add_div, Circle.exp_add, one_mul]
  ext1
  · change (p * p)⁻¹ * (p * (p * g)) = g
    group
  · change u * Circle.exp (F p g / 10) * Circle.exp (F p (p * g) / 10) *
      Circle.exp (F (p * p)⁻¹ (p * (p * g)) / 10) = _
    simp only [mul_assoc]

lemma T_iter (g : Circle) (n : ℕ) :
    T^[n] (mk g 1) = mk g (Circle.exp (n * (Dl g / 10))) := by
  induction n with
  | zero => simp [Circle.exp_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, T_eq]
    congr 1
    show _ = Circle.exp _
    rw [← Circle.exp_add]; congr 1; push_cast; ring

end MOx

open MOx

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409658.main) := by
  intro H
  have hL := (H (L := MOx.L)).1
  obtain ⟨E, hE, hEU, hinv⟩ :=
    hL {q : MOx.L × MOx.L | dist q.1 q.2 < 1} (Metric.dist_mem_uniformity one_pos)
  obtain ⟨r, hr, hrE⟩ := Metric.mem_uniformity_dist.1 hE
  set N : ℕ := ⌈(π / 2) / r⌉₊ + 1 with hN
  set h : ℝ := (π / 2) / N with hh
  have hNpos : (0 : ℝ) < N := by positivity
  have hpi := Real.pi_gt_three
  have hhpos : 0 < h := by positivity
  have hhr : h < r := by
    have h1 : (π / 2) / r ≤ ⌈(π / 2) / r⌉₊ := Nat.le_ceil _
    have h2 : (π / 2) / r < N := by rw [hN]; push_cast; linarith
    rw [hh, div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hr] at h2
    linarith
  have hk : ∃ k : ℕ, k < N ∧
      Dl (Circle.exp (k * h)) ≠ Dl (Circle.exp ((k + 1) * h)) := by
    by_contra hcon
    push Not at hcon
    have := chain (fun t => Dl (Circle.exp t)) h N hcon
    simp only [Circle.exp_zero] at this
    have hNh : (N : ℝ) * h = π / 2 := by rw [hh]; field_simp
    rw [hNh, Dl_one, Dl_I] at this
    norm_num at this
  obtain ⟨k, -, hkne⟩ := hk
  set g := Circle.exp (k * h)
  set g' := Circle.exp ((k + 1) * h)
  have hgg : dist g g' < r := by
    rw [dist_exp]
    have : ((k : ℝ) * h - (k + 1) * h) / 2 = -(h / 2) := by ring
    rw [this, Real.sin_neg, mul_neg, norm_neg, Real.norm_eq_abs, abs_mul, abs_two]
    have := Real.abs_sin_le_abs (x := h / 2)
    rw [abs_of_pos (by positivity : 0 < h / 2)] at this
    linarith
  set x : MOx.L := mk g 1
  set y : MOx.L := mk g' 1
  have hxy : (x, y) ∈ E := by
    apply hrE
    change dist ((g, 1) : Circle × Circle) (g', 1) < r
    rw [Prod.dist_eq]
    simp [hgg]
  have hT : ∀ a b : MOx.L, (a, b) ∈ E → (T a, T b) ∈ E := by
    intro a b hab
    exact hinv _ _ _ (hinv _ _ _ (hinv _ _ _ hab))
  have hiter : ∀ n : ℕ, (T^[n] x, T^[n] y) ∈ E := by
    intro n
    induction n with
    | zero => exact hxy
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hT _ _ ih
  set δ := Dl g / 10 - Dl g' / 10 with hδdef
  have hδ0 : δ ≠ 0 := by
    intro h0; apply hkne; rw [hδdef] at h0; linarith
  have hδ1 : |δ| < 1 := by
    have := Dl_abs g; have := Dl_abs g'
    rw [abs_le] at *; rw [abs_lt, hδdef]; constructor <;> linarith
  obtain ⟨n, hn⟩ := exists_far δ hδ0 hδ1
  have hmem := hEU (hiter n)
  have hd : dist (T^[n] x) (T^[n] y) < 1 := hmem
  have : dist (T^[n] x) (T^[n] y) =
      dist ((g, Circle.exp (n * (Dl g / 10))) : Circle × Circle)
        (g', Circle.exp (n * (Dl g' / 10))) := by
    rw [T_iter, T_iter]
    rfl
  rw [this, Prod.dist_eq] at hd
  have h2 := lt_of_le_of_lt (le_max_right _ _) hd
  simp only at h2
  rw [dist_exp] at h2
  have : ((n : ℝ) * (Dl g / 10) - n * (Dl g' / 10)) / 2 = n * δ / 2 := by ring
  rw [this] at h2
  linarith
