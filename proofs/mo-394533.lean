import OMAStatements.S_mo_394533
import Mathlib

lemma mo_anti_of (g g' : ℝ → ℝ) (x1 : ℝ)
    (hg : ∀ x, x1 ≤ x → HasDerivAt g (g' x) x) (h : ∀ x, x1 ≤ x → g' x ≤ 0) :
    ∀ x y, x1 ≤ x → x ≤ y → g y ≤ g x := by
  intro x y hx hxy
  have hA : AntitoneOn g (Set.Ici x1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici x1)
    · intro z hz; exact (hg z hz).continuousAt.continuousWithinAt
    · intro z hz; rw [interior_Ici] at hz
      exact (hg z (le_of_lt hz)).differentiableAt.differentiableWithinAt
    · intro z hz; rw [interior_Ici] at hz
      rw [(hg z (le_of_lt hz)).deriv]; exact h z (le_of_lt hz)
  exact hA (show x ∈ Set.Ici x1 from hx) (show y ∈ Set.Ici x1 from le_trans hx hxy) hxy

lemma mo_decay_lin (g g' : ℝ → ℝ) (x1 c : ℝ)
    (hg : ∀ x, x1 ≤ x → HasDerivAt g (g' x) x) (hc : ∀ x, x1 ≤ x → g' x ≤ -c) :
    ∀ x, x1 ≤ x → g x ≤ g x1 - c * (x - x1) := by
  intro x hx
  have := mo_anti_of (fun x => g x + c * x) (fun x => g' x + c) x1
    (fun z hz => ((hg z hz).add ((hasDerivAt_id z).const_mul c)).congr_deriv (by simp))
    (fun z hz => by have := hc z hz; linarith) x1 x le_rfl hx
  nlinarith

lemma mo_hasDerivAt_E_mul {q : ℝ → ℝ} {q' x : ℝ} (h : HasDerivAt q q' x) :
    HasDerivAt (fun x => Real.exp (x^2/2) * q x) (Real.exp (x^2/2) * (x * q x + q')) x := by
  have hE : HasDerivAt (fun x : ℝ => Real.exp (x^2/2)) (Real.exp (x^2/2) * x) x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).exp
    convert this using 1
    simp
  exact (hE.mul h).congr_deriv (by ring)

lemma mo_inv_d {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ => x⁻¹) (-(x^2)⁻¹) x :=
  hasDerivAt_inv hx.ne'

lemma mo_q0 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => Real.exp (x^2/2) * x⁻¹)
      (Real.exp (x^2/2) * (1 - (x⁻¹)^2)) x := by
  have hx' := hx.ne'
  refine (mo_hasDerivAt_E_mul (mo_inv_d hx)).congr_deriv ?_
  field_simp
  ring

lemma mo_q1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => Real.exp (x^2/2) * (1 - (x⁻¹)^2))
      (Real.exp (x^2/2) * (x - x⁻¹ + 2 * (x⁻¹)^3)) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - (x⁻¹)^2) (2 * x⁻¹ * (x^2)⁻¹) x := by
    have := ((mo_inv_d hx).pow 2)
    have := (hasDerivAt_const x (1:ℝ)).sub this
    have hx' := hx.ne'
    refine this.congr_deriv ?_
    norm_num
  have hx' := hx.ne'
  refine (mo_hasDerivAt_E_mul h1).congr_deriv ?_
  field_simp

lemma mo_q2 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => Real.exp (x^2/2) * (x - x⁻¹ + 2 * (x⁻¹)^3))
      (Real.exp (x^2/2) * (x^2 + 3 * (x⁻¹)^2 - 6 * (x⁻¹)^4)) x := by
  have h1 : HasDerivAt (fun x : ℝ => x - x⁻¹ + 2 * (x⁻¹)^3)
      (1 + (x^2)⁻¹ - 6 * (x⁻¹)^2 * (x^2)⁻¹) x := by
    have h3 := ((mo_inv_d hx).pow 3).const_mul 2
    have := ((hasDerivAt_id x).sub (mo_inv_d hx)).add h3
    have hx' := hx.ne'
    refine this.congr_deriv ?_
    norm_num
    field_simp
    ring
  have hx' := hx.ne'
  refine (mo_hasDerivAt_E_mul h1).congr_deriv ?_
  field_simp
  ring

lemma mo_key (f f1 f2 : ℝ → ℝ)
    (h0 : ∀ x, 0 < x → HasDerivAt f (f1 x) x)
    (h1 : ∀ x, 0 < x → HasDerivAt f1 (f2 x) x)
    (h2 : ∀ x, 0 < x → HasDerivAt f2 (-(x^3) * f x) x)
    (X : ℝ) (hX : 2 ≤ X)
    (hlo : ∀ x, X ≤ x → (Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2) / 2 ≤ f x)
    (hhi : ∀ x, X ≤ x → f x ≤ 3/2 * ((Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2))) : False := by
  have hpos : ∀ x, X ≤ x → 0 < x := fun x hx => by linarith
  have hPpos : ∀ x, X ≤ x → 0 < (Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2) := by
    intro x hx
    have := hpos x hx
    positivity
  have hsq1 : ∀ x, X ≤ x → (Real.sqrt x)⁻¹ ≤ 1 := by
    intro x hx
    apply inv_le_one_of_one_le₀
    rw [Real.one_le_sqrt]; linarith
  have hPle : ∀ x, X ≤ x → (Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2) ≤ 1 := by
    intro x hx
    have h1 := hsq1 x hx
    have h2 : Real.exp (-(x^2)/2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := sq_nonneg x; linarith
    have h3 : 0 ≤ (Real.sqrt x)⁻¹ := by have := hpos x hx; positivity
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 := by norm_num
  have fpos : ∀ x, X ≤ x → 0 < f x := by
    intro x hx
    have := hPpos x hx
    have := hlo x hx
    linarith
  have hanti2 : ∀ x y, X ≤ x → x ≤ y → f2 y ≤ f2 x :=
    mo_anti_of f2 (fun x => -(x^3) * f x) X (fun x hx => h2 x (hpos x hx))
      (fun x hx => by nlinarith [mul_pos (pow_pos (hpos x hx) 3) (fpos x hx)])
  -- f2 ≥ 0
  have C2 : ∀ x, X ≤ x → 0 ≤ f2 x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x1, hx1, hneg⟩ := hcon
    have hc : 0 < -f2 x1 := by linarith
    set c := -f2 x1 with hcdef
    have hf2c : ∀ x, x1 ≤ x → f2 x ≤ -c := by
      intro x hx
      have := hanti2 x1 x hx1 hx
      rw [hcdef]; linarith
    have hdec1 := mo_decay_lin f1 f2 x1 c (fun x hx => h1 x (hpos x (by linarith))) hf2c
    set x2 := x1 + (|f1 x1| + 1) / c with hx2
    have hx12 : x1 ≤ x2 := by
      rw [hx2]; have : 0 ≤ (|f1 x1| + 1) / c := by positivity
      linarith
    have hf1x2 : f1 x2 < 0 := by
      have := hdec1 x2 hx12
      have e : c * (x2 - x1) = |f1 x1| + 1 := by
        rw [hx2]; field_simp; ring
      have := le_abs_self (f1 x1)
      nlinarith
    have hf1d : ∀ x, x2 ≤ x → f1 x ≤ -(-f1 x2) := by
      intro x hx
      have := mo_anti_of f1 f2 x1 (fun x hx => h1 x (hpos x (by linarith)))
        (fun x hx => by have := hf2c x hx; linarith) x2 x hx12 hx
      linarith
    have hd : 0 < -f1 x2 := by linarith
    have hdec0 := mo_decay_lin f f1 x2 (-f1 x2)
      (fun x hx => h0 x (hpos x (by linarith))) hf1d
    have hfx2 := fpos x2 (by linarith)
    set x3 := x2 + (f x2 + 1) / (-f1 x2) with hx3
    have hx23 : x2 ≤ x3 := by
      rw [hx3]; have : 0 ≤ (f x2 + 1) / (-f1 x2) := by positivity
      linarith
    have hne : f1 x2 ≠ 0 := hf1x2.ne
    have e2 : (-f1 x2) * (x3 - x2) = f x2 + 1 := by
      rw [hx3]; field_simp; ring
    have := hdec0 x3 hx23
    have := fpos x3 (by linarith)
    nlinarith
  -- f1 ≤ 0
  have C1 : ∀ x, X ≤ x → f1 x ≤ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x1, hx1, hpos1⟩ := hcon
    have hmono : ∀ y, x1 ≤ y → f1 x1 ≤ f1 y := by
      intro y hy
      have := mo_anti_of (fun x => -f1 x) (fun x => -f2 x) x1
        (fun x hx => (h1 x (hpos x (by linarith))).neg)
        (fun x hx => neg_nonpos.mpr (C2 x (by linarith))) x1 y le_rfl hy
      linarith
    have hdec := mo_decay_lin (fun x => -f x) (fun x => -f1 x) x1 (f1 x1)
      (fun x hx => (h0 x (hpos x (by linarith))).neg)
      (fun x hx => by have := hmono x hx; linarith)
    set x3 := x1 + 2 / f1 x1 with hx3
    have hx13 : x1 ≤ x3 := by
      rw [hx3]; have : 0 ≤ 2 / f1 x1 := by positivity
      linarith
    have e2 : f1 x1 * (x3 - x1) = 2 := by
      rw [hx3]; field_simp; ring
    have h5 := hdec x3 hx13
    have h6 := hhi x3 (by linarith)
    have h7 := hPle x3 (by linarith)
    have h8 := fpos x1 hx1
    nlinarith
  -- Wronskian-type quantity
  let W : ℝ → ℝ := fun x =>
    Real.exp (x^2/2) * x⁻¹ * f2 x - Real.exp (x^2/2) * (1 - (x⁻¹)^2) * f1 x
      + Real.exp (x^2/2) * (x - x⁻¹ + 2 * (x⁻¹)^3) * f x
  have hW : ∀ x, 0 < x → HasDerivAt W
      (Real.exp (x^2/2) * (3 * (x⁻¹)^2 - 6 * (x⁻¹)^4) * f x) x := by
    intro x hx
    have hx' := hx.ne'
    have := (((mo_q0 hx).mul (h2 x hx)).sub ((mo_q1 hx).mul (h1 x hx))).add
      ((mo_q2 hx).mul (h0 x hx))
    refine this.congr_deriv ?_
    field_simp
    ring
  let V : ℝ → ℝ := fun x => W x + 5 * x⁻¹
  have hV : ∀ x, 0 < x → HasDerivAt V
      (Real.exp (x^2/2) * (3 * (x⁻¹)^2 - 6 * (x⁻¹)^4) * f x + 5 * (-(x^2)⁻¹)) x := by
    intro x hx
    exact (hW x hx).add ((mo_inv_d hx).const_mul 5)
  have hVle : ∀ x, X ≤ x → Real.exp (x^2/2) * (3 * (x⁻¹)^2 - 6 * (x⁻¹)^4) * f x
      + 5 * (-(x^2)⁻¹) ≤ 0 := by
    intro x hx
    have hx0 := hpos x hx
    have hE : 0 < Real.exp (x^2/2) := Real.exp_pos _
    have hEE : Real.exp (x^2/2) * Real.exp (-(x^2)/2) = 1 := by
      rw [← Real.exp_add]
      have : x^2/2 + -(x^2)/2 = 0 := by ring
      rw [this]; simp
    have hEP : Real.exp (x^2/2) * ((Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2))
        = (Real.sqrt x)⁻¹ := by
      calc _ = (Real.sqrt x)⁻¹ * (Real.exp (x^2/2) * Real.exp (-(x^2)/2)) := by ring
        _ = _ := by rw [hEE]; ring
    have hu : 0 < x⁻¹ := inv_pos.mpr hx0
    have hfp := fpos x hx
    have hfh := hhi x hx
    have hs1 := hsq1 x hx
    have hu2 : (x^2)⁻¹ = (x⁻¹)^2 := by rw [inv_pow]
    rw [hu2]
    have s1 : Real.exp (x^2/2) * (3 * (x⁻¹)^2 - 6 * (x⁻¹)^4) * f x
        ≤ Real.exp (x^2/2) * (3 * (x⁻¹)^2) * f x := by
      apply mul_le_mul_of_nonneg_right _ hfp.le
      apply mul_le_mul_of_nonneg_left _ hE.le
      have : 0 ≤ (x⁻¹)^4 := by positivity
      linarith
    have s2 : Real.exp (x^2/2) * (3 * (x⁻¹)^2) * f x
        ≤ Real.exp (x^2/2) * (3 * (x⁻¹)^2) * (3/2 * ((Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2))) := by
      apply mul_le_mul_of_nonneg_left hfh
      positivity
    have s3 : Real.exp (x^2/2) * (3 * (x⁻¹)^2) * (3/2 * ((Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2)))
        = 9/2 * (x⁻¹)^2 * (Real.sqrt x)⁻¹ := by
      calc _ = 9/2 * (x⁻¹)^2 * (Real.exp (x^2/2) * ((Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2))) := by ring
        _ = _ := by rw [hEP]
    have s4 : 9/2 * (x⁻¹)^2 * (Real.sqrt x)⁻¹ ≤ 9/2 * (x⁻¹)^2 * 1 := by
      apply mul_le_mul_of_nonneg_left hs1
      positivity
    have : 0 ≤ (x⁻¹)^2 := by positivity
    linarith
  have hVanti := mo_anti_of V _ X (fun x hx => hV x (hpos x hx)) hVle
  -- upper bound on W
  have hWup : ∀ x, X ≤ x → W x ≤ V X := by
    intro x hx
    have := hVanti X x le_rfl hx
    have h5 : 0 < 5 * x⁻¹ := by have := hpos x hx; positivity
    have : W x + 5 * x⁻¹ ≤ V X := this
    linarith
  -- lower bound on W
  have hWlow : ∀ x, X ≤ x → Real.sqrt x / 4 ≤ W x := by
    intro x hx
    have hx0 := hpos x hx
    have hE : 0 < Real.exp (x^2/2) := Real.exp_pos _
    have hEE : Real.exp (x^2/2) * Real.exp (-(x^2)/2) = 1 := by
      rw [← Real.exp_add]
      have : x^2/2 + -(x^2)/2 = 0 := by ring
      rw [this]; simp
    have hEP : Real.exp (x^2/2) * ((Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2))
        = (Real.sqrt x)⁻¹ := by
      calc _ = (Real.sqrt x)⁻¹ * (Real.exp (x^2/2) * Real.exp (-(x^2)/2)) := by ring
        _ = _ := by rw [hEE]; ring
    have hu : 0 < x⁻¹ := inv_pos.mpr hx0
    have hu1 : x⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
    have hf2 := C2 x hx
    have hf1 := C1 x hx
    have hfp := fpos x hx
    have hfl := hlo x hx
    have t1 : 0 ≤ Real.exp (x^2/2) * x⁻¹ * f2 x := by positivity
    have t2 : 0 ≤ - (Real.exp (x^2/2) * (1 - (x⁻¹)^2) * f1 x) := by
      have : 0 ≤ 1 - (x⁻¹)^2 := by nlinarith
      have : 0 ≤ Real.exp (x^2/2) * (1 - (x⁻¹)^2) := by positivity
      nlinarith
    have hy2 : Real.exp (x^2/2) * (x / 2) ≤ Real.exp (x^2/2) * (x - x⁻¹ + 2 * (x⁻¹)^3) := by
      apply mul_le_mul_of_nonneg_left _ hE.le
      have : 0 ≤ (x⁻¹)^3 := by positivity
      linarith
    have t3 : Real.exp (x^2/2) * (x / 2) * ((Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2) / 2)
        ≤ Real.exp (x^2/2) * (x - x⁻¹ + 2 * (x⁻¹)^3) * f x := by
      have hy2p : 0 ≤ Real.exp (x^2/2) * (x - x⁻¹ + 2 * (x⁻¹)^3) :=
        le_trans (by positivity) hy2
      apply mul_le_mul hy2 hfl (by have := hPpos x hx; positivity) hy2p
    have t4 : Real.exp (x^2/2) * (x / 2) * ((Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2) / 2)
        = x / 4 * (Real.sqrt x)⁻¹ := by
      calc _ = x / 4 * (Real.exp (x^2/2) * ((Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2))) := by ring
        _ = _ := by rw [hEP]
    have t5 : x / 4 * (Real.sqrt x)⁻¹ = Real.sqrt x / 4 := by
      have hs := Real.mul_self_sqrt hx0.le
      have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      field_simp
      nlinarith
    have : W x = Real.exp (x^2/2) * x⁻¹ * f2 x - Real.exp (x^2/2) * (1 - (x⁻¹)^2) * f1 x
      + Real.exp (x^2/2) * (x - x⁻¹ + 2 * (x⁻¹)^3) * f x := rfl
    linarith
  -- contradiction
  set M := V X with hM
  set x := max X ((4 * |M| + 4)^2) with hxdef
  have hxX : X ≤ x := le_max_left _ _
  have hs : 4 * |M| + 4 ≤ Real.sqrt x := by
    have h1 : (4 * |M| + 4)^2 ≤ x := le_max_right _ _
    have h2 : Real.sqrt ((4 * |M| + 4)^2) ≤ Real.sqrt x := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h2
    exact h2
  have a1 := hWup x hxX
  have a2 := hWlow x hxX
  have a3 := le_abs_self M
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394533.main) := by
  intro h
  obtain ⟨f, hf, -⟩ := h 3 (by norm_num) 3 (by norm_num)
  obtain ⟨hcd, heq, hequiv⟩ := hf
  have hopen : IsOpen (Set.Ioi (0:ℝ)) := isOpen_Ioi
  have hc1 : ContDiffOn ℝ 2 (deriv f) (Set.Ioi 0) :=
    hcd.deriv_of_isOpen hopen (by norm_num)
  have hc2 : ContDiffOn ℝ 1 (deriv (deriv f)) (Set.Ioi 0) :=
    hc1.deriv_of_isOpen hopen (by norm_num)
  have d0 : ∀ x : ℝ, 0 < x → HasDerivAt f (deriv f x) x := fun x hx =>
    ((hcd.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds hx)).hasDerivAt
  have d1 : ∀ x : ℝ, 0 < x → HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x hx =>
    ((hc1.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds hx)).hasDerivAt
  have d2 : ∀ x : ℝ, 0 < x →
      HasDerivAt (deriv (deriv f)) (-(x^3) * f x) x := by
    intro x hx
    have := ((hc2.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds hx)).hasDerivAt
    have e := heq x hx
    rw [iteratedDerivWithin_of_isOpen hopen hx] at e
    have e3 : iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
      simp [iteratedDeriv_succ]
    rw [e3] at e
    refine this.congr_deriv ?_
    rw [e]
    have : x ^ (3:ℝ) = x ^ 3 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    rw [this]
    ring
  have hprof : ∀ x : ℝ, 0 < x → OMA.S_mo_394533.profile 3 3 x
      = (Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2) := by
    intro x hx
    unfold OMA.S_mo_394533.profile
    have e1 : -((3:ℝ) / (2 * ((3:ℕ):ℝ))) = -(1/2) := by norm_num
    have e2 : (1 + (3:ℝ) / ((3:ℕ):ℝ)) = 2 := by norm_num
    rw [e1, e2, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, Real.rpow_two]
  have hev := (hequiv.isLittleO.def (c := 1/2) (by norm_num)).and
    (Filter.eventually_ge_atTop (2:ℝ))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
  have hX2 : 2 ≤ max X 2 := le_max_right _ _
  have hb : ∀ x : ℝ, max X 2 ≤ x →
      (Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2) / 2 ≤ f x ∧
      f x ≤ 3/2 * ((Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hX x (le_trans (le_max_left _ _) hx)
    have hx0 : 0 < x := by linarith
    rw [Pi.sub_apply, hprof x hx0] at h1
    have hP : 0 < (Real.sqrt x)⁻¹ * Real.exp (-(x^2)/2) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hP, abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  exact mo_key f (deriv f) (deriv (deriv f)) d0 d1 d2 (max X 2) hX2
    (fun x hx => (hb x hx).1) (fun x hx => (hb x hx).2)
