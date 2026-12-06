import OMAStatements.S_mo_159109
import Mathlib

open OMA.S_mo_159109 MeasureTheory

noncomputable def moSig (u : ℝ) : ℝ := Real.sqrt u - Real.sqrt (-u)
noncomputable def moPhi (x : ℝ) : ℝ := (max 0 x) ^ 2
noncomputable def moShr (a D : ℝ) : ℝ := max 0 (a - D) + min 0 (a + D)

lemma moSig_nonneg {u : ℝ} (h : 0 ≤ u) : moSig u = Real.sqrt u := by
  unfold moSig
  rw [Real.sqrt_eq_zero_of_nonpos (x := -u) (by linarith)]; ring

lemma moSig_nonpos {u : ℝ} (h : u ≤ 0) : moSig u = - Real.sqrt (-u) := by
  unfold moSig
  rw [Real.sqrt_eq_zero_of_nonpos h]; ring

lemma moSig_cont : Continuous moSig := by
  unfold moSig; fun_prop

lemma moSig_sq (u : ℝ) : moSig u ^ 2 = |u| := by
  rcases le_total 0 u with h | h
  · rw [moSig_nonneg h, Real.sq_sqrt h, abs_of_nonneg h]
  · rw [moSig_nonpos h, neg_sq, Real.sq_sqrt (by linarith), abs_of_nonpos h]

lemma moSig_zero : moSig 0 = 0 := by simp [moSig]

lemma moSig_mul_abs (Q : ℝ) : moSig (Q * |Q|) = Q := by
  rcases le_total 0 Q with h | h
  · rw [abs_of_nonneg h, ← sq, moSig_nonneg (sq_nonneg Q), Real.sqrt_sq h]
  · rw [abs_of_nonpos h, show Q * -Q = -(Q^2) by ring, moSig_nonpos (by nlinarith [sq_nonneg Q]), neg_neg,
      Real.sqrt_sq_eq_abs, abs_of_nonpos h]; ring

lemma moSig_id (u : ℝ) : moSig u * |moSig u| = u := by
  rcases le_total 0 u with h | h
  · rw [moSig_nonneg h, abs_of_nonneg (Real.sqrt_nonneg _), ← sq, Real.sq_sqrt h]
  · rw [moSig_nonpos h, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    have := Real.sq_sqrt (show 0 ≤ -u by linarith)
    nlinarith

lemma moMin (h : ℝ) : min 0 h = - max 0 (-h) := by
  rw [max_def, min_def]; split_ifs <;> linarith

lemma moShr_abs {a D : ℝ} (hD : 0 ≤ D) :
    moShr a D * |moShr a D| = moPhi (a - D) - moPhi (-(a + D)) := by
  unfold moShr moPhi
  rcases le_total 0 (a - D) with h1 | h1
  · have h2 : 0 ≤ a + D := by linarith
    rw [max_eq_right h1, min_eq_left h2, max_eq_left (by linarith : -(a+D) ≤ 0)]
    rw [abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_left h1]
    rcases le_total 0 (a + D) with h2 | h2
    · rw [min_eq_left h2, max_eq_left (by linarith : -(a+D) ≤ 0)]; simp
    · rw [min_eq_right h2, max_eq_right (by linarith : 0 ≤ -(a+D))]
      rw [abs_of_nonpos (by linarith)]; ring

lemma moShr_comp {a D1 D2 l : ℝ} (h1 : 0 ≤ D1) (h2 : 0 ≤ D2) (hl : 0 < l) :
    moShr (moShr a D1 * l) D2 = moShr (a * l) (D1 * l + D2) := by
  unfold moShr
  have e1 : (a - D1) * l = a * l - D1 * l := by ring
  have e2 : (a + D1) * l = a * l + D1 * l := by ring
  rcases le_total 0 (a - D1) with c1 | c1
  · have c1' : 0 ≤ a + D1 := by linarith
    have p := mul_nonneg c1 hl.le
    rw [max_eq_right c1, min_eq_left c1']
    simp only [add_zero, max_def, min_def]
    split_ifs <;> nlinarith
  · rcases le_total 0 (a + D1) with c2 | c2
    · rw [max_eq_left c1, min_eq_left c2]
      simp only [add_zero, zero_mul, max_def, min_def]
      have p := mul_nonneg c2 hl.le
      have q := mul_nonneg h1 hl.le
      split_ifs <;> nlinarith
    · have p := mul_nonneg (neg_nonneg.mpr c2) hl.le
      rw [max_eq_left c1, min_eq_right c2]
      simp only [zero_add, max_def, min_def]
      split_ifs <;> nlinarith

lemma moPhi_deriv (x : ℝ) : HasDerivAt moPhi (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have : moPhi =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [moPhi, max_eq_left (le_of_lt (show y < 0 from hy))]
    rw [max_eq_left h.le]
    simpa using (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq this
  · subst h
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have : (fun h : ℝ => moPhi (0 + h) - moPhi 0 - h • (2 * max 0 (0:ℝ))) = moPhi := by
      funext h; simp [moPhi]
    rw [this]
    have hb : moPhi =O[nhds 0] fun h : ℝ => h ^ 2 := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards with y
      simp only [moPhi, Real.norm_eq_abs, one_mul]
      rcases le_total 0 y with hy | hy
      · simp [max_eq_right hy]
      · simp [max_eq_left hy]; positivity
    exact hb.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))
  · have : moPhi =ᶠ[nhds x] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [moPhi, max_eq_right (le_of_lt (show 0 < y from hy))]
    rw [max_eq_right h.le]
    simpa using (hasDerivAt_pow 2 x).congr_of_eventuallyEq this

noncomputable def moF (z : State 2) : State 2 := ![z 0 - |z 1| * moSig (z 0), - z 1]

noncomputable def moQ (z : State 2) (t : ℝ) : ℝ :=
  moShr (moSig (z 0) * Real.exp (t / 2)) (|z 1| / 3 * (Real.exp (t / 2) - Real.exp (-t)))

noncomputable def moFlow (z : State 2) (t : ℝ) : State 2 :=
  ![moQ z t * |moQ z t|, z 1 * Real.exp (-t)]

lemma moFlow_0 (z : State 2) (t : ℝ) : moFlow z t 0 = moQ z t * |moQ z t| := by
  simp [moFlow]

lemma moFlow_1 (z : State 2) (t : ℝ) : moFlow z t 1 = z 1 * Real.exp (-t) := by
  simp [moFlow]

lemma moD_nonneg (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    0 ≤ c * (Real.exp (t / 2) - Real.exp (-t)) := by
  apply mul_nonneg hc
  have h1 : Real.exp (-t) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have h2 : 1 ≤ Real.exp (t / 2) := by
    rw [Real.one_le_exp_iff]; linarith
  linarith

lemma moShr_zero (a : ℝ) : moShr a 0 = a := by
  unfold moShr
  rw [sub_zero, add_zero, max_def, min_def]; split_ifs <;> linarith

lemma moFlow_zero (z : State 2) : moFlow z 0 = z := by
  have hq : moQ z 0 = moSig (z 0) := by
    unfold moQ; simp [moShr_zero]
  funext i
  fin_cases i
  · show moFlow z 0 0 = z 0
    rw [moFlow_0, hq, moSig_id]
  · show moFlow z 0 1 = z 1
    rw [moFlow_1]; simp

lemma moFlow_semi (z : State 2) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    moFlow (moFlow z s) t = moFlow z (s + t) := by
  have hq : moQ (moFlow z s) t = moQ z (s + t) := by
    have h0 : (moFlow z s) 0 = moQ z s * |moQ z s| := by simp [moFlow]
    have h1 : (moFlow z s) 1 = z 1 * Real.exp (-s) := by simp [moFlow]
    unfold moQ
    rw [h0, h1, moSig_mul_abs]
    unfold moQ
    rw [moShr_comp (moD_nonneg _ _ (by positivity) hs) (by
      have := moD_nonneg (|z 1 * Real.exp (-s)| / 3) t (by positivity) ht
      exact this) (Real.exp_pos _)]
    have e1 : Real.exp ((s + t) / 2) = Real.exp (s / 2) * Real.exp (t / 2) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by
      rw [← Real.exp_add]; ring_nf
    rw [e1, e2, abs_mul, abs_of_pos (Real.exp_pos _)]
    congr 1
    · ring
    · ring
  funext i
  fin_cases i
  · show moFlow _ _ 0 = moFlow _ _ 0
    rw [moFlow_0, moFlow_0, hq]
  · show moFlow _ _ 1 = moFlow _ _ 1
    rw [moFlow_1, moFlow_1, moFlow_1, mul_assoc, ← Real.exp_add]
    ring_nf

lemma moFlow_cont : Continuous (Function.uncurry moFlow) := by
  have h := moSig_cont
  refine continuous_pi fun i => ?_
  fin_cases i
  · show Continuous fun p : State 2 × ℝ => moFlow p.1 p.2 0
    simp only [moFlow_0, moQ, moShr]
    fun_prop
  · show Continuous fun p : State 2 × ℝ => moFlow p.1 p.2 1
    simp only [moFlow_1]
    fun_prop

lemma moQ_deriv (z : State 2) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => moQ z s * |moQ z s|)
      (moQ z t * |moQ z t| - |z 1| * Real.exp (-t) * moQ z t) (Set.Ici 0) t := by
  set q0 := moSig (z 0) with hq0
  set c := |z 1| / 3 with hc
  have hc0 : 0 ≤ c := by positivity
  have hE1 : HasDerivAt (fun s => Real.exp (s / 2)) (Real.exp (t / 2) / 2) t := by
    have := ((hasDerivAt_id t).div_const 2).exp
    simpa [div_eq_mul_inv, mul_comm] using this
  have hE2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
    have := (hasDerivAt_id t).neg.exp
    simpa using this
  have hg : HasDerivAt (fun s => q0 * Real.exp (s / 2) - c * (Real.exp (s / 2) - Real.exp (-s)))
      (q0 * (Real.exp (t / 2) / 2) - c * (Real.exp (t / 2) / 2 - -Real.exp (-t))) t :=
    (hE1.const_mul q0).sub ((hE1.sub hE2).const_mul c)
  have hh : HasDerivAt (fun s => q0 * Real.exp (s / 2) + c * (Real.exp (s / 2) - Real.exp (-s)))
      (q0 * (Real.exp (t / 2) / 2) + c * (Real.exp (t / 2) / 2 - -Real.exp (-t))) t :=
    (hE1.const_mul q0).add ((hE1.sub hE2).const_mul c)
  have h1 : HasDerivAt (fun s => moPhi (q0 * Real.exp (s / 2) - c * (Real.exp (s / 2) - Real.exp (-s))))
      (2 * max 0 (q0 * Real.exp (t / 2) - c * (Real.exp (t / 2) - Real.exp (-t))) *
        (q0 * (Real.exp (t / 2) / 2) - c * (Real.exp (t / 2) / 2 - -Real.exp (-t)))) t :=
    (moPhi_deriv _).comp t hg
  have h2 : HasDerivAt (fun s => moPhi (-(q0 * Real.exp (s / 2) + c * (Real.exp (s / 2) - Real.exp (-s)))))
      (2 * max 0 (-(q0 * Real.exp (t / 2) + c * (Real.exp (t / 2) - Real.exp (-t)))) *
        -(q0 * (Real.exp (t / 2) / 2) + c * (Real.exp (t / 2) / 2 - -Real.exp (-t)))) t :=
    (moPhi_deriv _).comp t hh.neg
  have h3 := (h1.sub h2).hasDerivWithinAt (s := Set.Ici 0)
  have key := h3.congr (f₁ := fun s => moQ z s * |moQ z s|) (fun s hs => ?_) ?_
  rotate_left
  · have hs' : 0 ≤ s := hs
    have := moShr_abs (a := moSig (z 0) * Real.exp (s / 2))
      (moD_nonneg c s hc0 hs')
    simp only [moQ]
    rw [this]
    rfl
  · have := moShr_abs (a := moSig (z 0) * Real.exp (t / 2))
      (moD_nonneg c t hc0 ht)
    simp only [moQ]
    rw [this]
    rfl
  refine key.congr_deriv ?_
  set g := q0 * Real.exp (t / 2) - c * (Real.exp (t / 2) - Real.exp (-t)) with hgdef
  set h := q0 * Real.exp (t / 2) + c * (Real.exp (t / 2) - Real.exp (-t)) with hhdef
  have hQ : moQ z t = max 0 g - max 0 (-h) := by
    have := moMin h
    unfold moQ moShr
    rw [this]; ring
  have hU : moQ z t * |moQ z t| = (max 0 g) ^ 2 - (max 0 (-h)) ^ 2 := by
    have := moShr_abs (a := moSig (z 0) * Real.exp (t / 2)) (moD_nonneg c t hc0 ht)
    unfold moQ
    rw [this]
    rfl
  have hMg : max 0 g * g = (max 0 g) ^ 2 := by
    rcases le_total 0 g with h' | h'
    · rw [max_eq_right h']; ring
    · rw [max_eq_left h']; ring
  have hNh : max 0 (-h) * h = -(max 0 (-h)) ^ 2 := by
    rcases le_total 0 (-h) with h' | h'
    · rw [max_eq_right h']; ring
    · rw [max_eq_left h']; ring
  have e1 : q0 * (Real.exp (t / 2) / 2) - c * (Real.exp (t / 2) / 2 - -Real.exp (-t))
      = g / 2 - |z 1| * Real.exp (-t) / 2 := by
    simp only [hgdef, hc]; ring
  have e2 : q0 * (Real.exp (t / 2) / 2) + c * (Real.exp (t / 2) / 2 - -Real.exp (-t))
      = h / 2 + |z 1| * Real.exp (-t) / 2 := by
    simp only [hhdef, hc]; ring
  rw [e1, e2, hU, hQ]
  linear_combination hMg + hNh

lemma moF_0 (z : State 2) : moF z 0 = z 0 - |z 1| * moSig (z 0) := by
  simp [moF]

lemma moF_1 (z : State 2) : moF z 1 = - z 1 := by
  simp [moF]

lemma moFlow_deriv (z : State 2) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (moFlow z) (moF (moFlow z t)) (Set.Ici 0) t := by
  rw [hasDerivWithinAt_pi]
  intro i
  fin_cases i
  · show HasDerivWithinAt (fun s => moFlow z s 0) (moF (moFlow z t) 0) (Set.Ici 0) t
    have e : moF (moFlow z t) 0 = moQ z t * |moQ z t| - |z 1| * Real.exp (-t) * moQ z t := by
      rw [moF_0, moFlow_0, moFlow_1, moSig_mul_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hf : (fun s => moFlow z s 0) = fun s => moQ z s * |moQ z s| :=
      funext fun s => moFlow_0 z s
    rw [hf, e]
    exact moQ_deriv z t ht
  · show HasDerivWithinAt (fun s => moFlow z s 1) (moF (moFlow z t) 1) (Set.Ici 0) t
    have hf : (fun s => moFlow z s 1) = fun s => z 1 * Real.exp (-s) :=
      funext fun s => moFlow_1 z s
    have h1 : HasDerivAt (fun s => z 1 * Real.exp (-s)) (-(z 1 * Real.exp (-t))) t := by
      have := ((hasDerivAt_id t).neg.exp).const_mul (z 1)
      simpa using this
    rw [hf, moF_1, moFlow_1]
    exact h1.hasDerivWithinAt

noncomputable def moV (z : State 2) : ℝ := z 1 ^ 2 - Real.sqrt (1 + z 0 ^ 2)

lemma moV_fderiv (z : State 2) : ∃ dV : State 2 →L[ℝ] ℝ, HasFDerivAt moV dV z ∧
    ∀ w, dV w = 2 * z 1 * w 1 - z 0 / Real.sqrt (1 + z 0 ^ 2) * w 0 := by
  have hp1 : HasFDerivAt (fun y : State 2 => y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  have hp0 : HasFDerivAt (fun y : State 2 => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have hA := hp1.mul hp1
  have hB := ((hasFDerivAt_const (1:ℝ) z).add (hp0.mul hp0)).sqrt
    (ne_of_gt (by show 0 < (1:ℝ) + z 0 * z 0; nlinarith [mul_self_nonneg (z 0)]))
  have hfun : moV = fun y : State 2 => (y 1 * y 1) - Real.sqrt (1 + (y 0 * y 0)) := by
    funext y; simp [moV, sq]
  rw [hfun]
  refine ⟨_, hA.sub hB, fun w => ?_⟩
  simp
  have hs : 0 < Real.sqrt (1 + z 0 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have : 1 + z 0 * z 0 = 1 + z 0 ^ 2 := by ring
  rw [this]
  field_simp
  ring

lemma moAlg (σ w : ℝ) : (σ * |σ|) * (σ * |σ| - w * σ) = |σ| ^ 4 - w * |σ| ^ 3 := by
  have h : σ ^ 2 = |σ| ^ 2 := (sq_abs σ).symm
  calc (σ * |σ|) * (σ * |σ| - w * σ) = σ ^ 2 * |σ| ^ 2 - w * σ ^ 2 * |σ| := by ring
    _ = |σ| ^ 4 - w * |σ| ^ 3 := by rw [h]; ring

lemma moIneq (r w s : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w) (hs : r ^ 2 ≤ s) (hs0 : 0 < s)
    (h : r ≠ 0 ∨ w ≠ 0) : -2 * w ^ 2 * s - r ^ 4 + w * r ^ 3 < 0 := by
  have h1 : 0 ≤ r ^ 2 * (w / 2 - r) ^ 2 := by positivity
  have h2 : r ^ 2 * w ^ 2 ≤ s * w ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg w)
  rcases h with h | h
  · have : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
    rcases eq_or_lt_of_le hw with hw0 | hw0
    · subst hw0
      have : 0 < r ^ 4 := by positivity
      nlinarith
    · have : 0 < s * w ^ 2 := by positivity
      nlinarith
  · have : 0 < w := lt_of_le_of_ne hw (Ne.symm h)
    have : 0 < s * w ^ 2 := by positivity
    nlinarith

lemma moV_dec (z : State 2) (hz : moF z ≠ 0) :
    2 * z 1 * moF z 1 - z 0 / Real.sqrt (1 + z 0 ^ 2) * moF z 0 < 0 := by
  have hs0 : 0 < Real.sqrt (1 + z 0 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set σ := moSig (z 0) with hσ
  have hu : z 0 = σ * |σ| := (moSig_id (z 0)).symm
  have hsr : |σ| ^ 2 ≤ Real.sqrt (1 + z 0 ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have h2 : |σ| ^ 2 = |z 0| := by rw [sq_abs]; exact moSig_sq (z 0)
    rw [h2, sq_abs]
    nlinarith [sq_nonneg (z 0)]
  have hne : |σ| ≠ 0 ∨ |z 1| ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hz
    have h0 : σ = 0 := abs_eq_zero.mp hcon.1
    have h1 : z 1 = 0 := abs_eq_zero.mp hcon.2
    have h2 : z 0 = 0 := by rw [hu, h0]; simp
    funext i
    fin_cases i
    · show moF z 0 = 0
      rw [moF_0, h2, h1]; simp
    · show moF z 1 = 0
      rw [moF_1, h1]; simp
  have key := moIneq |σ| |z 1| _ (abs_nonneg _) (abs_nonneg _) hsr hs0 hne
  have halg := moAlg σ |z 1|
  rw [← hu] at halg
  rw [moF_0, moF_1]
  have e : 2 * z 1 * -z 1 - z 0 / Real.sqrt (1 + z 0 ^ 2) * (z 0 - |z 1| * σ)
      = (-2 * |z 1| ^ 2 * Real.sqrt (1 + z 0 ^ 2) - |σ| ^ 4 + |z 1| * |σ| ^ 3)
        / Real.sqrt (1 + z 0 ^ 2) := by
    field_simp
    have : z 0 * (z 0 - |z 1| * σ) = |σ| ^ 4 - |z 1| * |σ| ^ 3 := halg
    rw [sq_abs]
    linear_combination (-1) * this
  rw [e]
  exact div_neg_of_neg_of_pos key hs0

noncomputable def moL : State 2 →L[ℝ] State 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ![w 0, - w 1]
      map_add' := by
        intro a b
        funext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c a
        funext i
        fin_cases i <;> simp }

lemma moL_apply (w : State 2) : moL w = ![w 0, - w 1] := rfl

lemma moF_hasFDeriv : HasFDerivAt moF moL 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : ContinuousAt (fun h : State 2 => |moSig (h 0)|) 0 :=
    (continuous_abs.comp (moSig_cont.comp (continuous_apply 0))).continuousAt
  have hev : ∀ᶠ h : State 2 in nhds 0, |moSig (h 0)| < ε := by
    apply hc.eventually_lt continuousAt_const
    simpa [moSig_zero] using hε
  filter_upwards [hev] with h hh
  have e0 : moF (0 + h) - moF 0 - moL h = ![-(|h 1| * moSig (h 0)), 0] := by
    funext i
    fin_cases i
    · simp [moF_0, moL_apply]
    · simp [moF_1, moL_apply]
  show ‖moF (0 + h) - moF 0 - moL h‖ ≤ ε * ‖h‖
  rw [e0]
  have hn : ‖h‖ ≥ 0 := norm_nonneg _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, norm_neg, norm_mul, Real.norm_eq_abs, abs_abs]
    have h1 : |h 1| ≤ ‖h‖ := by
      have := norm_le_pi_norm h 1
      simpa using this
    calc |h 1| * |moSig (h 0)| ≤ ‖h‖ * ε := by
          apply mul_le_mul h1 hh.le (abs_nonneg _) hn
      _ = ε * ‖h‖ := by ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, norm_zero]
    positivity

lemma moUnstable : IsUnstableEquilibrium moF 0 := by
  refine ⟨?_, moL, 1, 0, ![1, 0], 0, moF_hasFDeriv, one_pos, Or.inl ?_, ?_, ?_⟩
  · funext i
    fin_cases i
    · show moF 0 0 = 0
      simp [moF_0, moSig_zero]
    · show moF 0 1 = 0
      simp [moF_1]
  · intro h
    have := congrFun h 0
    simp at this
  · funext i
    fin_cases i <;> simp [moL_apply]
  · funext i
    fin_cases i <;> simp [moL_apply]

lemma moCollapse (z : State 2) (hz : |z 0| < z 1 ^ 2 / 9) :
    ∀ᶠ t in Filter.atTop, moFlow z t 0 = 0 := by
  set q0 := moSig (z 0) with hq0
  set c := |z 1| / 3 with hc
  have hc0 : 0 ≤ c := by positivity
  have hlt : |q0| < c := by
    apply abs_lt_of_sq_lt_sq _ hc0
    rw [hq0, moSig_sq, hc]
    have : (|z 1| / 3) ^ 2 = z 1 ^ 2 / 9 := by rw [div_pow, sq_abs]; norm_num
    rw [this]; exact hz
  set δ := c - |q0| with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  rw [Filter.eventually_atTop]
  refine ⟨max 0 (2 * c / δ), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : 2 * c / δ ≤ t := le_trans (le_max_right _ _) ht
  have hQ : moQ z t = 0 := by
    have h1 : Real.exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have h2 : t / 2 + 1 ≤ Real.exp (t / 2) := by
      have := Real.add_one_le_exp (t / 2); linarith
    have h3 : c ≤ δ * (t / 2) := by
      have : c / δ ≤ t / 2 := by
        rw [div_le_iff₀ hδ0]
        rw [div_le_iff₀ hδ0] at ht1
        linarith
      rw [div_le_iff₀ hδ0] at this
      linarith
    have h4 : c ≤ δ * Real.exp (t / 2) := by nlinarith
    have h5 : c * Real.exp (-t) ≤ c := by nlinarith
    have habs : |q0 * Real.exp (t / 2)| ≤ c * (Real.exp (t / 2) - Real.exp (-t)) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [hδ] at h4
      nlinarith
    have hl := (abs_le.mp habs)
    have hmq : moQ z t = moShr (q0 * Real.exp (t / 2)) (c * (Real.exp (t / 2) - Real.exp (-t))) := rfl
    rw [hmq]
    unfold moShr
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    ring
  rw [moFlow_0, hQ]; simp

lemma moOmega (z : State 2) (hz : |z 0| < z 1 ^ 2 / 9) : IsOmegaLimitPoint (moFlow z) 0 := by
  have hT : Filter.Tendsto (moFlow z) Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · show Filter.Tendsto (fun t => moFlow z t 0) Filter.atTop (nhds ((0 : State 2) 0))
      have : (0 : State 2) 0 = 0 := rfl
      rw [this]
      exact tendsto_const_nhds.congr' ((moCollapse z hz).mono fun t ht => ht.symm)
    · show Filter.Tendsto (fun t => moFlow z t 1) Filter.atTop (nhds ((0 : State 2) 1))
      have : (0 : State 2) 1 = 0 := rfl
      rw [this]
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (z 1)
      rw [mul_zero] at h
      simpa [moFlow_1] using h
  intro T ε hε
  have h1 := (Metric.tendsto_nhds.1 hT ε hε)
  obtain ⟨t, ht1, ht2⟩ := (h1.and (Filter.eventually_ge_atTop (max 0 T))).exists
  exact ⟨t, ht2, ht1⟩

lemma moOpen : IsOpen {z : State 2 | |z 0| < z 1 ^ 2 / 9} :=
  isOpen_lt (by fun_prop) (by fun_prop)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159109.main) := by
  intro h
  have key := h 2 moF moFlow moFlow_cont.continuousOn moFlow_zero
    (fun x s t hs ht => moFlow_semi x s t hs ht) (fun x t ht => moFlow_deriv x t ht)
    ⟨moV, fun x => by
      obtain ⟨dV, hd, hf⟩ := moV_fderiv x
      exact ⟨dV, hd, fun hx => by rw [hf]; exact moV_dec x hx⟩⟩
  have hpos : 0 < volume {z : State 2 | |z 0| < z 1 ^ 2 / 9} := by
    refine moOpen.measure_pos volume ⟨![0, 1], ?_⟩
    simp
  have hsub : {z : State 2 | |z 0| < z 1 ^ 2 / 9} ⊆
      {x : State 2 | ∃ p : State 2, IsUnstableEquilibrium moF p ∧ IsOmegaLimitPoint (moFlow x) p} :=
    fun z hz => ⟨0, moUnstable, moOmega z hz⟩
  exact hpos.ne' (measure_mono_null hsub key)
