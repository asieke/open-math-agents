import OMAStatements.S_mo_457718

open MeasureTheory Set Filter Real
open scoped ContDiff Topology FourierTransform ComplexConjugate

namespace OMA.S_mo_457718

section

variable {r : ℕ → ℝ} {φ : ℝ → ℂ}

noncomputable def arg (u : ℝ) := -u / (2*π)

lemma wave_fourier (φ : ℝ → ℂ) (u : ℝ) :
    oscillatory φ u = 𝓕 φ (arg u) := by
  rw [Real.fourier_real_eq_integral_exp_smul, oscillatory]
  apply integral_congr_ae
  filter_upwards with t
  have he : -2 * π * t * arg u = u*t := by
    rw [arg]
    field_simp
  rw [he, smul_eq_mul, wave]

lemma rapid (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (k : ℕ) :
    ∃ B : ℝ, ∀ u, (1 + ‖arg u‖)^k * ‖oscillatory φ u‖ ≤ B := by
  let f := hs.toSchwartzMap hc
  refine ⟨2^k * ((Finset.Iic (k,0)).sup fun p => SchwartzMap.seminorm ℝ p.1 p.2) (𝓕 f),?_⟩
  intro u
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,0))
    le_rfl le_rfl (𝓕 f) (arg u)
  rw [norm_iteratedFDeriv_zero, SchwartzMap.fourier_coe] at h
  rw [wave_fourier]
  exact h

lemma poly_growth (hr : Weyl r) :
    ∃ d : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, (n:ℝ)+1 ≤ B * (1 + ‖arg (r n)‖)^d := by
  obtain ⟨hm,hp,d,_,c,C,hc,hC,h⟩ := hr
  let D := (2*π + C + c) / c
  have hD : 0 < D := by unfold D; positivity
  refine ⟨d,D^d,pow_pos hD _,?_⟩
  intro n
  let m := ⌊(r n + C) / c⌋₊ + 1
  have hm' : r n + C < (m : ℝ)*c := by
    apply (div_lt_iff₀ hc).mp
    simpa [m] using Nat.lt_floor_add_one ((r n + C)/c)
  have hn : n+1 ≤ m^d := by
    by_contra! hn
    have he := hm (Nat.le_of_lt_succ hn)
    linarith [(abs_le.mp (h m)).1]
  have hl := Nat.floor_le (div_nonneg (add_nonneg (hp n) hC) hc.le)
  have hb : (m:ℝ) ≤ D * (1 + ‖arg (r n)‖) := by
    have ha : r n = 2*π*‖arg (r n)‖ := by
      rw [arg, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (hp n),
        abs_of_pos (by positivity : 0 < 2*π)]
      field_simp
    have hr' : (m:ℝ) ≤ (r n + C)/c + 1 := by
      unfold m
      push_cast
      gcongr
    apply hr'.trans
    unfold D
    field_simp
    nlinarith [norm_nonneg (arg (r n)), mul_nonneg hC (norm_nonneg (arg (r n))),
      mul_nonneg hc.le (norm_nonneg (arg (r n))), pi_pos]
  rw [← mul_pow]
  have hn' : (n:ℝ)+1 ≤ (m:ℝ)^d := by exact_mod_cast hn
  exact hn'.trans (pow_le_pow_left₀ (by positivity) hb _)

lemma wave_summable (hr : Weyl r) (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    Summable fun n => ‖oscillatory φ (r n)‖ := by
  obtain ⟨d,D,hD,h⟩ := poly_growth hr
  obtain ⟨B,hb⟩ := rapid hc hs (d*2)
  have hu := (summable_nat_add_iff 1).mpr
    ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hu.mul_left (D^2 * B))
  intro n
  push_cast
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  have h₁ := pow_le_pow_left₀ (by positivity) (h n) 2
  rw [mul_pow, ← pow_mul] at h₁
  apply (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _)

lemma no_raw_trace (r : ℕ → ℝ) (t : ℝ) : ¬ Summable fun n => wave (r n) t := by
  intro h
  have ht := h.tendsto_atTop_zero.norm
  simp only [wave, Complex.norm_exp_ofReal_mul_I, norm_zero] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end

section

variable {r u : ℕ → ℝ} {D : ℝ}

structure Spaced (u : ℕ → ℝ) (D : ℝ) : Prop where
  pos : 0 < D
  lower : ∀ k : ℕ, (k:ℝ)+1 ≤ u k
  upper : ∀ N i : ℕ, i < 2*N → u i ≤ D*N
  gap : ∀ k m : ℕ, (m:ℝ) ≤ u (k+m) - u k

lemma Weyl.extract (hr : Weyl r) : ∃ (p : ℕ → ℕ) (D : ℝ), Spaced (r ∘ p) D := by
  obtain ⟨_,_,d,_,c,C,hc,hC,h⟩ := hr
  obtain ⟨H,hH⟩ := exists_nat_gt ((2*C+1)/c)
  rw [div_lt_iff₀ hc] at hH
  let p := fun k : ℕ => (H*(k+1))^d
  have h₁ : ∀ k : ℕ, c*H*((k:ℝ)+1) - C ≤ r (p k) := by
    intro k
    have he := (abs_le.mp (h (H*(k+1)))).1
    push_cast at he
    unfold p
    linarith
  have h₂ : ∀ k : ℕ, r (p k) ≤ c*H*((k:ℝ)+1) + C := by
    intro k
    have he := (abs_le.mp (h (H*(k+1)))).2
    push_cast at he
    unfold p
    linarith
  refine ⟨p,2*(c*H+C),?_,?_,?_,?_⟩
  · linarith
  · intro k
    apply le_trans _ (h₁ k)
    nlinarith [show (0:ℝ) ≤ k by positivity]
  · intro N i hi
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hi' : (i:ℝ)+1 ≤ 2*N := by exact_mod_cast hi
    apply (h₂ i).trans
    nlinarith [mul_le_mul_of_nonneg_left hi' (show 0 ≤ c*H by positivity)]
  intro k m
  cases m with
  | zero => simp
  | succ m =>
    apply le_trans _ (sub_le_sub (h₁ _) (h₂ _))
    push_cast
    have h₃ := mul_le_mul_of_nonneg_right hH.le (show (0:ℝ) ≤ m by positivity)
    nlinarith [show (0:ℝ) ≤ m by positivity]

lemma Spaced.positive (hu : Spaced u D) (k : ℕ) : 0 < u k :=
  lt_of_lt_of_le (by positivity) (hu.lower k)

lemma Spaced.low (hu : Spaced u D) {N i : ℕ} (hi : N ≤ i) : (N:ℝ) ≤ u i :=
  (Nat.cast_le.mpr hi).trans ((le_add_of_nonneg_right zero_le_one).trans (hu.lower i))

lemma Spaced.sep (hu : Spaced u D) (k m : ℕ) : u k < u (k+(m+1)) := by
  have h := hu.gap k (m+1)
  exact sub_pos.mp ((show (0:ℝ) < ((m+1:ℕ):ℝ) by positivity).trans_le h)

end

section

variable {f : ℝ → ℝ} {u v : ℝ}

noncomputable def volterra (u : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  u * exp (-u*x) * ∫ t in (0:ℝ)..x, exp (u*t) * f t

lemma volterra_zero (u : ℝ) (f : ℝ → ℝ) : volterra u f 0 = 0 := by simp [volterra]

lemma volterra_deriv (hf : Continuous f) (u x : ℝ) :
    HasDerivAt (volterra u f) (u * (f x - volterra u f x)) x := by
  have hk : Continuous (fun t => exp (u*t) * f t) := by fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 x)
    (hk.stronglyMeasurableAtFilter volume _) hk.continuousAt
  have he := (((hasDerivAt_id' x).const_mul (-u)).exp.const_mul u).mul hd
  convert he using 1 <;> try rfl
  unfold volterra
  have hv : exp (-u*x) * exp (u*x) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  linear_combination -u * f x * hv

lemma volterra_cont (hf : Continuous f) (u : ℝ) : Continuous (volterra u f) :=
  continuous_iff_continuousAt.mpr fun x => (volterra_deriv hf u x).continuousAt

lemma vanish_ode (h₀ : f 0 = 0) (h : ∀ x, HasDerivAt f (-v * f x) x) : ∀ x, f x = 0 := by
  let g := fun x => exp (v*x) * f x
  have hd : ∀ x, HasDerivAt g 0 x := by
    intro x
    convert (((hasDerivAt_id' x).const_mul v).exp).mul (h x) using 1 <;> try rfl
    ring
  intro x
  have he := is_const_of_deriv_eq_zero (f := g) (fun y => (hd y).differentiableAt)
    (fun y => (hd y).deriv) x 0
  simpa [g, h₀, (exp_pos (v*x)).ne'] using he

lemma volterra_relation (hf : Continuous f) (u v x : ℝ) :
    (v-u) * volterra v (volterra u f) x = v * volterra u f x - u * volterra v f x := by
  let g := fun t => (v-u) * volterra v (volterra u f) t -
    (v * volterra u f t - u * volterra v f t)
  have h₀ : g 0 = 0 := by simp [g, volterra_zero]
  have hd : ∀ t, HasDerivAt g (-v * g t) t := by
    intro t
    have h₁ := (volterra_deriv (volterra_cont hf u) v t).const_mul (v-u)
    have h₂ := (volterra_deriv hf u t).const_mul v
    have h₃ := (volterra_deriv hf v t).const_mul u
    convert h₁.sub (h₂.sub h₃) using 1 <;> try rfl
    unfold g
    ring
  exact sub_eq_zero.mp (vanish_ode h₀ hd x)

lemma volterra_comm (hf : Continuous f) (u v : ℝ) :
    volterra v (volterra u f) = volterra u (volterra v f) := by
  by_cases he : u = v
  · rw [he]
  ext x
  apply mul_left_cancel₀ (sub_ne_zero.mpr he)
  linarith [volterra_relation hf u v x, volterra_relation hf v u x]

end

section

variable {f : ℝ → ℝ}

noncomputable def chain (u : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0 => f
  | m+1 => volterra (u (n+m)) (chain u f n m)

lemma chain_cont (hf : Continuous f) (u : ℕ → ℝ) (n m : ℕ) :
    Continuous (chain u f n m) := by
  induction m with
  | zero => exact hf
  | succ m ih => exact volterra_cont ih _

lemma chain_left (hf : Continuous f) (u : ℕ → ℝ) (n m : ℕ) :
    chain u f n (m+1) = volterra (u n) (chain u f (n+1) m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [chain, ih, chain, show n+(m+1)=n+1+m by omega]
    exact volterra_comm (chain_cont hf u _ _) _ _

lemma chain_relation (hf : Continuous f) (u : ℕ → ℝ) (n m : ℕ) (x : ℝ) :
    (u (n+(m+1)) - u n) * chain u f n (m+2) x =
      u (n+(m+1)) * chain u f n (m+1) x - u n * chain u f (n+1) (m+1) x := by
  rw [chain, chain_left hf u n m, chain,
    show n+1+m=n+(m+1) by omega]
  exact volterra_relation (chain_cont hf u _ _) _ _ _

end

section

variable {f : ℝ → ℝ} {u : ℕ → ℝ} {D R b : ℝ} {N : ℕ}

/-- A divided-difference estimate in a block of spectral samples. -/
lemma Spaced.bound (hu : Spaced u D) (hf : Continuous f)
    (hs : ∀ i : ℕ, N ≤ i → i < 2*N → |volterra (u i) f b| ≤ R)
    (m n : ℕ) (h₀ : N ≤ n) (h₁ : n+m < 2*N) :
    |chain u f n (m+1) b| ≤ R * ((2*D*N)^m / m.factorial) := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact hs n h₀ h₁
  | succ m ih =>
    let v := u (n+(m+1))
    let A := R * ((2*D*N)^m / m.factorial)
    have hx : |chain u f n (m+1) b| ≤ A := ih n h₀ (by omega)
    have hy : |chain u f (n+1) (m+1) b| ≤ A := ih (n+1) (by omega) (by omega)
    have hv : 0 < v := hu.positive _
    have hgap := hu.gap n (m+1)
    have hp := sub_pos.mpr (hu.sep n m)
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < ((m+1:ℕ):ℝ) by positivity)
    calc
      _ ≤ (v - u n) * |chain u f n (m+2) b| :=
        mul_le_mul_of_nonneg_right hgap (abs_nonneg _)
      _ = |v * chain u f n (m+1) b - u n * chain u f (n+1) (m+1) b| := by
        rw [← chain_relation hf, abs_mul, abs_of_pos hp]
      _ ≤ |v * chain u f n (m+1) b| + |u n * chain u f (n+1) (m+1) b| :=
        abs_sub _ _
      _ ≤ D*N*A + D*N*A := by
        rw [abs_mul, abs_mul, abs_of_pos hv, abs_of_pos (hu.positive _)]
        exact add_le_add
          (mul_le_mul (hu.upper N _ h₁) hx (abs_nonneg _) (hv.le.trans (hu.upper N _ h₁)))
          (mul_le_mul (hu.upper N _ (show n < 2*N by omega)) hy (abs_nonneg _)
            (hv.le.trans (hu.upper N _ h₁)))
      _ = _ := by
        rw [Nat.factorial_succ, pow_succ]
        unfold A
        push_cast
        field_simp
        ring

end

section

variable {f : ℝ → ℝ} {u : ℕ → ℝ} {D M b a A : ℝ}

lemma factorial_estimate (hD : 0 < D) (hA : 0 < A) (N m : ℕ) :
    (2*D*N)^m / m.factorial ≤ exp (A*m + 2*D*N/A) := by
  have hn : A^m ≤ exp (A*m) := by
    rw [mul_comm, exp_nat_mul]
    exact pow_le_pow_left₀ hA.le (by linarith [add_one_le_exp A]) _
  rw [exp_add]
  have hp : 0 ≤ 2*D*N/A := by positivity
  calc
    _ = A^m * ((2*D*N/A)^m / m.factorial) := by
      rw [← mul_div_assoc, ← mul_pow, mul_div_cancel₀ _ hA.ne']
    _ ≤ _ := mul_le_mul hn (pow_div_factorial_le_exp _ hp _) (by positivity) (exp_pos _).le

lemma Spaced.block_small (hu : Spaced u D) (hf : Continuous f)
    (hab : a < b) (hM : 0 < M)
    (hs : ∀ i, exp (-a*u i) * |∫ t in (0:ℝ)..b, exp (u i*t) * f t| ≤ M)
    (hA : 0 < A) (h₁ : 2*D/A ≤ (b-a)/4)
    (N m : ℕ) (hm : m < N) (h₂ : A*m ≤ (b-a)/4*N) :
    |chain u f N (m+1) b| ≤ M*D*N * exp (-((b-a)/2*N)) := by
  have hD := hu.pos
  have hbound : ∀ i : ℕ, N ≤ i → i < 2*N →
      |volterra (u i) f b| ≤ M*D*N * exp (-((b-a)*N)) := by
    intro i hi hj
    have h₀ := hu.positive i
    have hb : exp (-((b-a)*u i)) ≤ exp (-((b-a)*N)) :=
      exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hu.low hi) (sub_nonneg.mpr hab.le)))
    rw [volterra, abs_mul, abs_mul, abs_of_pos h₀, abs_of_pos (exp_pos _)]
    calc
      _ = (exp (-a*u i) * |∫ t in (0:ℝ)..b, exp (u i*t) * f t|) *
          (u i * exp (-((b-a)*u i))) := by
        rw [show -u i*b = -a*u i + -((b-a)*u i) by ring, exp_add]
        ring
      _ ≤ M * (D*N * exp (-((b-a)*N))) :=
        mul_le_mul (hs i) (mul_le_mul (hu.upper N _ hj) hb (exp_pos _).le (by positivity))
          (by positivity) hM.le
      _ = _ := by ring
  apply (hu.bound hf hbound m N le_rfl (by omega)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_left (factorial_estimate hD hA N m) (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp, mul_div_right_comm]
  linarith [mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ N by positivity)]

end

section

variable {f : ℝ → ℝ} {b c E z u : ℝ}

/-- A parabolic minorant advances by the reciprocal frequency. The loss
in its height is the curvature parameter times the squared advance. -/
lemma volterra_lower (hf : Continuous f) (h₀ : f 0 = 0)
    (hz : 0 ≤ z) (hE : 0 < E) (hu : 0 < u)
    (hl : ∀ t ∈ Icc (0:ℝ) b, c-E*(t-z)^2 ≤ f t) :
    ∀ x ∈ Icc (0:ℝ) b, c-E/u^2-E*(x-(z+1/u))^2 ≤ volterra u f x := by
  let g := fun x => exp (u*x)*(volterra u f x - (c-E/u^2-E*(x-(z+1/u))^2))
  have hd : ∀ x, HasDerivAt g (exp (u*x)*u*(f x - (c-E*(x-z)^2))) x := by
    intro x
    have hv := volterra_deriv hf u x
    have hp := ((((hasDerivAt_id' x).sub_const (z+1/u)).pow 2).const_mul E).const_sub (c-E/u^2)
    convert (((hasDerivAt_id' x).const_mul u).exp).mul (hv.sub hp) using 1 <;> try rfl
    norm_num only [Pi.sub_apply, Pi.pow_apply]
    field_simp
    ring
  have hg : Differentiable ℝ g := fun x => (hd x).differentiableAt
  have hm : MonotoneOn g (Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hg.continuous.continuousOn
      hg.differentiableOn ?_
    intro x hx
    rw [(hd x).deriv]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hl x (interior_subset hx)))
  intro x hx
  have hx₀ : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl,hx.1.trans hx.2⟩
  have hge : 0 ≤ g 0 := by
    have he := hl 0 hx₀
    rw [h₀] at he
    unfold g
    rw [volterra_zero]
    apply mul_nonneg (exp_pos _).le
    have hp : (0-z)^2 ≤ (0-(z+1/u))^2 := by
      rw [zero_sub, zero_sub, neg_sq, neg_sq]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    linarith [mul_le_mul_of_nonneg_left hp hE.le, show 0 ≤ E/u^2 by positivity]
  have H := hge.trans (hm hx₀ hx hx.1)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right H (exp_pos _))

end

section

variable {f : ℝ → ℝ} {b c E z D : ℝ} {u : ℕ → ℝ} {N : ℕ}

noncomputable def shift (u : ℕ → ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => shift u N m + 1 / u (N+m)

lemma Spaced.shift_nonneg (hu : Spaced u D) (N m : ℕ) : 0 ≤ shift u N m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [shift]
    exact add_nonneg ih (div_nonneg zero_le_one (hu.positive _).le)

lemma chain_zero (h₀ : f 0 = 0) (u : ℕ → ℝ) (N m : ℕ) : chain u f N m 0 = 0 := by
  cases m with
  | zero => exact h₀
  | succ m => rw [chain, volterra_zero]

lemma Spaced.chain_lower (hu : Spaced u D) (hf : Continuous f) (h₀ : f 0 = 0)
    (hz : 0 ≤ z) (hE : 0 < E) (hN : 0 < N)
    (hl : ∀ t ∈ Icc (0:ℝ) b, c-E*(t-z)^2 ≤ f t) (m : ℕ) :
    ∀ x ∈ Icc (0:ℝ) b, c-m*(E/N^2)-E*(x-(z+shift u N m))^2 ≤ chain u f N m x := by
  induction m with
  | zero => simpa [shift,chain] using hl
  | succ m ih =>
    intro x hx
    have h₁ : (N:ℝ) ≤ u (N+m) := hu.low (by omega)
    have h₂ : E / u (N+m)^2 ≤ E / N^2 := by gcongr
    have hg := volterra_lower (chain_cont hf u N m) (chain_zero h₀ _ _ _)
      (add_nonneg hz (hu.shift_nonneg N m)) hE (hu.positive (N+m)) ih x hx
    rw [chain, shift, ← add_assoc z]
    apply le_trans _ hg
    push_cast
    linarith

lemma Spaced.shift_bound (hu : Spaced u D) (N m : ℕ) (hm : m ≤ N) :
    (m:ℝ) ≤ shift u N m * (D*N) := by
  induction m with
  | zero => simp [shift]
  | succ m ih =>
    have hp := hu.positive (N+m)
    have hl : (1:ℝ) ≤ 1/u (N+m) * (D*N) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hp, one_mul]
      exact hu.upper N _ (by omega)
    rw [shift, add_mul, Nat.cast_succ]
    exact add_le_add (ih (by omega)) hl

end

section

variable {f : ℝ → ℝ} {b c E z D y : ℝ} {u : ℕ → ℝ} {N : ℕ}

/-- Select a composition concentrating at distance y to the left of b. -/
lemma Spaced.reach (hu : Spaced u D) (hN : 0 < N) (hy : 0 ≤ y) (hys : y*D < 1) :
    ∃ m : ℕ, m < N ∧ (m:ℝ) ≤ y*D*N ∧ |shift u N (m+1)-y| ≤ 1/(N:ℝ) := by
  have hD := hu.pos
  have hN' : (0:ℝ) < N := by positivity
  have h : y < shift u N N := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ D*N by positivity)
    rw [← mul_assoc]
    exact (mul_lt_of_lt_one_left hN' hys).trans_le (hu.shift_bound N N le_rfl)
  have he : ∃ k : ℕ, y < shift u N k := ⟨N,h⟩
  have hk := Nat.find_spec he
  have hn : Nat.find he ≤ N := Nat.find_min' he h
  cases hq : Nat.find he with
  | zero =>
    rw [hq, shift] at hk
    exact (not_lt.mpr hy hk).elim
  | succ m =>
    have hj := le_of_not_gt (Nat.find_min he (show m < Nat.find he by omega))
    rw [hq] at hn hk
    refine ⟨m, hn, ?_, ?_⟩
    · rw [mul_assoc]
      exact (hu.shift_bound N m (by omega)).trans
        (mul_le_mul_of_nonneg_right hj (by positivity))
    rw [abs_of_pos (sub_pos.mpr hk), shift]
    have h₁ : 1/u (N+m) ≤ 1/(N:ℝ) :=
      one_div_le_one_div_of_le hN' (hu.low (by omega))
    linarith

lemma Spaced.lower_end (hu : Spaced u D) (hf : Continuous f) (h₀ : f 0 = 0)
    (hz : 0 ≤ z) (hE : 0 < E) (hN : 0 < N) (hzb : z ≤ b) (hys : (b-z)*D < 1)
    (hl : ∀ t ∈ Icc (0:ℝ) b, c-E*(t-z)^2 ≤ f t) :
    ∃ m : ℕ, m < N ∧ (m:ℝ) ≤ (b-z)*D*N ∧ c-2*E/N ≤ |chain u f N (m+1) b| := by
  obtain ⟨m,hm,h₁,h₂⟩ := hu.reach hN (sub_nonneg.mpr hzb) hys
  refine ⟨m,hm,h₁,?_⟩
  have he := hu.chain_lower hf h₀ hz hE hN hl (m+1) b ⟨hz.trans hzb,le_rfl⟩
  apply le_trans _ (he.trans (le_abs_self _))
  have hn : ((m+1:ℕ):ℝ) ≤ N := by exact_mod_cast hm
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hb : (b-(z+shift u N (m+1)))^2 ≤ (1/(N:ℝ))^2 := by
    rw [show b-(z+shift u N (m+1)) = -(shift u N (m+1)-(b-z)) by ring, neg_sq,
      ← sq_abs (shift u N (m+1)-(b-z))]
    gcongr
  have h₃ : (N:ℝ)*(E/N^2) = E/N := by field_simp
  have h₄ : E*(1/(N:ℝ))^2 ≤ E/N := by
    field_simp
    nlinarith
  rw [mul_div_assoc (2:ℝ) E]
  linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ E/N^2 by positivity),
    mul_le_mul_of_nonneg_left hb hE.le]

end

section

variable {f : ℝ → ℝ} {b z c E D a M A : ℝ} {u : ℕ → ℝ}

lemma minorant (hf : Continuous f) (hz : 0 < f z) (b : ℝ) :
    ∃ c E : ℝ, 0 < c ∧ 0 < E ∧ ∀ t ∈ Icc (0:ℝ) b, c-E*(t-z)^2 ≤ f t := by
  let c := f z / 2
  have hc : 0 < c := half_pos hz
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := z)) c hc
  obtain ⟨K,hK⟩ := isCompact_Icc.bddBelow_image
    (hf.continuousOn (s := Icc (0:ℝ) b))
  let E := (c+|K|)/δ^2
  have hE : 0 < E := by unfold E; positivity
  refine ⟨c,E,hc,hE,?_⟩
  intro t ht
  by_cases he : dist t z < δ
  · have h := hd he
    rw [Real.dist_eq, abs_lt] at h
    linarith [mul_nonneg hE.le (sq_nonneg (t-z)), show f z = 2*c by unfold c; ring]
  have he' : δ^2 ≤ (t-z)^2 := by
    rw [Real.dist_eq] at he
    rw [← sq_abs (t-z)]
    exact pow_le_pow_left₀ hδ.le (le_of_not_gt he) _
  have heq : E * δ^2 = c + |K| := div_mul_cancel₀ _ (by positivity)
  have hlow : K ≤ f t := hK (mem_image_of_mem _ ht)
  linarith [mul_le_mul_of_nonneg_left he' hE.le, neg_le_abs K]

lemma exp_limit (M D : ℝ) (hab : a < b) :
    Tendsto (fun N : ℕ => M*D*N * exp (-((b-a)/2*N))) atTop (𝓝 0) := by
  have h : 0 < (b-a)/2 := by linarith
  have H : Tendsto (fun N : ℕ => (b-a)/2 * (N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop h
  have he := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp H).const_mul (M*D/((b-a)/2))
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards with N
  simp only [Function.comp_apply, pow_one]
  field_simp [(sub_pos.mpr hab).ne']

lemma Spaced.contradiction (hu : Spaced u D) (hf : Continuous f) (h₀ : f 0 = 0)
    (hz : 0 ≤ z) (hzb : z ≤ b) (hp : 0 < f z) (hab : a < b) (hM : 0 < M)
    (hs : ∀ i, exp (-a*u i) * |∫ t in (0:ℝ)..b, exp (u i*t) * f t| ≤ M)
    (hA : 0 < A) (h₁ : 2*D/A ≤ (b-a)/4)
    (h₂ : (b-z)*D < 1) (h₃ : A*((b-z)*D) ≤ (b-a)/4) : False := by
  obtain ⟨c,E,hc,hE,hl⟩ := minorant hf hp b
  have ht : Tendsto (fun N : ℕ => c-2*E/N) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
        (a := 2*E))
  apply hc.not_ge
  refine le_of_tendsto_of_tendsto ht (exp_limit M D hab) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  obtain ⟨m,hm,h₄,h₅⟩ := hu.lower_end hf h₀ hz hE hN hzb h₂ hl
  apply h₅.trans
  apply hu.block_small hf hab hM hs hA h₁ N m hm
  apply (mul_le_mul_of_nonneg_left h₄ hA.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₃ (by positivity)

end

section

variable {φ : ℝ → ℂ} {a b : ℝ}

lemma projection (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hp : Function.support φ ⊆ Ioc 0 b) (hb : 0 ≤ b)
    (L : ℂ →L[ℝ] ℝ) (u : ℝ) :
    (∫ t in (0:ℝ)..b, exp (u*t) * L (φ t)) = L (growing φ u) := by
  have hf : Continuous (fun t => exp (u*t) • φ t) := by fun_prop
  have hk : HasCompactSupport (fun t => exp (u*t) • φ t) :=
    hs.smul_left (f := fun t => exp (u*t))
  rw [growing, ← L.integral_comp_comm (hf.integrable_of_hasCompactSupport hk),
    intervalIntegral.integral_of_le hb, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp only [map_smul, smul_eq_mul]
  intro x hx
  have hz : φ x = 0 := by
    by_contra h
    exact hx (hp h)
  simp [hz]

lemma normalized_le (hc : Continuous φ) (hs : HasCompactSupport φ)
    (ha : ∀ t > a, φ t = 0) {u : ℝ} (hu : 0 ≤ u) :
    exp (-a*u) * ‖growing φ u‖ ≤ ∫ t, ‖φ t‖ := by
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) hs
  rw [growing, ← abs_of_pos (exp_pos (-a*u)), ← Real.norm_eq_abs,
    ← norm_smul, ← integral_smul]
  apply norm_integral_le_of_norm_le hi.norm
  filter_upwards with t
  by_cases ht : a < t
  · simp [ha t ht]
  rw [smul_smul, ← exp_add, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [exp_le_one_iff]
  linarith [mul_le_mul_of_nonneg_left (le_of_not_gt ht) hu]

lemma choose_near {s : Set ℝ} (hn : s.Nonempty) {D : ℝ} (hD : 0 < D)
    (h : b = sSup s) (hab : a < b) :
    ∃ A z : ℝ, 0 < A ∧ 2*D/A ≤ (b-a)/4 ∧ z ∈ s ∧
      (b-z)*D < 1 ∧ A*((b-z)*D) ≤ (b-a)/4 := by
  have hl : 0 < (b-a)/4 := by linarith
  let A := 2*D/((b-a)/4)
  have hA : 0 < A := by unfold A; positivity
  let ε := min (1/D) ((b-a)/4/A/D)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨z,hz,hb⟩ := exists_lt_of_lt_csSup hn (show b-ε < sSup s by rw [← h]; linarith)
  refine ⟨A,z,hA,?_,hz,?_,?_⟩
  · unfold A
    exact le_of_eq (by field_simp)
  · rw [← lt_div_iff₀ hD]
    exact (show b-z < ε by linarith).trans_le (min_le_left _ _)
  rw [mul_comm A, ← le_div_iff₀ hA, ← le_div_iff₀ hD]
  exact (show b-z ≤ ε by linarith).trans (min_le_right _ _)

end

section

lemma support_criterion {r : ℕ → ℝ} {φ : ℝ → ℂ} (hr : Weyl r) (hc : Continuous φ)
    (hs : HasCompactSupport φ) (hp : Function.support φ ⊆ Ioi 0) (a : ℝ) :
    BddAbove (Set.range fun n => exp (-a*r n) * ‖growing φ (r n)‖) ↔
      ∀ t > a, φ t = 0 := by
  constructor
  · rintro ⟨M,hM⟩ t ht
    by_contra hn
    have ht' : t ∈ Function.support φ := hn
    have hb : BddAbove (Function.support φ) :=
      hs.isCompact.bddAbove.mono subset_closure
    let b := sSup (Function.support φ)
    have htb : t ≤ b := le_csSup hb ht'
    have hab := ht.trans_le htb
    have hpos : 0 < b := lt_of_lt_of_le (hp ht') htb
    have hsup : Function.support φ ⊆ Ioc 0 b :=
      fun _ hx => ⟨hp hx,le_csSup hb hx⟩
    obtain ⟨p,D,hu⟩ := hr.extract
    obtain ⟨A,z,hA,h₁,hz,h₂,h₃⟩ := choose_near ⟨t,ht'⟩ hu.pos rfl hab
    have hz' : φ z ≠ 0 := hz
    obtain ⟨L,hL,hLz⟩ := exists_dual_vector ℝ (φ z) (norm_ne_zero_iff.mpr hz')
    have he : 0 < L (φ z) := by simpa [hLz] using norm_pos_iff.mpr hz'
    have h₀ : φ 0 = 0 := by
      by_contra h
      exact (lt_irrefl (0:ℝ)) (hp h)
    apply hu.contradiction (L.continuous.comp hc) (by simp [h₀]) (hsup hz).1.le (hsup hz).2
      he hab (show 0 < |M|+1 by positivity) _ hA h₁ h₂ h₃
    intro i
    simp only [Function.comp_apply, projection hc hs hsup hpos.le]
    have h := L.le_opNorm (growing φ (r (p i)))
    rw [Real.norm_eq_abs, hL, one_mul] at h
    apply (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
    have hu' : exp (-a*r (p i)) * ‖growing φ (r (p i))‖ ≤ M :=
      hM (mem_range_self (p i))
    linarith [le_abs_self M]
  intro ha
  refine ⟨∫ t, ‖φ t‖,?_⟩
  rintro _ ⟨n,rfl⟩
  exact normalized_le hc hs ha (hr.2.1 n)

end

end OMA.S_mo_457718

open OMA.S_mo_457718

theorem OMA.solution : type_of% @OMA.S_mo_457718.main := by
  intro r hr φ hc hs hp
  exact ⟨wave_summable hr hc hs, no_raw_trace r, support_criterion hr hc.continuous hs hp⟩
