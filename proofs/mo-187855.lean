import OMAStatements.S_mo_187855

/-!
# A second first integral for the Bak–Sneppen system

Source https://mathoverflow.net/questions/187855 by Eckhard.
The starting Wronskian identity (1′) is due to the questioner.
Compare E. Schlemm, arXiv:1506.06238, for a fifth-order approach.

The key reduction here gives an explicit solution in the very same
Gauss functions as the coefficient F. No higher derivatives of an
unknown, indefinite integrals or additional special functions are needed.

For p = (2+x³)/3 take a companion solution V to (3) normalized
at 1 by (1/2,−1/2). Write A = p(F−xF'), B = p(V−xV').
Their quotient R = B/A has derivative −x³/A².
For a solution (g,h) put Q = Fh−xg and U = h−xh'. The two
successive first integrals after (1′) give A U = x³Q and A Q = x²/5.
This identifies (h/x)' with R'/5 and gives h = xR/5,
g = (FR−x/A)/5. We verify the formulas on the whole closed interval
and then use the first integrals to prove uniqueness.
-/

/-!
## The hypergeometric pair

The recurrence advances by three and its absolute ratio is at most
one half. We can differentiate the series twice on a neighborhood
of the full closed interval.
-/

open Set Filter Topology OMA.S_mo_187855
noncomputable section
namespace CoupledODE

lemma coef_bound (a b : ℝ) (n : ℕ) :
    |coef a b n| ≤ (|a|+2*|b|)*(4/5:ℝ)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp only [coef, pow_zero, mul_one]; linarith [abs_nonneg b]
    | 1 => simp only [coef, pow_one]; linarith [abs_nonneg a, abs_nonneg b]
    | 2 => rw [coef, abs_zero]; positivity
    | n+3 =>
      have h : |(-(((n:ℝ)+1)^2+2))/(2*(n+3)*(n+2))| ≤ (4/5:ℝ)^3 := by
        rw [abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rw [coef, abs_mul, pow_add, ← mul_assoc, mul_comm _ ((4/5:ℝ)^3)]
      exact mul_le_mul h (ih n (by omega)) (abs_nonneg _) (by positivity)

def Good (c : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, Summable fun n : ℕ => (n:ℝ)^k * |c n| * (11/10:ℝ)^n

lemma good_coef (a b : ℝ) : Good (coef a b) := by
  intro k
  have hs := (summable_pow_mul_geometric_of_norm_lt_one k
    (r := (4/5:ℝ)*(11/10)) (by norm_num)).mul_left (|a|+2*|b|)
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hs
  intro n
  rw [mul_pow]
  calc
    _ ≤ (n:ℝ)^k * ((|a|+2*|b|)*(4/5:ℝ)^n) * (11/10:ℝ)^n := by
      gcongr
      exact coef_bound a b n
    _ = _ := by ring

variable {c : ℕ → ℝ}

lemma Good.next (hc : Good c) : Good (dcoef c) := by
  intro k
  have hs := (summable_nat_add_iff 1).mpr (hc (k+1))
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hs
  intro n
  dsimp only [dcoef]
  push_cast
  rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ n+1 by positivity)]
  calc
    _ ≤ ((n:ℝ)+1)^k * (((n:ℝ)+1)*|c (n+1)|) * (11/10:ℝ)^(n+1) := by
      gcongr
      · linarith
      · norm_num
      · omega
    _ = _ := by ring

abbrev J := Ioo (-(11/10:ℝ)) (11/10)

lemma inJ {x : ℝ} (hx : x ∈ I) : x ∈ J :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma majorant (c : ℕ → ℝ) (n : ℕ) (x : ℝ) (hx : x ∈ J) :
    ‖c n * x^n‖ ≤ (n:ℝ)^0 * |c n| * (11/10:ℝ)^n := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_zero, one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (abs_lt.mpr hx).le n) (abs_nonneg _)

lemma Good.conv (hc : Good c) {x : ℝ} (hx : x ∈ J) :
    Summable fun n : ℕ => c n * x^n :=
  (hc 0).of_norm_bounded fun n => majorant c n x hx

lemma Good.diff (hc : Good c) {x : ℝ} (hx : x ∈ J) :
    HasDerivAt (powerSeries c) (powerSeries (dcoef c) x) x := by
  have ht := hasDerivAt_tsum_of_isPreconnected
    (g := fun n : ℕ => fun y : ℝ => c (n+1)*y^(n+1))
    (g' := fun n : ℕ => fun y : ℝ => dcoef c n * y^n)
    (hc.next 0) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => by
      convert! (((hasDerivAt_id' y).fun_pow (n+1)).const_mul (c (n+1))) using 1
      simp only [dcoef, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring)
    (majorant _) hx ((summable_nat_add_iff 1).mpr (hc.conv hx)) hx
  apply (ht.const_add (c 0)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  unfold powerSeries
  rw [(hc.conv hy).tsum_eq_zero_add, pow_zero, mul_one]

lemma series_zero (c : ℕ → ℝ) : powerSeries c 0 = c 0 := by
  unfold powerSeries
  rw [tsum_eq_single 0 (fun i hi => by rw [zero_pow hi, mul_zero]), pow_zero, mul_one]

end CoupledODE
end

noncomputable section
namespace CoupledODE

variable {c : ℕ → ℝ} {x : ℝ}

lemma sum_d (hc : Good c) (hx : x ∈ J) :
    HasSum (fun n : ℕ => (n:ℝ)*c n*x^n) (x*powerSeries (dcoef c) x) := by
  have h : ∑ i ∈ Finset.range 1, (i:ℝ)*c i*x^i = 0 := by simp
  rw [← add_zero (x * _), ← h, ← hasSum_nat_add_iff]
  convert! (hc.next.conv hx).hasSum.mul_left x using 1
  funext n
  simp only [dcoef, Nat.cast_add, Nat.cast_one]
  ring

lemma sum_dd (hc : Good c) (hx : x ∈ J) :
    HasSum (fun n : ℕ => (n:ℝ)*(n-1:ℝ)*c n*x^n) (x^2*powerSeries (dcoef (dcoef c)) x) := by
  have h : ∑ i ∈ Finset.range 2, (i:ℝ)*(i-1:ℝ)*c i*x^i = 0 := by
    simp [Finset.sum_range_succ]
  rw [← add_zero (x^2 * _), ← h, ← hasSum_nat_add_iff]
  convert! (hc.next.next.conv hx).hasSum.mul_left (x^2) using 1
  funext n
  simp only [dcoef, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

def seriesDD (a b : ℝ) := powerSeries (dcoef (dcoef (coef a b)))

lemma coefficient_identity (a b : ℝ) (n : ℕ) :
    3*coef a b n + 3*(n:ℝ)*coef a b n + (n:ℝ)*(n-1:ℝ)*coef a b n +
      2*dcoef (dcoef (coef a b)) (n+1) = 0 := by
  simp only [dcoef, Nat.cast_add, Nat.cast_one]
  rw [show n+1+1+1 = n+3 by omega, coef]
  field_simp
  ring

lemma series_scalar (a b : ℝ) :
    Scalar (series a b) (seriesD a b) (seriesDD a b) := by
  have hc := good_coef a b
  constructor
  · intro x hx
    exact ⟨(hc.diff (inJ hx)).hasDerivWithinAt, (hc.next.diff (inJ hx)).hasDerivWithinAt⟩
  intro x hx
  have hy := inJ hx
  have h₀ : ∑ i ∈ Finset.range 1, dcoef (dcoef (coef a b)) i * x^i = 0 := by
    simp [dcoef, coef]
  have h₂ : HasSum (fun n : ℕ => dcoef (dcoef (coef a b)) (n+1)*x^(n+1))
      (seriesDD a b x) := by
    rw [hasSum_nat_add_iff (f := fun n => dcoef (dcoef (coef a b)) n * x^n) 1, h₀, add_zero]
    exact (hc.next.next.conv hy).hasSum
  have h := ((((hc.conv hy).hasSum.mul_left (3*x)).add
    ((sum_d hc hy).mul_left (3*x))).add ((sum_dd hc hy).mul_left x)).add (h₂.mul_left 2)
  have e : 3*x*series a b x + 3*x*(x*seriesD a b x) + x*(x^2*seriesDD a b x) +
      2*seriesDD a b x = 0 := by
    apply h.unique
    convert! (hasSum_zero (β := ℕ) (α := ℝ)) using 1
    funext n
    linear_combination x^(n+1) * coefficient_identity a b n
  unfold p
  linear_combination e / 3

def combDD (a b x : ℝ) := a*seriesDD 1 0 x + b*seriesDD 0 1 x

lemma comb_scalar (a b : ℝ) :
    Scalar (combination a b) (combinationD a b) (combDD a b) := by
  have hu := series_scalar 1 0
  have hv := series_scalar 0 1
  constructor
  · intro x hx
    exact ⟨((hu.1 x hx).1.const_mul a).fun_add ((hv.1 x hx).1.const_mul b),
      ((hu.1 x hx).2.const_mul a).fun_add ((hv.1 x hx).2.const_mul b)⟩
  intro x hx
  unfold combination combinationD combDD
  linear_combination a * hu.2 x hx + b * hv.2 x hx

end CoupledODE
end

noncomputable section
namespace CoupledODE

variable {s : Set ℝ} {x y : ℝ} {f u v g w z : ℝ → ℝ}

lemma increasing (hs : Convex ℝ s) (u : ℝ → ℝ)
    (hd : ∀ x ∈ s, HasDerivWithinAt f (u x) s x)
    (hn : ∀ x ∈ s, 0 ≤ u x) : MonotoneOn f s :=
  monotoneOn_of_hasDerivWithinAt_nonneg hs (f' := u)
    (fun t h => (hd t h).continuousWithinAt)
    (fun t h => (hd t (interior_subset h)).mono interior_subset)
    fun t h => hn t (interior_subset h)

lemma decreasing (hs : Convex ℝ s) (u : ℝ → ℝ)
    (hd : ∀ x ∈ s, HasDerivWithinAt f (u x) s x)
    (hn : ∀ x ∈ s, u x ≤ 0) : AntitoneOn f s :=
  antitoneOn_of_hasDerivWithinAt_nonpos hs (f' := u)
    (fun t h => (hd t h).continuousWithinAt)
    (fun t h => (hd t (interior_subset h)).mono interior_subset)
    fun t h => hn t (interior_subset h)

lemma flat (hs : Convex ℝ s) (hd : ∀ x ∈ s, HasDerivWithinAt f 0 s x)
    (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  have hi := increasing hs (fun _ => 0) hd (by intros; exact le_rfl)
  have hj := decreasing hs (fun _ => 0) hd (by intros; exact le_rfl)
  rcases le_total x y with h|h
  · exact le_antisymm (hi hx hy h) (hj hx hy h)
  · exact le_antisymm (hj hy hx h) (hi hy hx h)

lemma i0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
lemma i1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

lemma dx (x : ℝ) : HasDerivWithinAt (fun t => t) 1 I x :=
  (hasDerivAt_id' x).hasDerivWithinAt

lemma dp (x : ℝ) : HasDerivWithinAt p (x^2) I x := by
  unfold p
  convert! (((dx x).fun_pow 3).const_add 2).div_const 3 using 1
  norm_num

lemma p_lb (hx : x ∈ I) : 2/3 ≤ p x := by
  unfold p
  linarith [pow_nonneg hx.1 3]

/-- The weighted Wronskian of any two scalar solutions is constant. -/
lemma wr (hf : Scalar f u v) (hg : Scalar g w z) (hx : x ∈ I) (hy : y ∈ I) :
    p x*(f x*w x - u x*g x) = p y*(f y*w y - u y*g y) := by
  refine flat (f := fun t => p t*(f t*w t-u t*g t)) (convex_Icc _ _) ?_ hx hy
  intro t ht
  obtain ⟨df,du⟩ := hf.1 t ht
  obtain ⟨dg,dw⟩ := hg.1 t ht
  convert! (dp t).fun_mul ((df.fun_mul dw).fun_sub (du.fun_mul dg)) using 1
  linear_combination g t * hf.2 t ht - f t * hg.2 t ht

def F₂ := combDD aF bF
def V₂ := combDD aV bV

lemma Fscalar : Scalar F F₁ F₂ := comb_scalar aF bF
lemma Vscalar : Scalar V V₁ V₂ := comb_scalar aV bV

lemma determinant :
    series 1 0 1 * seriesD 0 1 1 - seriesD 1 0 1 * series 0 1 1 = 2/3 := by
  have h := wr (series_scalar 1 0) (series_scalar 0 1) i1 i0
  have h₀ (a b : ℝ) : series a b 0 = a := by rw [series, series_zero, coef]
  have h₁ (a b : ℝ) : seriesD a b 0 = b := by
    rw [seriesD, series_zero]
    simp [dcoef, coef]
  norm_num [p, h₀, h₁] at h
  exact h

lemma F_at : F 1 = 1 := by
  unfold F combination aF bF
  linear_combination 3/2 * determinant

lemma dF_at : F₁ 1 = 0 := by
  unfold F₁ combinationD aF bF
  ring

lemma V_at : V 1 = 1/2 := by
  unfold V combination aV bV
  linear_combination 3/4 * determinant

lemma dV_at : V₁ 1 = -1/2 := by
  unfold V₁ combinationD aV bV
  linear_combination -3/4 * determinant

lemma wrFV (hx : x ∈ I) : p x*(F x*V₁ x - F₁ x*V x) = -1/2 := by
  rw [wr Fscalar Vscalar hx i1, F_at, dF_at, V_at, dV_at]
  norm_num [p]

lemma unique_scalar (hf : Scalar f u v) (hi : f 1 = 1) (hi' : u 1 = 0) (hx : x ∈ I) :
    f x = F x ∧ u x = F₁ x ∧ v x = F₂ x := by
  have m : p x*(f x*V₁ x - u x*V x) = -1/2 := by
    rw [wr hf Vscalar hx i1, hi, hi', V_at, dV_at]
    norm_num [p]
  have n : p x*(f x*F₁ x - u x*F x) = 0 := by
    rw [wr hf Fscalar hx i1, hi, hi', F_at, dF_at]
    ring
  have a : f x = F x := by
    linear_combination 2*f x*wrFV hx - 2*F x*m + 2*V x*n
  have b : u x = F₁ x := by
    linear_combination 2*u x*wrFV hx - 2*F₁ x*m + 2*V₁ x*n
  refine ⟨a,b,mul_left_cancel₀ (show p x ≠ 0 by linarith [p_lb hx]) ?_⟩
  linear_combination hf.2 x hx - Fscalar.2 x hx - x*a - x^2*b

end CoupledODE
end

/-!
## Preventing a pole

The flux p F' has derivative −x F. Two polynomial barriers first
bound |F−1| by half the sup norm of F. Thus F is nonnegative, and the
flux shows F is increasing. Integrating A' = 2x²F gives A ≥ 1/3.
-/

noncomputable section
namespace CoupledODE

variable {x : ℝ}

lemma barrier (f u b v : ℝ → ℝ)
    (df : ∀ x ∈ I, HasDerivWithinAt f (u x) I x)
    (db : ∀ x ∈ I, HasDerivWithinAt b (v x) I x)
    (hh : ∀ x ∈ I, |u x| ≤ v x) (hx : x ∈ I) : |f x-f 1| ≤ b 1-b x := by
  have l := increasing (f := fun t => b t+f t) (convex_Icc 0 1) (fun t => v t + u t)
    (fun t ht => (db t ht).fun_add (df t ht))
    (fun t ht => by linarith [(abs_le.mp (hh t ht)).1]) hx i1 hx.2
  have r := increasing (f := fun t => b t-f t) (convex_Icc 0 1) (fun t => v t - u t)
    (fun t ht => (db t ht).fun_sub (df t ht))
    (fun t ht => by linarith [(abs_le.mp (hh t ht)).2]) hx i1 hx.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma flux (x : ℝ) (hx : x ∈ I) :
    HasDerivWithinAt (fun t => p t*F₁ t) (-(x*F x)) I x := by
  convert! (dp x).fun_mul (Fscalar.1 x hx).2 using 1
  linear_combination -Fscalar.2 x hx

lemma slope_bound {M : ℝ} (hm : ∀ t ∈ I, |F t| ≤ M) (x : ℝ) (hx : x ∈ I) :
    |F₁ x| ≤ M*(3-3*x^2)/4 := by
  have h := barrier (fun t => p t*F₁ t) (fun t => -(t*F t))
    (fun t => M*t^2/2) (fun t => M*t) flux
    (fun t _ => by
      convert! (((dx t).fun_pow 2).const_mul M).div_const 2 using 1
      norm_num
      ring)
    (fun t ht => by
      rw [abs_neg, abs_mul, abs_of_nonneg ht.1, mul_comm]
      exact mul_le_mul_of_nonneg_right (hm t ht) ht.1) hx
  rw [dF_at, mul_zero, sub_zero, abs_mul, abs_of_nonneg (show 0 ≤ p x by linarith [p_lb hx])] at h
  linarith [mul_le_mul_of_nonneg_right (p_lb hx) (abs_nonneg (F₁ x))]

lemma deviation {M : ℝ} (hm : ∀ t ∈ I, |F t| ≤ M) (x : ℝ) (hx : x ∈ I) :
    |F x - 1| ≤ M/2 := by
  have h := barrier F F₁ (fun t => M*(3*t-t^3)/4) (fun t => M*(3-3*t^2)/4)
    (fun t ht => (Fscalar.1 t ht).1)
    (fun t _ => by
      convert! ((((dx t).const_mul 3).fun_sub ((dx t).fun_pow 3)).const_mul M).div_const 4 using 1
      norm_num)
    (slope_bound hm) hx
  rw [F_at] at h
  have hM := (abs_nonneg _).trans (hm x hx)
  have e : x^3 ≤ x := by simpa using pow_le_of_le_one hx.1 hx.2 (by decide : 3 ≠ 0)
  linarith [mul_nonneg hM (show 0 ≤ 3*x-x^3 by linarith [hx.1])]

lemma F_nonneg (hx : x ∈ I) : 0 ≤ F x := by
  have hc : ContinuousOn F I := fun t ht => (Fscalar.1 t ht).1.continuousWithinAt
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨1,i1⟩ hc.abs
  have hb : ∀ t ∈ I, |F t| ≤ |F y| := fun _ ht => hm ht
  have h := abs_le.mp (deviation hb y hy)
  have e : |F y| ≤ 2 := by
    rcases le_total 0 (F y) with hy'|hy'
    · rw [abs_of_nonneg hy'] at h ⊢
      linarith
    · rw [abs_of_nonpos hy'] at h ⊢
      linarith
  linarith [(abs_le.mp (deviation hb x hx)).1]

lemma F_le (hx : x ∈ I) : F x ≤ 1 := by
  have h := decreasing (f := fun t => p t*F₁ t) (convex_Icc 0 1) (fun t => -(t*F t))
    flux (fun _ ht => neg_nonpos.mpr (mul_nonneg ht.1 (F_nonneg ht)))
  have hmono : MonotoneOn F I := by
    refine increasing (convex_Icc _ _) F₁ (fun t ht => (Fscalar.1 t ht).1) ?_
    intro t ht
    have e := h ht i1 ht.2
    simp only [dF_at, mul_zero] at e
    exact nonneg_of_mul_nonneg_right e (by linarith [p_lb ht])
  exact (hmono hx i1 hx.2).trans_eq F_at

lemma dpair {f u v : ℝ → ℝ} (hf : Scalar f u v) (hx : x ∈ I) :
    HasDerivWithinAt (fun t => p t*(f t - t*u t)) (2*x^2*f x) I x := by
  obtain ⟨df,du⟩ := hf.1 x hx
  convert! (dp x).fun_mul (df.fun_sub ((dx x).fun_mul du)) using 1
  linear_combination x * hf.2 x hx

lemma dA (hx : x ∈ I) : HasDerivWithinAt A (2*x^2*F x) I x := dpair Fscalar hx
lemma dB (hx : x ∈ I) : HasDerivWithinAt B (2*x^2*V x) I x := dpair Vscalar hx

lemma A_at : A 1 = 1 := by norm_num [A, F_at, dF_at, p]
lemma B_at : B 1 = 1 := by norm_num [B, V_at, dV_at, p]

lemma A_lb (x : ℝ) (hx : x ∈ I) : 1/3 ≤ A x := by
  have h := increasing (f := fun t => 2*t^3/3-A t) (convex_Icc 0 1)
    (fun t => 2*t^2-2*t^2*F t)
    (fun t ht => by
      convert! ((((dx t).fun_pow 3).const_mul 2).div_const 3).fun_sub (dA ht) using 1
      norm_num
      ring)
    (fun t ht => by nlinarith [mul_le_mul_of_nonneg_left (F_le ht) (sq_nonneg t)])
    hx i1 hx.2
  simp only [A_at] at h
  linarith [pow_nonneg hx.1 3]

lemma A_ne (hx : x ∈ I) : A x ≠ 0 := by linarith [A_lb x hx]

end CoupledODE
end

/-!
## Verification of the formulas

The scalar Wronskian gives R' = −x³/A². In the second derivatives
the terms containing F'R' cancel and a common factor E appears.
-/

noncomputable section
namespace CoupledODE

variable {x : ℝ}

lemma R_at : R 1 = 1 := by rw [R, A_at, B_at, div_one]

lemma dR (hx : x ∈ I) : HasDerivWithinAt R (-x^3/A x^2) I x := by
  unfold R
  convert! (dB hx).fun_div (dA hx) (A_ne hx) using 1
  congr 1
  unfold A B
  linear_combination -2*x^3 * wrFV hx

def E (x : ℝ) := 5*x^2/A x^2 - 4*x^5*F x/A x^3
def G₁ (x : ℝ) := (F₁ x*R x + x^3*F x/A x^2 - 1/A x)/5
def G₂ (x : ℝ) := (F₂ x*R x + F x*E x)/5
def H₁ (x : ℝ) := (R x - x^4/A x^2)/5
def H₂ (x : ℝ) := -(x*E x)/5

lemma G_twice : Twice G G₁ G₂ := by
  intro x hx
  obtain ⟨df,du⟩ := Fscalar.1 x hx
  have ha := A_ne hx
  have da := dA hx
  have dr := dR hx
  constructor
  · unfold G G₁
    convert! ((df.fun_mul dr).fun_sub ((dx x).fun_div da ha)).div_const 5 using 1
    field_simp
    ring
  · unfold G₁ G₂ E
    have dc : HasDerivWithinAt (fun _ => (1:ℝ)) 0 I x :=
      (hasDerivAt_const x (1:ℝ)).hasDerivWithinAt
    convert! (((du.fun_mul dr).fun_add ((((dx x).fun_pow 3).fun_mul df).fun_div
      (da.fun_pow 2) (pow_ne_zero _ ha))).fun_sub (dc.fun_div da ha)).div_const 5 using 1
    norm_num
    field_simp
    ring

lemma H_twice : Twice H H₁ H₂ := by
  intro x hx
  have ha := A_ne hx
  have dr := dR hx
  constructor
  · unfold H H₁
    convert! ((dx x).fun_mul dr).div_const 5 using 1
    ring
  · unfold H₁ H₂ E
    convert! (dr.fun_sub (((dx x).fun_pow 4).fun_div
      ((dA hx).fun_pow 2) (pow_ne_zero _ ha))).div_const 5 using 1
    norm_num
    field_simp
    ring

lemma eq_two (hx : x ∈ I) :
    4*x*G x + x^2*G₁ x + p x*G₂ x = 3*x*F x*H₁ x - p x*F₁ x*H₂ x := by
  have he : A x * E x = 5*x^2/A x - 4*x^5*F x/A x^2 := by
    have ha := A_ne hx
    unfold E
    field_simp
  have ha : A x = p x*(F x - x*F₁ x) := rfl
  unfold G G₁ G₂ H₁ H₂
  linear_combination (R x/5) * Fscalar.2 x hx + he/5 - (E x/5) * ha

lemma exists_solution : Solves F G H := by
  refine ⟨F₁,F₂,G₁,G₂,H₁,H₂,Fscalar,G_twice,H_twice,F_at,dF_at,?_,?_,?_,?_,?_⟩
  · norm_num [G, F_at, R_at, A_at]
  · norm_num [G₁, F_at, dF_at, R_at, A_at]
  · norm_num [H, R_at]
  · norm_num [H₁, R_at, A_at]
  intro t ht
  refine ⟨?_, eq_two ht⟩
  unfold G₂ H H₂
  ring

end CoupledODE
end

/-!
## First integrals of the coupled system

The source's integrated equation (1') gives W = 0. Set
Q = F h − x g and U = h − x h'. Then

* x Q' = 2Q − 2F U,
* A h'' = 4xF U − 5xQ.

In particular (A U − x³Q)' = 0. Its value at 1 is zero, which
in turn makes A Q / x² constant on (0,1]. These reductions require
only the two derivatives in the question.
-/

noncomputable section
namespace CoupledODE

structure System (g u v h w z : ℝ → ℝ) : Prop where
  dg : Twice g u v
  dh : Twice h w z
  gi : g 1 = 0
  ui : u 1 = 0
  hi : h 1 = 1/5
  wi : w 1 = 0
  one : ∀ x ∈ I, x*v x = F₂ x*h x - F x*z x
  two : ∀ x ∈ I, 4*x*g x + x^2*u x + p x*v x = 3*x*F x*w x - p x*F₁ x*z x

def Q (g h : ℝ → ℝ) (t : ℝ) := F t*h t - t*g t
def U (h w : ℝ → ℝ) (t : ℝ) := h t - t*w t

variable {g u v h w z : ℝ → ℝ} {x : ℝ}

lemma System.first (s : System g u v h w z) (hx : x ∈ I) :
    g x - x*u x - F x*w x + F₁ x*h x = 0 := by
  let W := fun t => g t - t*u t - F t*w t + F₁ t*h t
  have e : W x = W 1 := by
    refine flat (convex_Icc _ _) ?_ hx i1
    intro t ht
    obtain ⟨dg,du⟩ := s.dg t ht
    obtain ⟨dh,dw⟩ := s.dh t ht
    obtain ⟨df,df'⟩ := Fscalar.1 t ht
    unfold W
    convert! ((dg.fun_sub ((dx t).fun_mul du)).fun_sub (df.fun_mul dw)).fun_add
      (df'.fun_mul dh) using 1
    linear_combination s.one t ht
  exact e.trans (by simp [W, s.gi, s.ui, s.wi, dF_at])

lemma System.dQ (s : System g u v h w z) (hx : x ∈ I) :
    HasDerivWithinAt (Q g h) (2*(F x*w x-g x)) I x := by
  unfold Q
  convert! ((Fscalar.1 x hx).1.fun_mul (s.dh x hx).1).fun_sub
    ((dx x).fun_mul (s.dg x hx).1) using 1
  linear_combination -s.first hx

lemma System.h_second (s : System g u v h w z) (hx : x ∈ I) :
    A x*z x = 4*x*F x*U h w x - 5*x*Q g h x := by
  unfold A U Q
  linear_combination -x*s.two x hx + p x*s.one x hx + h x*Fscalar.2 x hx - x^2*s.first hx

lemma System.second (s : System g u v h w z) (hx : x ∈ I) :
    A x*U h w x - x^3*Q g h x = 0 := by
  let L := fun t => A t*U h w t - t^3*Q g h t
  have e : L x = L 1 := by
    refine flat (convex_Icc _ _) ?_ hx i1
    intro t ht
    obtain ⟨dh,dw⟩ := s.dh t ht
    have hs := s.h_second ht
    unfold U Q at hs
    unfold L U
    convert! ((dA ht).fun_mul (dh.fun_sub ((dx t).fun_mul dw))).fun_sub
      (((dx t).fun_pow 3).fun_mul (s.dQ ht)) using 1
    norm_num [Q]
    linear_combination t * hs
  exact e.trans (by norm_num [L, Q, U, s.gi, s.hi, s.wi, A_at, F_at])

abbrev K := Ioc (0:ℝ) 1

lemma k1 : (1:ℝ) ∈ K := ⟨zero_lt_one, le_rfl⟩

lemma System.third (s : System g u v h w z) (hx : x ∈ K) :
    A x*Q g h x = x^2/5 := by
  let T := fun t => A t*Q g h t / t^2
  have e : T x = T 1 := by
    refine flat (convex_Ioc _ _) ?_ hx k1
    intro t ht
    have hi : t ∈ I := Ioc_subset_Icc_self ht
    have hs := s.second hi
    unfold U Q at hs
    unfold T
    convert! (((dA hi).fun_mul (s.dQ hi)).fun_div ((dx t).fun_pow 2)
      (pow_ne_zero _ ht.1.ne')).mono Ioc_subset_Icc_self using 1
    symm
    apply div_eq_zero_iff.mpr
    left
    norm_num [Q]
    linear_combination -2*t*F t*hs
  have a : A x*Q g h x/x^2 = 1/5 := e.trans (by norm_num [T, Q, s.gi, s.hi, A_at, F_at])
  linear_combination (div_eq_iff (pow_ne_zero 2 hx.1.ne')).mp a

lemma System.fourth (s : System g u v h w z) (hx : x ∈ K) :
    A x^2 * (h x-x*w x) = x^5/5 := by
  have hs := s.second (Ioc_subset_Icc_self hx)
  unfold U at hs
  linear_combination A x*hs + x^3*s.third hx

end CoupledODE
end

noncomputable section
namespace CoupledODE

variable {g u v h w z : ℝ → ℝ} {x : ℝ}

lemma System.value_h (s : System g u v h w z) (hx : x ∈ K) : h x = H x := by
  let T := fun t => h t/t - R t/5
  have e : T x = T 1 := by
    refine flat (convex_Ioc _ _) ?_ hx k1
    intro t ht
    have hi : t ∈ I := Ioc_subset_Icc_self ht
    have ha := A_ne hi
    have ht' := ht.1.ne'
    unfold T
    convert! ((((s.dh t hi).1.fun_div (dx t) ht').fun_sub
      ((dR hi).div_const 5))).mono Ioc_subset_Icc_self using 1
    field_simp
    linear_combination 5 * s.fourth ht
  have a : h x/x - R x/5 = 0 := e.trans (by norm_num [T, s.hi, R_at])
  unfold H
  linear_combination (div_eq_iff hx.1.ne').mp (sub_eq_zero.mp a)

lemma System.value_g (s : System g u v h w z) (hx : x ∈ K) : g x = G x := by
  have a := s.third hx
  rw [Q, s.value_h hx, H] at a
  have ha := A_ne (Ioc_subset_Icc_self hx)
  have ht := hx.1.ne'
  unfold G
  field_simp
  apply mul_left_cancel₀ ht
  linear_combination -5 * a

/-- Continuity deals with zero, where division by x would be invalid. -/
lemma extend {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (he : EqOn f g K) : EqOn f g I := by
  intro t ht
  have hk : t ∈ closure K := by rw [closure_Ioc zero_ne_one]; exact ht
  have := mem_closure_iff_nhdsWithin_neBot.mp hk
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hf t ht).mono Ioc_subset_Icc_self) ((hg t ht).mono Ioc_subset_Icc_self)
    (eventuallyEq_of_mem self_mem_nhdsWithin he)

lemma unique_solution (f g h : ℝ → ℝ) (hs : Solves f g h) :
    EqOn f F I ∧ EqOn g G I ∧ EqOn h H I := by
  obtain ⟨a,b,u,v,w,z,hf,hg,hh,fi,ai,gi,ui,hi,wi,he⟩ := hs
  have hf' := fun {x : ℝ} (hx : x ∈ I) => unique_scalar hf fi ai hx
  have s : System g u v h w z := by
    refine ⟨hg,hh,gi,ui,hi,wi,?_,?_⟩
    · intro x hx
      rw [← (hf' hx).1, ← (hf' hx).2.2]
      exact (he x hx).1
    · intro x hx
      rw [← (hf' hx).1, ← (hf' hx).2.1]
      exact (he x hx).2
  exact ⟨fun _ hx => (hf' hx).1,
    extend (fun t ht => (hg t ht).1.continuousWithinAt)
      (fun t ht => (G_twice t ht).1.continuousWithinAt) (fun _ hx => s.value_g hx),
    extend (fun t ht => (hh t ht).1.continuousWithinAt)
      (fun t ht => (H_twice t ht).1.continuousWithinAt) (fun _ hx => s.value_h hx)⟩

end CoupledODE
end

open CoupledODE

theorem OMA.solution : type_of% @OMA.S_mo_187855.main := by
  refine ⟨?_, A_lb, exists_solution, unique_solution⟩
  intro a b x hx
  have h := good_coef a b
  exact ⟨h.conv (inJ hx), h.next.conv (inJ hx), h.diff (inJ hx)⟩
