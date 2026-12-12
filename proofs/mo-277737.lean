import OMAStatements.S_mo_277737

/-!
# Certified singular shooting and exclusion of half-line eigenvalues

Source https://mathoverflow.net/questions/277737 by Zinkin, CC BY-SA.
The discussion mentions SLEIGN2 and distinguishes oscillatory
solutions at infinity. For general background on exactly solvable
Schrödinger operators see J. Dereziński and P. Karimi, arXiv:2509.03235.
Here we give direct truncation and discretization estimates.

For a trial parameter r, halve b starting at 1/4 until b² |r| ≤ 1/16.
For a desired boundary-ratio tolerance ε, take n with 4b/(n+1) ≤ ε.
Put h = b/(n+1) and start z₀ = 0 at h. At each of the n steps set

  x = (i+1)h,    u = zᵢ+h,    zᵢ₊₁ = u / (1 + h (sinh(x)⁻²−r) u).

Use zₙ+2h for f(b)/f′(b). With nonnegative rounded iterates it
suffices to check that the sum of absolute local residuals is at
most ε/2. The midpoint and rounding estimates hold homogeneously,
including at a zero of the derivative.

An important feature of this problem is that the numerical eigenvalue
list must be empty. The right-hand mass estimate detects the failure
of square integrability from any point of positive energy. If the
energy is everywhere nonpositive, the product f f′ increases, and
the singular boundary test forces the square of the amplitude to
increase as well. No classification of special functions is needed.
-/

open Set Filter Topology MeasureTheory OMA.S_mo_277737
noncomputable section
namespace HalfLineTest

lemma rise {a b : ℝ} {F : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ d, HasDerivAt F d x ∧ 0 ≤ d) : F a ≤ F b := by
  have hm : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx
      exact (h x hx).choose_spec.1.continuousAt.continuousWithinAt
    · intro x hx
      exact (h x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨d,hd,hn⟩ := h x (interior_subset hx)
    rwa [hd.deriv]
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

lemma sinh_bound {x : ℝ} (hx : 0 ≤ x) : (1-x^2)*Real.sinh x ≤ x := by
  have h₁ : 0 ≤ x*Real.cosh x-Real.sinh x := by
    have h := rise (F := fun t => t*Real.cosh t-Real.sinh t) hx (by
      intro u hu
      refine ⟨_,((hasDerivAt_id' u).mul (Real.hasDerivAt_cosh u)).sub
        (Real.hasDerivAt_sinh u),?_⟩
      nlinarith [mul_nonneg hu.1 ((Real.self_le_sinh_iff.mpr hu.1).trans' hu.1)])
    simpa using h
  have h₂ : -1 ≤ x*Real.sinh x-Real.cosh x := by
    have h := rise (F := fun t => t*Real.sinh t-Real.cosh t) hx (by
      intro u hu
      refine ⟨_,((hasDerivAt_id' u).mul (Real.hasDerivAt_sinh u)).sub
        (Real.hasDerivAt_cosh u),?_⟩
      nlinarith [mul_nonneg hu.1 (Real.cosh_pos u).le])
    simpa using h
  nlinarith [mul_le_mul_of_nonneg_left h₂ hx]

lemma barrier {x a r : ℝ} (hx : 0 < x) (hxa : x ≤ a) (ha : a ≤ 1/4)
    (hr : a^2*|r| ≤ 1/16) : 3/4 ≤ x^2*(pot x-r) := by
  have hs := Real.sinh_pos_iff.mpr hx
  have h₁ : (15/16)*Real.sinh x ≤ x := by
    apply le_trans _ (sinh_bound hx.le)
    apply mul_le_mul_of_nonneg_right _ hs.le
    nlinarith
  have h₂ : (15/16:ℝ)^2 ≤ x^2*pot x := by
    rw [pot,← mul_div_assoc,mul_one,le_div_iff₀ (sq_pos_of_pos hs),← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₁ _
  have h₃ : x^2*r ≤ 1/16 :=
    le_trans (mul_le_mul_of_nonneg_left (le_abs_self r) (sq_nonneg _))
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hxa 2) (abs_nonneg r)).trans hr)
  linarith

variable {r : ℝ} {f g : ℝ → ℝ} {a b x : ℝ}

lemma cont (h : Solves r f g) : ContinuousOn (fun x => f x ^ 2) (Ioi 0) :=
  fun x hx => ((h x hx).1.fun_pow 2).continuousAt.continuousWithinAt

lemma integr (h : Solves r f g) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => f x ^ 2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (cont h).mono fun _ hx => ha.trans_le hx.1

lemma massD (h : Solves r f g) (ha : 0 < a) (hax : a ≤ x) :
    HasDerivAt (mass f a) (f x ^ 2) x := by
  have hx := ha.trans_le hax
  apply intervalIntegral.integral_hasDerivAt_right (integr h ha hax)
  · have hh := (cont h).stronglyMeasurableAtFilter_nhdsWithin
      (μ := volume) measurableSet_Ioi x
    rwa [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hx)] at hh
  exact ((h x hx).1.fun_pow 2).continuousAt

lemma mass0 (f : ℝ → ℝ) (a : ℝ) : mass f a a = 0 := by simp [mass]

lemma mass_nn (f : ℝ → ℝ) (hab : a ≤ b) : 0 ≤ mass f a b :=
  intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _

lemma mass_le (h : Solves r f g) (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    mass f a x ≤ mass f a b := by
  apply rise hxb
  intro t ht
  exact ⟨_,massD h ha (hax.trans ht.1),sq_nonneg _⟩

lemma mass_bound {S : Set ℝ} (h : IntegrableOn (fun x => f x ^ 2) S)
    (hab : a ≤ b) (hs : Ioc a b ⊆ S) :
    mass f a b ≤ ∫ x in S, f x ^ 2 := by
  rw [mass,intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_set h (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hx => hs hx)

end HalfLineTest
end

/-!
## At the singular end

The numerical cutoff gives x²(V−r) ≥ 3/4 throughout (0,a].
Completing the square makes f g + f²/(2x) increasing there.
-/

noncomputable section
namespace HalfLineTest

variable {r : ℝ} {f g : ℝ → ℝ} {a b x : ℝ}

def flux (f g : ℝ → ℝ) (x : ℝ) := f x*g x + f x^2/(2*x)

lemma flux_le (h : Solves r f g) (hx : 0 < x) (hxa : x ≤ a)
    (ha : a ≤ 1/4) (hr : a^2*|r| ≤ 1/16) : flux f g x ≤ flux f g a := by
  apply rise hxa
  intro t ht
  have hp := hx.trans_le ht.1
  obtain ⟨hf,hg⟩ := h t hp
  have hb := barrier hp ht.2 ha hr
  have hd := (hf.mul hg).add ((hf.fun_pow 2).div
    ((hasDerivAt_id' t).const_mul 2) (by change 2*t ≠ 0; positivity))
  refine ⟨_,hd,?_⟩
  norm_num
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (f t)),
    sq_nonneg (2*t*g t+f t)]

lemma log_bound (h : Solves r f g) (hx : 0 < x) (hxa : x ≤ a)
    {c : ℝ} (hc : ∀ t ∈ Icc x a, c ≤ t*f t^2) :
    c*Real.log (a/x) ≤ mass f x a := by
  have hm : ContinuousOn (fun t : ℝ => 1/t) (uIcc x a) := by
    rw [uIcc_of_le hxa]
    exact continuousOn_const.div continuousOn_id (fun t ht => (hx.trans_le ht.1).ne')
  have hz : 0 ∉ uIcc x a := by
    rw [uIcc_of_le hxa]
    exact fun h0 => hx.not_ge h0.1
  rw [← integral_one_div hz,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hxa
    (continuousOn_const.mul hm).intervalIntegrable (integr h hx hxa)
  intro t ht
  change c*(1/t) ≤ f t^2
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (hx.trans_le ht.1),mul_comm]
  exact hc t ht

lemma left_test (h : Solves r f g) (ha : 0 < a) (hu : a ≤ 1/4)
    (hr : a^2*|r| ≤ 1/16) (hi : IntegrableOn (fun t => f t^2) (Ioc 0 a)) :
    f a^2 ≤ 2*a*f a*g a := by
  let C := max 0 (flux f g a)
  have hp : 0 ≤ C := le_max_left _ _
  by_contra! he
  have hf : f a ≠ 0 := by intro hz; simp [hz] at he
  let c := a*f a^2 - C*a^2
  have hc : 0 < c := by
    unfold c C
    rcases le_total 0 (flux f g a) with hh|hh
    · rw [max_eq_right hh,flux]
      field_simp
      nlinarith [mul_lt_mul_of_pos_left he ha]
    rw [max_eq_left hh]
    simp only [zero_mul,sub_zero]
    exact mul_pos ha (sq_pos_of_ne_zero hf)
  have hlo (t : ℝ) (ht : 0 < t) (hta : t ≤ a) : c ≤ t*f t^2 := by
    have hm := rise (F := fun u => C*u^2-u*f u^2) hta (by
      intro u htu
      have hpos := ht.trans_le htu.1
      have hfu := (h u hpos).1
      refine ⟨_,(((hasDerivAt_id' u).fun_pow 2).const_mul C).sub
        ((hasDerivAt_id' u).mul (hfu.fun_pow 2)),?_⟩
      have hb : flux f g u ≤ C :=
        (flux_le h hpos htu.2 hu hr).trans (le_max_right _ _)
      rw [flux,← le_sub_iff_add_le',div_le_iff₀ (by positivity)] at hb
      norm_num
      linarith)
    unfold c
    linarith [mul_nonneg hp (sq_nonneg t)]
  let U := ∫ t in Ioc 0 a, f t^2
  have hU : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  let z := U/c+1
  have hz : 0 ≤ z := by unfold z; positivity
  let x := a/Real.exp z
  have hx : 0 < x := by unfold x; positivity
  have hxa : x ≤ a := div_le_self ha.le (Real.one_le_exp_iff.mpr hz)
  have hb : c*Real.log (a/x) ≤ U :=
    (log_bound h hx hxa (fun t ht => hlo t (hx.trans_le ht.1) ht.2)).trans
      (mass_bound hi hxa (fun _ ht => ⟨hx.trans ht.1,ht.2⟩))
  rw [show a/x = Real.exp z by unfold x; field_simp,Real.log_exp] at hb
  unfold z at hb
  rw [mul_add,mul_div_cancel₀ _ hc.ne'] at hb
  linarith

end HalfLineTest
end

/-!
## Quantitative test on a finite right-hand window

The local energy increases. For P = f g we have
P' ≥ E(b) − 2 max(r,0) f² to the right of b. Integrate this,
then the derivative of f², and finally f² itself.
-/

noncomputable section
namespace HalfLineTest

variable {r : ℝ} {f g : ℝ → ℝ} {b x y : ℝ}

lemma pot_falls (hx : 0 < x) : ∃ d, HasDerivAt pot d x ∧ d ≤ 0 := by
  have hs := Real.sinh_pos_iff.mpr hx
  refine ⟨_,(hasDerivAt_const x (1:ℝ)).div ((Real.hasDerivAt_sinh x).fun_pow 2)
    (by change (Real.sinh x)^2 ≠ 0; positivity),?_⟩
  norm_num
  have hc := Real.cosh_pos x
  apply div_nonpos_of_nonpos_of_nonneg
  · exact neg_nonpos.mpr (by positivity)
  positivity

lemma energy_rises (h : Solves r f g) (hb : 0 < b) (hbx : b ≤ x) :
    energy r f g b ≤ energy r f g x := by
  apply rise hbx
  intro t ht
  obtain ⟨hf,hg⟩ := h t (hb.trans_le ht.1)
  obtain ⟨d,hd,hd'⟩ := pot_falls (hb.trans_le ht.1)
  refine ⟨_,(hg.fun_pow 2).add (((hasDerivAt_const t r).sub hd).mul
    (hf.fun_pow 2)),?_⟩
  norm_num
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hd' (sq_nonneg (f t))]

lemma first_step (h : Solves r f g) (hb : 0 < b) (hbx : b ≤ x) :
    f b*g b + (x-b)*energy r f g b - 2*max r 0*mass f b x ≤ f x*g x := by
  have hm := rise (F := fun t => f t*g t - (t-b)*energy r f g b +
      2*max r 0*mass f b t) hbx (by
    intro t ht
    obtain ⟨hf,hg⟩ := h t (hb.trans_le ht.1)
    refine ⟨_,((hf.mul hg).sub (((hasDerivAt_id' t).sub_const b).mul_const
      (energy r f g b))).add ((massD h hb ht.1).const_mul (2*max r 0)),?_⟩
    have he := energy_rises h hb ht.1
    unfold energy at he
    have hv : 0 ≤ pot t := by unfold pot; positivity
    have hr : r-pot t ≤ max r 0 := (sub_le_self _ hv).trans (le_max_left _ _)
    norm_num
    unfold energy
    nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (f t))])
  rw [mass0] at hm
  linarith

lemma second_step (h : Solves r f g) (hb : 0 < b) (hbx : b ≤ x) (hxy : x ≤ y) :
    f b^2 + 2*(x-b)*(f b*g b-2*max r 0*mass f b y) +
      (x-b)^2*energy r f g b ≤ f x^2 := by
  let P := f b*g b-2*max r 0*mass f b y
  let E := energy r f g b
  have hm := rise (F := fun t => f t^2 - 2*(t-b)*P - (t-b)^2*E) hbx (by
    intro t ht
    have ht' := (hasDerivAt_id' t).sub_const b
    refine ⟨_,(((h t (hb.trans_le ht.1)).1.fun_pow 2).sub
      ((ht'.const_mul 2).mul_const P)).sub ((ht'.fun_pow 2).mul_const E),?_⟩
    have hl := first_step h hb ht.1
    have hu := mul_le_mul_of_nonneg_left (mass_le h hb ht.1 (ht.2.trans hxy))
      (show 0 ≤ 2*max r 0 by positivity)
    norm_num
    unfold P E
    linarith)
  unfold P E at hm
  linarith

lemma right_test (h : Solves r f g) (b L : ℝ) (hb : 0 < b) (hL : 0 ≤ L) :
    L*f b ^ 2 + L^2*f b*g b + L^3*energy r f g b/3 ≤
      (1 + 2*max r 0*L^2)*mass f b (b+L) := by
  let P := f b*g b-2*max r 0*mass f b (b+L)
  let E := energy r f g b
  have hm := rise (F := fun t => mass f b t - (t-b)*f b^2 - (t-b)^2*P - (t-b)^3*E/3)
    (le_add_of_nonneg_right hL : b ≤ b+L) (by
      intro t ht
      have hd := (hasDerivAt_id' t).sub_const b
      refine ⟨_,(((massD h hb ht.1).sub (hd.mul_const (f b^2))).sub
        ((hd.fun_pow 2).mul_const P)).sub (((hd.fun_pow 3).mul_const E).div_const 3),?_⟩
      have hh := second_step h hb ht.1 ht.2
      norm_num
      unfold P E
      linarith)
  rw [mass0] at hm
  unfold P E at hm
  linarith

end HalfLineTest
end

/-!
## Exclusion of point spectrum

If the total mass is finite, the coefficient of L³ in the
right-hand test cannot be positive. Nonpositive energy makes
the product f g increase. The left-hand test then supplies
a sign at arbitrarily small positive arguments.
-/

noncomputable section
namespace HalfLineTest

variable {r : ℝ} {f g : ℝ → ℝ}

lemma cubic_test {E P U R : ℝ} (hU : 0 ≤ U)
    (hb : ∀ L : ℝ, 1 ≤ L → L^2*P + L^3*E/3 ≤ (1 + 2*R*L^2)*U) : E ≤ 0 := by
  by_contra! he
  let L := max 1 (3*(U+2*R*U-P)/E+1)
  have hl : 1 ≤ L := le_max_left _ _
  have hp : 0 < L := zero_lt_one.trans_le hl
  have h₁ : 3*(U+2*R*U-P) < L*E :=
    (div_lt_iff₀ he).mp ((lt_add_one _).trans_le (le_max_right _ _))
  have h₂ : 1 ≤ L^2 := by nlinarith
  nlinarith [hb L hl,mul_lt_mul_of_pos_left h₁ (sq_pos_of_pos hp),
    mul_le_mul_of_nonneg_right h₂ hU]

lemma energy_nonpos (h : Solves r f g) (hi : IntegrableOn (fun x => f x ^ 2) (Ioi 0))
    (b : ℝ) (hb : 0 < b) : energy r f g b ≤ 0 := by
  let U := ∫ t in Ioi (0:ℝ), f t ^ 2
  have hU : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  apply cubic_test (P := f b*g b) (R := max r 0) hU
  intro L hL
  have hL' : 0 ≤ L := zero_le_one.trans hL
  have hm : mass f b (b+L) ≤ U :=
    mass_bound hi (le_add_of_nonneg_right hL') (fun _ ht => hb.trans ht.1)
  have hu := (right_test h b L hb hL').trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  linarith [mul_nonneg hL' (sq_nonneg (f b))]

lemma pick (r x : ℝ) (hx : 0 < x) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/4 ∧ a^2*|r| ≤ 1/16 ∧ a ≤ x := by
  let a := min x (min (1/4) ((1/16)/(|r|+1)))
  have ha : 0 < a := by unfold a; positivity
  have h : a ≤ 1/4 ∧ a ≤ (1/16)/(|r|+1) :=
    le_min_iff.mp (min_le_right x (min (1/4) ((1/16)/(|r|+1))))
  refine ⟨a,ha,h.1,?_,min_le_left _ _⟩
  have hh := (le_div_iff₀ (by positivity)).mp h.2
  have hb : a^2 ≤ a := by nlinarith [h.1]
  linarith [mul_le_mul_of_nonneg_right hb (abs_nonneg r)]

lemma product_nonneg (h : Solves r f g) (hi : IntegrableOn (fun x => f x ^ 2) (Ioi 0))
    (x : ℝ) (hx : 0 < x) : 0 ≤ f x*g x := by
  obtain ⟨a,ha,hc,hr,hax⟩ := pick r x hx
  have hf := left_test h ha hc hr (hi.mono_set fun _ ht => ht.1)
  have hs : 0 ≤ f a*g a := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*a by positivity)
    linarith [sq_nonneg (f a)]
  apply hs.trans
  apply rise (F := fun t => f t*g t) hax
  intro t ht
  have hp := ha.trans_le ht.1
  obtain ⟨hu,hv⟩ := h t hp
  have he := energy_nonpos h hi t hp
  unfold energy at he
  refine ⟨_,hu.mul hv,?_⟩
  nlinarith [sq_nonneg (g t)]

lemma zero (h : Solves r f g) (hi : IntegrableOn (fun x => f x ^ 2) (Ioi 0))
    (x : ℝ) (hx : 0 < x) : f x = 0 := by
  have hm (t : ℝ) (ht : x ≤ t) : f x^2 ≤ f t^2 := by
    apply rise (F := fun y => f y^2) ht
    intro u hu
    have hp := hx.trans_le hu.1
    refine ⟨_,(h u hp).1.fun_pow 2,?_⟩
    norm_num
    linarith [product_nonneg h hi u hp]
  by_contra hf
  let U := ∫ t in Ioi (0:ℝ), f t ^ 2
  have hU : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  have hp := sq_pos_of_ne_zero hf
  let L := U/(f x)^2 + 1
  have hl : x ≤ x+L := le_add_of_nonneg_right (by unfold L; positivity)
  have hI := intervalIntegral.integral_mono_on hl
    (intervalIntegrable_const (c := f x^2)) (integr h hx hl) (fun t ht => hm t ht.1)
  have hu : mass f x (x+L) ≤ U := mass_bound hi hl (fun _ ht => hx.trans ht.1)
  have hs := hI.trans hu
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at hs
  unfold L at hs
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hs
  linarith

end HalfLineTest
end

/-!
## Shooting through the singular layer

Choose the sign by the derivative at the last node. The left test
implies that both components are then nonnegative throughout.
-/

noncomputable section
namespace HalfLineTest

structure Layer (r b : ℝ) (f g : ℝ → ℝ) : Prop where
  sol : Solves r f g
  small : b ≤ 1/4
  freq : b^2*|r| ≤ 1/16
  reg : IntegrableOn (fun t => f t^2) (Ioc 0 b)
  sign : 0 ≤ g b

namespace Layer

variable {r b x y : ℝ} {f g : ℝ → ℝ} (H : Layer r b f g)
include H

lemma test (hx : 0 < x) (hb : x ≤ b) : f x^2 ≤ 2*x*f x*g x :=
  left_test H.sol hx (hb.trans H.small)
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hb 2) (abs_nonneg r)).trans H.freq)
    (H.reg.mono_set fun _ ht => ⟨ht.1,ht.2.trans hb⟩)

lemma qpos (hx : 0 < x) (hb : x ≤ b) : 0 ≤ pot x-r := by
  have h := barrier hx hb H.small H.freq
  exact nonneg_of_mul_nonneg_right (by linarith) (sq_pos_of_pos hx)

lemma signs (hx : 0 < x) (hb : x ≤ b) : 0 ≤ f x ∧ 0 ≤ g x := by
  have hg : 0 ≤ g x := by
    by_contra! hn
    have hc : ContinuousOn g (Icc x b) :=
      fun t ht => (H.sol t (hx.trans_le ht.1)).2.continuousAt.continuousWithinAt
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc hb hc (show (0:ℝ) ∈ Icc (g x) (g b)
      from ⟨hn.le,H.sign⟩)
    have hm := rise (F := fun t => g t^2) hy.1 (by
      intro t ht
      have hp := hx.trans_le ht.1
      have hu := ht.2.trans hy.2
      have hf : 0 ≤ f t*g t := by
        apply nonneg_of_mul_nonneg_right _ (show 0 < 2*t by positivity)
        linarith [H.test hp hu,sq_nonneg (f t)]
      refine ⟨_,(H.sol t hp).2.fun_pow 2,?_⟩
      norm_num
      nlinarith [mul_nonneg (H.qpos hp hu) hf])
    rw [he] at hm
    nlinarith [sq_pos_of_ne_zero hn.ne]
  refine ⟨?_,hg⟩
  by_contra! hn
  have ht := H.test hx hb
  nlinarith [mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*x by positivity) hn.le) hg]

lemma mono (hx : 0 < x) (hxy : x ≤ y) (hb : y ≤ b) :
    f x ≤ f y ∧ g x ≤ g y ∧ pot y ≤ pot x := by
  refine ⟨rise hxy ?_,rise hxy ?_,?_⟩
  · intro t ht
    have hp := hx.trans_le ht.1
    exact ⟨_,(H.sol t hp).1,(H.signs hp (ht.2.trans hb)).2⟩
  · intro t ht
    have hp := hx.trans_le ht.1
    have hu := ht.2.trans hb
    exact ⟨_,(H.sol t hp).2,mul_nonneg (H.qpos hp hu) (H.signs hp hu).1⟩
  apply neg_le_neg_iff.mp
  apply rise (F := fun t => -pot t) hxy
  intro t ht
  obtain ⟨d,hd,h⟩ := pot_falls (hx.trans_le ht.1)
  exact ⟨_,hd.neg,neg_nonneg.mpr h⟩

lemma step {s : ℝ} (hx : 0 < x) (hs : 0 < s) (hb : x+s ≤ b) :
    f x + s*g x ≤ f (x+s) ∧ f (x+s) ≤ f x + s*g (x+s) ∧
    g x + s*(pot (x+s)-r)*f x ≤ g (x+s) ∧
    g (x+s) ≤ g x + s*(pot x-r)*f (x+s) := by
  have hxy : x ≤ x+s := le_add_of_nonneg_right hs.le
  have ha (t : ℝ) (ht : t ∈ Icc x (x+s)) :
      g x ≤ g t ∧ g t ≤ g (x+s) ∧
      (pot (x+s)-r)*f x ≤ (pot t-r)*f t ∧
      (pot t-r)*f t ≤ (pot x-r)*f (x+s) := by
    have hp := hx.trans_le ht.1
    have hu := ht.2.trans hb
    obtain ⟨h₁,h₂,h₃⟩ := H.mono hx ht.1 hu
    obtain ⟨h₄,h₅,h₆⟩ := H.mono hp ht.2 hb
    exact ⟨h₂,h₅,mul_le_mul (sub_le_sub_right h₆ r) h₁ (H.signs hx (hxy.trans hb)).1
      (H.qpos hp hu),mul_le_mul (sub_le_sub_right h₃ r) h₄ (H.signs hp hu).1
      (H.qpos hx (hxy.trans hb))⟩
  have lo := rise (F := fun t => f t-t*g x) hxy (by
    intro t ht
    exact ⟨_,(H.sol t (hx.trans_le ht.1)).1.sub ((hasDerivAt_id' t).mul_const _),
      by simpa using sub_nonneg.mpr (ha t ht).1⟩)
  have up := rise (F := fun t => t*g (x+s)-f t) hxy (by
    intro t ht
    exact ⟨_,((hasDerivAt_id' t).mul_const _).sub (H.sol t (hx.trans_le ht.1)).1,
      by simpa using sub_nonneg.mpr (ha t ht).2.1⟩)
  have lo' := rise (F := fun t => g t-t*((pot (x+s)-r)*f x)) hxy (by
    intro t ht
    exact ⟨_,(H.sol t (hx.trans_le ht.1)).2.sub ((hasDerivAt_id' t).mul_const _),
      by simpa using sub_nonneg.mpr (ha t ht).2.2.1⟩)
  have up' := rise (F := fun t => t*((pot x-r)*f (x+s))-g t) hxy (by
    intro t ht
    exact ⟨_,((hasDerivAt_id' t).mul_const _).sub (H.sol t (hx.trans_le ht.1)).2,
      by simpa using sub_nonneg.mpr (ha t ht).2.2.2⟩)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end Layer
end HalfLineTest
end

/-!
## The one-step shift

The lower update uses the potential at the left end. For an upper
update the right endpoint suffices. These are the same sequence of
potential values shifted by one index. Compare with the NEXT lower
iterate to avoid any estimate on derivatives of the potential.
-/

noncomputable section
namespace HalfLineTest

variable {r a b s : ℝ} {f g : ℝ → ℝ}

lemma forward {G F' G' z p : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p)
    (hF : z*G ≤ F') (hG : G' ≤ G + p*F') :
    z/(1+p*z)*G' ≤ F' := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hG hz]

lemma shifted {F G F' G' z q e : ℝ} (hz : 0 ≤ z) (hq : 0 ≤ q) (he : 0 ≤ e)
    (hp : 0 ≤ G') (hm : G ≤ G') (hf : F ≤ (z+e)*G)
    (hF : F' ≤ F+s*G') (hG : G+q*F ≤ G') :
    F' ≤ (z/(1+q*z)+s+e)*G' := by
  have hl : F ≤ (z/(1+q*z)+e)*G' := by
    rw [add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hG hz,mul_le_mul_of_nonneg_left hm he,
      mul_nonneg (mul_nonneg (mul_nonneg he hp) hq) hz]
  linarith

namespace Layer

variable (H : Layer r b f g)
include H

lemma trap (ha : 0 < a) (hs : 0 < s) (n : ℕ) (hn : a+n*s ≤ b) :
    0 ≤ shoot r a s n ∧ 0 ≤ shoot r a s (n+1) ∧
      shoot r a s n*g (a+n*s) ≤ f (a+n*s) ∧
      f (a+n*s) ≤ (shoot r a s (n+1)+s+2*a)*g (a+n*s) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hn ⊢
    obtain ⟨hf,hg⟩ := H.signs ha hn
    have he := H.test ha hn
    have hfa : f a ≤ 2*a*g a := by
      rcases hf.eq_or_lt with h|h
      · rw [← h]
        positivity
      apply le_of_mul_le_mul_left _ h
      linarith
    have hz : 0 ≤ shoot r a s 1 := by
      simp only [shoot,Nat.cast_zero,zero_mul,add_zero,zero_add]
      have := H.qpos ha hn
      positivity
    refine ⟨le_rfl,hz,by simpa [shoot] using hf,?_⟩
    exact hfa.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hg)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at hn ⊢
    let x := a+n*s
    have hx : 0 < x := by unfold x; positivity
    have hxb : x ≤ b := (le_add_of_nonneg_right hs.le).trans hn
    obtain ⟨hd,he,hlo,hup⟩ := ih hxb
    obtain ⟨h₁,h₂,h₃,h₄⟩ := H.step hx hs hn
    have hp := H.qpos hx hxb
    have hq := H.qpos (add_pos hx hs) hn
    have hstep : shoot r a s (n+2) = (shoot r a s (n+1)+s) /
        (1+s*(pot (x+s)-r)*(shoot r a s (n+1)+s)) := by
      rw [shoot,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    have hpos : 0 ≤ shoot r a s (n+2) := by rw [hstep]; positivity
    refine ⟨he,hpos,?_,?_⟩
    · rw [shoot]
      exact forward (add_nonneg hd hs.le) (mul_nonneg hs.le hp)
        (by rw [add_mul]; exact (add_le_add_left hlo _).trans h₁) h₄
    rw [hstep]
    exact shifted (add_nonneg he hs.le) (mul_nonneg hs.le hq) (by positivity)
      (H.signs (add_pos hx hs) hn).2 (H.mono hx (le_add_of_nonneg_right hs.le) hn).2.1
      hup h₂ h₃

lemma final_window (ha : 0 < a) (hs : 0 < s) (n : ℕ) (hn : b = a+n*s) :
    shoot r a s n * |g b| ≤ |f b| ∧
      |f b| ≤ (shoot r a s n + 2*a + 2*s) * |g b| := by
  obtain ⟨hd,_,hl,hu⟩ := H.trap ha hs n hn.ge
  rw [← hn] at hl hu
  have hb : 0 < b := by rw [hn]; positivity
  obtain ⟨hf,hg⟩ := H.signs hb le_rfl
  rw [abs_of_nonneg hf,abs_of_nonneg hg]
  have he : shoot r a s (n+1) ≤ shoot r a s n+s := by
    rw [shoot,← hn]
    exact div_le_self (add_nonneg hd hs.le)
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hs.le (H.qpos hb le_rfl))
        (add_nonneg hd hs.le)))
  exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right (by linarith) hg)⟩

end Layer

lemma mesh (h : Solves r f g) (ha : 0 < a) (hs : 0 < s) (n : ℕ)
    (hn : b = a+n*s) (hb : b ≤ 1/4) (hr : b^2*|r| ≤ 1/16)
    (hi : IntegrableOn (fun t => f t^2) (Ioc 0 b)) :
    shoot r a s n * |g b| ≤ |f b| ∧
      |f b| ≤ (shoot r a s n + 2*a + 2*s) * |g b| := by
  rcases le_total 0 (g b) with hg|hg
  · exact (Layer.mk h hb hr hi hg).final_window ha hs n hn
  have hm : Solves r (-f) (-g) := by
    intro t ht
    exact ⟨(h t ht).1.neg,by simpa using (h t ht).2.neg⟩
  have hi' : IntegrableOn (fun t => (-f) t^2) (Ioc 0 b) := by simpa using hi
  have hg' : 0 ≤ (-g) b := by simpa
  simpa using (Layer.mk hm hb hr hi' hg').final_window ha hs n hn

end HalfLineTest
end

/-!
## A posteriori rounding errors

For q ≥ 0 the map u ↦ u/(1+q u) is nonexpansive on the
nonnegative ray. One can thus check a proposed table of numbers
locally, without needing a relative error at a nearly zero entry.
-/

noncomputable section
namespace HalfLineTest

variable {r b s : ℝ} {f g : ℝ → ℝ}

lemma contract {q x y : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x/(1+q*x)-y/(1+q*y)| ≤ |x-y| := by
  have ha : 0 < 1+q*x := by positivity
  have hb : 0 < 1+q*y := by positivity
  have he : x/(1+q*x)-y/(1+q*y) = (x-y)/((1+q*x)*(1+q*y)) := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (mul_pos ha hb)]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))

lemma residual (hs : 0 < s) (hu : b ≤ 1/4) (hr : b^2*|r| ≤ 1/16)
    (z : ℕ → ℝ) (hz : z 0 = 0) (n : ℕ) (hn : s+n*s ≤ b)
    (hp : ∀ i ≤ n, 0 ≤ z i) :
    0 ≤ shoot r s s n ∧
      |z n - shoot r s s n| ≤ ∑ i ∈ Finset.range n, defect r s z i := by
  induction n with
  | zero => simp [hz,shoot]
  | succ n ih =>
    have h : s+n*s ≤ b := by
      push_cast at hn
      linarith
    obtain ⟨hd,he⟩ := ih h (fun i hi => hp i (by omega))
    have hx : 0 < s+n*s := by positivity
    have hq : 0 ≤ pot (s+n*s) - r := by
      apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hx)
      linarith [barrier hx h hu hr]
    rw [shoot,Finset.sum_range_succ]
    refine ⟨by positivity,?_⟩
    let x := z n + s
    let q := s*(pot (s+n*s) - r)
    apply (abs_sub_le (z (n+1)) (x/(1+q*x)) _).trans
    rw [add_comm (∑ i ∈ Finset.range n, defect r s z i)]
    refine add_le_add le_rfl ?_
    have hc := contract (mul_nonneg hs.le hq) (add_nonneg (hp n (by omega)) hs.le)
      (add_nonneg hd hs.le)
    rw [add_sub_add_right_eq_sub] at hc
    exact hc.trans he

lemma rounded (h : Solves r f g) (b : ℝ) (n : ℕ) (z : ℕ → ℝ)
    (hb : 0 < b) (hu : b ≤ 1/4) (hr : b^2*|r| ≤ 1/16)
    (hi : IntegrableOn (fun t => f t^2) (Ioc 0 b)) (hz : z 0 = 0) (hp : ∀ i ≤ n, 0 ≤ z i) :
    let s := b/((n:ℝ)+1)
    |(|f b| - (z n+2*s)*|g b|)| ≤ (2*s+∑ i ∈ Finset.range n, defect r s z i) * |g b| := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  have hn : b = s+n*s := by unfold s; field_simp; ring
  obtain ⟨hl,hh⟩ := mesh h hs hs n hn hu hr hi
  have he := (residual hs hu hr z hz n hn.ge hp).2
  rw [abs_le] at he ⊢
  constructor
  · linarith [mul_le_mul_of_nonneg_right he.2 (abs_nonneg (g b))]
  linarith [mul_le_mul_of_nonneg_right he.1 (abs_nonneg (g b))]

end HalfLineTest
end

open HalfLineTest

theorem OMA.solution : type_of% @OMA.S_mo_277737.main := by
  intro r f g h
  exact ⟨fun _ => left_test h,fun _ _ _ n ha hs => mesh h ha hs n,rounded h,right_test h,zero h⟩
