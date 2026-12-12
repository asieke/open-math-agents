import OMAStatements.S_mo_132221

/-!
# Spectral gaps in C¹ for random projective actions

Source: https://mathoverflow.net/questions/132221
Credit: @asieke. See Bougerol and Lacroix, Products of Random Matrices
with Applications to Schrödinger Operators, V.2.5, for the small Hölder
case. The covering formulation uses Nussbaum's essential radius formula.

For countable actions, start the same operator on the degree-one lift
of the identity. The derivative of its m-th image dominates the absolute
derivatives on the unit ball, and is at least one somewhere. At each
point it is approached by derivatives of images of very small periodic
sine waves. The frequencies come from simultaneous recurrence on the
countable orbit. If a subsequence stays in a C¹ ball of radius r, then
its center must be r-Lipschitz, so each of these derivative limits is
at most 2r. Thus finite coverings cannot improve the exponential rate.

For rotations with a single additional hyperbolic atom, the derivative
multiplier has maximum 4p at a fixed point. The same small waves give
the obstruction for 4p at least one. Below one, finite sets of constant
functions give the desired covers.
-/

open Set Filter Topology
open scoped Real ComplexConjugate
open OMA.S_mo_132221

noncomputable section
namespace ProjectiveGaps

variable {A : MatrixLawAtom} {t x y r B D p : ℝ} {m k : ℕ} {f g : Fn} {T : Fn → Fn}

lemma turn_pos : 0 < turn := by unfold turn; positivity

lemma phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_ne (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl

lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_neg (x : ℝ) : phase (-x) = (phase x)⁻¹ := by
  simp [phase,neg_mul,Complex.exp_neg]

lemma phase_conj (x : ℝ) : conj (phase x) = phase (-x) := by
  rw [phase,← Complex.exp_conj,phase]
  simp [neg_mul]

lemma phase_re (x : ℝ) : (phase x).re = Real.cos x := by
  simp [phase,Complex.exp_re]

lemma phase_turn : phase turn = 1 := by
  simp [phase,turn,Complex.exp_mul_I]

lemma phase_periodic : Function.Periodic phase turn := by
  intro x
  rw [phase_add,phase_turn,mul_one]

lemma phase_cont : Continuous phase := by unfold phase; fun_prop

lemma phase_double (x : ℝ) : phase (2*x) = phase x / conj (phase x) := by
  rw [phase_conj,phase_neg,div_inv_eq_mul,← phase_add,two_mul]

lemma phase_arg {z : ℂ} (hz : z ≠ 0) : phase (2*z.arg) = z / conj z := by
  have he : (‖z‖:ℂ) * phase z.arg = z := Complex.norm_mul_exp_arg_mul_I _
  rw [phase_double]
  calc
    _ = ((‖z‖:ℂ) * phase z.arg) / conj ((‖z‖:ℂ) * phase z.arg) := by
      rw [map_mul,Complex.conj_ofReal,mul_div_mul_left _ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)]
    _ = _ := by rw [he]

lemma big_a (A : MatrixLawAtom) : ‖A.b‖ < ‖A.a‖ := by
  nlinarith [A.detOne,norm_nonneg A.a,norm_nonneg A.b]

lemma a_ne (A : MatrixLawAtom) : A.a ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg A.b).trans_lt (big_a A))

def part (A : MatrixLawAtom) (t : ℝ) := A.b * phase (-t)

def factor (A : MatrixLawAtom) (t : ℝ) := 1 + A.b / A.a * phase (-t)

lemma factor_pos (A : MatrixLawAtom) (t : ℝ) : 0 < (factor A t).re := by
  have h : ‖A.b / A.a * phase (-t)‖ < 1 := by
    rw [norm_mul,norm_div,phase_norm,mul_one,div_lt_one (norm_pos_iff.mpr (a_ne A))]
    exact big_a A
  rw [factor,Complex.add_re,Complex.one_re]
  linarith [Complex.abs_re_le_norm (A.b / A.a * phase (-t)),
    neg_le_abs (A.b / A.a * phase (-t)).re]

lemma factor_ne (A : MatrixLawAtom) (t : ℝ) : factor A t ≠ 0 :=
  fun h => (factor_pos A t).ne' (by rw [h];rfl)

lemma factor_mul (A : MatrixLawAtom) (t : ℝ) : A.a * factor A t = A.a + part A t := by
  unfold factor part
  have ha := a_ne A
  field_simp

lemma part_norm (A : MatrixLawAtom) (t : ℝ) : ‖part A t‖ = ‖A.b‖ := by
  rw [part,norm_mul,phase_norm,mul_one]

lemma total_ne (A : MatrixLawAtom) (t : ℝ) : A.a + part A t ≠ 0 := by
  rw [← factor_mul]
  exact mul_ne_zero (a_ne A) (factor_ne A t)

lemma factor_action (A : MatrixLawAtom) (t : ℝ) :
    action A (phase (t/2)) = phase (t/2) * A.a * factor A t := by
  rw [action,phase_conj, mul_assoc,factor_mul,part,
    show -(t/2) = t/2 + (-t) by ring,phase_add]
  ring

lemma angular (A : MatrixLawAtom) (t : ℝ) :
    phase (angle A t) = action A (phase (t/2)) / conj (action A (phase (t/2))) := by
  have he : phase t = phase (t/2) / conj (phase (t/2)) := by
    rw [← phase_double,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  change phase (t + 2*A.a.arg + 2*(factor A t).arg) = _
  rw [phase_add,phase_add,he,phase_arg (a_ne A),phase_arg (factor_ne A t),
    div_mul_div_comm,div_mul_div_comm,factor_action,map_mul,map_mul]

lemma angle_turn (A : MatrixLawAtom) (t : ℝ) :
    angle A (t+turn) = angle A t + turn := by
  have hp : phase (-(t+turn)) = phase (-t) := by
    rw [phase_neg,phase_periodic,phase_neg]
  unfold angle
  rw [hp]
  ring

lemma angle_bound_zero (A : MatrixLawAtom) : |angle A 0| ≤ 4*π := by
  change |0 + 2*A.a.arg + 2*(factor A 0).arg| ≤ _
  rw [zero_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [Complex.abs_arg_le_pi A.a,Complex.abs_arg_le_pi (factor A 0)]

def jac (A : MatrixLawAtom) (t : ℝ) : ℝ := 1 / ‖A.a + part A t‖^2

lemma jac_pos (A : MatrixLawAtom) (t : ℝ) : 0 < jac A t :=
  one_div_pos.mpr (pow_pos (norm_pos_iff.mpr (total_ne A t)) _)

lemma jac_le (A : MatrixLawAtom) (t : ℝ) : jac A t ≤ size A ^ 2 := by
  have h : 1 ≤ size A * ‖A.a + part A t‖ := by
    have he : size A * (‖A.a‖-‖A.b‖) = 1 := by
      rw [size,← sq_sub_sq,A.detOne]
    refine he.symm.trans_le (mul_le_mul_of_nonneg_left ?_ (by unfold size; positivity))
    rw [← part_norm A t]
    simpa using norm_sub_norm_le A.a (-(part A t))
  rw [jac,div_le_iff₀ (pow_pos (norm_pos_iff.mpr (total_ne A t)) _),← mul_pow]
  exact one_le_pow₀ h

lemma jac_cont (A : MatrixLawAtom) : Continuous (jac A) := by
  have h : Continuous (part A) := continuous_const.mul (phase_cont.comp continuous_neg)
  exact continuous_const.div ((continuous_const.add h).norm.pow 2)
    (fun t => pow_ne_zero _ (norm_ne_zero_iff.mpr (total_ne A t)))

lemma jac_eq (A : MatrixLawAtom) (t : ℝ) :
    1 - 2*(part A t/(A.a + part A t)).re = jac A t := by
  have hn := Complex.normSq_pos.mpr (total_ne A t)
  have hh : ‖A.a‖^2 - ‖part A t‖^2 = 1 := by rw [part_norm,A.detOne]
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply] at hh
  rw [jac,Complex.sq_norm,Complex.div_re]
  field_simp
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im]
  linear_combination hh

def rot (A : MatrixLawAtom) (z : ℂ) :=
  1 + A.b / A.a * Complex.exp (-z*Complex.I)

lemma rot_real (A : MatrixLawAtom) (t : ℝ) : rot A t = factor A t := by
  simp [rot,factor,phase]

lemma rot_deriv (A : MatrixLawAtom) (t : ℝ) :
    HasDerivAt (fun z : ℂ => -Complex.I * Complex.log (rot A z))
      (-(part A t/(A.a + part A t))) (t:ℂ) := by
  have hd := (((hasDerivAt_id' (t:ℂ)).neg.mul_const Complex.I).cexp.const_mul
    (A.b/A.a)).const_add 1
  have hp : rot A t ∈ Complex.slitPlane := by
    rw [rot_real]
    exact Or.inl (factor_pos A t)
  have hh := (hd.clog hp).const_mul (-Complex.I)
  have ha := a_ne A
  have ht := factor_ne A t
  change HasDerivAt (fun z : ℂ => -Complex.I * Complex.log (rot A z))
    (-Complex.I * (A.b/A.a * (Complex.exp (-(t:ℂ)*Complex.I) *
      (-1*Complex.I)) / rot A t)) (t:ℂ) at hh
  rw [rot_real] at hh
  convert hh using 1
  rw [← factor_mul]
  have he : Complex.exp (-(t:ℂ)*Complex.I) = phase (-t) := by simp [phase]
  rw [he,part]
  field_simp
  linear_combination -A.b * phase (-t) * Complex.I_sq

lemma factor_deriv (A : MatrixLawAtom) (t : ℝ) :
    HasDerivAt (fun u => (factor A u).arg) (-(part A t/(A.a + part A t)).re) t := by
  have h := (rot_deriv A t).real_of_complex
  simpa only [rot_real,Complex.mul_re,Complex.neg_re,Complex.I_re,Complex.neg_im,
    Complex.I_im,neg_zero,zero_mul,neg_mul,one_mul,zero_sub,neg_neg,Complex.log_im] using h

lemma angle_deriv (A : MatrixLawAtom) (t : ℝ) :
    HasDerivAt (angle A) (jac A t) t := by
  have hd := ((hasDerivAt_id' t).add_const (2*A.a.arg)).add ((factor_deriv A t).const_mul 2)
  rw [← jac_eq,sub_eq_add_neg,← mul_neg]
  exact hd

lemma angle_diff (A : MatrixLawAtom) : Differentiable ℝ (angle A) :=
  fun t => (angle_deriv A t).differentiableAt

lemma angle_abs (A : MatrixLawAtom) (t : ℝ) :
    |angle A t| ≤ 4*π + |t| := by
  have h : |angle A t - t| ≤ 4*π := by
    change |t + 2*A.a.arg + 2*(factor A t).arg - t| ≤ _
    rw [add_assoc,add_sub_cancel_left]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [Complex.abs_arg_le_pi A.a,Complex.abs_arg_le_pi (factor A t)]
  simpa only [sub_add_cancel] using (abs_add_le (angle A t - t) t).trans
    (add_le_add_left h |t|)

structure Reg (f : Fn) (B : ℝ) : Prop where
  diff : Differentiable ℝ f
  cont : Continuous (deriv f)
  bound : ∀ x, |deriv f x| ≤ B

lemma Reg.nonneg (h : Reg f B) : 0 ≤ B := (abs_nonneg _).trans (h.bound 0)

lemma Reg.lip (h : Reg f B) (x y : ℝ) : |f x - f y| ≤ B * |x-y| := by
  have hb (z : ℝ) (_ : z ∈ (univ : Set ℝ)) : ‖deriv f z‖ ≤ B := h.bound z
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => h.diff z) hb (mem_univ y) (mem_univ x)

lemma Reg.growth (h : Reg f B) (x : ℝ) : |f x| ≤ B * |x| + |f 0| := by
  have hh := h.lip x 0
  rw [sub_zero] at hh
  simpa only [sub_add_cancel] using (abs_add_le (f x - f 0) (f 0)).trans
    (add_le_add_left hh _)

lemma id_reg : Reg id 1 := by
  refine ⟨differentiable_id,?_,?_⟩ <;> simp
  exact continuous_const

lemma reg_ball (h : ball B f) : Reg f B := ⟨h.1.2.1,h.1.2.2,h.2.2⟩

lemma Reg.ball_of (h : Reg f B) (hp : Function.Periodic f turn)
    (hv : ∀ x, |f x| ≤ r) (hb : B ≤ r) : ball r f :=
  ⟨⟨hp,h.diff,h.cont⟩,hv,fun x => (h.bound x).trans hb⟩

lemma ball_increase (h : ball B f) (hr : B ≤ r) : ball r f :=
  ⟨h.1,fun x => (h.2.1 x).trans hr,fun x => (h.2.2 x).trans hr⟩

def Degree (f : Fn) (u : ℝ) : Prop := ∀ x, f (x+turn) = f x + u

lemma degree_mvt (hf : Differentiable ℝ f) (hd : Degree f turn) :
    ∃ t, deriv f t = 1 := by
  obtain ⟨t,_,ht⟩ := exists_deriv_eq_slope f turn_pos hf.continuous.continuousOn hf.differentiableOn
  have h := hd 0
  rw [zero_add] at h
  exact ⟨t,by rwa [h,add_sub_cancel_left,sub_zero,div_self turn_pos.ne'] at ht⟩

lemma degree_zero : Degree f 0 ↔ Function.Periodic f turn := by
  simp only [Degree,Function.Periodic,add_zero]

lemma recurrence {ι : Type} [Countable ι] (u : ι → ℝ) :
    ∃ K : ℕ → ℕ, (∀ j, j+1 ≤ K j) ∧
      ∀ i, Tendsto (fun j => Real.cos (K j * u i)) atTop (𝓝 1) := by
  let V : ℕ → ι → ℂ := fun j i => phase (j * u i)
  have hC : IsCompact {x : ι → ℂ | ∀ i, x i ∈ Metric.sphere 0 1} :=
    isCompact_pi_infinite fun i => isCompact_sphere _ _
  have hV (j : ℕ) : V j ∈ {x : ι → ℂ | ∀ i, x i ∈ Metric.sphere 0 1} :=
    fun i => by simp [V,phase_norm]
  obtain ⟨v,hv,k,hk,hlim⟩ := hC.tendsto_subseq hV
  let q := fun j : ℕ => j+1+j
  have hq : Tendsto q atTop atTop :=
    tendsto_atTop_mono (show id ≤ q by intro j; unfold q; simp) tendsto_id
  refine ⟨fun j => k (q j) - k j,fun j => ?_,fun i => ?_⟩
  · exact Nat.le_sub_of_add_le (hk.add_le_nat (j+1) j)
  · have hi := tendsto_pi_nhds.mp hlim i
    have hn : v i ≠ 0 := by
      have h : ‖v i‖ = 1 := by simpa using hv i
      exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
    have he (j : ℕ) :
        phase (((k (q j) - k j : ℕ):ℝ) * u i) = V (k (q j)) i / V (k j) i := by
      have hle : k j ≤ k (q j) := hk.monotone (by unfold q;omega)
      rw [Nat.cast_sub hle,sub_mul,sub_eq_add_neg,phase_add,phase_neg,div_eq_mul_inv]
    have ht := (hi.comp hq).div hi hn
    rw [div_self hn] at ht
    have hl := (Complex.continuous_re.tendsto (1:ℂ)).comp ht
    simp_rw [← phase_re,he]
    exact hl

def wave (k : ℕ) (t : ℝ) := Real.sin (k*t) / k

lemma wave_deriv (hk : 0 < k) (t : ℝ) : deriv (wave k) t = Real.cos (k*t) := by
  have h := ((((hasDerivAt_id' t).const_mul (k:ℝ)).sin).div_const (k:ℝ)).deriv
  unfold wave
  simpa only [mul_one,mul_div_cancel_right₀ _ (by positivity : (k:ℝ) ≠ 0)] using h

lemma wave_abs (k : ℕ) (t : ℝ) : |wave k t| ≤ 1/(k:ℝ) := by
  rw [wave,abs_div,abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (Nat.cast_nonneg _)

lemma wave_ball (hk : 0 < k) : ball 1 (wave k) := by
  refine ⟨⟨?_,?_,?_⟩,fun t => (wave_abs k t).trans ?_,fun t => ?_⟩
  · intro x
    have h := (Real.sin_periodic.nsmul k) ((k:ℝ)*x)
    rw [nsmul_eq_mul] at h
    rw [wave,wave,mul_add,turn,h]
  · unfold wave
    fun_prop
  · have h : deriv (wave k) = fun x => Real.cos (k*x) := funext (wave_deriv hk)
    rw [h]
    fun_prop
  · exact div_le_self zero_le_one (by exact_mod_cast hk)
  · rw [wave_deriv hk]
    exact Real.abs_cos_le_one _

lemma wave_small {K : ℕ → ℕ} (hK : ∀ j, j+1 ≤ K j)
    {u : ℕ → ℝ} (hu : ∀ j, |u j| ≤ 1/(K j:ℝ)) :
    Tendsto u atTop (𝓝 0) := by
  have h : Tendsto (fun j => (K j:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp
      (tendsto_atTop_mono (show id ≤ K from fun j => (Nat.le_succ j).trans (hK j)) tendsto_id)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hu (h.const_div_atTop 1)

lemma center_lip {u : ℕ → Fn} (h₀ : ∀ x, Tendsto (fun j => u j x) atTop (𝓝 0))
    (h : ∃ᶠ j in atTop, ball r (u j - g)) (x y : ℝ) :
    |g x - g y| ≤ r * |x-y| := by
  have ht := (((h₀ x).sub_const (g x)).sub ((h₀ y).sub_const (g y))).abs
  have hh := le_of_tendsto_of_frequently ht (b:=r*|x-y|)
    (h.mono fun _ hj => (reg_ball hj).lip x y)
  simpa only [zero_sub,sub_neg_eq_add,neg_add_eq_sub,abs_sub_comm (g y)] using hh

lemma cover_limit {u : ℕ → Fn} (hr : 0 ≤ r) (hT : covered T r)
    (hu : ∀ j, ball 1 (u j)) (hd : ∀ j, Differentiable ℝ (T (u j)))
    (h₀ : ∀ y, Tendsto (fun j => T (u j) y) atTop (𝓝 0))
    (h₁ : Tendsto (fun j => deriv (T (u j)) x) atTop (𝓝 D)) :
    D ≤ 2*r := by
  obtain ⟨S,hS,hg,hc⟩ := hT
  have h : ∃ᶠ j in atTop, ∃ g ∈ S, ball r (T (u j) - g) :=
    (Eventually.of_forall fun j => hc _ (hu j)).frequently
  obtain ⟨g,hgs,hh⟩ := hS.frequently_exists.mp h
  have hb : |deriv g x| ≤ r := norm_deriv_le_of_lip' (f:=g) (x₀:=x) hr
    (Eventually.of_forall fun y => center_lip h₀ hh y x)
  apply le_of_tendsto_of_frequently h₁
  apply hh.mono
  intro j hj
  have he := hj.2.2 x
  rw [deriv_sub (hd j x) ((hg g hgs).2.1 x)] at he
  linarith [le_abs_self (deriv (T (u j)) x - deriv g x),le_abs_self (deriv g x)]

lemma eventual_gap {a b C : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ m : ℕ in atTop, C * a^m ≤ b^m := by
  have hb := ha.trans hab
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos ha hb).le
    ((div_lt_one hb).mpr hab)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with m hm
  change C * (a/b)^m < 1 at hm
  rw [div_pow,← mul_div_assoc,div_lt_one (by positivity : 0 < b^m)] at hm
  exact hm.le

lemma no_gap (h : ∀ m : ℕ, ∀ r : ℝ, 0 < r → covered (T^[m]) r →
    boundedBy (T^[m]) (2*r)) : ¬ quasicompact T := by
  rintro ⟨a,b,ha,hab,hc,hb⟩
  obtain ⟨m,hm,hs,hle⟩ := (hb.and_eventually
    (hc.and (eventual_gap (C:=2) ha hab))).exists
  exact hm fun f hf => ball_increase (h m _ (pow_pos ha m) hs f hf) hle

lemma gap_of_covers {a C : ℝ} (ha : 0 < a) (ha' : a < 1)
    (h : ∀ m : ℕ, covered (T^[m]) (C * a^m)) (hone : T (fun _ => 1) = fun _ => 1) :
    quasicompact T := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  obtain ⟨c,hc,hc'⟩ := exists_between hb'
  have h1 : ball 1 (fun _ => 1) := by
    refine ⟨⟨fun _ => rfl,differentiable_const _,?_⟩,?_,?_⟩
    · rw [show deriv (fun _ : ℝ => (1:ℝ)) = fun _ => 0 by ext; simp]
      exact continuous_const
    · simp
    · simp
  refine ⟨b,c,ha.trans hb,hc,?_,?_⟩
  · filter_upwards [eventual_gap (C:=C) ha hb] with m hm
    obtain ⟨S,hS,hg,hs⟩ := h m
    refine ⟨S,hS,hg,fun f hf => ?_⟩
    obtain ⟨g,hg',hgf⟩ := hs f hf
    exact ⟨g,hg',ball_increase hgf hm⟩
  · apply Eventually.frequently
    filter_upwards [eventually_gt_atTop 0] with m hm
    intro hbound
    have hv := (hbound _ h1).2.1 0
    rw [Function.iterate_fixed hone,abs_one] at hv
    exact (pow_lt_one₀ (ha.trans (hb.trans hc)).le hc' hm.ne').not_ge hv

structure Law where
  atoms : ℕ → MatrixLawAtom
  w : ℕ → ℝ
  pos : ∀ i, 0 ≤ w i
  prob : HasSum w 1
  moment : Summable (fun i => w i * size (atoms i)^2)

namespace Law

variable (L : Law)

def op := atomic L.atoms L.w
def bound := ∑' i, L.w i * size (L.atoms i)^2
def term (f : Fn) (i : ℕ) (x : ℝ) :=
  L.w i * (deriv f (angle (L.atoms i) x) * jac (L.atoms i) x)

lemma summable_values (hf : Reg f B) (x : ℝ) :
    Summable (fun i => L.w i * f (angle (L.atoms i) x)) := by
  refine Summable.of_norm_bounded
    (L.prob.summable.mul_right (B * (4*π + |x|) + |f 0|)) ?_
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (L.pos i)]
  exact mul_le_mul_of_nonneg_left ((hf.growth _).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (angle_abs _ _) hf.nonneg) _)) (L.pos i)

lemma op_degree (hf : Reg f B) (hd : Degree f D) : Degree (L.op f) D := by
  intro x
  have hh := (L.prob.mul_right D)
  rw [one_mul] at hh
  have he := ((L.summable_values hf x).hasSum.add hh).tsum_eq
  unfold op atomic
  simp_rw [angle_turn,hd _,mul_add]
  exact he

lemma op_small (hv : ∀ y, |f y| ≤ r) (x : ℝ) : |L.op f x| ≤ r := by
  have hh := L.prob.mul_right r
  rw [one_mul] at hh
  have he (i : ℕ) : ‖L.w i * f (angle (L.atoms i) x)‖ ≤ L.w i * r := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (L.pos i)]
    exact mul_le_mul_of_nonneg_left (hv _) (L.pos i)
  exact (Summable.of_norm_bounded hh.summable he).hasSum.norm_le_of_bounded hh he

lemma term_bound (hf : Reg f B) (i : ℕ) (x : ℝ) :
    ‖L.term f i x‖ ≤ (L.w i * size (L.atoms i)^2) * B := by
  rw [term, Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (L.pos i),
    abs_of_pos (jac_pos _ _),mul_assoc, mul_comm (size _ ^ 2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.bound _) (jac_le _ _)
    (jac_pos _ _).le hf.nonneg) (L.pos i)

lemma summable_term (hf : Reg f B) (x : ℝ) : Summable (fun i => L.term f i x) :=
  Summable.of_norm_bounded (L.moment.mul_right B) (fun i => L.term_bound hf i x)

lemma op_deriv (hf : Reg f B) (x : ℝ) :
    HasDerivAt (L.op f) (∑' i, L.term f i x) x := by
  refine hasDerivAt_tsum (g:=fun i y => L.w i * f (angle (L.atoms i) y))
    (g':=L.term f) (y₀:=0) (L.moment.mul_right B) ?_ (L.term_bound hf)
    (L.summable_values hf 0) x
  exact fun i y => (((hf.diff _).hasDerivAt.comp y (angle_deriv (L.atoms i) y)).const_mul _)

end Law

namespace Law

variable (L : Law)

lemma op_reg (hf : Reg f B) : Reg (L.op f) (L.bound * B) := by
  have he : deriv (L.op f) = fun x => ∑' i, L.term f i x :=
    funext fun x => (L.op_deriv hf x).deriv
  refine ⟨fun x => (L.op_deriv hf x).differentiableAt,?_,?_⟩
  · rw [he]
    exact continuous_tsum (f:=L.term f)
      (fun i => continuous_const.mul ((hf.cont.comp (angle_diff (L.atoms i)).continuous).mul
        (jac_cont (L.atoms i)))) (L.moment.mul_right B) (L.term_bound hf)
  · intro x
    rw [he]
    exact (L.summable_term hf x).hasSum.norm_le_of_bounded
      (L.moment.hasSum.mul_right B) (fun i => L.term_bound hf i x)

lemma reg_iter (hf : Reg f 1) (m : ℕ) : Reg (L.op^[m] f) (L.bound^m) := by
  induction m with
  | zero => simpa
  | succ m ih => rw [Function.iterate_succ_apply',pow_succ']; exact L.op_reg ih

lemma degree_iter (hf : Reg f 1) (hd : Degree f D) (m : ℕ) : Degree (L.op^[m] f) D := by
  induction m with
  | zero => exact hd
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact L.op_degree (L.reg_iter hf m) ih

lemma small_iter (hv : ∀ y, |f y| ≤ r) (m : ℕ) :
    ∀ x, |L.op^[m] f x| ≤ r := by
  induction m with
  | zero => exact hv
  | succ m ih => rw [Function.iterate_succ_apply']; exact L.op_small ih

lemma iter_cOne (hf : ball 1 f) (m : ℕ) : COne (L.op^[m] f) := by
  have hh := L.reg_iter (reg_ball hf) m
  exact ⟨degree_zero.mp (L.degree_iter (reg_ball hf) (degree_zero.mpr hf.1.1) m),
    hh.diff,hh.cont⟩

lemma op_bound : boundedBy L.op (max 1 L.bound) := by
  intro f hf
  have hh := L.op_reg (reg_ball hf)
  rw [mul_one] at hh
  exact hh.ball_of (L.iter_cOne hf 1).1
    (fun x => (L.op_small hf.2.1 x).trans (le_max_left _ _)) (le_max_right _ _)

lemma iter_id_slope (m : ℕ) : ∃ t, deriv (L.op^[m] id) t = 1 :=
  degree_mvt (L.reg_iter id_reg m).diff (L.degree_iter id_reg (fun _ => rfl) m)

end Law

namespace Law

variable (L : Law)

lemma derivative_order (hf : Reg f B) (hg : Reg g B)
    (h : ∀ x, |deriv f x| ≤ deriv g x) (x : ℝ) :
    |deriv (L.op f) x| ≤ deriv (L.op g) x := by
  rw [(L.op_deriv hf x).deriv,(L.op_deriv hg x).deriv]
  refine (L.summable_term hf x).hasSum.norm_le_of_bounded
    (L.summable_term hg x).hasSum (fun i => ?_)
  rw [term,term,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (L.pos i),
    abs_of_pos (jac_pos _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (jac_pos _ _).le)
    (L.pos i)

lemma iter_order (hf : ball 1 f) (m : ℕ) (x : ℝ) :
    |deriv (L.op^[m] f) x| ≤ deriv (L.op^[m] id) x := by
  induction m generalizing x with
  | zero => simpa using hf.2.2 x
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact L.derivative_order (L.reg_iter (reg_ball hf) m) (L.reg_iter id_reg m) ih x

lemma derivative_tendsto {u : ℕ → Fn} (hu : ∀ j, Reg (u j) B) (hg : Reg g B)
    (x : ℝ) (h : ∀ i, Tendsto (fun j => deriv (u j) (angle (L.atoms i) x)) atTop
      (𝓝 (deriv g (angle (L.atoms i) x)))) :
    Tendsto (fun j => deriv (L.op (u j)) x) atTop (𝓝 (deriv (L.op g) x)) := by
  have he (j : ℕ) := (L.op_deriv (hu j) x).deriv
  simp_rw [he,(L.op_deriv hg x).deriv]
  exact tendsto_tsum_of_dominated_convergence
    (f:=fun j i => L.term (u j) i x) (g:=fun i => L.term g i x)
    (L.moment.mul_right B)
    (fun i => ((h i).mul_const (jac (L.atoms i) x)).const_mul (L.w i))
    (Eventually.of_forall fun j i => L.term_bound (hu j) i x)

end Law

namespace Law

variable (L : Law)

def orbit (x : ℝ) (w : List ℕ) := w.foldr (fun i t => angle (L.atoms i) t) x

lemma probe_convergence (x : ℝ) :
    ∃ K : ℕ → ℕ, (∀ j, j+1 ≤ K j) ∧ ∀ m : ℕ,
      Tendsto (fun j => deriv (L.op^[m] (wave (K j))) x) atTop
        (𝓝 (deriv (L.op^[m] id) x)) := by
  obtain ⟨K,hK,hc⟩ := recurrence (L.orbit x)
  have hk (j : ℕ) : 0 < K j := (Nat.succ_pos j).trans_le (hK j)
  have he (m : ℕ) (w : List ℕ) :
      Tendsto (fun j => deriv (L.op^[m] (wave (K j))) (L.orbit x w)) atTop
        (𝓝 (deriv (L.op^[m] id) (L.orbit x w))) := by
    induction m generalizing w with
    | zero =>
      simp only [Function.iterate_zero_apply,wave_deriv (hk _),deriv_id]
      exact hc w
    | succ m ih =>
      simp only [Function.iterate_succ_apply']
      exact L.derivative_tendsto (fun j => L.reg_iter (reg_ball (wave_ball (hk j))) m)
        (L.reg_iter id_reg m) _ (fun i => ih (i::w))
  exact ⟨K,hK,fun m => he m []⟩

lemma slope_limit (hr : 0 < r) (h : covered (L.op^[m]) r) (x : ℝ) :
    deriv (L.op^[m] id) x ≤ 2*r := by
  obtain ⟨K,hK,ht⟩ := L.probe_convergence x
  have hu (j : ℕ) := wave_ball ((Nat.succ_pos j).trans_le (hK j))
  exact cover_limit hr.le h hu (fun j => (L.iter_cOne (hu j) m).2.1)
    (fun y => wave_small hK (fun j => L.small_iter (wave_abs (K j)) m y)) (ht m)

end Law

lemma Law.cover_bound (L : Law) (hr : 0 < r) (h : covered (L.op^[m]) r) :
    boundedBy (L.op^[m]) (2*r) := by
  obtain ⟨x,hx⟩ := L.iter_id_slope m
  have hh := L.slope_limit hr h x
  rw [hx] at hh
  intro f hf
  exact ⟨L.iter_cOne hf m,fun y => (L.small_iter hf.2.1 m y).trans hh,
    fun y => (L.iter_order hf m y).trans (L.slope_limit hr h y)⟩

lemma atomic_result (A : ℕ → MatrixLawAtom) (p : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : HasSum p 1) (hs : Summable (fun i => p i * size (A i)^2)) :
    (∃ C : ℝ, boundedBy (atomic A p) C) ∧ ¬ quasicompact (atomic A p) := by
  let L : Law := ⟨A,p,hp,ht,hs⟩
  exact ⟨⟨_,L.op_bound⟩,no_gap (fun _ _ => L.cover_bound)⟩

def mean (f : Fn) := (∫ x in (0:ℝ)..turn, f x) / turn

lemma mixed_eq (p : ℝ) (hf : COne f) :
    mixed p f = fun x => p * f (angle stretch x) + (1-p)*mean f := by
  ext x
  rw [mixed,intervalIntegral.integral_comp_add_left f x,add_zero,
    hf.1.intervalIntegral_add_eq x 0,zero_add]
  rfl

lemma mean_bound (hv : ∀ x, |f x| ≤ r) : |mean f| ≤ r := by
  rw [mean,abs_div,abs_of_pos turn_pos,div_le_iff₀ turn_pos]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=turn) (f:=f) (C:=r) (fun x _ => hv x)
  rwa [Real.norm_eq_abs,sub_zero,abs_of_pos turn_pos] at h

lemma mixed_small (hp : 0 < p) (hp' : p < 1) (hf : COne f)
    (hv : ∀ x, |f x| ≤ r) (x : ℝ) : |mixed p f x| ≤ r := by
  rw [mixed_eq p hf]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (sub_pos.mpr hp')]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hv _) hp.le)
    (mul_le_mul_of_nonneg_left (mean_bound hv) (sub_nonneg.mpr hp'.le))).trans_eq (by ring)

lemma mixed_one (p : ℝ) : mixed p (fun _ => 1) = fun _ => 1 := by
  ext x
  rw [mixed,intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one,mul_one,
    div_self turn_pos.ne']
  ring

lemma stretch_angle : angle stretch 0 = 0 := by
  have h : stretch.a.arg = 0 := Complex.arg_eq_zero_iff.mpr (by
    norm_num [stretch,Complex.div_re,Complex.div_im,Complex.normSq_apply])
  have hg : (factor stretch 0).arg = 0 := by
    refine Complex.arg_eq_zero_iff.mpr ⟨(factor_pos _ _).le,?_⟩
    simp [factor,phase_zero,stretch,Complex.div_im]
  change 0 + 2*stretch.a.arg + 2*(factor stretch 0).arg = _
  rw [h,hg];ring

lemma stretch_jac : jac stretch 0 = 4 := by
  have h : stretch.a + part stretch 0 = (1:ℂ)/2 := by
    simp only [part,neg_zero,phase_zero,mul_one,stretch]
    norm_num
  rw [jac,h]
  norm_num [norm_div]

lemma stretch_bound (x : ℝ) : jac stretch x ≤ 4 := by
  refine (jac_le stretch x).trans_eq ?_
  norm_num [size,stretch,norm_div]

lemma mixed_deriv (p : ℝ) (hf : COne f) (x : ℝ) :
    HasDerivAt (mixed p f) (p * (deriv f (angle stretch x) * jac stretch x)) x := by
  rw [mixed_eq p hf]
  exact (((hf.2.1 _).hasDerivAt.comp x (angle_deriv stretch x)).const_mul p).add_const _

lemma mixed_cOne (p : ℝ) (hf : COne f) : COne (mixed p f) := by
  refine ⟨?_,fun x => (mixed_deriv p hf x).differentiableAt,?_⟩
  · intro x
    rw [mixed_eq p hf]
    dsimp only
    rw [angle_turn,hf.1]
  · rw [show deriv (mixed p f) = fun x =>
        p*(deriv f (angle stretch x)*jac stretch x) from funext fun x => (mixed_deriv p hf x).deriv]
    exact continuous_const.mul ((hf.2.2.comp (angle_diff stretch).continuous).mul (jac_cont _))

lemma mixed_iter_cOne (p : ℝ) (hf : COne f) (m : ℕ) : COne ((mixed p)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [Function.iterate_succ_apply']; exact mixed_cOne p ih

lemma mixed_iter_small (hp : 0 < p) (hp' : p < 1) (hf : COne f)
    (hv : ∀ y, |f y| ≤ r) (m : ℕ) : ∀ y, |(mixed p)^[m] f y| ≤ r := by
  induction m with
  | zero => exact hv
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact mixed_small hp hp' (mixed_iter_cOne p hf m) ih

lemma mixed_iter_reg (hp : 0 < p) (hf : ball 1 f) (m : ℕ) :
    Reg ((mixed p)^[m] f) ((4*p)^m) := by
  induction m with
  | zero => rw [pow_zero]; exact reg_ball hf
  | succ m ih =>
    have hh := mixed_iter_cOne p hf.1 m
    rw [Function.iterate_succ_apply',pow_succ']
    refine ⟨(mixed_cOne p hh).2.1,(mixed_cOne p hh).2.2,fun x => ?_⟩
    rw [(mixed_deriv p hh x).deriv,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (jac_pos _ _)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (ih.bound _) (stretch_bound x)
      (jac_pos _ _).le ih.nonneg) hp.le).trans_eq (by ring)

lemma mixed_bound (hp : 0 < p) (hp' : p < 1) : boundedBy (mixed p) (max 1 (4*p)) := by
  intro f hf
  have hr := mixed_iter_reg hp hf 1
  rw [pow_one] at hr
  exact hr.ball_of (mixed_cOne p hf.1).1
    (fun x => (mixed_small hp hp' hf.1 hf.2.1 x).trans (le_max_left _ _)) (le_max_right _ _)

lemma fixed_slope (p : ℝ) (hf : COne f) (m : ℕ) :
    deriv ((mixed p)^[m] f) 0 = (4*p)^m * deriv f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',(mixed_deriv p (mixed_iter_cOne p hf m) 0).deriv,
      stretch_angle,stretch_jac,ih,pow_succ]
    ring

lemma wrap_bound (hf : Reg f B) (hp : Function.Periodic f turn) (x : ℝ) :
    |f x - f 0| ≤ B * turn := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico turn_pos x 0
  have h := hf.lip (x - n • turn) 0
  rw [hp.sub_zsmul_eq n,sub_zero,abs_of_nonneg hn.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by simpa using hn.2.le) hf.nonneg)

lemma const_cOne (a : ℝ) : COne (fun _ => a) := by
  refine ⟨fun _ => rfl,differentiable_const _,?_⟩
  rw [show deriv (fun _ : ℝ => a) = fun _ => 0 by ext; simp]
  exact continuous_const

lemma subtract_const (hf : Reg f B) (hp : Function.Periodic f turn) (a : ℝ)
    (ha : |f 0 - a| ≤ B) : ball ((turn + 1)*B) (f - fun _ => a) := by
  have hd : deriv (f - fun _ => a) = deriv f := funext fun _ => deriv_sub_const _
  refine ⟨⟨hp.sub (const_cOne a).1,hf.diff.sub (differentiable_const _),?_⟩,?_,?_⟩
  · rw [hd]; exact hf.cont
  · intro x
    exact ((abs_sub_le _ (f 0) _).trans
      (add_le_add (wrap_bound hf hp x) ha)).trans_eq (by ring)
  · intro x
    rw [hd]
    exact (hf.bound x).trans (le_mul_of_one_le_left hf.nonneg
      (le_add_of_nonneg_left turn_pos.le))

lemma mixed_covers (hp : 0 < p) (hp' : p < 1) (m : ℕ) :
    covered ((mixed p)^[m]) ((turn+1)*(4*p)^m) := by
  obtain ⟨s,_,hs,hc⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).totallyBounded ((4*p)^m) (by positivity)
  refine ⟨(fun a _ => a) '' s,hs.image _,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩
    exact const_cOne a
  · intro f hf
    have hv := mixed_iter_small hp hp' hf.1 hf.2.1 m 0
    obtain ⟨a,ha,he⟩ := mem_iUnion₂.mp (hc (abs_le.mp hv))
    rw [Metric.mem_ball,Real.dist_eq] at he
    exact ⟨_,⟨a,ha,rfl⟩,subtract_const (mixed_iter_reg hp hf m)
      (mixed_iter_cOne p hf.1 m).1 a he.le⟩

lemma mixed_cost (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (h : covered ((mixed p)^[m]) r) : (4*p)^m ≤ 2*r := by
  have hu (j : ℕ) := wave_ball (Nat.succ_pos j)
  apply cover_limit (x:=0) hr.le h hu
    (fun j => (mixed_iter_cOne p (hu j).1 m).2.1)
  · exact fun y => wave_small (K:=fun j => j+1) (fun _ => le_rfl)
      (fun j => mixed_iter_small hp hp' (hu j).1 (wave_abs (j+1)) m y)
  · have he (j : ℕ) : deriv ((mixed p)^[m] (wave (j+1))) 0 = (4*p)^m := by
      rw [fixed_slope p (hu j).1,wave_deriv (Nat.succ_pos _),mul_zero,Real.cos_zero,mul_one]
    simp_rw [he]
    exact tendsto_const_nhds

lemma mixed_gap (hp : 0 < p) (hp' : p < 1) :
    quasicompact (mixed p) ↔ p < 1/4 := by
  constructor
  · intro hq
    by_contra! h
    apply no_gap (T:=mixed p) _ hq
    intro m r hr hc f hf
    have h₁ := mixed_cost hp hp' hr hc
    have h₂ := (one_le_pow₀ (n:=m) (by linarith : 1 ≤ 4*p)).trans h₁
    exact (mixed_iter_reg hp hf m).ball_of (mixed_iter_cOne p hf.1 m).1
      (fun y => (mixed_iter_small hp hp' hf.1 hf.2.1 m y).trans h₂) h₁
  · intro h
    exact gap_of_covers (by positivity : 0 < 4*p) (by linarith) (mixed_covers hp hp')
      (mixed_one p)

lemma unbounded_stretch (R : ℝ) : ∃ m : ℕ, R < ‖(action stretch)^[m] Complex.I‖ := by
  have he (m : ℕ) : (action stretch)^[m] Complex.I = (2:ℂ)^m * Complex.I := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',ih,action,map_mul,map_pow,map_ofNat,
        Complex.conj_I,pow_succ]
      unfold stretch
      ring
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  exact ⟨m,by simpa only [he,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_I,mul_one]⟩

lemma no_finite_directions (S : Set ℂ) (hS : S.Finite) (hu : ∀ z ∈ S, ‖z‖ = 1)
    (h : ∀ t : ℝ, ∀ z ∈ S, phase t * z ∈ S) : S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hn : z ≠ 0 := norm_ne_zero_iff.mp ((hu z hz).trans_ne one_ne_zero)
  have hi : InjOn (fun t => phase t * z) (Icc (0:ℝ) π) := by
    intro x hx y hy he
    have hh : phase x = phase y := mul_right_cancel₀ hn he
    exact Real.injOn_cos hx hy (by rw [← phase_re,← phase_re,hh])
  have hs : (fun t => phase t * z) '' Icc (0:ℝ) π ⊆ S := by
    rintro _ ⟨t,_,rfl⟩
    exact h t z hz
  exact ((Icc_infinite Real.pi_pos).image hi).mono hs hS

end ProjectiveGaps
end

open ProjectiveGaps

theorem OMA.solution : type_of% @OMA.S_mo_132221.main := by
  exact ⟨angular,atomic_result,fun _ hp hp' =>
    ⟨⟨_,mixed_bound hp hp'⟩,mixed_gap hp hp'⟩,unbounded_stretch,no_finite_directions⟩
