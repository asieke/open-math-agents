import OMAStatements.S_mo_108645

/-!
# Two-sided approximation of an interpolated operator ball

Source: https://mathoverflow.net/questions/108645
Credit: @asieke. The strip convention is Calderón's complex method.
For related periodic interpolation see E. Avni, The periodic complex
method in interpolation spaces, arXiv:1203.4183.

The left edge bounds the largest column, hence any combination of
columns with coefficients bounded by one has norm at most n there.
The three-lines principle bounds the excess on approaching the right
edge by n times the horizontal displacement. In disk coordinates, the
rational damping cancels the loss in this estimate near both endpoints
of the right semicircle. A Taylor tail estimate and a constant matrix
correction then suffice. In particular the number of coefficients is
fixed before any search for the matrix witnesses.
-/

open Set Filter Topology Complex Metric
open scoped Real
open OMA.S_mo_108645

noncomputable section
namespace MatrixInterpolation

variable {n N : ℕ} {M δ ρ θ : ℝ} {z w p : ℂ} {F : ℂ → Mat n} {A B : Mat n}
variable {Y : Mat n} {C : Fin N → Mat n}

def applyVec (x : Fin n → ℂ) : Mat n →L[ℂ] H n :=
  ∑ j, x j • ContinuousLinearMap.proj j

lemma applyVec_eq (A : Mat n) (x : Fin n → ℂ) : applyVec x A = act A x := by
  simp [applyVec,act]

lemma act_le (A : Mat n) {x : Fin n → ℂ} (hx : ‖x‖ ≤ 1) :
    ‖act A x‖ ≤ n * ‖A‖ := by
  refine (norm_sum_le _ _).trans ?_
  have h (j : Fin n) : ‖x j • A j‖ ≤ ‖A‖ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm x j).trans hx)).trans
      (norm_le_pi_norm A j)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)

lemma right_left (hM : 0 ≤ M) (h : right A M) : ‖A‖ ≤ M := by
  refine (pi_norm_le_iff_of_nonneg hM).mpr fun i => ?_
  have hh := h (Pi.single i 1) (by rw [Pi.norm_single,norm_one])
  simpa [act,Pi.single_apply] using hh

lemma right_mono {L : ℝ} (h : right A M) (hl : M ≤ L) : right A L :=
  fun x hx => (h x hx).trans hl

lemma act_change (A B : Mat n) {x : Fin n → ℂ} (hx : ‖x‖ ≤ 1) :
    ‖act A x‖ ≤ ‖act B x‖ + n * ‖A-B‖ := by
  have h := act_le (A-B) hx
  rw [← applyVec_eq,map_sub,applyVec_eq,applyVec_eq] at h
  exact (norm_le_norm_add_norm_sub' (act A x) (act B x)).trans (add_le_add_right h _)

lemma half_open : IsOpen inside := isOpen_Ioo.preimage continuous_re

lemma strip_closed : IsClosed strip := isClosed_Icc.preimage continuous_re

lemma inner_strip : inside ⊆ strip := preimage_mono Ioo_subset_Icc_self

lemma strip_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : ℂ → E} (hc : ContinuousOn G strip) (hd : DifferentiableOn ℂ G inside)
    (hb : ∃ C : ℝ, ∀ z ∈ strip, ‖G z‖ ≤ C)
    (hl : ∀ z : ℂ, z.re = 0 → ‖G z‖ ≤ M) (hr : ∀ z : ℂ, z.re = 1 → ‖G z‖ ≤ M)
    (hz : z ∈ strip) : ‖G z‖ ≤ M := by
  refine PhragmenLindelof.vertical_strip
    ⟨hd,hc.mono (closure_minimal inner_strip strip_closed)⟩ ?_ hl hr hz.1 hz.2
  obtain ⟨C,hC⟩ := hb
  refine ⟨0,by simp [Real.pi_pos],0,Asymptotics.IsBigO.of_bound C ?_⟩
  refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
  simpa using hC w (inner_strip hw)

lemma family_bound (hM : 0 ≤ M) (hf : Family F M) (hz : z ∈ strip) : ‖F z‖ ≤ M :=
  strip_max hf.cont hf.diff hf.bounded hf.leftBound
    (fun w hw => right_left hM (hf.rightBound w hw)) hz

def cay (z : ℂ) : ℂ := (z-I)/(z+I)

def upper (z : ℂ) : ℂ := exp (π*z*I)

lemma cay_den (hz : 0 ≤ z.im) : z + I ≠ 0 := by
  intro h
  have hi := congrArg im h
  simp only [add_im,I_im,zero_im] at hi
  linarith

lemma cay_im (z : ℂ) : (cay z).im = (-2*z.re) / normSq (z+I) := by
  simp only [cay,div_im,sub_im,I_im,add_re,I_re,sub_re,add_im]
  ring

lemma cay_compare (z : ℂ) : ‖z+I‖^2 - ‖z-I‖^2 = 4*z.im := by
  simp only [Complex.sq_norm,normSq_apply,add_re,sub_re,I_re,I_im,add_im,sub_im]
  ring

lemma cay_small (hz : 0 < z.im) : ‖cay z‖ < 1 := by
  rw [cay,norm_div,div_lt_one (norm_pos_iff.mpr (cay_den hz.le))]
  nlinarith [cay_compare z,norm_nonneg (z+I),norm_nonneg (z-I)]

lemma cay_unit (hz : z.im = 0) : ‖cay z‖ = 1 := by
  rw [cay,norm_div]
  have he : ‖z-I‖ = ‖z+I‖ := by
    nlinarith [cay_compare z,norm_nonneg (z+I),norm_nonneg (z-I)]
  rw [he,div_self (norm_ne_zero_iff.mpr (cay_den hz.ge))]

lemma upper_im (z : ℂ) : (upper z).im =
    Real.exp (π*z*I).re * Real.sin (π*z.re) := by
  rw [upper,exp_im]
  simp [mul_im,mul_re]

lemma upper_re (z : ℂ) : (upper z).re =
    Real.exp (π*z*I).re * Real.cos (π*z.re) := by
  rw [upper,exp_re]
  simp [mul_im,mul_re]

lemma upper_nonneg (hz : z ∈ strip) : 0 ≤ (upper z).im := by
  rw [upper_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc
    ⟨mul_nonneg Real.pi_pos.le hz.1,mul_le_of_le_one_right Real.pi_pos.le hz.2⟩)

lemma disk_inside (hz : z ∈ inside) : ‖diskPoint z‖ < 1 := by
  apply cay_small (z:=upper z)
  rw [upper_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hz.1) (mul_lt_of_lt_one_right Real.pi_pos hz.2))

lemma disk_closed (hz : z ∈ strip) : ‖diskPoint z‖ ≤ 1 := by
  rcases (upper_nonneg hz).eq_or_lt with h|h
  · exact (cay_unit h.symm).le
  · exact (cay_small h).le

lemma disk_left (hz : z.re = 0) : ‖diskPoint z‖ = 1 ∧ (diskPoint z).im ≤ 0 := by
  have hh : (upper z).im = 0 := by simp [upper_im,hz]
  have hr : 0 ≤ (upper z).re := by simp [upper_re,hz,(Real.exp_pos _).le]
  refine ⟨cay_unit hh,?_⟩
  change (cay (upper z)).im ≤ 0
  rw [cay_im]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (normSq_nonneg _)

lemma disk_right (hz : z.re = 1) : ‖diskPoint z‖ = 1 ∧ 0 ≤ (diskPoint z).im := by
  have hh : (upper z).im = 0 := by simp [upper_im,hz]
  have hr : (upper z).re ≤ 0 := by simp [upper_re,hz,(Real.exp_pos _).le]
  refine ⟨cay_unit hh,?_⟩
  change 0 ≤ (cay (upper z)).im
  rw [cay_im]
  exact div_nonneg (by linarith) (normSq_nonneg _)

lemma disk_diff (hz : z ∈ strip) : DifferentiableAt ℂ diskPoint z := by
  unfold diskPoint
  have hn := cay_den (upper_nonneg hz)
  fun_prop (disch := exact hn)

def undo (w : ℂ) : ℂ := I*(1+w)/(1-w)

lemma sub_ne (hw : ‖w‖ < 1) : 1-w ≠ 0 := by
  rintro h
  rw [← sub_eq_zero.mp h,norm_one] at hw
  exact lt_irrefl _ hw

lemma undo_re (w : ℂ) : (undo w).re = -2*w.im / normSq (1-w) := by
  simp only [undo,div_re,mul_re,mul_im,I_re,I_im,sub_re,sub_im,one_re,one_im,add_re,add_im]
  ring

lemma undo_im (w : ℂ) : (undo w).im = (1-‖w‖^2) / normSq (1-w) := by
  simp only [undo,div_im,mul_re,mul_im,I_re,I_im,sub_re,sub_im,one_re,one_im,
    add_re,add_im,Complex.sq_norm,normSq_apply]
  ring

lemma undo_pos (hw : ‖w‖ < 1) : 0 < (undo w).im := by
  rw [undo_im]
  exact div_pos (by nlinarith [norm_nonneg w]) (normSq_pos.mpr (sub_ne hw))

lemma undo_cay (hz : 0 ≤ z.im) : undo (cay z) = z := by
  have hn := cay_den hz
  have h : 1-cay z ≠ 0 := by
    rw [cay,← div_self hn,div_sub_div_same]
    apply div_ne_zero _ hn
    simp [add_sub_sub_cancel]
  rw [undo,div_eq_iff h,cay]
  field_simp
  ring

def liftDisk (w : ℂ) : ℂ := -I * log (undo w) / π

lemma lift_re (w : ℂ) : (liftDisk w).re = (undo w).arg / π := by
  rw [liftDisk,div_ofReal_re]
  simp [mul_re,Complex.log_im]

lemma lift_inside (hw : ‖w‖ < 1) : liftDisk w ∈ inside := by
  have hh := undo_pos hw
  have hn := arg_nonneg_iff.mpr hh.le
  have hp : 0 < (undo w).arg := hn.lt_of_ne fun e =>
    hh.ne' ((arg_eq_zero_iff.mp e.symm).2)
  change (liftDisk w).re ∈ Ioo (0:ℝ) 1
  rw [lift_re]
  exact ⟨div_pos hp Real.pi_pos,(div_lt_one Real.pi_pos).mpr
    (arg_lt_pi_iff.mpr (Or.inr hh.ne'))⟩

lemma lift_diff (hw : ‖w‖ < 1) : DifferentiableAt ℂ liftDisk w := by
  have hu : DifferentiableAt ℂ undo w := by unfold undo; fun_prop (disch := exact sub_ne hw)
  have hlog : DifferentiableAt ℂ (fun w => log (undo w)) w :=
    (Complex.differentiableAt_log (Or.inr (undo_pos hw).ne')).comp w hu
  exact (hlog.const_mul _).div_const _

lemma lift_disk (hz : z ∈ inside) : liftDisk (diskPoint z) = z := by
  change -I * log (undo (cay (upper z))) / π = z
  rw [undo_cay (upper_nonneg (inner_strip hz)),upper]
  have he : (π*z*I).im = π*z.re := by simp [mul_im,mul_re]
  have h₁ : -π < (π*z*I).im := by
    rw [he]
    exact (neg_lt_zero.mpr Real.pi_pos).trans (mul_pos Real.pi_pos hz.1)
  have h₂ : (π*z*I).im ≤ π := by rw [he]; exact mul_le_of_le_one_right Real.pi_pos.le hz.2.le
  rw [log_exp h₁ h₂,div_eq_iff (ofReal_ne_zero.mpr Real.pi_ne_zero)]
  linear_combination - (π:ℂ)*z * I_sq

lemma lifted_diff (hf : Family F M) :
    DifferentiableOn ℂ (F ∘ liftDisk) (ball 0 1) := by
  refine hf.diff.comp (fun w hw => (lift_diff ?_).differentiableWithinAt) ?_
  · simpa using hw
  · exact fun w hw => lift_inside (by simpa using hw)

lemma gap_nonneg (hw : ‖w‖ ≤ 1) : 0 ≤ (1-w^2).re := by
  rw [sub_re,one_re]
  exact sub_nonneg.mpr ((re_le_norm _).trans (by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw))

lemma denom_le (_hδ : 0 < δ) (hw : ‖w‖ ≤ 1) :
    δ ≤ ‖(δ:ℂ)+(1-w^2)‖ := by
  refine le_trans ?_ (re_le_norm _)
  rw [add_re,ofReal_re]
  exact le_add_of_nonneg_right (gap_nonneg hw)

lemma denom_ne (hδ : 0 < δ) (hw : ‖w‖ ≤ 1) : (δ:ℂ)+(1-w^2) ≠ 0 :=
  norm_pos_iff.mp (hδ.trans_le (denom_le hδ hw))

lemma damp_le (hδ : 0 < δ) (hw : ‖w‖ ≤ 1) : ‖damping δ w‖ ≤ 1 := by
  rw [damping,norm_div,div_le_one (hδ.trans_le (denom_le hδ hw))]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [Complex.sq_norm,normSq_apply,add_re,ofReal_re,add_im,ofReal_im]
  nlinarith [mul_nonneg hδ.le (gap_nonneg hw)]

lemma damp_diff (hδ : 0 < δ) (hw : ‖w‖ ≤ 1) : DifferentiableAt ℂ (damping δ) w := by
  unfold damping
  fun_prop (disch := exact denom_ne hδ hw)

lemma junction (hw : ‖w‖ = 1) (hy : 0 ≤ w.im) : ‖1-w^2‖ = 2*w.im := by
  have h : w.re*w.re + w.im*w.im = 1 := by
    rw [← normSq_apply,← Complex.sq_norm,hw,one_pow]
  have h' : ‖1-w^2‖^2 = (2*w.im)^2 := by
    rw [Complex.sq_norm,normSq_apply]
    simp only [pow_two,sub_re,one_re,mul_re,sub_im,one_im,mul_im]
    linear_combination (w.re*w.re + w.im*w.im - 1) * h
  nlinarith [norm_nonneg (1-w^2)]

lemma damp_junction (hδ : 0 < δ) (hw : ‖w‖ = 1) (hy : 0 ≤ w.im) :
    ‖damping δ w‖ ≤ 2*w.im / δ := by
  rw [damping,norm_div,junction hw hy]
  exact div_le_div_of_nonneg_left (by positivity) hδ (denom_le hδ hw.le)

lemma gap_center (hp : ‖p‖ < 1) : 1 - ‖p‖ ≤ ‖1-p^2‖ := by
  have h := norm_sub_norm_le (1:ℂ) (p^2)
  rw [norm_one,norm_pow] at h
  nlinarith [norm_nonneg p]

lemma damp_center (hδ : 0 < δ) (hp : ‖p‖ < 1) :
    damping δ p * (1 + (δ:ℂ)/(1-p^2)) = 1 := by
  have hn := denom_ne hδ hp.le
  have hm := norm_pos_iff.mp ((sub_pos.mpr hp).trans_le (gap_center hp))
  rw [damping]
  field_simp
  ring

lemma rho_bounds (hδ : 0 < δ) (hs : δ ≤ 1/2) :
    1/2 ≤ 1-δ^2 ∧ 1-δ^2 < 1 := by
  constructor <;> nlinarith

lemma shrink_mem (hr : 0 < ρ) (ht : ρ < 1) (hw : ‖w‖ ≤ 1) :
    ‖(ρ:ℂ)*w‖ < 1 := by
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact (mul_le_of_le_one_right hr.le hw).trans_lt ht

lemma angle_sine (hz : 0 < z.im) (hr : z.re ≤ 0) :
    (1-z.arg/π) * (-z.re) ≤ z.im := by
  have h₁ := arg_le_pi z
  have h₂ : π/2 ≤ z.arg := by
    by_contra! hn
    rcases arg_lt_pi_div_two_iff.mp hn with h|h|h
    · exact hr.not_gt h
    · exact hz.asymm h
    · simp [h] at hz
  have hs := Real.mul_le_sin (show 0 ≤ π-z.arg by linarith) (by linarith)
  rw [Real.sin_pi_sub] at hs
  have hp : 0 ≤ 1-z.arg/π := sub_nonneg.2 ((div_le_one Real.pi_pos).mpr h₁)
  have he : 1-z.arg/π ≤ Real.sin z.arg := by
    rw [show 2 / π * (π - z.arg) = 2*(1-z.arg/π) by field_simp] at hs
    linarith
  have hn : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (abs_re_le_norm z)
  exact (mul_le_mul he hn (neg_nonneg.2 hr) (hp.trans he)).trans_eq
    (by rw [mul_comm, norm_mul_sin_arg])

lemma angle_bound (hδ : 0 < δ) (hs : δ ≤ 1/2)
    (hr : ρ = 1-δ^2) (hw : ‖w‖ = 1) (hy : 0 ≤ w.im) :
    (1-(liftDisk ((ρ:ℂ)*w)).re) * (2*w.im) ≤ 4*δ^2 := by
  have hρ := rho_bounds hδ hs
  have hr' : 0 < ρ := by linarith [hρ.1]
  have ht : ρ < 1 := hr.trans_lt hρ.2
  have hu := shrink_mem hr' ht hw.le
  have hd := normSq_pos.mpr (sub_ne hu)
  have hre : (undo ((ρ:ℂ)*w)).re ≤ 0 := by
    rw [undo_re,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg hr'.le hy)) hd.le
  have ha := angle_sine (undo_pos hu) hre
  rw [undo_re,undo_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,norm_mul,
    norm_real,Real.norm_eq_abs,abs_of_pos hr',hw,mul_one,← neg_div,← mul_div_assoc,
    div_le_div_iff_of_pos_right hd] at ha
  rw [lift_re,← mul_le_mul_iff_right₀ hr']
  refine le_trans (le_of_eq ?_) (ha.trans ?_)
  · ring
  · rw [hr]
    nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hρ.1)]

lemma damp_angle (hδ : 0 < δ) (hs : δ ≤ 1/2)
    (hr : ρ = 1-δ^2) (hw : ‖w‖ = 1) (hy : 0 ≤ w.im) :
    ‖damping δ w‖ * (1-(liftDisk ((ρ:ℂ)*w)).re) ≤ 4*δ := by
  have hb := rho_bounds hδ hs
  have ht := lift_inside (shrink_mem (show 0 < ρ by linarith [hb.1]) (hr.trans_lt hb.2) hw.le)
  refine (mul_le_mul_of_nonneg_right (damp_junction hδ hw hy)
    (sub_nonneg.mpr ht.2.le)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hδ,mul_comm (2*w.im)]
  exact (angle_bound hδ hs hr hw hy).trans_eq (by ring)

def amp (n : ℕ) (z : ℂ) := Real.exp (Real.log n * (1-z.re))

def twisted (F : ℂ → Mat n) (x : Fin n → ℂ) (z : ℂ) :=
  exp ((Real.log n:ℂ) * (z-1)) • applyVec x (F z)

lemma twisted_norm (F : ℂ → Mat n) (x : Fin n → ℂ) (z : ℂ) :
    ‖twisted F x z‖ = ‖act (F z) x‖ / amp n z := by
  rw [twisted,norm_smul,norm_exp,applyVec_eq,mul_re,ofReal_re,ofReal_im,zero_mul,
    sub_zero,sub_re,one_re,show Real.log (n:ℝ)*(z.re-1) = -(Real.log n*(1-z.re)) by ring,
    Real.exp_neg,amp,div_eq_inv_mul]

lemma twist_max (hn : 0 < n) (hM : 0 ≤ M) (hf : Family F M)
    {x : Fin n → ℂ} (hx : ‖x‖ ≤ 1) (hz : z ∈ strip) : ‖twisted F x z‖ ≤ M := by
  have hc : ContinuousOn (twisted F x) strip := by
    have h : Continuous (fun z : ℂ => exp ((Real.log n:ℂ)*(z-1))) := by fun_prop
    exact h.continuousOn.smul ((applyVec x).continuous.comp_continuousOn hf.cont)
  have hd : DifferentiableOn ℂ (twisted F x) inside := by
    have h : Differentiable ℂ (fun z : ℂ => exp ((Real.log n:ℂ)*(z-1))) := by fun_prop
    exact h.differentiableOn.smul ((applyVec x).differentiable.comp_differentiableOn hf.diff)
  refine strip_max hc hd ⟨n*M,?_⟩ ?_ ?_ hz
  · intro w hw
    have hh : 1 ≤ amp n w := Real.one_le_exp_iff.mpr
      (mul_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (sub_nonneg.mpr hw.2))
    rw [twisted_norm]
    exact (div_le_self (norm_nonneg _) hh).trans ((act_le _ hx).trans
      (mul_le_mul_of_nonneg_left (family_bound hM hf hw) (by positivity)))
  · intro w hw
    rw [twisted_norm,amp,hw,sub_zero,mul_one,Real.exp_log (by positivity),div_le_iff₀
      (by positivity : 0 < (n:ℝ)),mul_comm M]
    exact (act_le _ hx).trans (mul_le_mul_of_nonneg_left (hf.leftBound w hw) (by positivity))
  · intro w hw
    rw [twisted_norm,amp,hw,sub_self,mul_zero,Real.exp_zero,div_one]
    exact hf.rightBound w hw x hx

lemma amp_linear (hn : 0 < n) (hz : z ∈ strip) :
    amp n z ≤ 1 + n*(1-z.re) := by
  have h := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (Real.log (n:ℝ)))
    hz.1 (sub_nonneg.mpr hz.2) (add_sub_cancel _ _)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one,
    Real.exp_log (by positivity : 0 < (n:ℝ))] at h
  unfold amp
  rw [mul_comm (Real.log _)]
  exact h.trans (by rw [mul_comm (1-z.re)]; exact add_le_add_left hz.2 _)

lemma inside_right (hn : 0 < n) (hM : 0 ≤ M) (hf : Family F M) (hz : z ∈ strip) :
    right (F z) (M * (1+n*(1-z.re))) := by
  intro x hx
  have h := twist_max hn hM hf hx hz
  rw [twisted_norm,div_le_iff₀ (show 0 < amp n z from Real.exp_pos _)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (amp_linear hn hz) hM)

lemma lifted_bound (hM : 0 ≤ M) (hf : Family F M) (hw : ‖w‖ < 1) :
    ‖(F ∘ liftDisk) w‖ ≤ M := family_bound (z:=liftDisk w) (F:=F) hM hf (inner_strip (lift_inside hw))

def radial (ρ : ℝ) (G : ℂ → Mat n) (w : ℂ) := G ((ρ:ℂ)*w)

lemma guarded_right (hn : 0 < n) (hM : 0 ≤ M) (hf : Family F M)
    (hδ : 0 < δ) (hs : δ ≤ 1/2) (hr : ρ = 1-δ^2)
    (hw : ‖w‖ = 1) (hy : 0 ≤ w.im) :
    right (damping δ w • radial ρ (F ∘ liftDisk) w) (M*(1+4*n*δ)) := by
  intro x hx
  rw [← applyVec_eq,map_smul,norm_smul,applyVec_eq]
  have hb := rho_bounds hδ hs
  have hu := lift_inside (shrink_mem (show 0 < ρ by linarith [hb.1])
    (hr.trans_lt hb.2) hw.le)
  refine (mul_le_mul_of_nonneg_left (inside_right hn hM hf (inner_strip hu) x hx)
    (norm_nonneg _)).trans ?_
  have hh := add_le_add (damp_le hδ hw.le)
    (mul_le_mul_of_nonneg_left (damp_angle hδ hs hr hw hy) (Nat.cast_nonneg n))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hh hM).trans_eq ?_) <;> ring

lemma move_center {G : ℂ → Mat n} (hd : DifferentiableOn ℂ G (ball 0 1))
    (hg : ∀ w, ‖w‖ < 1 → ‖G w‖ ≤ M) (hp : ‖p‖ < 1)
    (hr : 0 < ρ) (ht : ρ < 1) :
    ‖G p - radial ρ G p‖ ≤ 2*M*(1-ρ)/(1-‖p‖) := by
  let q := (ρ:ℂ)*p
  have hq : ‖q‖ = ρ*‖p‖ := by
    unfold q
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hq' : ‖q‖ < 1 := shrink_mem hr ht hp.le
  have hqp : ‖q‖ ≤ ‖p‖ := hq.trans_le (mul_le_of_le_one_left (norm_nonneg _) ht.le)
  have hdist : dist p q = (1-ρ)*‖p‖ := by
    rw [dist_eq_norm,show p-q = (1-(ρ:ℂ))*p by unfold q;ring,norm_mul,
      ← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht)]
  have hpq : p ∈ ball q (1-‖q‖) := by
    rw [mem_ball,hdist,hq]
    linarith
  have sub : ball q (1-‖q‖) ⊆ ball (0:ℂ) 1 := by
    intro y hy
    rw [mem_ball] at *
    linarith [dist_triangle y q 0,dist_zero_right q]
  have hm : MapsTo G (ball q (1-‖q‖)) (closedBall (G q) (2*M)) := by
    intro y hy
    rw [mem_closedBall]
    linarith [dist_le_norm_add_norm (G y) (G q),hg y (by simpa using sub hy),hg q hq']
  have hM := (norm_nonneg _).trans (hg q hq')
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.mono sub) hm hpq
  rw [dist_eq_norm,hdist,div_mul_eq_mul_div] at h
  refine h.trans (div_le_div₀ (mul_nonneg (by positivity) (sub_nonneg.mpr ht.le)) ?_ (sub_pos.mpr hp) (sub_le_sub_left hqp _))
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (sub_nonneg.mpr ht.le) hp.le) (by positivity)

def tCoeff (G : ℂ → Mat n) (j : ℕ) : Mat n :=
  (j.factorial:ℂ)⁻¹ • iteratedDeriv j G 0

lemma coefficient_bound {G : ℂ → Mat n} (hd : DifferentiableOn ℂ G (ball 0 1))
    (hg : ∀ w, ‖w‖ < 1 → ‖G w‖ ≤ M) (j : ℕ) : ‖tCoeff G j‖ ≤ M := by
  have ha : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖iteratedDeriv j G 0‖ * r^j ≤ j.factorial * M := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hr'
    change r < 1 at hr
    change 0 < r at hr'
    have hb : DiffContOnCl ℂ G (ball 0 r) :=
      ⟨hd.mono (ball_subset_ball hr.le),hd.continuousOn.mono
        (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr))⟩
    rw [← le_div_iff₀ (by positivity : 0 < r^j)]
    apply norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr' hb
    intro z hz
    rw [mem_sphere,dist_zero_right] at hz
    exact hg z (hz.trans_lt hr)
  have hl : Tendsto (fun r : ℝ => ‖iteratedDeriv j G 0‖ * r^j) (𝓝[<] 1)
      (𝓝 ‖iteratedDeriv j G 0‖) := by
    have hc : Continuous (fun r : ℝ => ‖iteratedDeriv j G 0‖ * r^j) := by fun_prop
    simpa using (hc.continuousWithinAt (x:=1) (s:=Iio (1:ℝ))).tendsto
  rw [tCoeff,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀
    (by exact_mod_cast Nat.factorial_pos j)]
  exact le_of_tendsto hl ha

lemma coeff_series {G : ℂ → Mat n} (hd : DifferentiableOn ℂ G (ball 0 1))
    (hw : ‖w‖ < 1) : HasSum (fun j => w^j • tCoeff G j) (G w) := by
  have h := hasSum_taylorSeries_on_ball hd (show w ∈ ball 0 1 by simpa)
  simpa only [sub_zero,tCoeff,smul_smul,mul_comm] using h

def sectionCoeffs (ρ : ℝ) (N : ℕ) (G : ℂ → Mat n) (j : Fin N) :=
  (ρ:ℂ)^j.val • tCoeff G j.val

def sectionVal (ρ : ℝ) (N : ℕ) (G : ℂ → Mat n) (w : ℂ) : Mat n :=
  ∑ j : Fin N, w^j.val • sectionCoeffs ρ N G j

lemma section_eq (G : ℂ → Mat n) (ρ : ℝ) (N : ℕ) (w : ℂ) :
    sectionVal ρ N G w =
      ∑ j ∈ Finset.range N, ((ρ:ℂ)*w)^j • tCoeff G j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => ((ρ:ℂ)*w)^j • tCoeff G j)]
  unfold sectionVal sectionCoeffs
  simp only [smul_smul,mul_pow,mul_comm]

lemma section_err {G : ℂ → Mat n} (hd : DifferentiableOn ℂ G (ball 0 1))
    (hg : ∀ w, ‖w‖ < 1 → ‖G w‖ ≤ M) (hr : 0 < ρ) (ht : ρ < 1)
    (hw : ‖w‖ ≤ 1) (N : ℕ) :
    ‖radial ρ G w - sectionVal ρ N G w‖ ≤ M * ρ^N / (1-ρ) := by
  let u := (ρ:ℂ)*w
  have hu := shrink_mem hr ht hw
  have hu' : ‖u‖ ≤ ρ := by
    unfold u
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hw
  have h : HasSum (fun j => u^(j+N) • tCoeff G (j+N))
      (radial ρ G w - sectionVal ρ N G w) := by
    rw [hasSum_nat_add_iff (f:=fun j => u^j • tCoeff G j),section_eq,sub_add_cancel]
    exact coeff_series hd hu
  rw [div_eq_mul_inv]
  refine h.norm_le_of_bounded ((hasSum_geometric_of_lt_one hr.le ht).mul_left (M*ρ^N))
    (fun j => ?_)
  rw [norm_smul,norm_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu' _)
    (coefficient_bound hd hg _) (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_add];ring)

lemma section_small {G : ℂ → Mat n} (hd : DifferentiableOn ℂ G (ball 0 1))
    (hg : ∀ w, ‖w‖ < 1 → ‖G w‖ ≤ M) (hM : 0 ≤ M)
    (hδ : 0 < δ) (hs : δ ≤ 1/2) (hr : ρ = 1-δ^2) (hN : ρ^N ≤ δ^3)
    (hw : ‖w‖ ≤ 1) :
    ‖radial ρ G w - sectionVal ρ N G w‖ ≤ M * δ := by
  have hb := rho_bounds hδ hs
  refine (section_err hd hg (show 0 < ρ by linarith [hb.1]) (hr.trans_lt hb.2) hw N).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr (hr.trans_lt hb.2))]
  exact (mul_le_mul_of_nonneg_left hN hM).trans_eq (by rw [hr]; ring)

def adjust (δ ρ : ℝ) (N : ℕ) (G : ℂ → Mat n) (p : ℂ) :=
  (1 + (δ:ℂ)/(1-p^2)) • G p - sectionVal ρ N G p

lemma adjusted_center (G : ℂ → Mat n) (N : ℕ) (ρ : ℝ)
    (hδ : 0 < δ) (hp : ‖p‖ < 1) :
    trial δ (adjust δ ρ N G p) (sectionCoeffs ρ N G) p = G p := by
  rw [trial,poly,adjust,← sectionVal,sub_add_cancel,smul_smul,damp_center hδ hp,one_smul]

def margin (p : ℂ) (δ : ℝ) : ℝ := δ/(1-‖p‖)

lemma margin_ge (hδ : 0 < δ) (hp : ‖p‖ < 1) : δ ≤ margin p δ :=
  le_div_iff₀ (sub_pos.mpr hp) |>.mpr (mul_le_of_le_one_right hδ.le
    (sub_le_self _ (norm_nonneg _)))

lemma adjust_bound {G : ℂ → Mat n} (hd : DifferentiableOn ℂ G (ball 0 1))
    (hg : ∀ w, ‖w‖ < 1 → ‖G w‖ ≤ M) (hM : 0 ≤ M)
    (hδ : 0 < δ) (hs : δ ≤ 1/2) (hr : ρ = 1-δ^2) (hN : ρ^N ≤ δ^3)
    (hp : ‖p‖ < 1) : ‖adjust δ ρ N G p‖ ≤ 4*M*margin p δ := by
  have hb := rho_bounds hδ hs
  have h₁ : ‖((δ:ℂ)/(1-p^2)) • G p‖ ≤ margin p δ * M := by
    rw [norm_smul,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_le_mul (div_le_div_of_nonneg_left hδ.le (sub_pos.mpr hp) (gap_center hp))
      (hg p hp) (norm_nonneg _) (hδ.le.trans (margin_ge hδ hp))
  have h₂ : ‖G p - radial ρ G p‖ ≤ 2*M*margin p δ := by
    refine (move_center hd hg hp (by linarith [hb.1]) (hr.trans_lt hb.2)).trans ?_
    rw [margin,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith : 1-ρ ≤ δ) (by positivity)) (sub_pos.mpr hp).le
  have h₃ := (section_small hd hg hM hδ hs hr hN hp.le).trans
    (mul_le_mul_of_nonneg_left (margin_ge hδ hp) hM)
  have he : adjust δ ρ N G p = ((δ:ℂ)/(1-p^2)) • G p +
      (G p - radial ρ G p) + (radial ρ G p - sectionVal ρ N G p) := by
    rw [adjust,add_smul,one_smul]
    abel
  rw [he]
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)).trans_eq (by ring)

lemma trial_bound {G : ℂ → Mat n} (hd : DifferentiableOn ℂ G (ball 0 1))
    (hg : ∀ w, ‖w‖ < 1 → ‖G w‖ ≤ M) (hM : 0 ≤ M)
    (hδ : 0 < δ) (hs : δ ≤ 1/2) (hr : ρ = 1-δ^2) (hN : ρ^N ≤ δ^3)
    (hp : ‖p‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖trial δ (adjust δ ρ N G p) (sectionCoeffs ρ N G) w -
        damping δ w • radial ρ G w‖ ≤ 5*M*margin p δ := by
  rw [trial,← smul_sub,norm_smul,poly,← sectionVal,add_sub_assoc]
  refine (mul_le_of_le_one_left (norm_nonneg _) (damp_le hδ hw)).trans ?_
  refine (norm_add_le _ _).trans ?_
  rw [norm_sub_rev]
  have h₁ := adjust_bound hd hg hM hδ hs hr hN hp
  have h₂ := (section_small hd hg hM hδ hs hr hN hw).trans
    (mul_le_mul_of_nonneg_left (margin_ge hδ hp) hM)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma poly_diff (Y : Mat n) (C : Fin N → Mat n) : Differentiable ℂ (poly Y C) := by
  unfold poly
  fun_prop

lemma trial_diff (Y : Mat n) (C : Fin N → Mat n) (hδ : 0 < δ) (hw : ‖w‖ ≤ 1) :
    DifferentiableAt ℂ (trial δ Y C) w :=
  (damp_diff hδ hw).smul (poly_diff Y C w)

lemma trial_to_family (hδ : 0 < δ)
    (ht : ∀ w : ℂ, ‖w‖ = 1 → (w.im ≤ 0 → ‖trial δ Y C w‖ ≤ M) ∧
      (0 ≤ w.im → right (trial δ Y C w) M)) :
    Family (trial δ Y C ∘ diskPoint) M := by
  have hd (z : ℂ) (hz : z ∈ strip) :
      DifferentiableAt ℂ (trial δ Y C ∘ diskPoint) z :=
    (trial_diff Y C hδ (disk_closed hz)).comp z (disk_diff hz)
  refine ⟨fun z hz => (hd z hz).continuousAt.continuousWithinAt,
    fun z hz => (hd z (inner_strip hz)).differentiableWithinAt,?_,
    fun z hz => (ht _ (disk_left hz).1).1 (disk_left hz).2,
    fun z hz => (ht _ (disk_right hz).1).2 (disk_right hz).2⟩
  have hc : ContinuousOn (trial δ Y C) (closedBall 0 1) :=
    fun w hw => (trial_diff Y C hδ (by simpa using hw)).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  exact ⟨K,fun z hz => hK _ (by simpa using disk_closed hz)⟩

lemma family_of_test (hδ : 0 < δ) (ht : test δ N θ A M) :
    ∃ F : ℂ → Mat n, Family F M ∧ F θ = A := by
  obtain ⟨Y,C,he,hb⟩ := ht
  exact ⟨_,trial_to_family hδ hb,he⟩

lemma test_mono {L : ℝ} (ht : test δ N θ A M) (hl : M ≤ L) : test δ N θ A L := by
  obtain ⟨Y,C,he,hb⟩ := ht
  exact ⟨Y,C,he,fun w hw =>
    ⟨fun hy => ((hb w hw).1 hy).trans hl,fun hy => right_mono ((hb w hw).2 hy) hl⟩⟩

def factor (n : ℕ) (p : ℂ) (δ : ℝ) : ℝ := 1 + 9*n*margin p δ

lemma left_arith (hn : 0 < n) (hM : 0 ≤ M) (hδ : 0 < δ) (hp : ‖p‖ < 1) :
    M + 5*M*margin p δ ≤ M*factor n p δ := by
  have hm := hδ.trans_le (margin_ge hδ hp)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold factor
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') (mul_nonneg hM hm.le),mul_nonneg hM hm.le]

lemma right_arith (n : ℕ) (hM : 0 ≤ M) (hδ : 0 < δ) (hp : ‖p‖ < 1) :
    M*(1+4*n*δ) + n*(5*M*margin p δ) ≤ M*factor n p δ := by
  unfold factor
  nlinarith [mul_nonneg (mul_nonneg hM (Nat.cast_nonneg n))
    (sub_nonneg.mpr (margin_ge hδ hp))]

lemma trial_left (hn : 0 < n) (hM : 0 ≤ M) (hf : Family F M)
    (hδ : 0 < δ) (hs : δ ≤ 1/2) (hr : ρ = 1-δ^2) (hN : ρ^N ≤ δ^3)
    (hp : ‖p‖ < 1) (hw : ‖w‖ = 1) :
    ‖trial δ (adjust δ ρ N (F ∘ liftDisk) p) (sectionCoeffs ρ N (F ∘ liftDisk)) w‖ ≤
      M * factor n p δ := by
  have hb := rho_bounds hδ hs
  have he := trial_bound (lifted_diff hf) (fun _ => lifted_bound hM hf)
    hM hδ hs hr hN hp hw.le
  have hl : ‖damping δ w • radial ρ (F ∘ liftDisk) w‖ ≤ M := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (damp_le hδ hw.le)).trans
      (lifted_bound hM hf (shrink_mem (by linarith [hb.1]) (hr.trans_lt hb.2) hw.le))
  exact ((norm_le_norm_add_norm_sub' _ _).trans (add_le_add hl he)).trans
    (left_arith hn hM hδ hp)

lemma trial_right (hn : 0 < n) (hM : 0 ≤ M) (hf : Family F M)
    (hδ : 0 < δ) (hs : δ ≤ 1/2) (hr : ρ = 1-δ^2) (hN : ρ^N ≤ δ^3)
    (hp : ‖p‖ < 1) (hw : ‖w‖ = 1) (hy : 0 ≤ w.im) :
    right (trial δ (adjust δ ρ N (F ∘ liftDisk) p) (sectionCoeffs ρ N (F ∘ liftDisk)) w)
      (M * factor n p δ) := by
  intro x hx
  have he := trial_bound (lifted_diff hf) (fun _ => lifted_bound hM hf)
    hM hδ hs hr hN hp hw.le
  have hl := guarded_right hn hM hf hδ hs hr hw hy x hx
  exact ((act_change _ _ hx).trans
    (add_le_add hl (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))).trans
      (right_arith n hM hδ hp)

lemma degree_exists (hδ : 0 < δ) (hs : δ ≤ 1/2) : ∃ N : ℕ, (1-δ^2)^N ≤ δ^3 := by
  have hb := rho_bounds hδ hs
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hb.1] : 0 ≤ 1-δ^2) hb.2
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds (show 0 < δ^3 by positivity))).exists
  exact ⟨N,le_of_lt hN⟩

lemma test_of_family (hn : 0 < n) (hθ : θ ∈ Ioo (0:ℝ) 1) (hM : 0 ≤ M)
    (hf : Family F M) (he : F θ = A)
    (hδ : 0 < δ) (hs : δ ≤ 1/2) (hN : (1-δ^2)^N ≤ δ^3) :
    test δ N θ A (M * factor n (diskPoint θ) δ) := by
  let p := diskPoint θ
  let G := F ∘ liftDisk
  have hz : (θ:ℂ) ∈ inside := hθ
  have hp : ‖p‖ < 1 := disk_inside hz
  refine ⟨adjust δ (1-δ^2) N G p,sectionCoeffs (1-δ^2) N G,?_,fun w hw =>
    ⟨fun _ => trial_left hn hM hf hδ hs rfl hN hp hw,
      fun hy => trial_right hn hM hf hδ hs rfl hN hp hw hy⟩⟩
  rw [adjusted_center G N _ hδ hp]
  change F (liftDisk (diskPoint θ)) = A
  rw [lift_disk hz,he]

lemma outer (hn : 0 < n) (hθ : θ ∈ Ioo (0:ℝ) 1) (h : inBall θ A)
    (hδ : 0 < δ) (hs : δ ≤ 1/2) (hN : (1-δ^2)^N ≤ δ^3) :
    test δ N θ A (loss n θ δ) := by
  have hp := disk_inside (show (θ:ℂ) ∈ inside from hθ)
  have hm := hδ.trans_le (margin_ge hδ hp)
  have hb : 0 < factor n (diskPoint θ) δ := by unfold factor; positivity
  have hg : factor n (diskPoint θ) δ < loss n θ δ := by
    unfold factor loss
    rw [mul_div_assoc]
    change 1 + 9*n*margin (diskPoint θ) δ < 1 + 10*n*margin (diskPoint θ) δ
    nlinarith [mul_pos (Nat.cast_pos.mpr hn : (0:ℝ) < n) hm]
  have hl : 1 < loss n θ δ / factor n (diskPoint θ) δ := (one_lt_div hb).mpr hg
  obtain ⟨F,hf,he⟩ := h _ hl
  have ht := test_of_family hn hθ (zero_lt_one.trans hl).le hf he hδ hs hN
  rwa [div_mul_cancel₀ _ hb.ne'] at ht

lemma inner (hδ : 0 < δ) (h : test δ N θ A 1) : inBall θ A :=
  fun _ hM => family_of_test hδ (test_mono h hM.le)

lemma from_outer (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ N : ℕ,
    (1-δ^2)^N ≤ δ^3 → test δ N θ A (loss n θ δ)) : inBall θ A := by
  intro M hM
  have hc : Continuous (loss n θ) := by
    unfold loss
    exact continuous_const.add ((continuous_const.mul continuous_id).div_const _)
  have ht : Tendsto (loss n θ) (𝓝[>] 0) (𝓝 1) := by
    simpa [loss] using (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have h₀ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hs,hm⟩ := (h₀.and (h₁.and
    (ht.eventually (gt_mem_nhds hM)))).exists
  obtain ⟨N,hN⟩ := degree_exists hδ hs.le
  exact family_of_test hδ (test_mono (h δ hδ hs.le N hN) (le_of_lt hm))

end MatrixInterpolation
end

open MatrixInterpolation

theorem OMA.solution : type_of% @OMA.S_mo_108645.main := by
  intro n hn θ hθ
  exact ⟨fun _ hδ hs => degree_exists hδ hs,fun _ =>
    ⟨fun _ hδ _ _ ht => MatrixInterpolation.inner hδ ht,
    fun h _ hδ hs _ hN => outer hn hθ h hδ hs hN,from_outer⟩⟩
