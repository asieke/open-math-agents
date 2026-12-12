import OMAStatements.S_mo_470574

open Real Set Filter Function
open scoped ContDiff Topology

namespace OMA.S_mo_470574

section

-- Establish the necessary global existence result directly from
-- Picard–Lindelöf and an a priori bound on each finite interval.


-- Local Picard–Lindelöf existence and a priori estimates suffice for
-- continuation through each prescribed compact time interval.
def Runs (F : State → State) (x : State) (q : ℝ → State) (r : ℝ) :=
  q 0 = x ∧ ∀ t ∈ Icc 0 r, HasDerivAt q (F (q t)) t

theorem Runs.mono {F : State → State} {x : State} {q : ℝ → State} {r s : ℝ}
    (h : Runs F x q s) (hu : r ≤ s) : Runs F x q r :=
  ⟨h.1, fun t ht => h.2 t ⟨ht.1, ht.2.trans hu⟩⟩

theorem uniform_local {F : State → State} (hF : ContDiff ℝ 1 F) {K : Set State}
    (hK : IsCompact K) :
    ∃ δ > (0:ℝ), ∀ x ∈ K, ∃ q, Runs F x q δ := by
  refine hK.induction_on (p := fun S => ∃ δ > (0:ℝ), ∀ x ∈ S, ∃ q, Runs F x q δ)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨δ,hδ,h⟩
    exact ⟨δ,hδ,fun x hx => h x (hst hx)⟩
  · rintro s t ⟨d,hd,hs⟩ ⟨e,he,ht⟩
    refine ⟨min d e,lt_min hd he,fun x hx => ?_⟩
    rcases hx with h | h
    · obtain ⟨q,hq⟩ := hs x h
      exact ⟨q,hq.mono (min_le_left _ _)⟩
    · obtain ⟨q,hq⟩ := ht x h
      exact ⟨q,hq.mono (min_le_right _ _)⟩
  · intro x _
    obtain ⟨r,hr,ε,hε,h⟩ :=
      (hF.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨Metric.closedBall x r, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hr),
      ε/2, half_pos hε, ?_⟩
    intro z hz
    obtain ⟨q,hq₀,hq⟩ := h z hz
    exact ⟨q,hq₀,fun t ht => hq t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

end

section

variable {F : State → State} {x : State}

theorem Runs.glue {q v : ℝ → State} {r s : ℝ} (h : Runs F x q r)
    (k : Runs F (q r) v s) (hr : 0 ≤ r) (_hs : 0 ≤ s) :
    ∃ p, Runs F x p (r+s) := by
  let p (t : ℝ) := if t ≤ r then q t else v (t-r)
  have hl (t : ℝ) (ht : t ≤ r) : p t = q t := if_pos ht
  have hu (t : ℝ) (ht : r ≤ t) : p t = v (t-r) := by
    rcases ht.eq_or_lt with h' | h'
    · subst t
      rw [hl _ le_rfl, sub_self, k.1]
    · exact if_neg h'.not_ge
  have hu' (t : ℝ) (ht : r ≤ t) (ht' : t ≤ r+s) :
      HasDerivAt (fun u => v (u-r)) (F (p t)) t := by
    rw [hu t ht]
    exact (k.2 (t-r) ⟨sub_nonneg.mpr ht,by linarith⟩).comp_sub_const t r
  refine ⟨p,(hl 0 hr).trans h.1,fun t ht => ?_⟩
  rcases lt_trichotomy t r with h' | rfl | h'
  · rw [hl t h'.le]
    exact (h.2 t ⟨ht.1,h'.le⟩).congr_of_eventuallyEq
      ((gt_mem_nhds h').mono fun u he => hl u he.le)
  · have h₁ : HasDerivWithinAt p (F (p t)) (Iic t) t := by
      rw [hl t le_rfl]
      exact (h.2 t ⟨hr,le_rfl⟩).hasDerivWithinAt.congr hl (hl t le_rfl)
    have h₂ := (hu' t le_rfl ht.2).hasDerivWithinAt (s := Ici t)
    exact (h₁.union (h₂.congr hu (hu t le_rfl))).hasDerivAt (by simp)
  · exact (hu' t h'.le ht.2).congr_of_eventuallyEq
      ((lt_mem_nhds h').mono fun u he => hu u he.le)

end

section

theorem continue_ode {F : State → State} (hF : ContDiff ℝ 1 F)
    (x : State) {L : ℝ} (hL : 0 < L) {M : ℝ}
    (hbound : ∀ r ∈ Icc 0 L, ∀ q, Runs F x q r → ‖q r‖ ≤ M) :
    ∃ q, Runs F x q L := by
  obtain ⟨d,hd,h⟩ := uniform_local hF (isCompact_closedBall 0 M)
  obtain ⟨q,hq,hq₁⟩ :=
    (hF.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  obtain ⟨e,he,hq₂⟩ := hq₁
  have h₀ : Runs F x q 0 := by
    refine ⟨hq, fun t ht => hq₂ t ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  have many (n : ℕ) : ∃ p, Runs F x p (min (n*d) L) := by
    induction n with
    | zero => exact ⟨q,h₀.mono ((min_le_left _ _).trans (by simp))⟩
    | succ n ih =>
      obtain ⟨p,hp⟩ := ih
      have hh : min (n*d) L ∈ Icc 0 L :=
        ⟨le_min (by positivity) hL.le, min_le_right _ _⟩
      obtain ⟨v,hv⟩ := h _ (Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact hbound _ hh p hp))
      obtain ⟨w,hw⟩ := hp.glue hv hh.1 hd.le
      refine ⟨w,hw.mono ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      rcases le_total (n*d) L with k | k
      · rw [min_eq_left k]
        exact min_le_left _ _
      · rw [min_eq_right k]
        exact (min_le_right _ _).trans (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt (L/d)
  simpa [min_eq_right (le_of_lt ((div_lt_iff₀ hd).mp hn))] using many n

end

section

theorem Tpos : 0 < T := by
  apply log_pos
  linarith [sqrt_nonneg 2]

theorem freqpos : 0 < freq := div_pos pi_pos Tpos
theorem freqT : freq * T = π := div_mul_cancel₀ _ Tpos.ne'

theorem W_nonneg (p u : ℝ) : 0 ≤ W p u := mul_nonneg (abs_nonneg _) (exp_pos _).le

theorem W_mon (p : ℝ) {u u' : ℝ} (h : u ≤ u') : W p u ≤ W p u' :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (abs_nonneg _)

theorem B_abs (u : ℝ) : |B u| ≤ 1 := abs_sin_le_one _

theorem B_sq (u : ℝ) : B u ^ 2 ≤ 1 :=
  by nlinarith [(abs_le.mp (B_abs u)).1,(abs_le.mp (B_abs u)).2]

theorem field_smooth (p : ℝ) : ContDiff ℝ 1 (field p) := by
  unfold field W B
  fun_prop

noncomputable def Q (p : ℝ) (x : State) := W p x.1.1 * sin x.2.1
noncomputable def I (p : ℝ) (x : State) := x.2.2 ^ 2 + Q p x ^ 2
noncomputable def E (p : ℝ) (x : State) := x.1.2 ^ 2 + I p x - W p x.1.1 ^ 2 * B x.1.1 ^ 2

theorem I_nonneg (p : ℝ) (x : State) : 0 ≤ I p x := by unfold I; positivity
theorem I_cont (p : ℝ) : Continuous (I p) := by unfold I Q W; fun_prop

abbrev Hist := ℝ → State
abbrev Arc (p : ℝ) (x : State) (q : Hist) (r : ℝ) := Runs (field p) x q r

variable {p r t : ℝ} {x : State} {q : Hist}

theorem Arc.cont (hq : Arc p x q r) : ContinuousOn q (Icc 0 r) :=
  fun s hs => (hq.2 s hs).continuousAt.continuousWithinAt

theorem Arc.du (hq : Arc p x q r) (ht : t ∈ Icc 0 r) :
    HasDerivAt (fun s => (q s).1.1) (q t).1.2 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hq.2 t ht))

theorem Arc.dv (hq : Arc p x q r) (ht : t ∈ Icc 0 r) :
    HasDerivAt (fun s => (q s).1.2) (field p (q t)).1.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hq.2 t ht))

theorem Arc.dz (hq : Arc p x q r) (ht : t ∈ Icc 0 r) :
    HasDerivAt (fun s => (q s).2.1) (q t).2.2 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hq.2 t ht))

theorem Arc.dw (hq : Arc p x q r) (ht : t ∈ Icc 0 r) :
    HasDerivAt (fun s => (q s).2.2) (field p (q t)).2.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hq.2 t ht))

end

section

variable {p r t : ℝ} {x : State} {q : Hist}

-- The transverse energy I has derivative 2vQ², while E is conserved.
theorem Arc.dW (hq : Arc p x q r) (ht : t ∈ Icc 0 r) :
    HasDerivAt (fun s => W p (q s).1.1) (W p (q t).1.1 * (q t).1.2) t := by
  rw [W, mul_assoc]
  exact (hq.du ht).exp.const_mul _

theorem Arc.dB (hq : Arc p x q r) (ht : t ∈ Icc 0 r) :
    HasDerivAt (fun s => B (q s).1.1)
      (cos (freq*(q t).1.1) * (freq*(q t).1.2)) t :=
  ((hq.du ht).const_mul freq).sin

theorem Arc.dQ (hq : Arc p x q r) (ht : t ∈ Icc 0 r) :
    HasDerivAt (fun s => Q p (q s))
      ((q t).1.2 * Q p (q t) + W p (q t).1.1 * cos (q t).2.1 * (q t).2.2) t := by
  convert (hq.dW ht).mul (hq.dz ht).sin using 1
  all_goals first | rfl | (unfold Q; ring)

theorem Arc.dI (hq : Arc p x q r) (ht : t ∈ Icc 0 r) :
    HasDerivAt (fun s => I p (q s)) (2 * (q t).1.2 * Q p (q t)^2) t := by
  convert ((hq.dw ht).pow 2).add ((hq.dQ ht).pow 2) using 1
  all_goals first | rfl | (simp only [Q,field]; ring)

theorem Arc.dE (hq : Arc p x q r) (ht : t ∈ Icc 0 r) :
    HasDerivAt (fun s => E p (q s)) 0 t := by
  convert (((hq.dv ht).pow 2).add (hq.dI ht)).sub
    (((hq.dW ht).pow 2).mul ((hq.dB ht).pow 2)) using 1
  all_goals first | rfl | (simp only [Q,field,Pi.pow_apply]; ring)

theorem Arc.energy (hq : Arc p x q r) (ht : t ∈ Icc 0 r) : E p (q t) = E p x := by
  have hn := (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) (fun _ hs => (hq.dE hs).hasDerivWithinAt)
    (by simp) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa [hq.1, sub_eq_zero] using hn

end

section

theorem rising {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) :
    MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · intro t ht
    obtain ⟨_,h',_⟩ := h t ht
    exact h'.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_,h',_⟩ := h t (interior_subset ht)
    exact h'.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨_,h',hd⟩ := h t (interior_subset ht)
    rwa [h'.deriv]

theorem gain {f f' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (h' : ∀ t ∈ Icc a b, m ≤ f' t) : m*(b-a) ≤ f b - f a := by
  have hr : MonotoneOn (fun t => f t-m*t) (Icc a b) := by
    apply rising
    intro t ht
    exact ⟨_, (h t ht).sub ((hasDerivAt_id' t).const_mul m),
      by simpa only [mul_one,sub_nonneg] using h' t ht⟩
  have h₀ := hr (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  linarith

theorem deriv_zero_const {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, HasDerivAt f 0 t) : f b = f a := by
  have hn := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) (fun _ hs => (h _ hs).hasDerivWithinAt)
    (by simp) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simpa [sub_eq_zero] using hn

end

section

variable {p r t : ℝ} {x : State} {q : Hist}

-- On z = w = 0 the transverse energy stays zero by Grönwall.
theorem Arc.axis (hq : Arc p x q r) (hx : I p x = 0)
    (ht : t ∈ Icc 0 r) : I p (q t) = 0 := by
  have h₀ := left_mem_Icc.mpr (ht.1.trans ht.2)
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h₀⟩ hq.cont.fst.snd
  let k := max (q u).1.2 0
  have hk := le_max_right (q u).1.2 (0:ℝ)
  have hr : MonotoneOn (fun s => -(exp (-2*k*s)*I p (q s))) (Icc 0 r) := by
    apply rising
    intro s hs
    have hd := (((hasDerivAt_id' s).const_mul (-2*k)).exp.mul (hq.dI hs)).neg
    refine ⟨_,hd,?_⟩
    have hv : (q s).1.2 ≤ k := (hu hs).trans (le_max_left _ _)
    have h₁ := mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg (Q p (q s)))
    have h₂ := mul_nonneg (show 0 ≤ k from hk) (sq_nonneg (q s).2.2)
    unfold I
    have he := mul_nonneg (exp_pos (-2*k*s)).le (add_nonneg h₁ h₂)
    linarith
  have hle := hr h₀ ht ht.1
  dsimp only at hle
  rw [hq.1,hx,mul_zero,neg_zero] at hle
  apply le_antisymm _ (I_nonneg _ _)
  exact nonpos_of_mul_nonpos_right (neg_nonneg.mp hle) (exp_pos _)

noncomputable def initial : State := ((0,1),(0,0))

theorem Arc.fast (hq : Arc 1 initial q r) (ht : t ∈ Icc 0 r) :
    1 ≤ (q t).1.2 ∧ exp (q t).1.1 * |B (q t).1.1| ≤ (q t).1.2 := by
  have he (s : ℝ) (hs : s ∈ Icc 0 r) : (q s).1.2^2 =
      1+(exp (q s).1.1 * |B (q s).1.1|)^2 := by
    have ee := hq.energy hs
    rw [E,hq.axis (by simp [initial,I,Q]) hs] at ee
    have ha : E 1 initial = 1 := by simp [E,I,Q,initial,B]
    rw [ha] at ee
    simp [W,mul_pow] at ee ⊢
    linarith
  have hp : 0 < (q t).1.2 := by
    by_contra! hh
    have h₀ := left_mem_Icc.mpr (ht.1.trans ht.2)
    obtain ⟨s,hs,heq⟩ := isPreconnected_Icc.intermediate_value ht h₀ hq.cont.fst.snd
      (show (0:ℝ) ∈ Icc (q t).1.2 (q 0).1.2 from ⟨hh,by simp [hq.1,initial]⟩)
    have h := he s hs
    dsimp only at heq
    rw [heq] at h
    nlinarith [sq_nonneg (exp (q s).1.1 * |B (q s).1.1|)]
  constructor <;> nlinarith [he t ht,sq_nonneg (exp (q t).1.1 * |B (q t).1.1|)]

end

section

-- Cross each period in time O(exp(−nT/2)). The two edge intervals
-- have this width. In the middle the speed has the reciprocal size.
noncomputable def rho := exp (-(T/2))

theorem rho_pos : 0 < rho := exp_pos _
theorem rho_small : rho < 1 := exp_lt_one_iff.mpr (by linarith [Tpos])

theorem rho_scale (n : ℕ) : exp ((n:ℝ)*T)*(rho^n)^2 = 1 := by
  unfold rho
  rw [← exp_nat_mul,pow_two,← exp_add,← exp_add]
  convert exp_zero using 2
  ring

theorem sine_est {y R : ℝ} (hL : R*T/4 ≤ y) (hR : y ≤ T-R*T/4) (hr : 0 ≤ R) :
    R/2 ≤ |sin (freq*y)| := by
  have hlo : R*π/4 ≤ freq*y := by
    have h := mul_le_mul_of_nonneg_left hL freqpos.le
    rw [← freqT]
    linarith
  have hhi : freq*y ≤ π-R*π/4 := by
    have h := mul_le_mul_of_nonneg_left hR freqpos.le
    rw [← freqT]
    linarith
  have haux (x : ℝ) (hx : R*π/4 ≤ x) (hx' : x ≤ π/2) : R/2 ≤ sin x := by
    have h0 := (show 0 ≤ R*π/4 by positivity).trans hx
    refine le_trans ?_ (Real.mul_le_sin h0 hx')
    rw [div_mul_eq_mul_div,le_div_iff₀ pi_pos]
    linarith
  apply le_trans _ (le_abs_self _)
  rcases le_total (freq*y) (π/2) with h | h
  · exact haux _ hlo h
  · simpa using haux (π-freq*y) (by linarith) (by linarith)

theorem high_speed (n : ℕ) {u : ℝ}
    (hl : n*T+rho^n*T/4 ≤ u) (hr : u ≤ n*T+T-rho^n*T/4) :
    1 ≤ 2 * rho^n * (exp u * |B u|) := by
  have hp := pow_pos rho_pos n
  have hb : rho^n/2 ≤ |B u| := by
    have he : freq*u = freq*(u-n*T)+n*π := by
      rw [← freqT]
      ring
    rw [B,he,sin_add_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact sine_est (by linarith) (by linarith) hp.le
  have hu : (n:ℝ)*T ≤ u := by nlinarith [Tpos]
  have h := mul_le_mul (exp_le_exp.mpr hu) hb (by positivity) (exp_pos _).le
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * rho^n by positivity)
  linarith [rho_scale n]

end

section

variable {p r t : ℝ} {x : State} {q : Hist}

theorem Arc.increasing (hq : Arc 1 initial q r) :
    MonotoneOn (fun s => (q s).1.1) (Icc 0 r) := by
  apply rising
  intro s hs
  exact ⟨_,hq.du hs, zero_le_one.trans (hq.fast hs).1⟩

theorem Arc.elapsed (hq : Arc 1 initial q r) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ r)
    (hab : a ≤ b) : b-a ≤ (q b).1.1 - (q a).1.1 := by
  have he := gain (f := fun s => (q s).1.1) (f' := fun s => (q s).1.2)
    hab (fun _ hs => hq.du (Icc_subset_Icc ha hb hs))
    (fun _ hs => (hq.fast (Icc_subset_Icc ha hb hs)).1)
  simpa using he

theorem Arc.interior_time (hq : Arc 1 initial q r) (n : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ r) (hab : a ≤ b)
    (hl : n*T + rho^n*T/4 ≤ (q a).1.1)
    (hu : (q b).1.1 ≤ n*T + T - rho^n*T/4) :
    b-a ≤ 2*rho^n*T := by
  have hs : Icc a b ⊆ Icc 0 r := Icc_subset_Icc ha hb
  have h₁ := hs (left_mem_Icc.mpr hab)
  have h₂ := hs (right_mem_Icc.mpr hab)
  have hp := pow_pos rho_pos n
  have hspeed (s : ℝ) (hst : s ∈ Icc a b) : 1 ≤ 2*rho^n * (q s).1.2 :=
    (high_speed n (hl.trans (hq.increasing h₁ (hs hst) hst.1))
      ((hq.increasing (hs hst) h₂ hst.2).trans hu)).trans
        (mul_le_mul_of_nonneg_left (hq.fast (hs hst)).2 (by positivity))
  have e := gain (f := fun s => 2*rho^n * (q s).1.1) (f' := fun s => 2*rho^n * (q s).1.2)
    hab (fun _ ht => (hq.du (hs ht)).const_mul _) hspeed
  have hdiff : (q b).1.1 - (q a).1.1 ≤ T := by nlinarith [Tpos]
  linarith [mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 2*rho^n by positivity)]

end

section

variable {p r t : ℝ} {x : State} {q : Hist}

theorem Arc.level (hq : Arc 1 initial q r) {a b y : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ r) (hab : a ≤ b)
    (hl : (q a).1.1 ≤ y) (hu : y ≤ (q b).1.1) :
    ∃ s ∈ Icc a b, (q s).1.1 = y :=
  intermediate_value_Icc hab (hq.cont.fst.fst.mono (Icc_subset_Icc ha hb))
    (show y ∈ Icc (q a).1.1 (q b).1.1 from ⟨hl,hu⟩)

theorem Arc.cell_time (hq : Arc 1 initial q r) (n : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ r) (hab : a ≤ b)
    (hl : (q a).1.1 = n*T) (hu : (q b).1.1 ≤ n*T+T) : b-a ≤ 3*T*rho^n := by
  have hp := pow_pos rho_pos n
  have hp₁ : rho^n ≤ 1 := pow_le_one₀ rho_pos.le rho_small.le
  have hd := mul_pos hp Tpos
  by_cases hx : (q b).1.1 ≤ n*T + rho^n*T/4
  · linarith [hq.elapsed ha hb hab]
  obtain ⟨u,⟨hau,hub⟩,he⟩ := hq.level ha hb hab (by linarith : (q a).1.1 ≤ n*T + rho^n*T/4)
    (not_le.mp hx).le
  have htime := hq.elapsed ha (hub.trans hb) hau
  by_cases hy : (q b).1.1 ≤ n*T + T - rho^n*T/4
  · linarith [hq.interior_time n (ha.trans hau) hb hub he.ge hy]
  have hfit : (q u).1.1 ≤ n*T + T - rho^n*T/4 := by nlinarith [Tpos]
  obtain ⟨v,⟨huv,hvb⟩,he'⟩ := hq.level (ha.trans hau) hb hub hfit (not_le.mp hy).le
  linarith [hq.interior_time n (ha.trans hau) (hvb.trans hb) huv he.ge he'.le,
    hq.elapsed ((ha.trans hau).trans huv) hb hvb]

end

section

variable {p r t : ℝ} {x : State} {q : Hist}

theorem Arc.time_bound (hq : Arc 1 initial q r) (n : ℕ) :
    ∀ t ∈ Icc 0 r, (q t).1.1 ≤ n*T → t*(1-rho) ≤ 3*T*(1-rho^n) := by
  have hzero : (q 0).1.1 = 0 := by rw [hq.1]; rfl
  have hr := sub_pos.mpr rho_small
  induction n with
  | zero =>
    intro s hs he
    have h := hq.elapsed le_rfl hs.2 hs.1
    rw [hzero] at h
    simp at he
    have e : s = 0 := by linarith [hs.1]
    simp [e]
  | succ n ih =>
    intro s hs he
    rw [Nat.cast_succ, add_mul,one_mul] at he
    rw [pow_succ]
    by_cases hh : (q s).1.1 ≤ n*T
    · have hp := mul_nonneg (mul_nonneg Tpos.le (pow_pos rho_pos n).le) hr.le
      linarith [ih s hs hh]
    have h0 : (q 0).1.1 ≤ n*T := by rw [hzero]; exact mul_nonneg (by positivity) Tpos.le
    obtain ⟨u,hu,heq⟩ := hq.level le_rfl hs.2 hs.1 h0 (not_le.mp hh).le
    have htime := hq.cell_time n hu.1 hs.2 hu.2 heq he
    have hi := ih u ⟨hu.1,hu.2.trans hs.2⟩ heq.le
    linarith [mul_le_mul_of_nonneg_right htime hr.le]

theorem bad_origin : Bad 0 0 := by
  have hr := sub_pos.mpr rho_small
  let L := 3*T/(1-rho) + 1
  have ht := Tpos
  have hL : 0 < L := by unfold L; positivity
  refine ⟨1,0,1,0, by norm_num [twiceH,B],L,hL,?_⟩
  rintro ⟨q,h₀,hq⟩
  have h : Arc 1 initial q L := ⟨h₀,hq⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((q L).1.1 / T)
  have htime := h.time_bound n L (right_mem_Icc.mpr hL.le) ((div_lt_iff₀ ht).mp hn).le
  have e : L*(1-rho) = 3*T+(1-rho) := by
    unfold L
    rw [add_mul,div_mul_cancel₀ _ hr.ne',one_mul]
  linarith [mul_pos ht (pow_pos rho_pos n)]

end

section

variable {p r t : ℝ} {x : State} {q : Hist}

-- Whenever v > 0 and I < E, the same holds throughout the preceding
-- arc. A last nonpositive velocity would have v = 0 and hence I ≥ E.
theorem Arc.I_incr (hq : Arc p x q r) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ r)
    (hv : ∀ s ∈ Icc a b, 0 ≤ (q s).1.2) : MonotoneOn (fun s => I p (q s)) (Icc a b) := by
  refine rising fun s hs => ⟨_,hq.dI (Icc_subset_Icc ha hb hs), ?_⟩
  have := hv s hs
  positivity

theorem Arc.forward (hq : Arc p x q r) (ht : t ∈ Icc 0 r)
    (hv : 0 < (q t).1.2) (hi : I p (q t) < E p x) :
    ∀ u ∈ Icc 0 t, 0 < (q u).1.2 := by
  intro u hu
  by_contra! h
  have hcv := hq.cont.fst.snd.mono (Icc_subset_Icc (le_refl 0) ht.2)
  have hcomp := hcv.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
  obtain ⟨d,⟨⟨hd,hdv⟩,hmax⟩⟩ := hcomp.exists_isGreatest ⟨u,hu,h⟩
  change (q d).1.2 ≤ 0 at hdv
  have hd' : (q d).1.2 = 0 := by
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc hd.2
      (hcv.mono (Icc_subset_Icc hd.1 le_rfl))
      (show (0:ℝ) ∈ Icc (q d).1.2 (q t).1.2 from ⟨hdv,hv.le⟩)
    dsimp only at he
    have he' := hmax (show s ∈ _ from ⟨⟨hd.1.trans hs.1,hs.2⟩,he.le⟩)
    rwa [le_antisymm he' hs.1] at he
  have hpos : ∀ s ∈ Icc d t, 0 ≤ (q s).1.2 := by
    intro s hs
    by_contra! he
    have he' := hmax (show s ∈ _ from ⟨⟨hd.1.trans hs.1,hs.2⟩,he.le⟩)
    rw [le_antisymm he' hs.1,hd'] at he
    exact lt_irrefl _ he
  have hle : I p (q d) ≤ I p (q t) := hq.I_incr hd.1 ht.2 hpos
    (left_mem_Icc.mpr hd.2) (right_mem_Icc.mpr hd.2) hd.2
  have he := hq.energy (show d ∈ Icc 0 r from ⟨hd.1,hd.2.trans ht.2⟩)
  rw [E,hd'] at he
  nlinarith [mul_nonneg (sq_nonneg (W p (q d).1.1)) (sq_nonneg (B (q d).1.1))]

end

section

variable {p r t : ℝ} {x : State} {q : Hist}

-- To control the oscillator use the mixed term D = cos(z) Q w. The
-- derivative of I bounds Q², and that of D supplies the missing w².
noncomputable def D (p : ℝ) (x : State) :=
  cos x.2.1 * Q p x * x.2.2

noncomputable def H (p : ℝ) (x : State) :=
  (1-2*sin x.2.1^2)*x.2.2^2 - cos x.2.1^2 * Q p x^2

noncomputable def Lyap (p k m : ℝ) (x : State) :=
  m*I p x + k*B x.1.1^2 * D p x

noncomputable def rate (p k m : ℝ) (x : State) :=
  m*(2*x.1.2*Q p x^2) + k*(2*B x.1.1 * (cos (freq*x.1.1)*(freq*x.1.2))) * D p x +
    k*B x.1.1^2 * (x.1.2*D p x + W p x.1.1 * H p x)

theorem Arc.dD (hq : Arc p x q r) (ht : t ∈ Icc 0 r) :
    HasDerivAt (fun s => D p (q s))
      ((q t).1.2 * D p (q t) + W p (q t).1.1 * H p (q t)) t := by
  convert (((hq.dz ht).cos.mul (hq.dQ ht)).mul (hq.dw ht)) using 1
  all_goals first | rfl | skip
  simp only [D,H,Q,field,Pi.mul_apply]
  linear_combination -W p (q t).1.1*(q t).2.2^2 * sin_sq_add_cos_sq (q t).2.1

theorem Arc.dLyap (hq : Arc p x q r) (ht : t ∈ Icc 0 r) (k m : ℝ) :
    HasDerivAt (fun s => Lyap p k m (q s)) (rate p k m (q t)) t := by
  convert ((hq.dI ht).const_mul m).add
    ((((hq.dB ht).pow 2).const_mul k).mul (hq.dD ht)) using 1
  all_goals first | rfl | (simp only [rate,Pi.pow_apply]; ring)

noncomputable def prim (u : ℝ) := u/2-sin (2*(freq*u))/(4*freq)

theorem prim_deriv (u : ℝ) : HasDerivAt prim (B u ^ 2) u := by
  have hi := hasDerivAt_id' u
  have hc := ((((hi.const_mul freq).const_mul 2).sin).div_const (4*freq))
  convert (hi.div_const 2).sub hc using 1
  all_goals first | rfl | skip
  have hf := freqpos
  rw [B,cos_two_mul']
  field_simp
  nlinarith [sin_sq_add_cos_sq (freq*u)]

end

section

noncomputable def coeff (x : State) :=
  (2*freq*cos (freq*x.1.1) + B x.1.1)*cos x.2.1

noncomputable def mass (d k : ℝ) := k*(1+2*d) + k^2*(2*freq+1)^2 + 1

theorem coeff_sq (x : State) : coeff x ^ 2 ≤ (2*freq+1)^2 := by
  have h := freqpos
  have h₁ : |2*freq*cos (freq*x.1.1)| ≤ 2*freq := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*freq)]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  have h₂ : |coeff x| ≤ 2*freq+1 := by
    rw [coeff,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      ((abs_add_le _ _).trans (add_le_add h₁ (B_abs _)))
  nlinarith [(abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem H_bound (p d : ℝ) (x : State) (hw : x.2.2^2 ≤ d*W p x.1.1^2) :
    x.2.2^2 - (1+2*d)*Q p x^2 ≤ H p x := by
  have h₁ := mul_le_mul_of_nonneg_right hw (sq_nonneg (sin x.2.1))
  have h₂ := mul_le_mul_of_nonneg_right
    (show cos x.2.1^2 ≤ 1 by nlinarith [sin_sq_add_cos_sq x.2.1]) (sq_nonneg (Q p x))
  unfold H Q at *
  linarith

theorem rate_split (p k m : ℝ) (x : State) :
    rate p k m x = x.1.2 * (2*m*Q p x^2 + k * coeff x * Q p x * (B x.1.1*x.2.2)) +
    k*W p x.1.1 * B x.1.1^2 * H p x := by
  unfold rate coeff D
  ring

theorem mixed (p k : ℝ) (x : State) :
    -(k^2*(2*freq+1)^2 * Q p x^2 + B x.1.1^2 * x.2.2^2) ≤
      2 * (k * coeff x * Q p x * (B x.1.1*x.2.2)) := by
  have h := mul_le_mul_of_nonneg_right (coeff_sq x)
    (show 0 ≤ k^2*Q p x^2 by positivity)
  linarith [sq_nonneg (k*coeff x*Q p x + B x.1.1*x.2.2)]

end

section

-- Combine the two derivatives with a periodic weight B². It cancels
-- the difficulty near the zeros of B, where v can be small relative to W.
theorem rate_lower (p d k : ℝ) (x : State) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hv : 0 ≤ x.1.2) (hu : x.1.2 ≤ k*W p x.1.1)
    (hb : W p x.1.1*B x.1.1^2 ≤ x.1.2) (hw : x.2.2^2 ≤ d*W p x.1.1^2) :
    x.1.2*B x.1.1^2*I p x ≤ 2*rate p k (mass d k) x := by
  have hA := W_nonneg p x.1.1
  have h₁ := mul_le_mul_of_nonneg_left (H_bound p d x hw)
    (show 0 ≤ k*W p x.1.1*B x.1.1^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hu (show 0 ≤ B x.1.1^2*x.2.2^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hb (show 0 ≤ k*(1+2*d)*Q p x^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (mixed p k x) hv
  have h₅ := mul_le_mul_of_nonneg_right (B_sq x.1.1)
    (show 0 ≤ x.1.2*Q p x^2 by positivity)
  have h₆ : 0 ≤ x.1.2*(2*k*(1+2*d)+3*k^2*(2*freq+1)^2+3)*Q p x^2 := by
    positivity
  rw [rate_split]
  unfold I mass
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem Lyap_upper (p d k : ℝ) (x : State) (hk : 0 ≤ k) :
    Lyap p k (mass d k) x ≤ (mass d k + k)*I p x := by
  have h₁ : D p x ≤ I p x := by
    have h := mul_le_mul_of_nonneg_right
      (show cos x.2.1^2 ≤ 1 by nlinarith [sin_sq_add_cos_sq x.2.1]) (sq_nonneg (Q p x))
    unfold D I
    nlinarith [sq_nonneg (cos x.2.1 * Q p x - x.2.2),sq_nonneg (Q p x),sq_nonneg x.2.2]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ k*B x.1.1^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (B_sq x.1.1) (mul_nonneg hk (I_nonneg p x))
  unfold Lyap
  linarith

end

section

theorem good_speed {p d : ℝ} {x : State}
    (hv : 0 ≤ x.1.2) (hi : I p x ≤ E p x) (hd : 0 ≤ d)
    (he : E p x ≤ d * W p x.1.1^2) :
    x.1.2 ≤ (d+2)*W p x.1.1 ∧ W p x.1.1*B x.1.1^2 ≤ x.1.2 ∧
    x.2.2^2 ≤ d * W p x.1.1^2 := by
  have he' : x.1.2^2 + I p x - W p x.1.1^2*B x.1.1^2 = E p x := rfl
  have ha := W_nonneg p x.1.1
  have hb := B_sq x.1.1
  have hc := mul_le_mul_of_nonneg_left hb (sq_nonneg (W p x.1.1))
  refine ⟨?_,?_,?_⟩
  · have h₁ : x.1.2^2 ≤ (d+1)*W p x.1.1^2 := by linarith [I_nonneg p x]
    have h₂ := mul_le_mul_of_nonneg_right
      (show d+1 ≤ (d+2)^2 by nlinarith) (sq_nonneg (W p x.1.1))
    nlinarith [mul_nonneg (by linarith : 0 ≤ d+2) ha]
  · have h₁ := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ W p x.1.1^2*B x.1.1^2 by positivity)
    nlinarith
  · exact (le_add_of_nonneg_right (sq_nonneg (Q p x))).trans (hi.trans he)

-- The lower bound integrates against B(u)² du, whose primitive grows
-- linearly. If I starts positive, bounded transverse energy thus bounds u.
noncomputable def modifiedEnergy (p d J : ℝ) (x : State) :=
  2 * Lyap p (d+2) (mass d (d+2)) x - J * prim x.1.1

theorem Arc.modifiedEnergy_step {p r d t J : ℝ} {x : State} {q : Hist}
    (hq : Arc p x q r) (ht : t ∈ Icc 0 r) (hd : 0 ≤ d)
    (hv : 0 ≤ (q t).1.2) (hi : I p (q t) ≤ E p x) (hj : J ≤ I p (q t))
    (he : E p x ≤ d * W p (q t).1.1 ^ 2) :
    ∃ y, HasDerivAt (fun s => modifiedEnergy p d J (q s)) y t ∧ 0 ≤ y := by
  rw [← hq.energy ht] at hi he
  obtain ⟨h₁,h₂,h₃⟩ := good_speed hv hi hd he
  have hr := rate_lower p d (d+2) (q t) hd (by positivity) hv h₁ h₂ h₃
  have hb := mul_le_mul_of_nonneg_left hj
    (show 0 ≤ (q t).1.2*B (q t).1.1^2 by positivity)
  have hl := hq.dLyap ht (d+2) (mass d (d+2))
  refine ⟨_, (hl.const_mul 2).sub (((prim_deriv _).comp t (hq.du ht)).const_mul J), ?_⟩
  linarith only [hr,hb]

end

section

variable {p r t : ℝ} {x : State} {q : Hist}

theorem Arc.growth (hq : Arc p x q r) (ht : t ∈ Icc 0 r)
    {d : ℝ} (hd : 0 ≤ d) (he : E p x ≤ d*W p x.1.1^2)
    (hv : 0 < (q t).1.2) (hi : I p (q t) < E p x) :
    modifiedEnergy p d (I p x) x ≤ modifiedEnergy p d (I p x) (q t) := by
  have hf := hq.forward ht hv hi
  have h₀ := left_mem_Icc.mpr ht.1
  have ht' := right_mem_Icc.mpr ht.1
  have hI := hq.I_incr le_rfl ht.2 (fun s hs => (hf s hs).le)
  have hU : MonotoneOn (fun s => (q s).1.1) (Icc 0 t) := by
    apply rising
    intro s hs
    exact ⟨_,hq.du (Icc_subset_Icc le_rfl ht.2 hs), (hf s hs).le⟩
  have hm : MonotoneOn (fun s => modifiedEnergy p d (I p x) (q s)) (Icc 0 t) := by
    apply rising
    intro s hs
    have huv : x.1.1 ≤ (q s).1.1 := by simpa [hq.1] using hU h₀ hs hs.1
    have hij : I p x ≤ I p (q s) := by simpa [hq.1] using hI h₀ hs hs.1
    have hiy : I p (q s) ≤ E p x := (hI hs ht' hs.2).trans hi.le
    have hwy := pow_le_pow_left₀ (W_nonneg p _) (W_mon p huv) 2
    exact hq.modifiedEnergy_step (Icc_subset_Icc le_rfl ht.2 hs) hd (hf s hs).le hiy hij
      (he.trans (mul_le_mul_of_nonneg_left hwy hd))
  simpa [hq.1] using hm h₀ ht' ht.1

theorem prim_lower (u : ℝ) : u/2-1/(4*freq) ≤ prim u := by
  have hf := freqpos
  exact sub_le_sub_left (div_le_div_of_nonneg_right (sin_le_one _) (by positivity)) _

end

section

def Threshold (p : ℝ) (x : State) (K : ℝ) :=
  ∀ {r t : ℝ} {q : Hist}, Arc p x q r → t ∈ Icc 0 r →
    0 < (q t).1.2 → I p (q t) < E p x → (q t).1.1 ≤ K

theorem threshold {p : ℝ} {x : State} (hp : p ≠ 0) (hx : sin x.2.1 ≠ 0) :
    ∃ K, Threshold p x K := by
  have hW : 0 < W p x.1.1 := mul_pos (abs_pos.mpr hp) (exp_pos _)
  have hQ : Q p x ≠ 0 := mul_ne_zero hW.ne' hx
  have hI : 0 < I p x := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hQ)
  let d := |E p x| / (W p x.1.1)^2
  have hd : 0 ≤ d := by unfold d; positivity
  have he : E p x ≤ d * W p x.1.1^2 := by
    rw [show d = |E p x| / (W p x.1.1)^2 from rfl,div_mul_cancel₀ _ (by positivity)]
    exact le_abs_self _
  let k := d+2
  let l := (mass d k + k)*E p x
  let j := I p x
  let c := modifiedEnergy p d j x
  refine ⟨(4*l - 2*c + 2*j*(1/(4*freq)))/j, ?_⟩
  intro r t q hq ht hv hi
  have hb : c ≤ 2*Lyap p k (mass d k) (q t) - j*prim (q t).1.1 :=
    hq.growth ht hd he hv hi
  have hk : 0 ≤ k := by unfold k; linarith
  have hm : 0 ≤ mass d k + k := by unfold mass; positivity
  have hu : Lyap p k (mass d k) (q t) ≤ l := (Lyap_upper p d k _ hk).trans
    (mul_le_mul_of_nonneg_left hi.le hm)
  have hj : 0 < j := hI
  rw [le_div_iff₀ hj]
  linarith only [hb,hu,mul_le_mul_of_nonneg_left (prim_lower (q t).1.1) hj.le]

theorem lattice_B (n : ℕ) : B (n*T) = 0 := by
  rw [B,mul_left_comm,freqT,sin_nat_mul_pi]

theorem slow_near_lattice (n : ℕ) {u : ℝ} (hu : u ≤ n*T) :
    |B u| ≤ freq*(n*T-u) := by
  have h := Real.abs_sin_sub_sin_le (freq*(n*T)) (freq*u)
  rw [show sin (freq*(n*T)) = 0 from lattice_B n, zero_sub, abs_neg, ← mul_sub,
    abs_of_nonneg (mul_nonneg freqpos.le (sub_nonneg.mpr hu))] at h
  exact h

end

section

variable {p r t : ℝ} {x : State} {q : Hist}

noncomputable def bound (p : ℝ) (x : State) (R : ℝ) := √(|E p x| + W p R ^ 2)

theorem Arc.bounded_speed (hq : Arc p x q r) (ht : t ∈ Icc 0 r)
    {R : ℝ} (hu : (q t).1.1 ≤ R) :
    |(q t).1.2| ≤ bound p x R ∧ |(q t).2.2| ≤ bound p x R := by
  have he := hq.energy ht
  have hw := pow_le_pow_left₀ (W_nonneg p _) (W_mon p hu) 2
  have hb := mul_le_of_le_one_right (sq_nonneg (W p (q t).1.1)) (B_sq (q t).1.1)
  have hi : (q t).1.2^2 + (q t).2.2^2 ≤ |E p x| + W p R ^ 2 := by
    rw [E,I] at he
    linarith [le_abs_self (E p x),sq_nonneg (Q p (q t))]
  rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_sq_eq_abs]
  exact ⟨Real.sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg _)).trans hi),
    Real.sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg _)).trans hi)⟩

theorem Arc.slow (hq : Arc p x q r) (ht : t ∈ Icc 0 r)
    {K : ℝ} (hK : Threshold p x K) (n : ℕ) (hn : K+1 ≤ n*T) (hu : (q t).1.1 ≤ n*T) :
    (q t).1.2 ≤ (bound p x (n*T) + W p (n*T)*freq)*(n*T - (q t).1.1) := by
  have hr := sub_nonneg.mpr hu
  have hm := mul_nonneg (W_nonneg p (n*T)) freqpos.le
  have hc : 0 ≤ bound p x (n*T) := Real.sqrt_nonneg _
  by_cases hl : (q t).1.1 ≤ K
  · have hv := (le_abs_self _).trans (hq.bounded_speed ht hu).1
    exact hv.trans ((le_mul_of_one_le_right hc (by linarith : 1 ≤ n*T - (q t).1.1)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hm) hr))
  by_cases hv : 0 < (q t).1.2
  · have hi : E p x ≤ I p (q t) := le_of_not_gt fun h => hl (hK hq ht hv h)
    have he := hq.energy ht
    rw [E] at he
    have hw := W_nonneg p (q t).1.1
    have h₁ : (q t).1.2 ≤ W p (q t).1.1 * |B (q t).1.1| := by
      have h₂ : (q t).1.2^2 ≤ (W p (q t).1.1 * |B (q t).1.1|)^2 := by
        rw [mul_pow,sq_abs]
        linarith
      nlinarith [mul_nonneg hw (abs_nonneg (B (q t).1.1))]
    have h₂ := mul_le_mul (W_mon p hu) (slow_near_lattice n hu) (abs_nonneg _) (W_nonneg p _)
    rw [← mul_assoc] at h₂
    exact (h₁.trans h₂).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) hr)
  · exact (le_of_not_gt hv).trans (mul_nonneg (add_nonneg hc hm) hr)

end

section

variable {p r t : ℝ} {x : State} {q : Hist}

-- Above that bound every positive v satisfies v ≤ W |B|. An exponential
-- comparison then prevents crossing the next zero of B in finite time.
theorem Arc.no_crossing (hq : Arc p x q r) (ht : t ∈ Icc 0 r)
    {K : ℝ} (hK : Threshold p x K) (n : ℕ) (hn : K+1 ≤ n*T) (hx : x.1.1 < n*T) :
    (q t).1.1 < n*T := by
  by_contra! he
  have hc := hq.cont.fst.fst.upperSemicontinuousOn.isCompact_inter_preimage_Ici
    isCompact_Icc (n*T)
  obtain ⟨d,⟨⟨hd,hdu⟩,hmin⟩⟩ := hc.exists_isLeast ⟨t,ht,he⟩
  change n*T ≤ (q d).1.1 at hdu
  let k := bound p x (n*T) + W p (n*T)*freq
  have hr : MonotoneOn (fun s => exp (k*s) * (n*T-(q s).1.1)) (Icc 0 d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · have hu := hq.cont.fst.fst.mono (Icc_subset_Icc le_rfl hd.2)
      have hce : ContinuousOn (fun s : ℝ => exp (k*s)) (Icc 0 d) := by fun_prop
      exact hce.mul (continuousOn_const.sub hu)
    · intro s hs
      have hu := (hq.du (Icc_subset_Icc le_rfl hd.2 (interior_subset hs))).differentiableAt
      have hde := ((hasDerivAt_id' s).const_mul k).exp.differentiableAt
      exact (hde.mul (hu.const_sub _)).differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Icc 0 r := ⟨hs.1.le,hs.2.le.trans hd.2⟩
      have hlt : (q s).1.1 ≤ n*T := le_of_not_gt fun h => hs.2.not_ge (hmin ⟨hs',h.le⟩)
      have hslo : (q s).1.2 ≤ k * (n*T - (q s).1.1) := hq.slow hs' hK n hn hlt
      have hh := (((hasDerivAt_id' s).const_mul k).exp).mul ((hq.du hs').const_sub (n*T))
      have hh' : HasDerivAt (fun v => exp (k*v)*(n*T-(q v).1.1))
          (exp (k*s)*(k*(n*T-(q s).1.1)-(q s).1.2)) s := by
        convert hh using 1
        all_goals first | rfl | ring
      rw [hh'.deriv]
      exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr hslo)
  have e := hr (left_mem_Icc.mpr hd.1) (right_mem_Icc.mpr hd.1) hd.1
  simp only [hq.1,mul_zero,exp_zero,one_mul] at e
  exact (sub_pos.mpr hx).not_ge (e.trans (mul_nonpos_of_nonneg_of_nonpos
    (exp_pos _).le (sub_nonpos.mpr hdu)))

end

section

theorem speed_bound {x : State} (hx : sin x.2.1 ≠ 0) (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} {q : Hist}, Arc p x q r →
      ∀ t ∈ Icc 0 r, |(q t).1.2| ≤ C ∧ |(q t).2.2| ≤ C := by
  by_cases hp : p = 0
  · subst p
    refine ⟨bound 0 x 0, Real.sqrt_nonneg _, ?_⟩
    intro r q hq t ht
    simpa [bound,W] using hq.bounded_speed ht le_rfl
  · obtain ⟨K,hK⟩ := threshold hp hx
    obtain ⟨n,hn⟩ := exists_nat_gt (max (K+1) x.1.1 / T)
    have hh := max_lt_iff.mp ((div_lt_iff₀ Tpos).mp hn)
    refine ⟨bound p x (n*T), Real.sqrt_nonneg _, ?_⟩
    intro r q hq t ht
    exact hq.bounded_speed ht (hq.no_crossing ht hK n hh.1.le hh.2).le

theorem position_bound {u v : ℝ → ℝ} {r L C : ℝ} (hr : r ∈ Icc 0 L) (hC : 0 ≤ C)
    (hu : ∀ t ∈ Icc 0 r, HasDerivAt u (v t) t) (hv : ∀ t ∈ Icc 0 r, |v t| ≤ C) :
    ‖u r‖ ≤ ‖u 0‖ + C*L := by
  have h := (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := v) (C := C) (fun _ hs => (hu _ hs).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hv t ht)
    (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1)
  rw [sub_zero,Real.norm_of_nonneg hr.1] at h
  linarith [norm_le_norm_sub_add (u r) (u 0), mul_le_mul_of_nonneg_left hr.2 hC]

end

section

theorem off_axis (p : ℝ) (x : State) (hx : sin x.2.1 ≠ 0) (L : ℝ) (hL : 0 < L) :
    ExistsTo p x L := by
  obtain ⟨C,hC,h⟩ := speed_bound hx p
  let M := max (max (‖x.1.1‖ + C*L) C) (max (‖x.2.1‖ + C*L) C)
  have hbound : ∀ r ∈ Icc 0 L, ∀ q : Hist, Arc p x q r → ‖q r‖ ≤ M := by
    intro r hr q hq
    have h₁ := position_bound (u := fun t => (q t).1.1) (v := fun t => (q t).1.2)
      hr hC (fun _ ht => hq.du ht) (fun t ht => (h hq t ht).1)
    have h₂ := position_bound (u := fun t => (q t).2.1) (v := fun t => (q t).2.2)
      hr hC (fun _ ht => hq.dz ht) (fun t ht => (h hq t ht).2)
    rw [hq.1] at h₁ h₂
    have h₃ := h hq r (right_mem_Icc.mpr hr.1)
    simp only [Prod.norm_def,Real.norm_eq_abs,M] at h₁ h₂ ⊢
    exact max_le_max (max_le_max h₁ h₃.1) (max_le_max h₂ h₃.2)
  exact continue_ode (field_smooth p) x hL hbound

theorem not_open : ¬ IsOpen {q : ℝ × ℝ | Bad q.1 q.2} := by
  intro ho
  have hv : ContinuousAt (fun z : ℝ => ((0:ℝ),z)) 0 := by fun_prop
  have he : ∀ᶠ z in 𝓝 (0:ℝ), Bad 0 z :=
    hv.eventually (ho.mem_nhds (show ((0:ℝ),(0:ℝ)) ∈ _ from bad_origin))
  obtain ⟨z,hz,hz',h⟩ := (eventually_mem_nhdsWithin.and
    (((gt_mem_nhds pi_pos).and he).filter_mono nhdsWithin_le_nhds)).exists
      (f := 𝓝[>] (0:ℝ))
  obtain ⟨v,X,p,w,_,L,hL,hbad⟩ := h
  exact hbad (off_axis p ((0,v),(z,w)) (sin_pos_of_pos_of_lt_pi hz hz').ne' L hL)

end

theorem descends : Descends := by
  constructor
  · intro m n
    have e : exp T = 3+2*√2 := exp_log (by positivity)
    have e' : exp (-T) = 3-2*√2 := by
      rw [exp_neg,e]
      apply inv_eq_of_mul_eq_one_right
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [e,e']
    push_cast
    constructor <;> linear_combination -2*(n:ℝ)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  · intro X p u v z w
    have e : W (exp (-T)*p) (u+T) = W p u := by
      rw [W,W,abs_mul,abs_of_pos (exp_pos _),exp_add,exp_neg]
      have he := (exp_pos T).ne'
      field_simp
    have hb : B (u+T) = -B u := by rw [B,B,mul_add,freqT,sin_add_pi]
    simp only [twiceH,e,hb,neg_sq]
    rw [exp_neg]
    have he := (exp_pos T).ne'
    field_simp

end OMA.S_mo_470574

open OMA.S_mo_470574

theorem OMA.solution : type_of% @OMA.S_mo_470574.main :=
  ⟨descends,bad_origin, off_axis, not_open⟩
