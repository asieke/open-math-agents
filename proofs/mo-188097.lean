import OMAStatements.S_mo_188097

/-!
Hugo Chapdelaine suggests separating one coordinate at a time. The
difficulty with this for meromorphic families is that there need not be
a common regular parameter on a whole coordinate line. We first get a
local expansion on an interval using Baire category in parameter space,
then use meromorphic uniqueness and connectedness to move along the line.
Interpolation by values instead of derivatives keeps all coefficients
meromorphic, including at collisions of exponents.
-/

open OMA.S_mo_188097 Filter Set Topology
namespace WeightedODE
noncomputable section

private lemma residual_of_cd {p : ℂ → Prop} (h : ∀ᶠ s in codiscrete ℂ, p s) :
    ∀ᶠ s in residual ℂ, p s := by
  refine mem_residual.mpr ⟨{s | p s}, Subset.rfl, (mem_codiscrete'.mp h).1.isGδ, ?_⟩
  intro x
  have h' := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp h x (mem_univ _)
  simp only [compl_univ, union_empty] at h'
  rw [mem_closure_iff_nhds]
  intro U hU
  exact Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hU) h')

/-- Equality for a nonmeagre set of parameters suffices in one complex variable. -/
private lemma extend_eq {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (he : ∃ᶠ s in residual ℂ, f s = g s) : ∀ᶠ s in codiscrete ℂ, f s = g s := by
  have hm : MeromorphicOn (f - g) univ := fun x _ => hf.sub hg x
  have htop (x : ℂ) : meromorphicOrderAt (f - g) x = ⊤ := by
    by_contra hn
    have h := hm.eventually_codiscreteWithin_apply_ne_zero (fun y hy =>
      hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ x) hy hn)
    exact he ((residual_of_cd h).mono fun s hs hz => hs (sub_eq_zero.mpr hz))
  apply mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr
  intro x _
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp (htop x)] with z hz
  exact Or.inl (sub_eq_zero.mp hz)

/-- Obtain one interval with a nonmeagre family of solutions. -/
private lemma patch {P : ℂ → ℝ → Prop} {x : ℝ} (hx : 0 < x)
    (h : ∀ᶠ s in codiscrete ℂ, ∀ᶠ y in 𝓝 x, P s y) :
    ∃ U : Set ℝ, IsOpen U ∧ IsPreconnected U ∧ x ∈ U ∧ U ⊆ Ioi 0 ∧
      ∃ᶠ s in residual ℂ, ∀ y ∈ U, P s y := by
  let U (n : ℕ) := Metric.ball x (1 / ((n:ℝ)+1)) ∩ Ioi 0
  have he : ∃ n, ∃ᶠ s in residual ℂ, ∀ y ∈ U n, P s y := by
    by_contra! hbad
    have hh : ∀ᶠ s in residual ℂ, ∀ n, ¬ ∀ y ∈ U n, P s y := by
      apply eventually_countable_forall.mpr
      intro n
      filter_upwards [hbad n] with z hz
      obtain ⟨t, ht, hnt⟩ := hz
      exact fun hsol => hnt (hsol t ht)
    obtain ⟨s, hs, hn⟩ := (dense_of_mem_residual ((residual_of_cd h).and hh)).nonempty
    obtain ⟨r, hr, hw⟩ := Metric.eventually_nhds_iff.mp hs
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hr
    exact hn n fun y hy => hw (lt_trans (Metric.mem_ball.mp hy.1) hn')
  obtain ⟨n, hn⟩ := he
  exact ⟨U n, Metric.isOpen_ball.inter isOpen_Ioi,
    ((convex_ball x _).inter (convex_Ioi _)).isPreconnected,
    ⟨Metric.mem_ball_self (by positivity), hx⟩, inter_subset_right, hn⟩

private lemma first_integral {a b : ℂ} {u : ℝ → ℂ} {U : Set ℝ}
    (hab : a + b = 1) (ho : IsOpen U) (hc : IsPreconnected U)
    (hp : U ⊆ Ioi 0) (hu : ∀ x ∈ U, EquationAt a u x)
    {r : ℝ} (hr : r ∈ U) :
    ∃ C : ℂ, ∀ t ∈ U, (t : ℂ) * deriv u t - b * u t = power t a * C := by
  let H (x : ℝ) := Complex.exp (-(a * Real.log x)) * ((x : ℂ) * deriv u x - b * u x)
  have dH : ∀ x ∈ U, HasDerivAt H 0 x := by
    intro x hx
    obtain ⟨h, h', h''⟩ := hu x hx
    have hpos : 0 < x := hp hx
    have hne := Complex.ofReal_ne_zero.mpr hpos.ne'
    have d := (((Real.hasDerivAt_log hpos.ne').ofReal_comp.const_mul a).neg.cexp).mul
      (((hasDerivAt_id' x).ofReal_comp.mul h'.hasDerivAt).sub (h.hasDerivAt.const_mul b))
    apply d.congr_deriv
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.mul_apply, Complex.ofReal_one, Complex.ofReal_inv]
    rw [show b = 1 - a by linear_combination hab]
    field_simp
    linear_combination -Complex.exp (-(a * Real.log x)) * h''
  refine ⟨H r, fun t ht => ?_⟩
  have he : H t = H r := ho.is_const_of_deriv_eq_zero hc
    (fun x hx => (dH x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (dH x hx).deriv) ht hr
  have hh : Complex.exp (-(a * Real.log t)) * ((t : ℂ) * deriv u t - b * u t) = H r := he
  rw [Complex.exp_neg] at hh
  unfold power
  rw [← hh, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

private lemma separated {a : ℂ} {u : ℝ → ℂ} {U : Set ℝ}
    (ha : a ≠ 1 - a) (ho : IsOpen U) (hc : IsPreconnected U)
    (hp : U ⊆ Ioi 0) (hu : ∀ x ∈ U, EquationAt a u x)
    {r : ℝ} (hr : r ∈ U) :
    ∃ A B : ℂ, ∀ t ∈ U, u t = A * power t a + B * power t (1 - a) := by
  let b := 1 - a
  have hab : a + b = 1 := by unfold b; ring
  have hv : ∀ x ∈ U, EquationAt b u x := by
    simpa [EquationAt, b, mul_comm (1 - a) a] using hu
  obtain ⟨C, hC⟩ := first_integral hab ho hc hp hu hr
  obtain ⟨D, hD⟩ := first_integral ((add_comm b a).trans hab) ho hc hp hv hr
  refine ⟨C / (a-b), -D / (a-b), fun t ht => ?_⟩
  have he : (a-b) * u t = C * power t a - D * power t b := by
    linear_combination hC t ht - hD t ht
  have hn : a-b ≠ 0 := sub_ne_zero.mpr ha
  change u t = C / (a-b) * power t a + -D / (a-b) * power t b
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, neg_mul, ← sub_eq_add_neg,
    ← he, mul_div_cancel_left₀ _ hn]

private def L (w : ℤ) (t : ℝ) (s : ℂ) := power t (root w s)
private def R (w : ℤ) (t : ℝ) (s : ℂ) := power t (1 - root w s)
private def den (w : ℤ) (u v : ℝ) (s : ℂ) := L w u s * R w v s - L w v s * R w u s

private lemma dL (w : ℤ) (t : ℝ) : Differentiable ℂ (L w t) := by
  unfold L power root
  fun_prop

private lemma dR (w : ℤ) (t : ℝ) : Differentiable ℂ (R w t) := by
  unfold R power root
  fun_prop

private lemma mL (w : ℤ) (t : ℝ) : Meromorphic (L w t) :=
  fun s => ((dL w t).analyticAt s).meromorphicAt

private lemma mR (w : ℤ) (t : ℝ) : Meromorphic (R w t) :=
  fun s => ((dR w t).analyticAt s).meromorphicAt

private lemma md (w : ℤ) (u v : ℝ) : Meromorphic (den w u v) :=
  ((mL w u).fun_mul (mR w v)).fun_sub ((mL w v).fun_mul (mR w u))

private lemma generic_den (w : ℤ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    ∀ᶠ s in codiscrete ℂ, den w u v s ≠ 0 := by
  have hd : Differentiable ℂ (den w u v) :=
    ((dL w u).mul (dR w v)).sub ((dL w v).mul (dR w u))
  have han : AnalyticOnNhd ℂ (den w u v) univ := fun s _ => hd.analyticAt s
  have h : den w u v ((w:ℂ) / 2) ≠ 0 := by
    simp only [den, L, R, root, sub_self, power, zero_mul, Complex.exp_zero,
      one_mul, sub_zero, ← Complex.ofReal_exp, Real.exp_log hu, Real.exp_log hv]
    exact sub_ne_zero.mpr (Complex.ofReal_injective.ne hne.symm)
  exact han.preimage_zero_mem_codiscreteWithin h (mem_univ _) isConnected_univ

private lemma generic_exp (w : ℤ) : ∀ᶠ s in codiscrete ℂ, root w s ≠ 1 - root w s := by
  filter_upwards [(Set.finite_singleton (((w:ℂ) + 1) / 2)).compl_mem_codiscrete] with z hz
  intro he
  apply hz
  change z = _
  unfold root at he
  linear_combination he / 2

private lemma cramer {a b c d x y u v : ℂ} (h : a * d - c * b ≠ 0)
    (hx : x = u * a + v * b) (hy : y = u * c + v * d) :
    (x * d - y * b) / (a * d - c * b) = u ∧
    (a * y - c * x) / (a * d - c * b) = v := by
  rw [hx, hy]
  constructor <;> apply (div_eq_iff h).mpr <;> ring

private def Rep (w : ℤ) (f : ℝ → ℂ → ℂ) (A B : ℂ → ℂ) (x : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 x, ∀ᶠ s in codiscrete ℂ, f t s = A s * L w t s + B s * R w t s

private lemma next_point {P : ℝ → Prop} {x : ℝ} (h : ∀ᶠ t in 𝓝 x, P t) :
    ∃ t, x < t ∧ P t := by
  obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨x + r/2, by linarith, hP ?_⟩
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
  linarith

private lemma local_rep {w : ℤ} {f : ℝ → ℂ → ℂ} {x : ℝ}
    (hm : ∀ t, 0 < t → Meromorphic (f t)) (hx : 0 < x)
    (h : ∀ᶠ s in codiscrete ℂ, ∀ᶠ t in 𝓝 x,
      EquationAt (root w s) (fun z => f z s) t) :
    ∃ A B, Rep w f A B x := by
  obtain ⟨U, ho, hc, hU, hp, hs⟩ := patch hx h
  obtain ⟨y, hxy, hy⟩ := next_point (P := fun t => t ∈ U) (ho.mem_nhds hU)
  let A := fun s => (f x s * R w y s - f y s * R w x s) / den w x y s
  let B := fun s => (L w x s * f y s - L w y s * f x s) / den w x y s
  have mx := hm x hx
  have my := hm y (hp hy)
  have ma : Meromorphic A :=
    ((mx.fun_mul (mR w y)).fun_sub (my.fun_mul (mR w x))).fun_div (md w x y)
  have mb : Meromorphic B :=
    (((mL w x).fun_mul my).fun_sub ((mL w y).fun_mul mx)).fun_div (md w x y)
  refine ⟨A, B, ?_⟩
  unfold Rep
  filter_upwards [ho.mem_nhds hU] with t ht
  refine extend_eq (hm t (hp ht)) ((ma.fun_mul (mL w t)).fun_add (mb.fun_mul (mR w t))) ?_
  have hg := residual_of_cd ((generic_den w hx (hp hy) hxy.ne).and (generic_exp w))
  refine (hs.and_eventually hg).mono ?_
  rintro s ⟨hsol, hd, ha⟩
  obtain ⟨a, b, hab⟩ := separated ha ho hc hp hsol hU
  have hAB : A s = a ∧ B s = b := cramer hd (hab x hU) (hab y hy)
  rw [hAB.1, hAB.2]
  exact hab t ht

private lemma transfer {w : ℤ} {f : ℝ → ℂ → ℂ} {x y : ℝ} {A B C D : ℂ → ℂ}
    (hx : 0 < x) (h1 : Rep w f A B x) (h2 : Rep w f C D x)
    (h3 : Rep w f C D y) : Rep w f A B y := by
  obtain ⟨z, hxz, hAz, hCz⟩ := next_point (h1.and h2)
  have hcoeff : ∀ᶠ s in codiscrete ℂ, A s = C s ∧ B s = D s := by
    filter_upwards [h1.self_of_nhds, h2.self_of_nhds, hAz, hCz,
      generic_den w hx (hx.trans hxz) hxz.ne] with s ha hc ha' hc' hd
    unfold den at hd
    obtain ⟨hA, hB⟩ := cramer hd ha ha'
    obtain ⟨hC, hD⟩ := cramer hd hc hc'
    exact ⟨hA.symm.trans hC, hB.symm.trans hD⟩
  unfold Rep at *
  filter_upwards [h3] with t ht
  filter_upwards [ht, hcoeff] with s hs h
  rw [h.1, h.2, hs]

private lemma global_rep {w : ℤ} {f : ℝ → ℂ → ℂ}
    (hm : ∀ t, 0 < t → Meromorphic (f t))
    (h : ∀ x, 0 < x → ∀ᶠ s in codiscrete ℂ, ∀ᶠ t in 𝓝 x,
      EquationAt (root w s) (fun z => f z s) t) :
    ∃ A B : ℂ → ℂ, ∀ x, 0 < x → ∀ᶠ s in codiscrete ℂ,
      f x s = A s * L w x s + B s * R w x s := by
  obtain ⟨A, B, h1⟩ := local_rep hm zero_lt_one (h 1 zero_lt_one)
  let P := Rep w f A B
  have step (x : ℝ) (hx : x ∈ Ioi 0) : ∀ᶠ y in 𝓝[Ioi 0] x, P x ↔ P y := by
    obtain ⟨C, D, hCD⟩ := local_rep hm hx (h x hx)
    unfold Rep at hCD
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hCD.eventually_nhds]
      with y hy hCD'
    exact ⟨fun hx' => transfer hx hx' hCD hCD', fun hy' => transfer hy hy' hCD' hCD⟩
  refine ⟨A, B, fun x hx => ?_⟩
  have hiff : P 1 ↔ P x := (isPreconnected_Ioi (a := (0:ℝ))).induction₂
    (fun u v => P u ↔ P v) step (fun _ _ _ _ _ _ => Iff.trans)
      (fun _ _ _ _ => Iff.symm) (mem_Ioi.mpr zero_lt_one) hx
  have hv : Rep w f A B x := hiff.mp h1
  exact hv.self_of_nhds

private def blend (w : ℤ) (x : ℝ) (f g : ℂ) (s : ℂ) : ℂ :=
    (f * (R w 2 s / den w 1 2 s) * L w x s +
     f * (-L w 2 s / den w 1 2 s) * R w x s) +
    (g * (-R w 1 s / den w 1 2 s) * L w x s +
     g * (L w 1 s / den w 1 2 s) * R w x s)

private lemma interpolate {w : ℤ} {f : ℝ → ℂ → ℂ}
    (hm : ∀ t, 0 < t → Meromorphic (f t))
    (h : ∀ x, 0 < x → ∀ᶠ s in codiscrete ℂ, ∀ᶠ t in 𝓝 x,
      EquationAt (root w s) (fun z => f z s) t)
    {x : ℝ} (hx : 0 < x) :
    ∀ᶠ s in codiscrete ℂ, f x s = blend w x (f 1 s) (f 2 s) s := by
  obtain ⟨A, B, hAB⟩ := global_rep hm h
  filter_upwards [hAB 1 zero_lt_one, hAB 2 zero_lt_two, hAB x hx,
      generic_den w zero_lt_one zero_lt_two (by norm_num)] with s h1 h2 ht hd
  unfold den at hd
  obtain ⟨ha, hb⟩ := cramer hd h1 h2
  rw [ht, ← ha, ← hb]
  unfold blend den
  ring

variable {g : ℕ} {w : Fin g → ℤ}
private abbrev Family (g : ℕ) := (Fin g → ℝ) → ℂ → ℂ

private def mono (w : Fin g → ℤ) (S J : Finset (Fin g)) (y : Fin g → ℝ) (s : ℂ) :=
  ∏ j ∈ S, power (y j) (if j ∈ J then root (w j) s else 1 - root (w j) s)

private def Terms (w : Fin g → ℤ) (S : Finset (Fin g)) (f : Family g) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (A : ι → ℂ → ℂ) (J : ι → Finset (Fin g)),
    (∀ i, Meromorphic (A i)) ∧ ∀ y, (∀ j, 0 < y j) →
    ∀ᶠ s in codiscrete ℂ, f y s = ∑ i, A i s * mono w S (J i) y s

variable {f h : Family g} {S : Finset (Fin g)} {j : Fin g}

private lemma Terms.change (ht : Terms w S f)
    (he : ∀ y, (∀ i, 0 < y i) → ∀ᶠ s in codiscrete ℂ, h y s = f y s) : Terms w S h := by
  obtain ⟨ι, _, A, J, hm, hr⟩ := ht
  refine ⟨ι, inferInstance, A, J, hm, fun y hy => ?_⟩
  filter_upwards [he y hy, hr y hy] with s hs hs' using hs.trans hs'

private lemma Terms.add (hf : Terms w S f) (hh : Terms w S h) :
    Terms w S (fun y s => f y s + h y s) := by
  obtain ⟨ι, _, A, J, hm, hr⟩ := hf
  obtain ⟨κ, _, B, K, hn, hs⟩ := hh
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim A B, Sum.elim J K, ?_, fun y hy => ?_⟩
  · rintro (i|i)
    · exact hm i
    · exact hn i
  · filter_upwards [hr y hy, hs y hy] with s he he'
    rw [he, he', Fintype.sum_sum_type]
    rfl

private lemma Terms.lift (hf : Terms w S f) (hj : j ∉ S) {c : ℂ → ℂ}
    (hc : Meromorphic c) (b : Bool) :
    Terms w (insert j S) (fun y s =>
      f y s * c s * (if b then L (w j) (y j) s else R (w j) (y j) s)) := by
  obtain ⟨ι, _, A, J, hm, hr⟩ := hf
  let K (i : ι) := if b then insert j (J i) else (J i).erase j
  refine ⟨ι, inferInstance, fun i s => A i s * c s, K, fun i => (hm i).fun_mul hc, fun y hy => ?_⟩
  filter_upwards [hr y hy] with s hs
  rw [hs, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmono : mono w S (K i) y s = mono w S (J i) y s := by
    unfold mono
    apply Finset.prod_congr rfl
    intro k hk
    have hkj : k ≠ j := by rintro rfl; contradiction
    cases b <;> simp [K, hkj]
  have hstep : mono w (insert j S) (K i) y s =
      (if b then L (w j) (y j) s else R (w j) (y j) s) * mono w S (J i) y s := by
    rw [← hmono]
    unfold mono
    rw [Finset.prod_insert hj]
    cases b <;> simp [K, L, R]
  rw [hstep]
  ring

private lemma Terms.combine (hf : Terms w S f) (hh : Terms w S h) (hj : j ∉ S) :
    Terms w (insert j S) (fun y s => blend (w j) (y j) (f y s) (h y s) s) := by
  have hm := md (w j) 1 2
  exact ((hf.lift hj ((mR _ _).fun_div hm) true).add
    (hf.lift hj ((mL _ _).neg.fun_div hm) false)).add
    ((hh.lift hj ((mR _ _).neg.fun_div hm) true).add
      (hh.lift hj ((mL _ _).fun_div hm) false))

private def chooseY (S : Finset (Fin g)) (z y : Fin g → ℝ) (j : Fin g) :=
  if j ∈ S then y j else z j

private lemma upd_pos {x : Fin g → ℝ} (hx : ∀ i, 0 < x i) (j : Fin g)
    {t : ℝ} (ht : 0 < t) : ∀ i, 0 < Function.update x j t i := by
  intro i
  by_cases h : i = j
  · simpa [h] using ht
  · simpa [h] using hx i

private lemma upd_choose (hj : j ∉ S) (z y : Fin g → ℝ) (t : ℝ) :
    Function.update (chooseY (insert j S) z y) j t =
      chooseY S (Function.update z j t) y := by
  funext i
  by_cases h : i = j
  · simp [h, chooseY, hj]
  · simp [h, chooseY]

private lemma expand (hm : ∀ y, (∀ j, 0 < y j) → Meromorphic (f y))
    (he : ∀ (j : Fin g) y, (∀ i, 0 < y i) → ∀ᶠ s in codiscrete ℂ,
      ∀ᶠ t in 𝓝 (y j), EquationAt (root (w j) s) (fun r => f (Function.update y j r) s) t)
    (S : Finset (Fin g)) (z : Fin g → ℝ) (hz : ∀ i, 0 < z i) :
    Terms w S (fun y => f (chooseY S z y)) := by
  induction S using Finset.induction_on generalizing z with
  | empty =>
    refine ⟨Unit, inferInstance, fun _ => f z, fun _ => ∅, fun _ => hm z hz, fun y _ => ?_⟩
    have hu : chooseY ∅ z y = z := by funext i; simp [chooseY]
    exact Eventually.of_forall fun s => by simp [hu, mono]
  | @insert j S hj ih =>
    have h1 := ih (Function.update z j 1) (upd_pos hz j zero_lt_one)
    have h2 := ih (Function.update z j 2) (upd_pos hz j zero_lt_two)
    apply (h1.combine h2 hj).change
    intro y hy
    let x := chooseY (insert j S) z y
    have hx : ∀ i, 0 < x i := by
      intro i
      unfold x chooseY
      split
      · exact hy _
      · exact hz _
    let φ (t : ℝ) := f (Function.update x j t)
    have hφ (t : ℝ) (ht : 0 < t) : Meromorphic (φ t) := hm _ (upd_pos hx j ht)
    have hsol (t : ℝ) (ht : 0 < t) : ∀ᶠ s in codiscrete ℂ, ∀ᶠ r in 𝓝 t,
        EquationAt (root (w j) s) (fun u => φ u s) r := by
      simpa only [Function.update_self, Function.update_idem, φ] using
        he j (Function.update x j t) (upd_pos hx j ht)
    have hi := interpolate hφ hsol (hx j)
    have hxy : x j = y j := by simp [x, chooseY]
    have hbase : φ (x j) = f x := by unfold φ; rw [Function.update_eq_self]
    rw [hbase, hxy] at hi
    simpa only [φ, x, upd_choose hj] using hi

end
end WeightedODE

open WeightedODE

theorem OMA.solution : type_of% @OMA.S_mo_188097.main := by
  intro g _ w f hm he
  have ht := expand hm he Finset.univ (fun _ => 1) (fun _ => zero_lt_one)
  have h : Terms w Finset.univ f := by
    apply ht.change
    intro y _
    have heq : chooseY Finset.univ (fun _ => 1) y = y := by funext i; simp [chooseY]
    rw [heq]
    exact Eventually.of_forall fun _ => rfl
  exact h
