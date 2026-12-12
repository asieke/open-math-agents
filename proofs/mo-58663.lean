import OMAStatements.S_mo_58663

/-!
The lower bound uses a single family of adversarial matchings. Tilt the
uniform law by a small multiple of the centered paired statistic. This
tests exactly the direction of the lost independent variance. A square
completion proves optimality with no symmetry hypothesis on a competitor.
-/

open MeasureTheory Equiv OMA.S_mo_58663
namespace SparseMatching
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

private lemma aadd (f g : A → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  simp only [avg,Finset.sum_add_distrib,add_div]

private lemma asub (f g : A → ℝ) :
    avg (fun a => f a - g a) = avg f - avg g := by
  simp only [avg,Finset.sum_sub_distrib,sub_div]

private lemma amul (r : ℝ) (f : A → ℝ) :
    avg (fun a => r * f a) = r * avg f := by
  simp only [avg,← Finset.mul_sum, mul_div_assoc]

private lemma aconst [Nonempty A] (r : ℝ) : avg (fun _ : A => r) = r := by
  simp only [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h : (0:ℝ) < Fintype.card A := by positivity
  field_simp

private lemma ann (f : A → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun i _ => hf i) (by positivity)

private lemma acomm (f : A → B → ℝ) :
    avg (fun a => avg (f a)) = avg (fun b => avg fun a => f a b) := by
  simp only [avg,← Finset.sum_div]
  rw [Finset.sum_comm,div_right_comm]

private lemma cauchy (f g : A → ℝ) :
    (avg fun a => f a * g a)^2 ≤ avg (fun a => (f a)^2) * avg (fun a => (g a)^2) := by
  simp only [avg,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right
    (Finset.sum_mul_sq_le_sq_mul_sq _ f g) (sq_nonneg _)

private def mix (f : A → ℝ) (r : ℝ) (a : A) := (1-r)*f a + r*avg f

private lemma spread_nn (f : A → ℝ) : 0 ≤ spread f := ann _ (fun _ => sq_nonneg _)

variable [Nonempty A]

private lemma centered (f : A → ℝ) :
    avg (fun a => f a - avg f) = 0 := by
  rw [asub,aconst,sub_self]

private lemma mix_safe (f : A → ℝ) (r : ℝ) : safe f (mix f r) r := by
  intro w _ _
  have he : avg (fun a => w a * (mix f r a - f a)) =
      -r * avg (fun a => (f a - avg f) * (w a - 1)) := by
    calc
      _ = avg (fun a => -r * ((f a - avg f)*(w a - 1)) - r * (f a - avg f)) := by
        congr 1
        funext a
        unfold mix
        ring
      _ = _ := by rw [asub,amul,amul,centered,mul_zero,sub_zero]
  rw [he,mul_pow,neg_sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (cauchy _ _) (sq_nonneg _)

private lemma mean_safe {f g : A → ℝ} {r : ℝ} (hs : safe f g r) : avg g = avg f := by
  have h := hs (fun _ => 1) (fun _ => zero_le_one) (aconst _)
  simp only [one_mul,sub_self,zero_pow (by decide : 2 ≠ 0),aconst,mul_zero,asub] at h
  nlinarith [sq_nonneg (avg g-avg f)]

private lemma tilt (f : A → ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ a, 0 ≤ 1 + d * (f a - avg f) := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun a => |f a - avg f|)
    Finset.univ_nonempty
  have h : 0 < |f a - avg f|+1 := by positivity
  refine ⟨1/(|f a - avg f|+1),by positivity,?_⟩
  intro b
  rw [div_mul_eq_mul_div,one_mul,← neg_le_iff_add_nonneg',le_div_iff₀ h]
  linarith [ha b (Finset.mem_univ _),neg_le_abs (f b - avg f)]

private lemma cov_lower {f g : A → ℝ} {r : ℝ} (hr : 0 ≤ r) (hs : safe f g r) :
    0 ≤ avg (fun a => (f a - avg f) * (g a - f a)) + r * spread f := by
  obtain ⟨d,hd,hw⟩ := tilt f
  let w a := 1 + d * (f a - avg f)
  have hm : avg w = 1 := by
    unfold w
    rw [aadd,aconst,amul,centered,mul_zero,add_zero]
  have h := hs w hw hm
  let b := avg (fun a => (f a - avg f) * (g a - f a))
  have hb : avg (fun a => w a * (g a - f a)) = d*b := by
    calc
      _ = avg (fun a => (g a - f a) + d * ((f a - avg f) * (g a - f a))) := by
        congr 1
        funext a
        unfold w
        ring
      _ = _ := by rw [aadd,asub,mean_safe hs,sub_self,zero_add,amul]
  have hc : avg (fun a => (w a - 1)^2) = d^2 * spread f := by
    simp only [w,add_sub_cancel_left,mul_pow,amul,spread]
  rw [hb,hc] at h
  have hsq : (d * -b)^2 ≤ (d * (r * spread f))^2 := by
    convert h using 1 <;> ring
  have hl := le_of_sq_le_sq hsq (mul_nonneg hd.le (mul_nonneg hr (spread_nn f)))
  exact neg_le_iff_add_nonneg'.mp ((mul_le_mul_iff_right₀ hd).mp hl)

private lemma risk_mix (f : A → ℝ) (r t : ℝ) :
    avg (fun a => (mix f r a - t)^2) = (avg f - t)^2 + (1-r)^2 * spread f := by
  calc
    _ = avg (fun a => (avg f - t)^2 + (1-r)^2 * (f a - avg f)^2 +
        (2*(1-r)*(avg f-t)) * (f a-avg f)) := by
      congr 1
      funext a
      unfold mix
      ring
    _ = _ := by rw [aadd,aadd,aconst,amul,amul,centered,mul_zero,add_zero]; rfl

private lemma best {f g : A → ℝ} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : safe f g r) (t : ℝ) :
    avg (fun a => (mix f r a - t)^2) + avg (fun a => (g a - mix f r a)^2) ≤
      avg (fun a => (g a - t)^2) := by
  have he : avg (fun a => (g a - t)^2) =
      avg (fun a => (mix f r a - t)^2 + (g a - mix f r a)^2 +
        (2*(1-r)) * ((f a - avg f)*(g a - f a) + r*(f a - avg f)^2) +
        (2*(avg f-t)) * (g a - mix f r a)) := by
    congr 1
    funext a
    unfold mix
    ring
  rw [he,aadd,aadd,aadd,amul,amul,aadd,amul,asub,mean_safe hs,
    mean_safe (mix_safe f r),sub_self,mul_zero,add_zero]
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr')) (cov_lower hr hs))

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Nonempty I]

private lemma average_perm (f : I → ℝ) (i : I) :
    avg (fun p : Perm I => f (p i)) = avg f := by
  have h (j : I) : avg (fun p : Perm I => f (p i)) =
      avg (fun p : Perm I => f (p j)) := by
    unfold avg
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight (swap j i)) _ _ fun p => ?_
    change f (p i) = f (p ((swap j i) j))
    rw [swap_apply_left]
  calc
    _ = avg (fun _ : I => avg (fun p : Perm I => f (p i))) := (aconst _).symm
    _ = avg (fun j : I => avg (fun p : Perm I => f (p j))) := by
      congr 1
      funext j
      exact h j
    _ = avg (fun p : Perm I => avg (fun j => f (p j))) := acomm _
    _ = avg (fun _ : Perm I => avg f) := by
      congr 1
      funext p
      simp only [avg,Equiv.sum_comp p]
    _ = _ := aconst _

private lemma shuffle_avg (φ : X × Y → ℝ) (z : Cloud I X Y) :
    avg (paired φ ∘ shuffle z) = crossed φ z := by
  change avg (fun p : Perm I => avg fun i => φ (z.1 i,z.2 (p i))) = _
  rw [acomm]
  unfold crossed
  congr 1
  funext i
  exact average_perm (fun j => φ (z.1 i,z.2 j)) i

omit [Nonempty I] [DecidableEq I] in
private lemma shuffle_cross (φ : X × Y → ℝ) (z : Cloud I X Y) (p : Perm I) :
    crossed φ (shuffle z p) = crossed φ z := by
  unfold crossed
  congr 1
  funext i
  exact congrArg (fun a : ℝ => a / Fintype.card I)
    (Equiv.sum_comp p fun j => φ (z.1 i,z.2 j))

private lemma shuffle_mix (φ : X × Y → ℝ) (z : Cloud I X Y) (r : ℝ) :
    rule φ r ∘ shuffle z = mix (paired φ ∘ shuffle z) r := by
  funext p
  simp only [Function.comp_apply,rule,mix,shuffle_avg,shuffle_cross]

private lemma rule_admissible (φ : X × Y → ℝ) (r : ℝ) :
    admissible (I := I) φ r (rule φ r) := by
  intro z
  rw [shuffle_mix]
  exact mix_safe _ _

private lemma orbit (φ : X × Y → ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (z : Cloud I X Y) (t : ℝ) :
    let F := paired φ ∘ shuffle z
    let G := rule φ r ∘ shuffle z
    avg F = crossed φ z ∧ avg G = crossed φ z ∧
    avg (fun p => (G p - t)^2) = (crossed φ z - t)^2 + (1-r)^2 * spread F ∧
    ∀ S, safe F S r →
      avg (fun p => (G p - t)^2) + avg (fun p => (S p - G p)^2) ≤
        avg (fun p => (S p - t)^2) := by
  dsimp only
  rw [shuffle_mix,← shuffle_avg]
  exact ⟨rfl,mean_safe (mix_safe _ _),risk_mix _ _ _,fun _ h => best hr hr' h _⟩

private lemma no_transport (E : Type) [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] (M : E → E) (hM : Measurable M)
    (h : ∀ s : Set E, MeasurableSet s →
      (∫ x, s.indicator (fun _ => (1:ℝ)) (M x) ∂P) =
      ∫ x, s.indicator (fun _ => (1:ℝ)) x ∂P) (n : ℕ) :
    MeasurePreserving (fun z : Fin n → E => M ∘ z)
      (Measure.pi fun _ => P) (Measure.pi fun _ => P) := by
  have hp : MeasurePreserving M P P := by
    refine ⟨hM,Measure.ext fun s hs => ?_⟩
    have he := h s hs
    have hi : (fun x => s.indicator (fun _ => (1:ℝ)) (M x)) =
        (M ⁻¹' s).indicator (fun _ => (1:ℝ)) := by
      funext x
      by_cases hx : M x ∈ s
      · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (show x ∈ M ⁻¹' s from hx)]
      · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (show x ∉ M ⁻¹' s from hx)]
    rw [hi,integral_indicator_const _ (hM hs),integral_indicator_const _ hs,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,measureReal_def,measureReal_def] at he
    rw [Measure.map_apply hM hs,← ENNReal.ofReal_toReal (measure_ne_top P (M ⁻¹' s)),
      he,ENNReal.ofReal_toReal (measure_ne_top P s)]
  exact measurePreserving_pi _ _ (fun _ => hp)

variable [MeasurableSpace X] [MeasurableSpace Y]
variable (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private def cloudLaw (I : Type) [Fintype I] :=
  (Measure.pi (fun _ : I => P)).prod (Measure.pi (fun _ : I => Q))

omit [DecidableEq I] [Nonempty I] in
private lemma shuffle_preserves (p : Perm I) :
    MeasurePreserving (fun z : Cloud I X Y => shuffle z p) (cloudLaw P Q I) (cloudLaw P Q I) := by
  have hu : (fun y : I → Y => fun i => y (p i)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : I => Y) p.symm) := by
    funext y i
    have h := MeasurableEquiv.piCongrLeft_apply_apply p.symm (β := fun _ => Y) y (p i)
    rw [p.symm_apply_apply] at h
    exact h.symm
  have hQ : MeasurePreserving (fun y : I → Y => fun i => y (p i))
      (Measure.pi (fun _ : I => Q)) (Measure.pi (fun _ : I => Q)) := by
    rw [hu]
    exact measurePreserving_piCongrLeft (fun _ : I => Q) p.symm
  exact (MeasurePreserving.id (Measure.pi fun _ : I => P)).prod hQ

private lemma pull {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} {u : E → F} (h : MeasurePreserving u μ ν)
    {f : F → ℝ} (hf : Integrable f ν) :
    Integrable (f ∘ u) μ ∧ (∫ x, f (u x) ∂μ) = ∫ y, f y ∂ν := by
  refine ⟨(h.integrable_comp hf.aestronglyMeasurable).mpr hf,?_⟩
  rw [← integral_map h.measurable.aemeasurable (by rw [h.map_eq];exact hf.aestronglyMeasurable),
    h.map_eq]

omit [Nonempty A] in
private lemma integrate_avg {E : Type} [MeasurableSpace E] {μ : Measure E}
    {f : A → E → ℝ} (hf : ∀ a, Integrable (f a) μ) :
    Integrable (fun x => avg (fun a => f a x)) μ ∧
      (∫ x, avg (fun a => f a x) ∂μ) = avg (fun a => ∫ x, f a x ∂μ) := by
  unfold avg
  exact ⟨(integrable_finsetSum _ fun i _ => hf i).div_const _,
    by rw [integral_div,integral_finsetSum _ fun i _ => hf i]⟩

omit [Nonempty I] in
private lemma orbit_integral {T : Cloud I X Y → ℝ} (hT : Integrable T (cloudLaw P Q I)) :
    Integrable (fun z => avg (T ∘ shuffle z)) (cloudLaw P Q I) ∧
      (∫ z, avg (T ∘ shuffle z) ∂cloudLaw P Q I) = ∫ z, T z ∂cloudLaw P Q I := by
  have h := integrate_avg (f := fun p z => T (shuffle z p))
    (fun p => (pull (shuffle_preserves P Q p) hT).1)
  refine ⟨h.1,h.2.trans ?_⟩
  simp_rw [(fun p => (pull (shuffle_preserves P Q p) hT).2)]
  exact aconst _

private lemma unbiased {φ : X × Y → ℝ} (hφ : Integrable φ (P.prod Q)) (r : ℝ) :
    (∫ z, rule φ r z ∂cloudLaw P Q I) = ∫ x, φ x ∂P.prod Q := by
  have hp (i : I) := pull
    ((measurePreserving_eval (fun _ : I => P) i).prod
      (measurePreserving_eval (fun _ : I => Q) i)) hφ
  have h := integrate_avg (f := fun i (z : Cloud I X Y) => φ (z.1 i,z.2 i))
    (μ := cloudLaw P Q I) (fun i => (hp i).1)
  have he : (∫ z, paired φ z ∂cloudLaw P Q I) = ∫ x, φ x ∂P.prod Q := by
    refine h.2.trans ?_
    rw [← aconst (A := I) (∫ x, φ x ∂P.prod Q)]
    exact congrArg avg (funext fun i => (hp i).2)
  have h₁ : Integrable (paired φ) (cloudLaw P Q I) := h.1
  have h₂ := orbit_integral P Q h₁
  simp_rw [shuffle_avg] at h₂
  unfold rule
  rw [integral_add (h₁.const_mul _) (h₂.1.const_mul _), integral_const_mul,
      integral_const_mul, h₂.2, he]
  ring

open ProbabilityTheory

omit [DecidableEq I] [Nonempty I] in
private lemma off_diagonal (R : Measure (X × Y)) [IsProbabilityMeasure R]
    {i j : I} (hij : i ≠ j) :
    MeasurePreserving (fun z : I → X × Y => ((z i).1,(z j).2))
      (Measure.pi (fun _ : I => R)) ((R.map Prod.fst).prod (R.map Prod.snd)) := by
  have h : iIndepFun (fun i (z : I → X × Y) => z i) (Measure.pi fun _ : I => R) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hd := (h.indepFun hij).comp measurable_fst measurable_snd
  have hi := measurePreserving_eval (fun _ : I => R) i
  have hj := measurePreserving_eval (fun _ : I => R) j
  refine ⟨by fun_prop,?_⟩
  have he := hd.map_prod_eq_prod_map_map
    (measurable_fst.comp hi.measurable).aemeasurable
    (measurable_snd.comp hj.measurable).aemeasurable
  change Measure.map _ _ = (Measure.map (Prod.fst ∘ Function.eval i)
      (Measure.pi (fun _ : I => R))).prod (Measure.map (Prod.snd ∘ Function.eval j)
      (Measure.pi (fun _ : I => R))) at he
  rw [← Measure.map_map measurable_fst hi.measurable,
    ← Measure.map_map measurable_snd hj.measurable,hi.map_eq,hj.map_eq] at he
  exact he

private lemma bias (φ : X × Y → ℝ) (r : ℝ) (R : Measure (X × Y))
    [IsProbabilityMeasure R] :
    let R₀ := (R.map Prod.fst).prod (R.map Prod.snd)
    let μ := Measure.pi (fun _ : I => R)
    Integrable φ R → Integrable φ R₀ →
      (∫ z, rule φ r (Prod.fst ∘ z, Prod.snd ∘ z) ∂μ) - (∫ x, φ x ∂ R) =
      r * (1 - 1/(Fintype.card I : ℝ)) * ((∫ x, φ x ∂ R₀) - ∫ x, φ x ∂ R) := by
  intro R₀ μ h₀ h₁
  let a := ∫ x, φ x ∂ R
  let b := ∫ x, φ x ∂ R₀
  let H (i j : I) (z : I → X × Y) := φ ((z i).1,(z j).2)
  have hf (i j : I) : Integrable (H i j) μ ∧
      (∫ z, H i j z ∂μ) = b + if i = j then a-b else 0 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl,add_comm,sub_add_cancel]
      exact pull (measurePreserving_eval (fun _ : I => R) i) h₀
    · rw [if_neg hij,add_zero]
      exact pull (off_diagonal R hij) h₁
  have hp := integrate_avg (f := fun i => H i i) (fun i => (hf i i).1)
  have ha : (∫ z, avg (fun i => H i i z) ∂μ) = a := by
    rw [hp.2]
    refine Eq.trans ?_ (aconst (A := I) a)
    refine congrArg avg (funext fun i => ?_)
    exact (pull (measurePreserving_eval (fun _ : I => R) i) h₀).2
  have hh (i : I) := integrate_avg (f := H i) (fun j => (hf i j).1)
  have hb (i : I) : (∫ z, avg (fun j => H i j z) ∂μ) = b + (a-b)/Fintype.card I := by
    rw [(hh i).2]
    simp_rw [fun j => (hf i j).2]
    rw [aadd,aconst]
    simp [avg]
  have hc := integrate_avg (f := fun i z => avg (fun j => H i j z))
    (fun i => (hh i).1)
  have he : (∫ z, avg (fun i => avg fun j => H i j z) ∂μ) = b + (a-b)/Fintype.card I := by
    rw [hc.2]
    simp_rw [hb]
    exact aconst _
  change (∫ z, (1-r) * avg (fun i => H i i z) +
    r * avg (fun i => avg fun j => H i j z) ∂μ) - a = _ * (b - a)
  rw [integral_add (hp.1.const_mul _) (hc.1.const_mul _),integral_const_mul,
    integral_const_mul,ha,he]
  ring

private lemma optimal {φ : X × Y → ℝ} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {t : ℝ} (h₁ : Integrable (losses t (rule φ r)) (cloudLaw P Q I))
    (T : Cloud I X Y → ℝ) (hs : admissible φ r T)
    (h₂ : Integrable (losses t T) (cloudLaw P Q I)) :
    (∫ z, losses t (rule φ r) z ∂cloudLaw P Q I) ≤ ∫ z, losses t T z ∂cloudLaw P Q I := by
  obtain ⟨hi,he⟩ := orbit_integral P Q h₁
  obtain ⟨hj,hf⟩ := orbit_integral P Q h₂
  rw [← he,← hf]
  refine integral_mono hi hj (fun z => ?_)
  have ho := (orbit φ hr hr' z t).2.2.2 (T ∘ shuffle z) (hs z)
  exact (le_add_of_nonneg_right (ann _ fun _ => sq_nonneg _)).trans ho

omit [Nonempty I] [MeasurableSpace X] [MeasurableSpace Y] in
private lemma paired_safe (φ : X × Y → ℝ) (r : ℝ) :
    admissible (I := I) φ r (paired φ) := by
  intro z w _ _
  simp only [sub_self,mul_zero,aconst,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (spread_nn _)) (ann _ fun _ => sq_nonneg _)

end
end SparseMatching

open SparseMatching

theorem OMA.solution : type_of% @OMA.S_mo_58663.main := by
  refine ⟨no_transport,?_⟩
  intro I X Y _ _ _ φ r hr hr'
  refine ⟨rule_admissible _ _,orbit φ hr hr',?_,?_⟩
  · intro _ _ R _
    exact bias φ r R
  intro _ _ P Q _ _ μ t hφ
  refine ⟨unbiased P Q hφ r,fun h₁ => ?_⟩
  exact ⟨optimal P Q hr hr' h₁ _ (paired_safe _ _),optimal P Q hr hr' h₁⟩
