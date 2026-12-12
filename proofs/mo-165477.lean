import OMAStatements.S_mo_165477

/-!
The finite game has a pure response attaining each sliding maximum.
Separate its convex hull from the confidence orthant, then pass to the
full simplex by compactness of probability measures. An elementary
variance calculation supplies a finite cap on the search for m.
-/

open OMA.S_mo_165477 MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace SampleComplexity

variable {n m : ℕ} {p q : Dist n} {c ε : ℝ}

private lemma tv_mem (p q : Dist n) : tv p q ∈ Set.Icc (0 : ℝ) 1 := by
  unfold tv
  refine ⟨by positivity, ?_⟩
  have h : ∑ i, |p.val i - q.val i| ≤ ∑ i, (p.val i + q.val i) := by
    apply Finset.sum_le_sum
    intro i _
    rw [abs_le]
    constructor <;> linarith [p.property.1 i, q.property.1 i]
  rw [Finset.sum_add_distrib, p.property.2, q.property.2] at h
  linarith

private lemma lik_nn (q : Dist n) (s : Word n m) : 0 ≤ likelihood q s :=
  Finset.prod_nonneg fun _ _ => q.property.1 _

private lemma hit_closed (p q : Dist n) (ε : ℝ) : IsClosed (hit p q ε) :=
  isClosed_le (by fun_prop) continuous_const

private def pure (f : Word n m → Answer) : Estimator n m :=
  fun s => ⟨Measure.dirac (f s), inferInstance⟩

private lemma pure_prob (f : Word n m → Answer) (p q : Dist n) (ε : ℝ) :
    success p q ε (pure f) = ∑ s, (hit p q ε).indicator (fun _ => likelihood q s) (f s) := by
  classical
  apply Finset.sum_congr rfl
  intro s _
  change likelihood q s * (Measure.dirac (f s)).real _ = _
  rw [measureReal_def, Measure.dirac_apply' _ (hit_closed _ _ _).measurableSet]
  by_cases h : f s ∈ hit p q ε <;> simp [h]

private lemma success_usc (p q : Dist n) (ε : ℝ) :
    UpperSemicontinuous (success (m := m) p q ε) := by
  have h : UpperSemicontinuous fun μ : ProbabilityMeasure Answer =>
      (μ : Measure Answer).real (hit p q ε) := by
    intro μ b hb
    have H : UpperSemicontinuous fun ν : ProbabilityMeasure Answer =>
        (ν : Measure Answer) (hit p q ε) :=
      upperSemicontinuous_iff_limsup_le.mpr fun _ =>
        ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id (hit_closed _ _ _)
    exact (H μ _ ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hb)).mono
      fun _ hx => ENNReal.toReal_lt_of_lt_ofReal hx
  unfold success
  induction (Finset.univ : Finset (Word n m)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const.upperSemicontinuous
  | @insert s S hs ih =>
    simp only [Finset.sum_insert hs]
    apply UpperSemicontinuous.add _ ih
    rcases (lik_nn q s).eq_or_lt with hz | hp
    · simp only [← hz, zero_mul]; exact continuous_const.upperSemicontinuous
    intro A b hb
    exact ((h.comp (continuous_apply s)) A _ ((lt_div_iff₀' hp).mpr hb)).mono
      fun _ hx => (lt_div_iff₀' hp).mp hx

private def mix (A B : Estimator n m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : Estimator n m :=
  fun s => ⟨ENNReal.ofReal a • (A s : Measure Answer) +
    ENNReal.ofReal b • (B s : Measure Answer), ⟨by
      simp [← ENNReal.ofReal_add ha hb, hab]⟩⟩

private lemma mix_prob (A B : Estimator n m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    success p q ε (mix A B ha hb hab) = a * success p q ε A + b * success p q ε B := by
  simp only [success, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  change likelihood q s * (ENNReal.ofReal a • (A s : Measure Answer) +
    ENNReal.ofReal b • (B s : Measure Answer)).real _ = _
  rw [measureReal_add_apply (by simp [ENNReal.mul_ne_top, measure_ne_top])
    (by simp [ENNReal.mul_ne_top, measure_ne_top])]
  simp only [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  ring

variable {k : ℕ} [NeZero k]

private def realTest (p : Dist n) (ε c : ℝ) (m : ℕ) :=
  ∀ (k : ℕ) [NeZero k] (Q : Fin k → Dist n) (w : Fin k → ℝ), (∀ i, 0 ≤ w i) →
    c * ∑ i, w i ≤ scan p ε m Q w

private lemma window_bound (p : Dist n) (Q : Fin k → Dist n) (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j)
    (s : Word n m) (z : Answer) :
    ∑ j : Fin k, (hit p (Q j) ε).indicator (fun _ => w j * likelihood (Q j) s) z ≤
      Finset.univ.sup' (show (Finset.univ : Finset (Fin k)).Nonempty from
        Finset.univ_nonempty) (window p ε Q w s) := by
  classical
  suffices ∃ i : Fin k, ∀ j : Fin k, z ∈ hit p (Q j) ε → tv p (Q i) ≤ tv p (Q j) ∧ tv p (Q j) ≤ tv p (Q i) + 2*ε by
    obtain ⟨i,hi⟩ := this
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
    apply Finset.sum_le_sum
    intro j _
    by_cases hz : z ∈ hit p (Q j) ε
    · simp only [indicator_of_mem hz, if_pos (hi j hz), le_refl]
    · rw [indicator_of_notMem hz]
      split
      exacts [mul_nonneg (hw j) (lik_nn _ _), le_rfl]
  let S := Finset.univ.filter (fun j : Fin k => z ∈ hit p (Q j) ε)
  by_cases hs : S.Nonempty
  · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S (fun j => tv p (Q j)) hs
    refine ⟨i,fun j hj => ⟨hmin j (by simp [S,hj]), ?_⟩⟩
    have hi' : |z.val - tv p (Q i)| ≤ ε := (Finset.mem_filter.mp hi).2
    change |z.val - tv p (Q j)| ≤ ε at hj
    linarith [(abs_le.mp hi').2, (abs_le.mp hj).1]
  · exact ⟨(0 : Fin k), fun j hj =>
      (hs ⟨j, by simp [S,hj]⟩).elim⟩

private lemma necessary (h : feasible p ε c m) : passes p ε c m := by
  classical
  obtain ⟨A,hA⟩ := h
  intro k _ Q _ w hw
  have hp : ∀ i, (0:ℝ) ≤ w i := fun i => by exact_mod_cast hw i
  unfold scan
  calc
    _ = ∑ j, (w j : ℝ) * c := by rw [← Finset.sum_mul,mul_comm]
    _ ≤ ∑ j, (w j : ℝ) * success p (Q j) ε A :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hA _) (hp j)
    _ ≤ _ := by
      simp only [success, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro s _
      let f := fun (j : Fin k) => (hit p (Q j) ε).indicator (fun _ => (w j : ℝ) * likelihood (Q j) s)
      let μ : Measure Answer := A s
      have hint : ∀ j, Integrable (f j) μ := fun j =>
        (integrable_const _).indicator (hit_closed _ _ _).measurableSet
      have H := integral_mono (integrable_finsetSum _ fun j _ => hint j)
        (integrable_const _) (fun z => window_bound p Q (fun j => w j) hp s z)
      rw [integral_finsetSum _ (fun j _ => hint j)] at H
      simpa only [f, integral_indicator_const _ (hit_closed _ _ _).measurableSet, smul_eq_mul,
        integral_const, probReal_univ, one_mul, μ, mul_comm] using H

private def endpoint (p q : Dist n) (he : 0 < ε) : Answer :=
  ⟨min 1 (tv p q + ε), le_min zero_le_one (add_nonneg (tv_mem _ _).1 he.le), min_le_left _ _⟩

private lemma best_response (he : 0 < ε) (h : realTest p ε c m)
    (Q : Fin k → Dist n) (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ f : Word n m → Fin k, c * ∑ i, w i ≤
      ∑ j, w j * success p (Q j) ε (pure fun s => endpoint p (Q (f s)) he) := by
  classical
  have hU : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty
  choose f _ hf using fun s : Word n m =>
    Finset.exists_mem_eq_sup' hU (window p ε Q w s)
  refine ⟨f, le_trans (h k Q w hw) ?_⟩
  simp only [pure_prob, Finset.mul_sum]
  unfold scan
  rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
  apply Finset.sum_le_sum
  intro s _
  rw [hf s]
  apply Finset.sum_le_sum
  intro j _
  split
  · rename_i hwin
    have hz : endpoint p (Q (f s)) he ∈ hit p (Q j) ε := by
      change |min 1 (tv p (Q (f s)) + ε) - tv p (Q j)| ≤ ε
      obtain ⟨hl,hr⟩ := hwin
      rcases le_total 1 (tv p (Q (f s)) + ε) with h1 | h1
      · rw [min_eq_left h1, abs_le]
        constructor <;> linarith [(tv_mem p (Q j)).2]
      · rw [min_eq_right h1, abs_le]
        constructor <;> linarith
    rw [indicator_of_mem hz]
  · exact mul_nonneg (hw j) (indicator_nonneg (fun _ _ => lik_nn _ _) _)

private lemma finite_game (he : 0 < ε) (h : realTest p ε c m)
    (Q : Fin k → Dist n) :
    ∃ A : Estimator n m, ∀ j : Fin k, c ≤ success p (Q j) ε A := by
  classical
  let v := fun (A : Estimator n m) (j : Fin k) => success p (Q j) ε A
  let V := fun f : Word n m → Fin k => v (pure fun s => endpoint p (Q (f s)) he)
  let b : Fin k → ℝ := fun _ => c
  have cv : Convex ℝ (Set.range v) := by
    rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩ a b ha hb hab
    exact ⟨mix A B ha hb hab, funext fun _ => mix_prob A B ha hb hab⟩
  suffices ¬Disjoint (convexHull ℝ (Set.range V)) (Ici b) by
    obtain ⟨x,hx,hxb⟩ := Set.not_disjoint_iff.mp this
    have hsub : Set.range V ⊆ Set.range v := by
      rintro _ ⟨f,rfl⟩
      exact ⟨_, rfl⟩
    obtain ⟨A,rfl⟩ := convexHull_min hsub cv hx
    exact ⟨A,hxb⟩
  intro hd
  obtain ⟨L,u,t,hL,hut,ht⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) ((Set.finite_range V).isCompact_convexHull ℝ)
    (convex_Ici b) isClosed_Ici hd
  let e := fun i : Fin k => (Pi.single i (1 : ℝ) : Fin k → ℝ)
  let w := fun i => L (e i)
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    by_contra! hneg
    let a := (L b - t) / (-w i)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (ht b Set.self_mem_Ici).le) (by linarith)
    have he' : 0 ≤ e i := Pi.single_nonneg.mpr zero_le_one
    have H := ht (b + a • e i) (le_add_of_nonneg_right (smul_nonneg ha he'))
    rw [map_add, map_smul, smul_eq_mul] at H
    have heq : a * (-w i) = L b - t := div_mul_cancel₀ _ (by linarith)
    change t < L b + a * w i at H
    linarith
  have reprL (x : Fin k → ℝ) : L x = ∑ i, w i * x i := by
    have hrep : x = ∑ i, x i • e i := by
      ext i
      simp [e, Pi.single_apply, Finset.sum_apply]
    conv_lhs => rw [hrep, map_sum]
    simp only [map_smul, smul_eq_mul, w, mul_comm]
  obtain ⟨f,hf⟩ := best_response he h Q w hw
  have H := lt_trans (hL (V f) (subset_convexHull ℝ _ (Set.mem_range_self f)))
    (hut.trans (ht b Set.self_mem_Ici))
  rw [reprL, reprL, show (∑ i, w i * b i) = c * ∑ i, w i from
    by simp [b, Finset.mul_sum, mul_comm]] at H
  exact (not_lt.mpr hf) H

private lemma sufficient (he : 0 < ε) (h : realTest p ε c m) : feasible p ε c m := by
  classical
  let C := fun q => {A : Estimator n m | c ≤ success p q ε A}
  have hC (q) : IsClosed (C q) := (success_usc p q ε).isClosed_preimage c
  have hF (Q : Finset (Dist n)) : (Set.univ ∩ ⋂ q ∈ Q, C q).Nonempty := by
    let S := insert p Q
    have : Nonempty S := ⟨⟨p, Finset.mem_insert_self _ _⟩⟩
    have : NeZero (Fintype.card S) := ⟨Fintype.card_pos.ne'⟩
    let e := Fintype.equivFin S
    obtain ⟨A,hA⟩ := finite_game he h (fun i => (e.symm i).val)
    refine ⟨A, Set.mem_univ _, Set.mem_iInter₂.mpr fun q hq => ?_⟩
    let j : S := ⟨q, Finset.mem_insert_of_mem hq⟩
    simpa only [e.symm_apply_apply, j, C, Set.mem_ofPred_eq] using hA (e j)
  obtain ⟨A,_,hA⟩ := isCompact_univ.inter_iInter_nonempty C hC hF
  exact ⟨A, Set.mem_iInter.mp hA⟩

private lemma sum_cons (q : Dist n) (f : Word n (m+1) → ℝ) :
    ∑ s, likelihood q s * f s =
      ∑ t : Word n m, likelihood q t * ∑ x, q.val x * f (Fin.cons x t) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => Fin n)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change likelihood q (Fin.cons x t) * f (Fin.cons x t) = _
  simp only [likelihood, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

private lemma norm_lik (q : Dist n) (m : ℕ) : ∑ s : Word n m, likelihood q s = 1 := by
  induction m with
  | zero => simp [likelihood, Word]
  | succ m ih =>
    simpa only [mul_one, q.property.2, ih] using sum_cons (m := m) q (fun _ => 1)

private def err (q : Dist n) (i : Fin n) (s : Word n m) :=
  ∑ j, ((if s j = i then (1 : ℝ) else 0) - q.val i)

private lemma one_step (q : Dist n) (i : Fin n) (a : ℝ) :
    (∑ x, q.val x * (((if x = i then 1 else 0) - q.val i) + a)^2) =
      a^2 + (q.val i - q.val i^2) := by
  calc
    _ = ∑ x, (q.val x * (a - q.val i)^2 +
        if x = i then q.val i * (1 + 2*(a - q.val i)) else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x = i <;> simp [hx] <;> ring_nf
      simp
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, q.property.2]
      simp
      ring

private lemma variance (q : Dist n) (m : ℕ) (i : Fin n) :
    ∑ s : Word n m, likelihood q s * err q i s ^ 2 =
      m * (q.val i - q.val i ^ 2) := by
  induction m with
  | zero => simp [err]
  | succ m ih =>
    rw [sum_cons q (fun s => err q i s ^ 2)]
    have hstep (t : Word n m) : ∑ x, q.val x * err q i (Fin.cons x t) ^ 2 =
        err q i t ^ 2 + (q.val i - q.val i ^ 2) := by
      simpa only [err, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using
        one_step q i (err q i t)
    simp only [hstep, mul_add, Finset.sum_add_distrib, ih, ← Finset.sum_mul, norm_lik]
    push_cast
    ring

private lemma total_var (q : Dist n) (m : ℕ) :
    ∑ s : Word n m, likelihood q s * ∑ i, err q i s ^ 2 ≤ (m : ℝ) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [variance, ← Finset.mul_sum, Finset.sum_sub_distrib, q.property.2]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (Finset.sum_nonneg
    fun _ _ => sq_nonneg _)) (Nat.cast_nonneg m)).trans_eq (mul_one _)

private def empirical (hm : 0 < (m : ℝ)) (s : Word n m) : Dist n :=
  ⟨fun i => (∑ j, if s j = i then (1 : ℝ) else 0) / m, by
    refine ⟨fun _ => by positivity, ?_⟩
    rw [← Finset.sum_div, Finset.sum_comm]
    simp [hm.ne']⟩

private lemma err_eq (hm : 0 < (m : ℝ)) (q : Dist n) (s : Word n m) (i : Fin n) :
    err q i s = (m : ℝ) * ((empirical hm s).val i - q.val i) := by
  simp [err, Finset.sum_sub_distrib, empirical, mul_sub, mul_div_cancel₀ _ hm.ne']

private lemma tv_error (hm : 0 < (m : ℝ)) (p q : Dist n) (s : Word n m) :
    (2 * m * |tv p (empirical hm s) - tv p q|)^2 ≤ n * ∑ i, err q i s ^ 2 := by
  have h : 2 * m * |tv p (empirical hm s) - tv p q| ≤ ∑ i, |err q i s| := by
    rw [tv, tv, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
      ← Finset.sum_sub_distrib]
    rw [show 2 * (m : ℝ) = (m : ℝ) * 2 by ring, mul_assoc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hm.le).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [err_eq hm, abs_mul, abs_of_pos hm]
    apply mul_le_mul_of_nonneg_left _ hm.le
    have H := abs_abs_sub_abs_le_abs_sub (p.val i - (empirical hm s).val i) (p.val i - q.val i)
    rwa [sub_sub_sub_cancel_left, abs_sub_comm (q.val i)] at H
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  simpa only [sq_abs, Finset.card_univ, Fintype.card_fin] using
    sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |err q i s|)

private lemma cap (p : Dist n) (he : 0 < ε)
    (h : (n : ℝ) ≤ 4 * ε^2 * (1-c) * m) : feasible p ε c m := by
  classical
  have hm : 0 < (m : ℝ) := by
    by_contra! hh
    have hm0 := le_antisymm hh (Nat.cast_nonneg m)
    simp only [hm0, mul_zero] at h
    have hn : n = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
    subst n
    simpa using p.property.2
  let g := fun s : Word n m => (⟨tv p (empirical hm s), tv_mem _ _⟩ : Answer)
  refine ⟨pure g, fun q => ?_⟩
  let K := (2 * (m:ℝ) * ε)^2
  have hk : 0 < K := by unfold K; positivity
  have hbound : K * (1 - success p q ε (pure g)) ≤ K * (1-c) := by
    calc
      _ = ∑ s : Word n m, K * (likelihood q s -
          (hit p q ε).indicator (fun _ => likelihood q s) (g s)) := by
        rw [pure_prob, ← Finset.mul_sum, Finset.sum_sub_distrib, norm_lik]
      _ ≤ ∑ s : Word n m, (n : ℝ) * (likelihood q s * ∑ i, err q i s ^ 2) := by
        apply Finset.sum_le_sum
        intro s _
        by_cases hz : g s ∈ hit p q ε
        · rw [indicator_of_mem hz, sub_self, mul_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (lik_nn _ _)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        · rw [indicator_of_notMem hz, sub_zero, mul_comm K, mul_left_comm (n : ℝ)]
          apply mul_le_mul_of_nonneg_left _ (lik_nn _ _)
          change ¬|tv p (empirical hm s) - tv p q| ≤ ε at hz
          exact (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (not_le.mp hz).le (by positivity : 0 ≤ 2*(m:ℝ))) 2).trans
            (tv_error hm p q s)
      _ ≤ (n : ℝ) * m := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (total_var q m) (Nat.cast_nonneg _)
      _ ≤ (4 * ε^2 * (1-c) * m) * m := mul_le_mul_of_nonneg_right h hm.le
      _ = _ := by unfold K; ring
  linarith [le_of_mul_le_mul_left hbound hk]

private lemma more (h : feasible p ε c m) : feasible p ε c (m+1) := by
  obtain ⟨A,hA⟩ := h
  refine ⟨fun s => A (Fin.tail s), fun q => ?_⟩
  unfold success
  rw [sum_cons]
  simpa only [Fin.tail_cons, ← Finset.sum_mul, q.property.2, one_mul] using
    (show c ≤ ∑ s : Word n m, likelihood q s * (A s : Measure Answer).real (hit p q ε)
      from hA q)


private lemma rats {x : ℝ} (h : 0 ≤ x) :
    ∃ a : ℕ → ℚ, (∀ t, 0 ≤ a t) ∧ Tendsto (fun t => (a t : ℝ)) atTop (𝓝 x) ∧
      (∀ t, x ≤ a t) := by
  choose a ha hb using fun t : ℕ => exists_rat_btwn
    (show x < x + 1 / ((t : ℝ) + 1) from lt_add_of_pos_right _ (by positivity))
  refine ⟨a, fun t => by exact_mod_cast (h.trans (ha t).le), ?_, fun t => (ha t).le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat)
    (fun t => (ha t).le) (fun t => (hb t).le)

private lemma rationalize (q : Dist n) :
    ∃ a : ℕ → Dist n, (∀ t j, ∃ r : ℚ, (a t).val j = r) ∧
      ∀ j, Tendsto (fun t => (a t).val j) atTop (𝓝 (q.val j)) := by
  choose w hw hw' hwq using fun i => rats (q.property.1 i)
  let u := fun t => ∑ j, (w j t : ℝ)
  have hu (t) : 0 < u t := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hwq j t)
    rw [q.property.2] at hsum
    exact zero_lt_one.trans_le hsum
  have hlim : Tendsto u atTop (𝓝 1) := by
    simpa only [q.property.2] using tendsto_finsetSum Finset.univ (fun i _ => hw' i)
  refine ⟨fun t => ⟨fun j => w j t / u t, ?_⟩, ?_, ?_⟩
  · exact ⟨fun j => div_nonneg (by exact_mod_cast hw j t) (hu t).le,
      by rw [← Finset.sum_div]; exact div_self (hu t).ne'⟩
  · intro t j
    exact ⟨w j t / ∑ i, w i t, by simp [u]⟩
  · intro j
    have H := (hw' j).div hlim one_ne_zero
    rw [div_one] at H
    exact H

-- At a limit of finite lists, window membership can be gained but cannot
-- be lost. Freeze membership at the limit to get a continuous majorant.
private lemma toReal_test (h : passes p ε c m) : realTest p ε c m := by
  classical
  intro k _ Q w hw
  choose A ha hlim using fun i => rationalize (Q i)
  choose r hr hrlim _ using fun j => rats (hw j)
  let R := fun (t : ℕ) (j : Fin k) => A j t
  let B := fun (s : Word n m) (i : Fin k) (t : ℕ) =>
    ∑ j, if tv p (Q i) ≤ tv p (Q j) ∧ tv p (Q j) ≤ tv p (Q i) + 2*ε then
      (r j t : ℝ) * likelihood (R t j) s else 0
  let S := fun t => ∑ s, Finset.univ.sup' Finset.univ_nonempty (fun i => B s i t)
  have hlimS : Tendsto S atTop (𝓝 (scan p ε m Q w)) := by
    apply tendsto_finsetSum
    intro s _
    apply Tendsto.finset_sup'_nhds_apply (f := B s)
    intro i _
    unfold window B
    apply tendsto_finsetSum
    intro j _
    by_cases hwin : tv p (Q i) ≤ tv p (Q j) ∧ tv p (Q j) ≤ tv p (Q i) + 2*ε
    · simp only [if_pos hwin]
      exact (hrlim j).mul (tendsto_finsetProd Finset.univ fun l _ => hlim j (s l))
    · simp only [if_neg hwin]
      exact tendsto_const_nhds
  have htv (i) : Tendsto (fun t => tv p (R t i)) atTop (𝓝 (tv p (Q i))) := by
    unfold tv
    exact (tendsto_finsetSum Finset.univ fun j _ =>
      ((tendsto_const_nhds (x := p.val j)).sub (hlim i j)).abs).div_const _
  have hwin : ∀ᶠ t in atTop, ∀ i j, tv p (R t i) ≤ tv p (R t j) ∧
      tv p (R t j) ≤ tv p (R t i) + 2*ε →
      tv p (Q i) ≤ tv p (Q j) ∧ tv p (Q j) ≤ tv p (Q i) + 2*ε := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h₁ : tv p (Q i) ≤ tv p (Q j)
    · by_cases h₂ : tv p (Q j) ≤ tv p (Q i) + 2*ε
      · exact Eventually.of_forall fun _ _ => ⟨h₁,h₂⟩
      · filter_upwards [((htv i).add_const (2*ε)).eventually_lt (htv j) (not_le.mp h₂)]
          with t ht using fun H => (not_le.mpr ht H.2).elim
    · filter_upwards [(htv j).eventually_lt (htv i) (not_le.mp h₁)]
        with t ht using fun H => (not_le.mpr ht H.1).elim
  refine le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := c)).mul
    (tendsto_finsetSum Finset.univ fun i _ => hrlim i)) hlimS ?_
  filter_upwards [hwin] with t ht
  refine le_trans (h k (R t) (fun i => ha i t) (fun j => r j t) (fun j => hr j t)) ?_
  apply Finset.sum_le_sum
  intro s _
  apply Finset.sup'_le
  intro i _
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
  apply Finset.sum_le_sum
  intro j _
  split
  · rename_i hij
    rw [if_pos (ht i j hij)]
  · split
    · exact mul_nonneg (by exact_mod_cast hr j t) (lik_nn _ _)
    · exact le_rfl

theorem solve (p : Dist n) (ε c : ℝ) (he : 0 < ε) (_hc : 0 < c) (hc1 : c < 1) :
    (∀ m, feasible p ε c m ↔ passes p ε c m) ∧
      (∀ m : ℕ, (n : ℝ) ≤ 4 * ε^2 * (1-c) * m → feasible p ε c m) ∧
      (∀ m, feasible p ε c m ↔ sInf {l | passes p ε c l} ≤ m) := by
  refine ⟨fun _ => ⟨necessary,fun h => sufficient he (toReal_test h)⟩, fun _ => cap p he, fun m => ⟨?_,?_⟩⟩
  · intro h
    exact Nat.sInf_le (s := {l | passes p ε c l}) (necessary h)
  · have hδ : 0 < 1 - c := by linarith
    have hd : 0 < 4 * ε^2 * (1-c) := by positivity
    obtain ⟨r,hr⟩ := exists_nat_gt ((n : ℝ) / (4 * ε^2 * (1-c)))
    have hn : {l | passes p ε c l}.Nonempty :=
      ⟨r, necessary (cap p he ((div_lt_iff₀' hd).mp hr).le)⟩
    intro h
    induction m, h using Nat.le_induction with
    | base => exact sufficient he (toReal_test (Nat.sInf_mem hn))
    | succ _ _ ih => exact more ih

end SampleComplexity
end

theorem OMA.solution : type_of% @OMA.S_mo_165477.main := @SampleComplexity.solve
