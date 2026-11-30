import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open Filter Finset Real MeasureTheory Set
open scoped ENNReal

namespace OMAH2Proof


def EE (a b : ℝ) (j : Bool) (n : ℕ) (i : Bool) (s R : ℝ) : Set (Fin n → ℝ) :=
 {y | Antitone y ∧ (∀ k, 2 < exp (y k)) ∧ (∀ k, s * exp (y k) ≤ R) ∧
   (∀ k : Fin n, (i ^^ decide (Odd k.val)) = true →
      2*exp (y k) ≤ R - ∑ l ∈ Finset.univ.filter (· ≤ k), exp (y l)) ∧
   (R - ∑ k, exp (y k)) ∈ Set.Icc a b ∧ (i ^^ decide (Odd n)) = j ∧ (n = 0 → 2*s < R)}

lemma EE_meas (a b : ℝ) (j : Bool) (n : ℕ) (i : Bool) (s R : ℝ) :
    MeasurableSet (EE a b j n i s R) := by
  have hA : MeasurableSet {y : Fin n → ℝ | Antitone y} := by
    have : {y : Fin n → ℝ | Antitone y} = ⋂ p : Fin n, ⋂ q : Fin n, {y | p ≤ q → y q ≤ y p} := by
      ext y; simp [Antitone]
    rw [this]
    refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => ?_
    by_cases h : p ≤ q
    · simp only [h, true_implies]; exact measurableSet_le (measurable_pi_apply q) (measurable_pi_apply p)
    · simp [h]
  have e1 : ∀ k : Fin n, Measurable fun y : Fin n → ℝ => exp (y k) :=
    fun k => (measurable_pi_apply k).exp
  have hs : ∀ T : Finset (Fin n), Measurable fun y : Fin n → ℝ => ∑ l ∈ T, exp (y l) :=
    fun T => Finset.measurable_sum _ fun l _ => e1 l
  have : EE a b j n i s R = {y | Antitone y} ∩ (⋂ k, {y | 2 < exp (y k)}) ∩ (⋂ k, {y | s * exp (y k) ≤ R})
     ∩ (⋂ k : Fin n, {y | (i ^^ decide (Odd k.val)) = true →
      2*exp (y k) ≤ R - ∑ l ∈ Finset.univ.filter (· ≤ k), exp (y l)}) ∩
      ({y | a ≤ R - ∑ k, exp (y k)} ∩ {y | R - ∑ k, exp (y k) ≤ b}) ∩ {_y | (i ^^ decide (Odd n)) = j ∧ (n = 0 → 2*s < R)} := by
    ext y; simp only [EE, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_Icc]; tauto
  rw [this]
  refine (((((hA.inter ?_).inter ?_).inter ?_).inter ?_).inter ?_)
  · exact MeasurableSet.iInter fun k => measurableSet_lt measurable_const (e1 k)
  · exact MeasurableSet.iInter fun k => measurableSet_le (measurable_const.mul (e1 k)) measurable_const
  · refine MeasurableSet.iInter fun k => ?_
    by_cases h : (i ^^ decide (Odd k.val)) = true
    · simp only [h, true_implies]
      exact measurableSet_le (measurable_const.mul (e1 k)) (measurable_const.sub (hs _))
    · simp [h]
  · exact (measurableSet_le measurable_const (measurable_const.sub (hs _))).inter
      (measurableSet_le (measurable_const.sub (hs _)) measurable_const)
  · exact MeasurableSet.const _

lemma vol_succ (S : Set (Fin (n+1) → ℝ)) (hS : MeasurableSet S) :
    volume S = ∫⁻ x, volume {z : Fin n → ℝ | Fin.cons x z ∈ S} := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  rw [← h.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_apply]
  · congr 1; ext x; congr 1; ext z
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']
  · exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.measurable hS
lemma anti_cons {n : ℕ} (x : ℝ) (z : Fin n → ℝ) :
    Antitone (Fin.cons x z : Fin (n+1) → ℝ) ↔ (∀ k, z k ≤ x) ∧ Antitone z := by
  constructor
  · intro h
    refine ⟨fun k => ?_, fun p q hpq => ?_⟩
    · simpa using h (Fin.zero_le k.succ)
    · simpa using h (Fin.succ_le_succ_iff.2 hpq)
  · rintro ⟨h1, h2⟩ p q hpq
    induction p using Fin.cases with
    | zero =>
      induction q using Fin.cases with
      | zero => simp
      | succ q => simpa using h1 q
    | succ p =>
      induction q using Fin.cases with
      | zero => exact absurd hpq (by simp [Fin.succ_ne_zero])
      | succ q => simpa using h2 (Fin.succ_le_succ_iff.1 hpq)

lemma sum_cons_succ {n : ℕ} (f : Fin (n+1) → ℝ) (k : Fin n) :
    ∑ l ∈ Finset.univ.filter (· ≤ k.succ), f l = f 0 + ∑ l ∈ Finset.univ.filter (· ≤ k), f l.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
  simp [Fin.succ_le_succ_iff]

lemma sum_cons_zero {n : ℕ} (f : Fin (n+1) → ℝ) :
    ∑ l ∈ Finset.univ.filter (· ≤ (0 : Fin (n+1))), f l = f 0 := by
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.le_zero_iff]

lemma par (i : Bool) (k : ℕ) : (i ^^ decide (Odd (k+1))) = ((!i) ^^ decide (Odd k)) := by
  have : decide (Odd (k+1)) = !decide (Odd k) := by simp [Nat.odd_add_one, ← Nat.not_odd_iff_even]
  rw [this]; cases i <;> cases decide (Odd k) <;> rfl

lemma lo_iff (i : Bool) (s R e : ℝ) (he : 0 < e) :
    (if i then max 2 (s-1) else s-1) ≤ R / e - 1 ↔ (s*e ≤ R ∧ (i = true → 2*e ≤ R - e)) := by
  have h1 : s - 1 ≤ R / e - 1 ↔ s*e ≤ R := by
    rw [sub_le_sub_iff_right, le_div_iff₀ he]
  have h2 : 2 ≤ R / e - 1 ↔ 2*e ≤ R - e := by
    rw [le_sub_iff_add_le, le_div_iff₀ he]; constructor <;> intro h <;> linarith
  cases i <;> simp [h1, h2, and_comm]

lemma slice (a b : ℝ) (j : Bool) (n : ℕ) (i : Bool) (s R : ℝ)
    (hs : (if i = true then (95:ℝ)/100 else 198/100) ≤ s) (hR : 0 < R)
    (x : ℝ) (z : Fin n → ℝ) :
    (Fin.cons x z : Fin (n+1) → ℝ) ∈ EE a b j (n+1) i s R ↔
     ((if i then max 2 (s-1) else s-1) ≤ R / exp x - 1 ∧
       z ∈ EE a b j n (!i) (R / exp x - 1) (R - exp x)) := by
  have he := exp_pos x
  have hs0 : 0 < s := by
    have : (0:ℝ) < (if i = true then (95:ℝ)/100 else 198/100) := by split_ifs <;> norm_num
    linarith
  rw [lo_iff i s R _ he]
  have hRe : R - exp x = (R / exp x - 1) * exp x := by field_simp
  have tpos : (s * exp x ≤ R ∧ (i = true → 2 * exp x ≤ R - exp x)) → 0 < R / exp x - 1 := by
    rintro ⟨h1, h2⟩
    have : 0 < R - exp x := by
      cases i
      · simp at hs; nlinarith
      · have := h2 rfl; linarith
    have h3 : R / exp x - 1 = (R - exp x) / exp x := by field_simp
    rw [h3]; exact div_pos this he
  have hodd0 : (i ^^ decide (Odd 0)) = i := by simp
  simp only [EE, Set.mem_setOf_eq, anti_cons, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ, sum_cons_succ, sum_cons_zero, Fin.val_zero, Fin.val_succ, par,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, false_implies, and_true, sub_add_eq_sub_sub]
  constructor
  · rintro ⟨⟨hzx, hA⟩, ⟨h2x, h2z⟩, ⟨hsx, hsz⟩, ⟨h0, hk⟩, hI, hj⟩
    have hlo : s * exp x ≤ R ∧ (i = true → 2 * exp x ≤ R - exp x) := ⟨hsx, fun h => h0 (by simpa using h)⟩
    have ht := tpos hlo
    refine ⟨hlo, hA, h2z, fun k => ?_, hk, hI, hj, fun _ => ?_⟩
    · rw [hRe]; exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (hzx k)) ht.le
    · rw [hRe]; nlinarith
  · rintro ⟨hlo, hA, h2z, hz, hk, hI, hj, h0⟩
    have ht := tpos hlo
    have hzx : ∀ k, z k ≤ x := fun k => by
      have := hz k; rw [hRe] at this; exact exp_le_exp.1 (le_of_mul_le_mul_left this ht)
    have h2x : 2 < exp x := by
      rcases n with _ | n
      · have := h0 rfl; rw [hRe] at this; by_contra hc; push Not at hc; nlinarith
      · exact lt_of_lt_of_le (h2z 0) (exp_le_exp.2 (hzx 0))
    exact ⟨⟨hzx, hA⟩, ⟨h2x, h2z⟩, ⟨hlo.1, fun k =>
      le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (hzx k)) hs0.le) hlo.1⟩, ⟨fun h => hlo.2 (by simpa using h), hk⟩, hI, hj⟩

lemma cov (R : ℝ) (hR : 0 < R) (c : ℝ) (hc : -1 < c) (F : ℝ → ℝ≥0∞) :
    ∫⁻ t in Set.Ici c, ENNReal.ofReal (1/(t+1)) * F t =
      ∫⁻ x, (if c ≤ R / exp x - 1 then F (R / exp x - 1) else 0) := by
  set φ : ℝ → ℝ := fun x => R / exp x - 1 with hφ
  have hd : ∀ x, HasDerivAt φ (-(R / exp x)) x := by
    intro x
    have := ((hasDerivAt_const x R).div (hasDerivAt_exp x) (exp_pos x).ne').sub_const 1
    have h1 : HasDerivAt φ ((0 * rexp x - R * rexp x) / rexp x ^ 2) x := this
    have := (exp_pos x).ne'
    exact h1.congr_deriv (by field_simp; ring)
  have hinj : Set.InjOn φ Set.univ := by
    intro x _ y _ h
    simp only [hφ, sub_left_inj] at h
    have h2 : exp x = exp y := by
      have := congrArg (fun u => R / u) h
      simp only [div_div_cancel₀ hR.ne'] at this
      field_simp at h
      nlinarith [exp_pos x, exp_pos y]
    exact exp_injective h2
  have himg : Set.Ici c ⊆ φ '' Set.univ := by
    intro t ht
    have ht1 : 0 < t + 1 := by simp at ht; linarith
    refine ⟨log (R / (t+1)), trivial, ?_⟩
    simp only [hφ]
    rw [exp_log (div_pos hR ht1)]
    field_simp
    ring
  set g : ℝ → ℝ≥0∞ := (Set.Ici c).indicator (fun t => ENNReal.ofReal (1/(t+1)) * F t) with hg
  have key := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun x _ => (hd x).hasDerivWithinAt) hinj g
  have lhs : ∫⁻ t in φ '' Set.univ, g t = ∫⁻ t in Set.Ici c, ENNReal.ofReal (1/(t+1)) * F t := by
    rw [hg, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_left.2 himg]
  rw [← lhs, key, Measure.restrict_univ]
  refine lintegral_congr fun x => ?_
  have hp : 0 < R / exp x := div_pos hR (exp_pos x)
  simp only [hg, Set.indicator, Set.mem_Ici]
  split_ifs with h
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
    have : |-(R / exp x)| * (1 / (φ x + 1)) = 1 := by
      simp only [hφ, abs_neg, abs_of_pos hp, sub_add_cancel]; field_simp
    rw [this, ENNReal.ofReal_one, one_mul]
  · simp

lemma vol0 (S : Set (Fin 0 → ℝ)) (h : S = Set.univ) : volume S = 1 := by
  subst h; rw [volume_pi, Measure.pi_univ]; simp

lemma main_ind (q : Bool → ℕ → Bool → ℝ → ℝ → ℝ≥0∞) (a b : ℝ)
    (hq : ∀ j n i s R, (if i = true then (95:ℝ)/100 else 198/100) ≤ s → 0 < R →
     q j 0 i s R = (if i=j ∧ R∈Set.Icc a b ∧ 2*s<R then 1 else 0) ∧
     q j (n+1) i s R =
      ∫⁻ t in Set.Ici (if i then max 2 (s-1) else s-1), ENNReal.ofReal (1/(t+1)) *
        q j n (!i) t (R*t/(t+1))) (j : Bool) :
    ∀ n i s R, (if i = true then (95:ℝ)/100 else 198/100) ≤ s → 0 < R →
      q j n i s R = volume (EE a b j n i s R) := by
  intro n
  induction n with
  | zero =>
    intro i s R hs hR
    rw [(hq j 0 i s R hs hR).1]
    split_ifs with hc
    · rw [vol0]
      ext y
      simp only [EE, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      refine ⟨fun p => p.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, ?_, ?_, fun _ => hc.2.2⟩
      · simpa using hc.2.1
      · simpa using hc.1
    · symm
      rw [measure_eq_zero_iff_ae_notMem]
      refine Filter.Eventually.of_forall fun y hy => hc ?_
      obtain ⟨-, -, -, -, h5, h6, h7⟩ := hy
      exact ⟨by simpa using h6, by simpa using h5, h7 rfl⟩
  | succ n ih =>
    intro i s R hs hR
    rw [(hq j n i s R hs hR).2, vol_succ _ (EE_meas a b j (n+1) i s R)]
    have hlo : -1 < (if i then max 2 (s-1) else s-1) := by
      cases i
      · simp at hs ⊢; linarith
      · rw [if_pos rfl]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    rw [setLIntegral_congr_fun measurableSet_Ici (g := fun t => ENNReal.ofReal (1/(t+1)) *
        volume (EE a b j n (!i) t (R*t/(t+1)))) ?_]
    · rw [cov R hR _ hlo]
      refine lintegral_congr fun x => ?_
      have hset : {z : Fin n → ℝ | (Fin.cons x z : Fin (n+1) → ℝ) ∈ EE a b j (n+1) i s R} =
          {z | (if i then max 2 (s-1) else s-1) ≤ R / exp x - 1 ∧
            z ∈ EE a b j n (!i) (R / exp x - 1) (R - exp x)} := by
        ext z; exact slice a b j n i s R hs hR x z
      rw [hset]
      by_cases h : (if i then max 2 (s-1) else s-1) ≤ R / exp x - 1
      · rw [if_pos h]
        have h2 : {z | (if i then max 2 (s-1) else s-1) ≤ R / exp x - 1 ∧
            z ∈ EE a b j n (!i) (R / exp x - 1) (R - exp x)} = EE a b j n (!i) (R / exp x - 1) (R - exp x) :=
          Set.ext fun z => ⟨fun hz => hz.2, fun hz => ⟨h, hz⟩⟩
        have h3 : R * (R / exp x - 1) / (R / exp x - 1 + 1) = R - exp x := by
          have := exp_pos x
          field_simp
          rw [sub_add_cancel]
          field_simp
        rw [h2, h3]
      · rw [if_neg h]
        have h2 : {z | (if i then max 2 (s-1) else s-1) ≤ R / exp x - 1 ∧
            z ∈ EE a b j n (!i) (R / exp x - 1) (R - exp x)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun z hz => h hz.1
        rw [h2, measure_empty]
    · intro t ht
      simp only [Set.mem_Ici] at ht
      have ht0 : (if (!i) = true then (95:ℝ)/100 else 198/100) ≤ t := by
        cases i
        · simp at hs ht ⊢; linarith
        · simp at ht ⊢; linarith [le_max_left 2 (s-1)]
      have htp : 0 < t := by linarith [show (0:ℝ) < (if (!i) = true then (95:ℝ)/100 else 198/100) by split_ifs <;> norm_num]
      dsimp only
      rw [ih (!i) t (R*t/(t+1)) ht0 (by positivity)]

end OMAH2Proof

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro q a b hq j n R U hU hR hRU
  have hU0 : 0 < U := by linarith
  have hs : (if false = true then (95:ℝ)/100 else 198/100) ≤ R/U := by simpa using hRU
  rw [OMAH2Proof.main_ind q a b hq j n false (R/U) R hs hR]
  have hpar : ∀ k : ℕ, Even (k+1) ↔ (false ^^ decide (Odd k)) = true := by
    intro k; simp [Nat.even_add_one, Nat.not_even_iff_odd]
  have hle : ∀ e : ℝ, R / U * e ≤ R ↔ e ≤ U := by
    intro e
    rw [div_mul_eq_mul_div, div_le_iff₀ hU0]
    constructor
    · intro h; exact le_of_mul_le_mul_left h hR
    · intro h; exact mul_le_mul_of_nonneg_left h hR.le
  have h2s : 2 * (R / U) < R := by
    rw [mul_div_assoc', div_lt_iff₀ hU0]; nlinarith
  split_ifs with hp
  · apply le_antisymm
    · apply measure_mono
      rintro y ⟨h1, h2, h3, h4, h5, -, -⟩
      exact ⟨h1, fun k => ⟨(h2 k).le, (hle _).1 (h3 k)⟩, fun k hk => h4 k ((hpar k.val).1 hk), h5⟩
    · have hsub : {y : Fin n → ℝ | Antitone y ∧ (∀ i, 2≤exp (y i) ∧ exp (y i)≤U) ∧
          (∀ i : Fin n, Even (i.val+1) → 2*exp (y i)≤R-∑ k ∈ Finset.univ.filter (· ≤ i),exp (y k)) ∧
          (R-∑ i,exp (y i))∈Set.Icc a b} ⊆
          OMAH2Proof.EE a b j n false (R/U) R ∪ ⋃ k : Fin n, {y | y k = log 2} := by
        rintro y ⟨h1, h2, h4, h5⟩
        by_cases hk : ∃ k, y k = log 2
        · right; obtain ⟨k, hk⟩ := hk; exact Set.mem_iUnion.2 ⟨k, hk⟩
        · left
          push Not at hk
          refine ⟨h1, fun k => ?_, fun k => (hle _).2 (h2 k).2, fun k hk' => h4 k ((hpar k.val).2 hk'),
            h5, by simpa using hp, fun _ => h2s⟩
          refine lt_of_le_of_ne (h2 k).1 fun he => hk k ?_
          rw [he, log_exp]
      calc _ ≤ _ := measure_mono hsub
        _ ≤ _ := measure_union_le _ _
        _ = _ := by
          rw [measure_iUnion_null (fun k => ?_), add_zero]
          rw [volume_pi]; exact Measure.pi_hyperplane _ k _
  · have : OMAH2Proof.EE a b j n false (R/U) R = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => hp ?_
      simpa using hy.2.2.2.2.2.1
    rw [this, measure_empty]
