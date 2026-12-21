import OMAStatements.S_mo_357694
import Mathlib

open Polynomial Set Topology

namespace OMA.P_mo_357694
open OMA.S_mo_357694 (Torus trop base strip)

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)

lemma coe_eq_iff (a b : ℝ) :
    (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) ↔ ∃ n : ℤ, a = n + b := by
  constructor
  · intro h
    have h' := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).mp h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h'
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    push_cast
    linarith
  · rintro ⟨n, rfl⟩
    apply (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).mpr
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    push_cast
    ring

noncomputable def scale (q : K) (hq : q ≠ 0) (n : ℤ) (x : Torus v) : Torus v :=
  ⟨fun p => x.val (p.comp (C (q ^ n) * X)), by
    obtain ⟨h0, hC, hmul, hna, hX⟩ := x.2
    refine ⟨fun p => h0 _, fun c => by simp [hC], fun p r => by simp [mul_comp, hmul],
      fun p r => by simpa only [add_comp] using hna _ _, ?_⟩
    simp only [X_comp]
    rw [hmul, hC]
    exact mul_pos (v.pos (zpow_ne_zero n hq)) hX⟩

lemma comp_scale (a b : K) (p : K[X]) :
    (p.comp (C a * X)).comp (C b * X) = p.comp (C (a * b) * X) := by
  rw [comp_assoc]
  congr 1
  simp only [mul_comp, C_comp, X_comp, C_mul]
  ring

section
variable (q : K) (hq : q ≠ 0)

lemma scale_scale (n m : ℤ) (x : Torus v) :
    scale v q hq m (scale v q hq n x) = scale v q hq (n + m) x := by
  apply Subtype.ext
  funext p
  show x.val ((p.comp (C (q ^ m) * X)).comp (C (q ^ n) * X)) = x.val (p.comp (C (q ^ (n + m)) * X))
  rw [comp_scale, zpow_add₀ hq, mul_comm (q ^ n)]

lemma scale_zero (x : Torus v) : scale v q hq 0 x = x := by
  apply Subtype.ext
  funext p
  show x.val (p.comp (C (q ^ (0:ℤ)) * X)) = x.val p
  simp

lemma scale_cont (n : ℤ) : Continuous (scale v q hq n) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun p => (continuous_apply _).comp continuous_subtype_val

def Q : Setoid (Torus v) where
  r x y := ∃ n : ℤ, ∀ p, y.val p = x.val (p.comp (C (q ^ n) * X))
  iseqv := by
    refine ⟨fun x => ⟨0, fun p => by simp⟩, ?_, ?_⟩
    · rintro x y ⟨n, hn⟩
      have hy : y = scale v q hq n x := Subtype.ext (funext hn)
      refine ⟨-n, fun p => ?_⟩
      have := congrArg (fun z : Torus v => z.val p) (scale_scale v q hq n (-n) x)
      simp only [add_neg_cancel, scale_zero] at this
      rw [hy, ← this]
      rfl
    · rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
      have hy : y = scale v q hq n x := Subtype.ext (funext hn)
      have hz : z = scale v q hq m y := Subtype.ext (funext hm)
      refine ⟨n + m, fun p => ?_⟩
      rw [hz, hy, scale_scale]
      rfl

lemma rel_scale (n : ℤ) (x : Torus v) : (Q v q hq).r x (scale v q hq n x) := ⟨n, fun _ => rfl⟩

lemma eq_scale_of_rel {x y : Torus v} (h : (Q v q hq).r x y) : ∃ n, y = scale v q hq n x := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, Subtype.ext (funext hn)⟩

omit hq in
lemma logq_neg (hq' : q ≠ 0) (hq1 : v q < 1) : Real.log (v q) < 0 := Real.log_neg (v.pos hq') hq1

lemma trop_scale (hq1 : v q < 1) (n : ℤ) (x : Torus v) :
    trop v q (scale v q hq n x) = trop v q x + n := by
  have hL := (logq_neg v q hq hq1).ne
  have hX := x.2.2.2.2.2
  obtain ⟨_, hC, hmul, _, _⟩ := x.2
  unfold trop
  have e : (scale v q hq n x).val X = v q ^ n * x.val X := by
    show x.val (X.comp (C (q ^ n) * X)) = _
    rw [X_comp, hmul, hC, map_zpow₀]
  rw [e, Real.log_mul (zpow_ne_zero n (v.pos hq).ne') hX.ne', Real.log_zpow]
  field_simp
  ring

end

lemma trop_cont (q : K) : Continuous (trop v q) := by
  unfold trop
  exact (((continuous_apply X).comp continuous_subtype_val).log
    (fun x => x.2.2.2.2.2.ne')).div_const _

noncomputable def gauss (hv : IsNonarchimedean v) (r : ℝ) (hr : 0 < r) : Torus v :=
  ⟨fun p => p.gaussNorm v r, by
    refine ⟨fun p => Polynomial.gaussNorm_nonneg (p := p) (v := v) hr.le, fun c => by simp,
      fun p s => Polynomial.gaussNorm_mul (c := r) hv hr p s,
      Polynomial.isNonarchimedean_gaussNorm (v := v) hv hr.le, ?_⟩
    show 0 < (X : K[X]).gaussNorm v r
    rw [← monomial_one_one_eq_X, gaussNorm_monomial, map_one, pow_one, one_mul]
    exact hr⟩

lemma trop_surj (hv : IsNonarchimedean v) (q : K) (hq : q ≠ 0) (hq1 : v q < 1) :
    Function.Surjective (trop v q) := by
  intro t
  have hL := (logq_neg v q hq hq1).ne
  refine ⟨gauss v hv (Real.exp (t * Real.log (v q))) (Real.exp_pos _), ?_⟩
  unfold trop
  show Real.log ((X : K[X]).gaussNorm v (Real.exp (t * Real.log (v q)))) / Real.log (v q) = t
  rw [← monomial_one_one_eq_X, gaussNorm_monomial, map_one, pow_one, one_mul, Real.log_exp]
  field_simp

end OMA.P_mo_357694

open OMA.P_mo_357694

theorem OMA.solution : type_of% @OMA.S_mo_357694.main := by
  intro K _ v hv q hq hq1
  have hL := (logq_neg v q hq hq1).ne
  let QQ := Q v q hq
  have hwd : ∀ x y : OMA.S_mo_357694.Torus v, QQ.r x y →
      OMA.S_mo_357694.base (OMA.S_mo_357694.trop v q x) =
        OMA.S_mo_357694.base (OMA.S_mo_357694.trop v q y) := by
    intro x y h
    obtain ⟨n, rfl⟩ := eq_scale_of_rel v q hq h
    rw [trop_scale v q hq hq1]
    symm
    exact (coe_eq_iff _ _).mpr ⟨n, by ring⟩
  let ρ : Quotient QQ → AddCircle (1 : ℝ) :=
    Quotient.lift (fun x => OMA.S_mo_357694.base (OMA.S_mo_357694.trop v q x)) hwd
  have hbase : Continuous OMA.S_mo_357694.base := continuous_quotient_mk'
  have hρ : Continuous ρ := (hbase.comp (trop_cont v q)).quotient_lift _
  have hopen : ∀ a : ℝ, IsOpen (OMA.S_mo_357694.strip v q a) :=
    fun a => isOpen_Ioo.preimage (trop_cont v q)
  refine ⟨trop_cont v q, trop_surj v hv q hq hq1, QQ, fun x y => Iff.rfl, ρ, hρ, ?_,
    fun x => rfl, ?_, ?_⟩
  · intro t
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨x, hx⟩ := trop_surj v hv q hq hq1 s
    refine ⟨Quotient.mk QQ x, ?_⟩
    show OMA.S_mo_357694.base (OMA.S_mo_357694.trop v q x) = _
    rw [hx]
    rfl
  · intro t
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact ⟨s - 1/2, s, ⟨by linarith, by linarith⟩, rfl⟩
  · intro a
    refine ⟨?_, ?_, ?_⟩
    · have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
      exact (AddCircle.openPartialHomeomorphCoe (1:ℝ) a).isOpenEmbedding_restrict
    · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_quotient_mk'.comp continuous_subtype_val) ?_ ?_
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        have hr : QQ.r x y := Quotient.exact hxy
        obtain ⟨n, rfl⟩ := eq_scale_of_rel v q hq hr
        have h1 : OMA.S_mo_357694.trop v q x ∈ Ioo a (a + 1) := hx
        have h2 : OMA.S_mo_357694.trop v q (scale v q hq n x) ∈ Ioo a (a + 1) := hy
        rw [trop_scale v q hq hq1] at h2
        have hn1 : (n : ℝ) < 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
        have hn2 : (-1 : ℝ) < n := by linarith [h1.1, h1.2, h2.1, h2.2]
        have : n = 0 := by
          have := (show n < 1 by exact_mod_cast hn1)
          have := (show -1 < n by exact_mod_cast hn2)
          omega
        subst this
        apply Subtype.ext
        exact (scale_zero v q hq x).symm
      · intro U hU
        refine (isQuotientMap_quotient_mk' (s := QQ)).isOpen_preimage.mp ?_
        have hV : IsOpen (Subtype.val '' U : Set (OMA.S_mo_357694.Torus v)) :=
          (hopen a).isOpenMap_subtype_val U hU
        have heq : Quotient.mk' ⁻¹' ((fun x : OMA.S_mo_357694.strip v q a =>
            Quotient.mk QQ x.val) '' U) =
            ⋃ n : ℤ, scale v q hq n ⁻¹' (Subtype.val '' U) := by
          ext y
          simp only [mem_preimage, mem_image, mem_iUnion]
          constructor
          · rintro ⟨x, hxU, hxy⟩
            have hr : QQ.r x.val y := Quotient.exact hxy
            obtain ⟨n, rfl⟩ := eq_scale_of_rel v q hq hr
            refine ⟨-n, x, hxU, ?_⟩
            rw [scale_scale, add_neg_cancel, scale_zero]
          · rintro ⟨n, x, hxU, hx⟩
            refine ⟨x, hxU, ?_⟩
            rw [hx]
            exact (Quotient.sound (rel_scale v q hq n y)).symm
        rw [heq]
        exact isOpen_iUnion fun n => (scale_cont v q hq n).isOpen_preimage _ hV
    · ext w
      induction w using Quotient.inductionOn with
      | h y =>
        simp only [mem_image, mem_preimage]
        constructor
        · rintro ⟨x, hx, hxy⟩
          rw [← hxy]
          exact ⟨_, hx, rfl⟩
        · rintro ⟨s, hs, hsy⟩
          have hsy' : (s : AddCircle (1:ℝ)) = (OMA.S_mo_357694.trop v q y : AddCircle (1:ℝ)) :=
            hsy
          obtain ⟨k, hk⟩ := (coe_eq_iff _ _).mp hsy'.symm
          refine ⟨scale v q hq (-k) y, ?_, ?_⟩
          · show OMA.S_mo_357694.trop v q (scale v q hq (-k) y) ∈ Ioo a (a + 1)
            rw [trop_scale v q hq hq1, hk]
            push_cast
            convert hs using 1
            ring
          · exact (Quotient.sound (rel_scale v q hq (-k) y)).symm
