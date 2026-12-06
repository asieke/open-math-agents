import OMAStatements.S_mo_254825
import Mathlib

namespace MO254825

open scoped TensorProduct
open Matrix

abbrev A := Matrix (Fin 2) (Fin 2) ℂ

instance instLRA : LieRing A := LieRing.ofAssociativeRing

def P : LieSubalgebra ℝ A where
  carrier := {x | x.trace = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.trace_add, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.trace_smul, hx, smul_zero]
  lie_mem' := by
    intro x y _ _
    simp only [Set.mem_ofPred_eq, Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm x y,
      sub_self]

lemma mem_P (x : A) : x ∈ P ↔ x.trace = 0 := Iff.rfl

def mk (a b c : ℂ) : P := ⟨!![a, b; c, -a], by
  rw [mem_P, Matrix.trace_fin_two]; simp⟩

lemma mk_val (a b c : ℂ) : ((mk a b c : P) : A) = !![a, b; c, -a] := rfl

lemma mk_eta (x : P) : x = mk ((x : A) 0 0) ((x : A) 0 1) ((x : A) 1 0) := by
  have h := x.2
  rw [mem_P, Matrix.trace_fin_two] at h
  apply Subtype.ext
  rw [mk_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination h

lemma lie_mk (a b c a' b' c' : ℂ) :
    ⁅mk a b c, mk a' b' c'⁆ = mk (b * c' - c * b') (2 * (a * b' - b * a')) (2 * (c * a' - a * c')) := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, mk_val, mk_val, mk_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma mk_congr {a b c a' b' c' : ℂ} (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    mk a b c = mk a' b' c' := by subst h1 h2 h3; rfl

lemma mk_add (a b c a' b' c' : ℂ) : mk a b c + mk a' b' c' = mk (a + a') (b + b') (c + c') := by
  apply Subtype.ext
  change (mk a b c : A) + (mk a' b' c' : A) = _
  simp only [mk_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp; ring

lemma mk_zero : mk 0 0 0 = 0 := by
  apply Subtype.ext
  rw [mk_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma mem_of_eq {I : LieIdeal ℝ P} {x y : P} (h : x ∈ I) (e : x = y) : y ∈ I := e ▸ h

lemma mk_zero_ne : mk 1 0 0 ≠ 0 := by
  intro h
  have := congrArg (fun x : P => (x : A) 0 0) h
  simp [mk_val] at this

instance simpleP : LieAlgebra.IsSimple ℝ P where
  eq_bot_or_eq_top I := by
    by_cases h : ∃ x ∈ I, x ≠ 0
    · right
      obtain ⟨x, hxI, hx0⟩ := h
      rw [mk_eta x] at hxI hx0
      generalize (x : A) 0 0 = a at hxI hx0
      generalize (x : A) 0 1 = b at hxI hx0
      generalize (x : A) 1 0 = c at hxI hx0
      have step1 : ∃ ν : ℂ, ν ≠ 0 ∧ mk 0 ν 0 ∈ I := by
        by_cases hc : c = 0
        · subst hc
          by_cases ha : a = 0
          · subst ha
            refine ⟨b, ?_, hxI⟩
            rintro rfl
            exact hx0 mk_zero
          · refine ⟨-2 * a, by simpa using ha, ?_⟩
            have := I.lie_mem (x := mk 0 1 0) hxI
            rw [lie_mk] at this
            exact mem_of_eq this (mk_congr (by ring) (by ring) (by ring))
        · refine ⟨-2 * c, by simpa using hc, ?_⟩
          have := I.lie_mem (x := mk 0 1 0) (I.lie_mem (x := mk 0 1 0) hxI)
          rw [lie_mk, lie_mk] at this
          exact mem_of_eq this (mk_congr (by ring) (by ring) (by ring))
      obtain ⟨ν, hν, hνI⟩ := step1
      have hE : ∀ μ : ℂ, mk 0 μ 0 ∈ I := by
        intro μ
        have := I.lie_mem (x := mk (μ / (2 * ν)) 0 0) hνI
        rw [lie_mk] at this
        refine mem_of_eq this (mk_congr ?_ ?_ ?_) <;> field_simp <;> ring
      have hH : ∀ μ : ℂ, mk μ 0 0 ∈ I := by
        intro μ
        have := I.lie_mem (x := mk 0 0 (-μ)) (hE 1)
        rw [lie_mk] at this
        exact mem_of_eq this (mk_congr (by ring) (by ring) (by ring))
      have hF : ∀ μ : ℂ, mk 0 0 μ ∈ I := by
        intro μ
        have := I.lie_mem (x := mk 0 0 1) (hH (μ / 2))
        rw [lie_mk] at this
        exact mem_of_eq this (mk_congr (by ring) (by ring) (by ring))
      rw [eq_top_iff]
      intro p _
      rw [mk_eta p]
      have e : mk ((p : A) 0 0) ((p : A) 0 1) ((p : A) 1 0) =
          mk ((p : A) 0 0) 0 0 + mk 0 ((p : A) 0 1) 0 + mk 0 0 ((p : A) 1 0) := by
        rw [mk_add, mk_add]; apply mk_congr <;> ring
      rw [e]
      exact I.add_mem (I.add_mem (hH _) (hE _)) (hF _)
    · left
      push Not at h
      rw [eq_bot_iff]
      intro x hx
      rw [LieSubmodule.mem_bot]
      exact h x hx
  non_abelian := by
    intro hab
    have := hab.trivial (mk 0 1 0) (mk 0 0 1)
    rw [lie_mk] at this
    apply mk_zero_ne
    rw [← this]
    apply mk_congr <;> ring


lemma mk_smul (r : ℝ) (a b c : ℂ) : r • mk a b c = mk (r * a) (r * b) (r * c) := by
  apply Subtype.ext
  change r • (mk a b c : A) = _
  simp only [mk_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]

def E : P := mk 0 1 0
def E' : P := mk 0 Complex.I 0
def F : P := mk 0 0 1
def F' : P := mk 0 0 Complex.I
def H : P := mk 1 0 0
def H' : P := mk Complex.I 0 0

lemma mk_decomp (a b c : ℂ) : mk a b c = a.re • H + a.im • H' + b.re • E + b.im • E' +
    c.re • F + c.im • F' := by
  simp only [H, H', E, E', F, F', mk_smul, mk_add]
  apply mk_congr <;> apply Complex.ext <;> simp

noncomputable def C1 : P ⊗[ℝ] P := E ⊗ₜ F + F ⊗ₜ E - E' ⊗ₜ F' - F' ⊗ₜ E' + (1/2 : ℝ) • (H ⊗ₜ H) -
  (1/2 : ℝ) • (H' ⊗ₜ H')

noncomputable def C2 : P ⊗[ℝ] P := E ⊗ₜ F' + F' ⊗ₜ E + E' ⊗ₜ F + F ⊗ₜ E' + (1/2 : ℝ) • (H ⊗ₜ H') +
  (1/2 : ℝ) • (H' ⊗ₜ H)

lemma C1_inv (x : P) : ⁅x, C1⁆ = 0 := by
  rw [mk_eta x]
  generalize (x : A) 0 0 = a
  generalize (x : A) 0 1 = b
  generalize (x : A) 1 0 = c
  simp only [C1, E, E', F, F', H, H', lie_add, lie_sub, lie_smul,
    TensorProduct.LieModule.lie_tmul_right, lie_mk]
  simp only [mk_decomp]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.tmul_smul, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.neg_re,
    Complex.neg_im]
  simp only [mul_zero, zero_mul, mul_one, one_mul, sub_zero, zero_sub, add_zero, zero_add,
    zero_smul, smul_zero, smul_add, smul_sub, smul_smul, neg_zero, sub_self, smul_neg, one_smul]
  module

lemma C2_inv (x : P) : ⁅x, C2⁆ = 0 := by
  rw [mk_eta x]
  generalize (x : A) 0 0 = a
  generalize (x : A) 0 1 = b
  generalize (x : A) 1 0 = c
  simp only [C2, E, E', F, F', H, H', lie_add, lie_sub, lie_smul,
    TensorProduct.LieModule.lie_tmul_right, lie_mk]
  simp only [mk_decomp]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.tmul_smul, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.neg_re,
    Complex.neg_im]
  simp only [mul_zero, zero_mul, mul_one, one_mul, sub_zero, zero_sub, add_zero, zero_add,
    zero_smul, smul_zero, smul_add, smul_sub, smul_smul, neg_zero, sub_self, smul_neg, one_smul]
  module


noncomputable def B : P →ₗ[ℝ] P →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun x y : P => ((x : A) * (y : A)).trace)
    (fun x y z => by simp [add_mul, Matrix.trace_add])
    (fun r x y => by simp [Matrix.trace_smul])
    (fun x y z => by simp [mul_add, Matrix.trace_add])
    (fun r x y => by simp [Matrix.trace_smul])

noncomputable def φ : P ⊗[ℝ] P →ₗ[ℝ] ℂ := TensorProduct.lift B

lemma φ_mk (a b c a' b' c' : ℂ) :
    φ (mk a b c ⊗ₜ mk a' b' c') = 2 * a * a' + b * c' + c * b' := by
  simp only [φ, TensorProduct.lift.tmul, B, LinearMap.mk₂_apply, mk_val]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma φ_C1 : φ C1 = 6 := by
  simp only [C1, map_add, map_sub, map_smul, E, E', F, F', H, H', φ_mk]
  apply Complex.ext <;> simp <;> norm_num

lemma φ_C2 : φ C2 = 6 * Complex.I := by
  simp only [C2, map_add, map_sub, map_smul, E, E', F, F', H, H', φ_mk]
  apply Complex.ext <;> simp <;> norm_num

noncomputable def g : A →ₗ[ℝ] P ⊗[ℝ] P :=
  (Complex.reLm ∘ₗ Matrix.traceLinearMap (Fin 2) ℝ ℂ).smulRight C1 +
  (Complex.imLm ∘ₗ Matrix.traceLinearMap (Fin 2) ℝ ℂ).smulRight C2

lemma g_apply (a : A) : g a = a.trace.re • C1 + a.trace.im • C2 := rfl

lemma g_inv (a : A) (x : P) : ⁅x, g a⁆ = 0 := by
  rw [g_apply, lie_add, lie_smul, lie_smul, C1_inv, C2_inv, smul_zero, smul_zero, add_zero]

lemma g_eq_zero (a : A) : g a = 0 ↔ a.trace = 0 := by
  constructor
  · intro h
    have := congrArg φ h
    rw [g_apply, map_add, map_smul, map_smul, φ_C1, φ_C2, map_zero] at this
    have hr := congrArg Complex.re this
    have hi := congrArg Complex.im this
    simp at hr hi
    apply Complex.ext
    · simp; linarith
    · simp; linarith
  · intro h
    rw [g_apply, h]
    simp

noncomputable abbrev Q : LieSubmodule ℝ P A := ⊤

noncomputable def δ : Q →ₗ⁅ℝ,P⁆ (P ⊗[ℝ] P) where
  toFun q := g (q : A)
  map_add' x y := by simp
  map_smul' r x := by simp
  map_lie' := by
    intro x m
    show g _ = ⁅x, g _⁆
    rw [g_inv, LieSubmodule.coe_bracket, LieSubalgebra.coe_bracket_of_module, g_eq_zero,
      Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

lemma comm_lie (p : P) (T : P ⊗[ℝ] P) :
    TensorProduct.map P.toSubmodule.subtype P.toSubmodule.subtype ⁅p, T⁆ =
      ((1 : A) ⊗ₜ[ℝ] (p : A) + (p : A) ⊗ₜ[ℝ] (1 : A)) *
        TensorProduct.map P.toSubmodule.subtype P.toSubmodule.subtype T -
      TensorProduct.map P.toSubmodule.subtype P.toSubmodule.subtype T *
        ((1 : A) ⊗ₜ[ℝ] (p : A) + (p : A) ⊗ₜ[ℝ] (1 : A)) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, TensorProduct.map_tmul,
      TensorProduct.map_tmul, TensorProduct.map_tmul]
    simp only [Submodule.subtype_apply, LieSubalgebra.coe_bracket, Ring.lie_def, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub]
    abel
  | add x y hx hy =>
    rw [lie_add, map_add, hx, hy, map_add]
    noncomm_ring

lemma central (s : ℂ) (X : A ⊗[ℝ] A) :
    X * ((1 : A) ⊗ₜ[ℝ] (s • (1 : A)) + (s • (1 : A)) ⊗ₜ[ℝ] (1 : A)) =
      ((1 : A) ⊗ₜ[ℝ] (s • (1 : A)) + (s • (1 : A)) ⊗ₜ[ℝ] (1 : A)) * X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      smul_mul_assoc, mul_smul_comm]
  | add x y hx hy => rw [add_mul x y, mul_add _ x y, hx, hy]

lemma key (T : P ⊗[ℝ] P) (hT : ∀ p : P, ⁅p, T⁆ = 0) (w : A) :
    TensorProduct.map P.toSubmodule.subtype P.toSubmodule.subtype T *
        ((1 : A) ⊗ₜ[ℝ] w + w ⊗ₜ[ℝ] (1 : A)) -
      ((1 : A) ⊗ₜ[ℝ] w + w ⊗ₜ[ℝ] (1 : A)) *
        TensorProduct.map P.toSubmodule.subtype P.toSubmodule.subtype T = 0 := by
  have hp : w - (w.trace / 2) • (1 : A) ∈ P := by
    rw [mem_P, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
    simp
  have h1 := comm_lie ⟨_, hp⟩ T
  rw [hT, map_zero, eq_comm, sub_eq_zero] at h1
  have hw : (1 : A) ⊗ₜ[ℝ] w + w ⊗ₜ[ℝ] (1 : A) =
      ((1 : A) ⊗ₜ[ℝ] (w - (w.trace / 2) • (1 : A)) + (w - (w.trace / 2) • (1 : A)) ⊗ₜ[ℝ] (1 : A)) +
      ((1 : A) ⊗ₜ[ℝ] ((w.trace / 2) • (1 : A)) + ((w.trace / 2) • (1 : A)) ⊗ₜ[ℝ] (1 : A)) := by
    rw [TensorProduct.tmul_sub, TensorProduct.sub_tmul]
    abel
  rw [hw, mul_add, add_mul, central]
  erw [h1]
  abel


instance finP : FiniteDimensional ℝ P := FiniteDimensional.finiteDimensional_submodule P.toSubmodule

instance finQ : FiniteDimensional ℝ Q := FiniteDimensional.finiteDimensional_submodule Q.toSubmodule

lemma rank_bound :
    2 ≤ Module.finrank ℝ (Q.toSubmodule ⧸ P.toSubmodule.comap Q.toSubmodule.subtype) := by
  let N := P.toSubmodule.comap Q.toSubmodule.subtype
  let x1 : Q.toSubmodule := ⟨1, LieSubmodule.mem_top _⟩
  let x2 : Q.toSubmodule := ⟨Complex.I • (1 : A), LieSubmodule.mem_top _⟩
  have hli : LinearIndependent ℝ ![N.mkQ x1, N.mkQ x2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hst
    have h2 : (s • (1 : A) + t • (Complex.I • (1 : A))).trace = 0 := hst
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one] at h2
    have hr := congrArg Complex.re h2
    have hi := congrArg Complex.im h2
    simp at hr hi
    exact ⟨hr, hi⟩
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  exact this

end MO254825

open MO254825

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254825.main) := by
  intro h
  have hker : ∀ q : Q, δ q = 0 ↔ (q : A) ∈ P := fun q => (g_eq_zero _).trans (mem_P _).symm
  have h' := h ℝ A P Q (fun x _ => LieSubmodule.mem_top x) rank_bound δ hker
  obtain ⟨z, w, -, -, -, u, hu, hne⟩ := h'
  apply hne
  have k1 := key (δ z) (fun p => g_inv _ p) (w : A)
  have k2 := key (δ w) (fun p => g_inv _ p) (z : A)
  rw [k1, zero_add, ← neg_sub, k2, neg_zero] at hu
  have inj := Module.Flat.rTensor_preserves_injective_linearMap (M := A)
    Q.toSubmodule.subtype Subtype.val_injective
  have hu0 : u = 0 := inj (by rw [map_zero]; exact hu)
  rw [hu0, map_zero]
