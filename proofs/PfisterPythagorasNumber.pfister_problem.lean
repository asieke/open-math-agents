import FormalConjectures.Paper.PfisterPythagorasNumber

/-!
# Computing the Pythagoras number from arithmetic obstruction graphs

The answer in dimension n is n+1 plus a finite count. For each k from
n+1 through 2^n−1 count one if there exist a natural d and a function
f from ℕ to ℕ such that, for every natural e,

    edge (n−1) k d e (f e) (f (e+1)) = true.

The graph uses only integers and rational arithmetic. The strict lower cut of the answer is
given by existence of an infinite path in an explicit recursive relation.
This formula does involve an unbounded path quantifier. It gives no
terminating evaluation algorithm in general. In particular it leaves
the numerical three-variable case and optimality of the bound 2^n open.

## The finite graph test

Fix m = n−1. A node gives a rational point in a coefficient cube and
a resolution R. For each budget e, gridValue evaluates a finite minimum
on the boundary of an output cube with mesh 1/R. Its objective is the
largest absolute column sum of a signed convolution of the coordinates.
A sufficiently large minimum excludes the whole input box of radius 2/R.
The next node refines this box by at least a factor four. Nested compact
boxes turn any path into one obstruction at every budget simultaneously.

The reduction uses Cassels reflection in one distinguished variable. For
input width d, every output numerator may have degree at most d in that
variable and a single denominator in just the other m variables suffices.
Compactness then comes from normalizing the output coefficients together.
Formal reality prevents a spurious solution with zero denominator.

## Quantitative results proved below

* grid_size. The grid before restriction to the boundary has
  (2R+1)^((1+k(d+1))(e+1)^m) points. The exponent has degree n−1 in e.
* cost_formula and error_bound. Put
  C = 4 [k(d+1) + (k+1)((d+1)(d+1)^m)^2] (e+1)^m.
  At input error at most r with r ≥ 1/R, the finite grid optimum differs
  from the exact minimum residual by at most C r. Recovering one missing
  exponent from the target column is what keeps this factor of degree m.
* budget_iff and dense_local. A uniform budget on a whole input cube is
  equivalent to a sequence of finite tests. A valid length bound gives
  local uniform budgets on a dense open subset of each closed input family.
* stabilizes and escapes. Given arbitrary observations of the input with
  error at most 1/R, a finite estimator eventually returns the least feasible
  budget if there is one, and tends to infinity otherwise.
* factor_two. Adding a fresh square X² costs nothing in the other degree
  budgets. Removing it from an affine representation costs at most doubling
  each budget for both numerator and denominator, by a cleared reflection.

For background see Pfister's 1971 ICM article, §4 Problem 1, and Cassels
1964, On the representation of rational functions as sums of squares,
cited in the imported Formal Conjectures file. We use the existing Lean
proof of Pfister's upper bound and the polynomial descent lemmas for
Cassels' theorem from the credited sources immediately below.
-/

/-
## Pfister's upper bound

For the finite upper endpoint we use the existing formal proof. It proves
the needed C_n property over the complex field, uses the multiplicativity
and pure subform lemmas for Pfister forms, and passes back to the real field.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H1.lean#L30-L1999 (via LTS Wiki)
namespace PfisterUpperBound

open Finset MvPolynomial Polynomial
open scoped BigOperators Classical

/- ## Section 1: Diagonal Quadratic Forms and Pfister's Preliminaries -/

section QuadForms

variable {K : Type*} [Field K] [CharZero K]

/-- Evaluation of a diagonal quadratic form `∑ i, d i * (v i) ^ 2`. -/
def evalDiag {α : Type*} [Fintype α] (d : α → K) (v : α → K) : K :=
  ∑ i, d i * v i ^ 2

/-- Associated symmetric bilinear form `∑ i, d i * u i * v i`. -/
def bilinDiag {α : Type*} [Fintype α] (d : α → K) (u v : α → K) : K :=
  ∑ i, d i * u i * v i

/-- Nondegeneracy of a diagonal form. -/
def Nondeg {α : Type*} (d : α → K) : Prop :=
  ∀ i, d i ≠ 0

/-- Representation of a scalar `c` by a diagonal form `d`. -/
def Represents {α : Type*} [Fintype α] (d : α → K) (c : K) : Prop :=
  ∃ v : α → K, evalDiag d v = c

/-- Isotropy of a diagonal form `d`. -/
def Isotropic {α : Type*} [Fintype α] (d : α → K) : Prop :=
  ∃ v : α → K, v ≠ 0 ∧ evalDiag d v = 0

/-- Equivalence (isometry) of diagonal quadratic forms via a `K`-linear equivalence. -/
def QEquiv {α β : Type*} [Fintype α] [Fintype β] (d₁ : α → K) (d₂ : β → K) : Prop :=
  ∃ e : (α → K) ≃ₗ[K] (β → K), ∀ v, evalDiag d₂ (e v) = evalDiag d₁ v

omit [CharZero K] in
private lemma evalDiag_add_smul {α : Type*} [Fintype α] (d u v : α → K) (t : K) :
    evalDiag d (u + t • v) = evalDiag d u + 2 * t * bilinDiag d u v + t ^ 2 * evalDiag d v := by
  simp only [evalDiag, bilinDiag, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [CharZero K] in
private lemma evalDiag_smul {α : Type*} [Fintype α] (d v : α → K) (t : K) :
    evalDiag d (t • v) = t ^ 2 * evalDiag d v := by
  simp only [evalDiag, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [CharZero K] in
private lemma evalDiag_scale {α : Type*} [Fintype α] (c : K) (d v : α → K) :
    evalDiag (c • d) v = c * evalDiag d v := by
  simp only [evalDiag, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [CharZero K] in
private lemma evalDiag_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (d₁ : α → K) (d₂ : β → K) (v : α ⊕ β → K) :
    evalDiag (Sum.elim d₁ d₂) v =
      evalDiag d₁ (fun a => v (Sum.inl a)) + evalDiag d₂ (fun b => v (Sum.inr b)) := by
  simp [evalDiag, Fintype.sum_sum_type]

omit [CharZero K] in
private lemma QEquiv.refl {α : Type*} [Fintype α] (d : α → K) : QEquiv d d :=
  ⟨LinearEquiv.refl K _, fun _ => rfl⟩

omit [CharZero K] in
private lemma QEquiv.symm {α β : Type*} [Fintype α] [Fintype β] {d₁ : α → K} {d₂ : β → K}
    (h : QEquiv d₁ d₂) : QEquiv d₂ d₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun v => ?_⟩
  have := he (e.symm v)
  simpa using this.symm

omit [CharZero K] in
private lemma QEquiv.trans {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {d₁ : α → K} {d₂ : β → K} {d₃ : γ → K}
    (h₁ : QEquiv d₁ d₂) (h₂ : QEquiv d₂ d₃) : QEquiv d₁ d₃ := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁.trans e₂, fun v => by simp [he₂, he₁]⟩

omit [CharZero K] in
private lemma QEquiv.represents_iff {α β : Type*} [Fintype α] [Fintype β]
    {d₁ : α → K} {d₂ : β → K} (h : QEquiv d₁ d₂) {c : K} :
    Represents d₁ c ↔ Represents d₂ c := by
  obtain ⟨e, he⟩ := h
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨e v, by rw [he, hv]⟩
  · rintro ⟨w, hw⟩
    refine ⟨e.symm w, ?_⟩
    have := he (e.symm w)
    simpa [hw] using this.symm

omit [CharZero K] in
private lemma QEquiv.isotropic_iff {α β : Type*} [Fintype α] [Fintype β]
    {d₁ : α → K} {d₂ : β → K} (h : QEquiv d₁ d₂) :
    Isotropic d₁ ↔ Isotropic d₂ := by
  obtain ⟨e, he⟩ := h
  constructor
  · rintro ⟨v, hv0, hv⟩
    refine ⟨e v, fun h0 => hv0 (e.injective (by simpa using h0)), by rw [he, hv]⟩
  · rintro ⟨w, hw0, hw⟩
    refine ⟨e.symm w, fun h0 => hw0 (e.symm.injective (by simpa using h0)), ?_⟩
    have := he (e.symm w)
    simpa [hw] using this.symm

omit [CharZero K] in
private lemma QEquiv.reindex {α β : Type*} [Fintype α] [Fintype β]
    (d : β → K) (σ : α ≃ β) : QEquiv (d ∘ σ) d := by
  refine ⟨LinearEquiv.funCongrLeft K K σ.symm, fun v => ?_⟩
  simp only [evalDiag, LinearEquiv.funCongrLeft_apply, Function.comp_apply]
  exact Fintype.sum_equiv σ.symm _ _ fun b => by simp

omit [CharZero K] in
private lemma QEquiv.scale {α β : Type*} [Fintype α] [Fintype β]
    {d₁ : α → K} {d₂ : β → K} (c : K) (h : QEquiv d₁ d₂) :
    QEquiv (c • d₁) (c • d₂) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun v => by rw [evalDiag_scale, evalDiag_scale, he]⟩

omit [CharZero K] in
private lemma QEquiv.sum {α₁ β₁ α₂ β₂ : Type*} [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    {d₁ : α₁ → K} {d₁' : β₁ → K} {d₂ : α₂ → K} {d₂' : β₂ → K}
    (h₁ : QEquiv d₁ d₁') (h₂ : QEquiv d₂ d₂') :
    QEquiv (Sum.elim d₁ d₂) (Sum.elim d₁' d₂') := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  let e : (α₁ ⊕ α₂ → K) ≃ₗ[K] (β₁ ⊕ β₂ → K) :=
    (LinearEquiv.sumArrowLequivProdArrow α₁ α₂ K K).trans
      ((LinearEquiv.prodCongr e₁ e₂).trans
        (LinearEquiv.sumArrowLequivProdArrow β₁ β₂ K K).symm)
  refine ⟨e, fun v => ?_⟩
  rw [evalDiag_sumElim, evalDiag_sumElim]
  have hL : (fun b => e v (Sum.inl b)) = e₁ (fun a => v (Sum.inl a)) := rfl
  have hR : (fun b => e v (Sum.inr b)) = e₂ (fun a => v (Sum.inr a)) := rfl
  rw [hL, hR, he₁, he₂]

omit [CharZero K] in
private lemma QEquiv.tensor_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {d₁ : α → K} {d₂ : β → K} (h : QEquiv d₁ d₂) (g : γ → K) :
    QEquiv (fun p : α × γ => d₁ p.1 * g p.2) (fun p : β × γ => d₂ p.1 * g p.2) := by
  obtain ⟨e, he⟩ := h
  let φ : (α × γ → K) ≃ₗ[K] (β × γ → K) :=
    { toFun := fun f p => e (fun a => f (a, p.2)) p.1
      invFun := fun f p => e.symm (fun b => f (b, p.2)) p.1
      map_add' := fun f₁ f₂ => by
        ext ⟨b, c⟩
        change e ((fun a => f₁ (a, c)) + (fun a => f₂ (a, c))) b = _
        simp
      map_smul' := fun r f => by
        ext ⟨b, c⟩
        change e (r • fun a => f (a, c)) b = _
        simp
      left_inv := fun f => by
        ext ⟨a, c⟩
        change e.symm (e (fun a' => f (a', c))) a = f (a, c)
        simp
      right_inv := fun f => by
        ext ⟨b, c⟩
        change e (e.symm (fun b' => f (b', c))) b = f (b, c)
        simp }
  refine ⟨φ, fun v => ?_⟩
  simp only [evalDiag, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc := he (fun a => v (a, c))
  simp only [evalDiag] at hc
  calc ∑ b : β, d₂ b * g c * (φ v (b, c)) ^ 2
      = g c * ∑ b : β, d₂ b * (e (fun a => v (a, c)) b) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        ring
    _ = g c * ∑ a : α, d₁ a * (v (a, c)) ^ 2 := by rw [hc]
    _ = ∑ a : α, d₁ a * g c * (v (a, c)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring

/-- Prop. 1a: An isotropic nondegenerate diagonal form is universal. -/
private lemma universal_of_isotropic {α : Type*} [Fintype α] {d : α → K}
    (hnd : Nondeg d) (hiso : Isotropic d) (c : K) : Represents d c := by
  obtain ⟨v, hv0, hv⟩ := hiso
  have hex : ∃ i : α, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv0 (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let w : α → K := fun j => if j = i₀ then (2 * d i₀ * v i₀)⁻¹ else 0
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hbw : 2 * bilinDiag d w v = 1 := by
    simp only [bilinDiag, w]
    rw [Finset.sum_eq_single i₀]
    · simp only [↓reduceIte]
      have hd0 : d i₀ ≠ 0 := hnd i₀
      field_simp [h2, hd0, hi₀]
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  refine ⟨w + (c - evalDiag d w) • v, ?_⟩
  rw [evalDiag_add_smul, hv, mul_zero, add_zero]
  have hcomm : 2 * (c - evalDiag d w) * bilinDiag d w v = (c - evalDiag d w) * (2 * bilinDiag d w v) := by
    ring
  rw [hcomm, hbw, mul_one]
  ring

omit [CharZero K] in
/-- Prop. 1b: If `d` is anisotropic and `d ⊕ ⟨-c⟩` is isotropic, then `d` represents `c`. -/
private lemma represents_of_anisotropic_add {α : Type*} [Fintype α] {d : α → K}
    (haniso : ¬ Isotropic d) {c : K}
    (hiso : Isotropic (Sum.elim d (fun _ : Unit => -c))) : Represents d c := by
  obtain ⟨w, hw0, hw⟩ := hiso
  rw [evalDiag_sumElim] at hw
  simp only [evalDiag, Finset.univ_unique, Finset.sum_singleton] at hw
  let u : α → K := fun a => w (Sum.inl a)
  let t : K := w (Sum.inr ())
  have hwu : evalDiag d u + -c * t ^ 2 = 0 := hw
  have ht : t ≠ 0 := by
    intro ht0
    apply haniso
    refine ⟨u, ?_, ?_⟩
    · intro hu0
      apply hw0
      ext x
      cases x with
      | inl a => exact congrFun hu0 a
      | inr b => cases b; exact ht0
    · rw [ht0, zero_pow two_ne_zero, mul_zero, add_zero] at hwu
      exact hwu
  refine ⟨t⁻¹ • u, ?_⟩
  rw [evalDiag_smul]
  have heq : evalDiag d u = c * t ^ 2 := by
    linear_combination hwu
  rw [heq]
  field_simp [ht]

omit [CharZero K] in
/-- Prop. 2: Binary equivalence `⟨a, b⟩ ≅ ⟨a + b, a * b * (a + b)⟩` when `a + b ≠ 0`. -/
private lemma binary_equiv {a b : K} (hc : a + b ≠ 0) :
    QEquiv (fun x : Bool => if x then b else a)
      (fun x : Bool => if x then a * b * (a + b) else a + b) := by
  let c := a + b
  let e : (Bool → K) ≃ₗ[K] (Bool → K) :=
    { toFun := fun f x => if x then (f true - f false) / c else (a * f false + b * f true) / c
      invFun := fun g x => if x then g false + a * g true else g false - b * g true
      map_add' := fun f₁ f₂ => by
        ext x; cases x <;> simp <;> ring
      map_smul' := fun r f => by
        ext x; cases x <;> simp <;> ring
      left_inv := fun f => by
        ext x; cases x <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          (dsimp only [c]; field_simp [hc]; ring)
      right_inv := fun g => by
        ext x; cases x <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          (dsimp only [c]; field_simp [hc]; ring) }
  refine ⟨e, fun v => ?_⟩
  simp only [evalDiag, Fintype.sum_bool, e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    ↓reduceIte, Bool.false_eq_true]
  dsimp only [c]
  field_simp [hc]
  ring

/-- The `n`-fold Pfister form `⟨1, a_0⟩ ⊗ ... ⊗ ⟨1, a_{n-1}⟩` indexed by `Fin n → Bool`. -/
def pfisterForm {n : ℕ} (a : Fin n → K) (s : Fin n → Bool) : K :=
  ∏ i : Fin n, if s i then a i else 1

/-- The pure subform `φ'` of an `n`-fold Pfister form (`s ≠ fun _ => false`). -/
def pfisterPure {n : ℕ} (a : Fin n → K) (s : {s : Fin n → Bool // s ≠ fun _ => false}) : K :=
  pfisterForm a s.1

private lemma pfisterForm_nondeg {n : ℕ} {a : Fin n → K} (ha : ∀ i, a i ≠ 0) :
    Nondeg (pfisterForm a) := by
  intro s
  unfold pfisterForm
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  cases s i <;> simp [ha i]

omit [CharZero K] in
private lemma pfisterForm_zero_entry {n : ℕ} (a : Fin n → K) :
    pfisterForm a (fun _ => false) = 1 := by
  simp [pfisterForm]

/-- Splitting `Fin (n + 1) → Bool` by the `0`-th coordinate. -/
private def splitFinBool (n : ℕ) : (Fin n → Bool) ⊕ (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun := Sum.elim (fun s => Fin.cons false s) (fun s => Fin.cons true s)
  invFun := fun s => if s 0 then Sum.inr (Fin.tail s) else Sum.inl (Fin.tail s)
  left_inv := fun x => by cases x <;> simp [Fin.tail_cons]
  right_inv := fun s => by
    cases h : s 0 with
    | false =>
      simp only
      ext i; refine Fin.cases ?_ ?_ i <;> simp [h, Fin.tail]
    | true =>
      simp only
      ext i; refine Fin.cases ?_ ?_ i <;> simp [h, Fin.tail]

omit [CharZero K] in
private lemma pfisterForm_cons_equiv {n : ℕ} (a₀ : K) (a : Fin n → K) :
    QEquiv (Sum.elim (pfisterForm a) (a₀ • pfisterForm a)) (pfisterForm (Fin.cons a₀ a)) := by
  have hcomp : pfisterForm (Fin.cons a₀ a) ∘ splitFinBool n =
      Sum.elim (pfisterForm a) (a₀ • pfisterForm a) := by
    ext x
    cases x with
    | inl s =>
      simp [splitFinBool, pfisterForm, Fin.prod_univ_succ]
    | inr s =>
      simp [splitFinBool, pfisterForm, Fin.prod_univ_succ]
  rw [← hcomp]
  exact QEquiv.reindex (pfisterForm (Fin.cons a₀ a)) (splitFinBool n)

omit [CharZero K] in
/-- Splitting `pfisterForm a ≅ ⟨1⟩ ⊕ pfisterPure a`. -/
private lemma pfisterForm_split_pure {n : ℕ} (a : Fin n → K) :
    QEquiv (Sum.elim (fun _ : Unit => (1 : K)) (pfisterPure a)) (pfisterForm a) := by
  let σ : Unit ⊕ {s : Fin n → Bool // s ≠ fun _ => false} ≃ (Fin n → Bool) :=
    { toFun := Sum.elim (fun _ => fun _ => false) Subtype.val
      invFun := fun s => if h : s = fun _ => false then Sum.inl () else Sum.inr ⟨s, h⟩
      left_inv := fun x => by
        cases x with
        | inl u => cases u; simp
        | inr s => simp [s.2]
      right_inv := fun s => by
        by_cases h : s = fun _ => false
        · simp [h]
        · simp [h] }
  have hcomp : pfisterForm a ∘ σ = Sum.elim (fun _ : Unit => (1 : K)) (pfisterPure a) := by
    ext x
    cases x with
    | inl u => simp [σ, pfisterForm_zero_entry]
    | inr s => rfl
  rw [← hcomp]
  exact QEquiv.reindex (pfisterForm a) σ

omit [CharZero K] in
private lemma pfisterForm_swap_first_two {n : ℕ} (a₀ a₁ : K) (a : Fin n → K) :
    QEquiv (pfisterForm (Fin.cons a₀ (Fin.cons a₁ a)))
      (pfisterForm (Fin.cons a₁ (Fin.cons a₀ a))) := by
  let swap01 : Fin (n + 2) ≃ Fin (n + 2) := Equiv.swap 0 1
  let σ : (Fin (n + 2) → Bool) ≃ (Fin (n + 2) → Bool) := Equiv.arrowCongr swap01 (Equiv.refl Bool)
  have hcomp : pfisterForm (Fin.cons a₁ (Fin.cons a₀ a)) ∘ σ =
      pfisterForm (Fin.cons a₀ (Fin.cons a₁ a)) := by
    ext s
    simp only [Function.comp_apply, pfisterForm, σ, Equiv.arrowCongr_apply, Equiv.refl_apply]

    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have htail : ∀ i : Fin n, Equiv.swap (0 : Fin (n + 2)) 1 i.succ.succ = i.succ.succ := fun i => by
      apply Equiv.swap_apply_of_ne_of_ne
      · exact Fin.succ_ne_zero _
      · intro h
        have hv := congrArg Fin.val h
        simp at hv
    simp only [swap01, Equiv.symm_swap, Fin.succ_zero_eq_one, Equiv.swap_apply_left,
      Equiv.swap_apply_right, htail]
    rcases Bool.eq_false_or_eq_true (s 0) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (s 1) with h1 | h1 <;>
      simp [h0, h1]; ring
  rw [← hcomp]
  exact QEquiv.reindex _ σ

omit [CharZero K] in
private lemma pfisterForm_represents_one {n : ℕ} (a : Fin n → K) :
    Represents (pfisterForm a) 1 := by
  refine ⟨fun s => if s = fun _ => false then 1 else 0, ?_⟩
  simp only [evalDiag]
  rw [Finset.sum_eq_single (fun _ : Fin n => false)]
  · simp [pfisterForm_zero_entry]
  · intro s _ hs; simp [hs]
  · intro h; exact (h (Finset.mem_univ _)).elim

omit [CharZero K] in
/-- Prop. 3 (Pfister): Every `n`-fold Pfister form is multiplicative. -/
private lemma pfister_multiplicative :
    ∀ {n : ℕ} {a : Fin n → K} (_ha : ∀ i, a i ≠ 0) {c : K} (_hc : c ≠ 0),
      Represents (pfisterForm a) c → QEquiv (c • pfisterForm a) (pfisterForm a)
  | 0, a, _, c, hc, ⟨v, hv⟩ => by
    have hcard : ∀ s : Fin 0 → Bool, s = Fin.elim0 := fun s => funext fun i => i.elim0
    have hv0 : (v Fin.elim0) ^ 2 = c := by
      rw [← hv]
      simp only [evalDiag]
      rw [Finset.sum_eq_single Fin.elim0]
      · simp [pfisterForm]
      · intro s _ hs; exact (hs (hcard s)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hne : v Fin.elim0 ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hv0; exact hc hv0.symm
    let e : ((Fin 0 → Bool) → K) ≃ₗ[K] ((Fin 0 → Bool) → K) :=
      LinearEquiv.smulOfNeZero K _ (v Fin.elim0) hne
    refine ⟨e, fun w => ?_⟩
    simp only [evalDiag, e, LinearEquiv.smulOfNeZero_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single Fin.elim0, Finset.sum_eq_single Fin.elim0]
    · simp only [pfisterForm, Finset.univ_eq_empty, Finset.prod_empty, one_mul, ← hv0]
      ring
    · intro s _ hs; exact (hs (hcard s)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro s _ hs; exact (hs (hcard s)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | n + 1, a, ha, c, hc, hrep => by
    let a₀ := a 0
    let a' : Fin n → K := Fin.tail a
    have ha₀ : a₀ ≠ 0 := ha 0
    have ha' : ∀ i, a' i ≠ 0 := fun i => ha i.succ
    have haeq : Fin.cons a₀ a' = a := Fin.cons_self_tail a
    have hsplit : QEquiv (Sum.elim (pfisterForm a') (a₀ • pfisterForm a')) (pfisterForm a) := by
      rw [← haeq]; exact pfisterForm_cons_equiv a₀ a'
    have hrep' : Represents (Sum.elim (pfisterForm a') (a₀ • pfisterForm a')) c :=
      hsplit.represents_iff.mpr hrep
    obtain ⟨w, hw⟩ := hrep'
    rw [evalDiag_sumElim, evalDiag_scale] at hw
    let x := evalDiag (pfisterForm a') (fun s => w (Sum.inl s))
    let y := evalDiag (pfisterForm a') (fun s => w (Sum.inr s))
    have hxy : x + a₀ * y = c := hw
    have hxrep : Represents (pfisterForm a') x := ⟨_, rfl⟩
    have hyrep : Represents (pfisterForm a') y := ⟨_, rfl⟩
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := by
        intro hy; rw [hx0, hy, mul_zero, add_zero] at hxy; exact hc hxy.symm
      have hcy : c = a₀ * y := by rw [hx0, zero_add] at hxy; exact hxy.symm
      have hyq : QEquiv (y • pfisterForm a') (pfisterForm a') :=
        pfister_multiplicative ha' hy0 hyrep
      have hsq : QEquiv ((a₀ * a₀) • pfisterForm a') (pfisterForm a') := by
        refine ⟨LinearEquiv.smulOfNeZero K _ a₀ ha₀, fun v => ?_⟩
        rw [evalDiag_scale, LinearEquiv.smulOfNeZero_apply, evalDiag_smul]
        ring
      have h1 : QEquiv (Sum.elim (c • pfisterForm a') (c • (a₀ • pfisterForm a')))
          (Sum.elim (a₀ • pfisterForm a') (pfisterForm a')) := by
        refine QEquiv.sum ?_ ?_
        · have heq : c • pfisterForm a' = a₀ • (y • pfisterForm a') := by
            ext s; simp [hcy, mul_assoc]
          rw [heq]; exact hyq.scale a₀
        · have heq : c • (a₀ • pfisterForm a') = (a₀ * a₀) • (y • pfisterForm a') := by
            ext s; simp [hcy]; ring
          rw [heq]; exact (hyq.scale (a₀ * a₀)).trans hsq
      have hswap : QEquiv (Sum.elim (a₀ • pfisterForm a') (pfisterForm a'))
          (Sum.elim (pfisterForm a') (a₀ • pfisterForm a')) := by
        have hcomp : Sum.elim (pfisterForm a') (a₀ • pfisterForm a') ∘ Equiv.sumComm _ _ =
            Sum.elim (a₀ • pfisterForm a') (pfisterForm a') := by
          ext s; cases s <;> rfl
        rw [← hcomp]; exact QEquiv.reindex _ (Equiv.sumComm _ _)
      have hsumc : c • Sum.elim (pfisterForm a') (a₀ • pfisterForm a') =
          Sum.elim (c • pfisterForm a') (c • (a₀ • pfisterForm a')) := by
        ext s; cases s <;> simp
      exact (hsplit.symm.scale c).trans (by rw [hsumc]; exact h1.trans (hswap.trans hsplit))
    · by_cases hy0 : y = 0
      · have hcx : c = x := by rw [hy0, mul_zero, add_zero] at hxy; exact hxy.symm
        have hxq : QEquiv (x • pfisterForm a') (pfisterForm a') :=
          pfister_multiplicative ha' hx0 hxrep
        have hsumc : c • Sum.elim (pfisterForm a') (a₀ • pfisterForm a') =
            Sum.elim (c • pfisterForm a') (a₀ • (c • pfisterForm a')) := by
          ext s; cases s <;> simp [mul_left_comm]
        exact (hsplit.symm.scale c).trans (by
          rw [hsumc, hcx]
          exact (QEquiv.sum hxq (hxq.scale a₀)).trans hsplit)
      · -- Both `x ≠ 0` and `y ≠ 0`: Pfister's Prop. 3 using Prop. 2!
        have hxq : QEquiv (x • pfisterForm a') (pfisterForm a') :=
          pfister_multiplicative ha' hx0 hxrep
        have hyq : QEquiv (y • pfisterForm a') (pfisterForm a') :=
          pfister_multiplicative ha' hy0 hyrep
        have hbin : QEquiv (fun b : Bool => if b then a₀ * y else x)
            (fun b : Bool => if b then x * (a₀ * y) * c else c) := by
          simpa [hxy] using binary_equiv (a := x) (b := a₀ * y) (by rwa [hxy])
        have hten := hbin.tensor_right (pfisterForm a')
        -- Equivalence between `Bool × (Fin n → Bool)` and `(Fin n → Bool) ⊕ (Fin n → Bool)`
        let σ : (Fin n → Bool) ⊕ (Fin n → Bool) ≃ Bool × (Fin n → Bool) :=
          { toFun := Sum.elim (fun s => (false, s)) (fun s => (true, s))
            invFun := fun p => if p.1 then Sum.inr p.2 else Sum.inl p.2
            left_inv := fun s => by cases s <;> simp
            right_inv := fun p => by cases p with | mk b s => cases b <;> simp }
        have hL : (fun p : Bool × (Fin n → Bool) => (if p.1 then a₀ * y else x) * pfisterForm a' p.2) ∘ σ =
            Sum.elim (x • pfisterForm a') ((a₀ * y) • pfisterForm a') := by
          ext s; cases s <;> simp [σ]
        have hR : (fun p : Bool × (Fin n → Bool) => (if p.1 then x * (a₀ * y) * c else c) * pfisterForm a' p.2) ∘ σ =
            Sum.elim (c • pfisterForm a') ((x * (a₀ * y) * c) • pfisterForm a') := by
          ext s; cases s <;> simp [σ]
        have hmid : QEquiv (Sum.elim (x • pfisterForm a') ((a₀ * y) • pfisterForm a'))
            (Sum.elim (c • pfisterForm a') ((x * (a₀ * y) * c) • pfisterForm a')) := by
          have h1 := QEquiv.reindex (fun p : Bool × (Fin n → Bool) =>
            (if p.1 then a₀ * y else x) * pfisterForm a' p.2) σ
          have h2 := QEquiv.reindex (fun p : Bool × (Fin n → Bool) =>
            (if p.1 then x * (a₀ * y) * c else c) * pfisterForm a' p.2) σ
          rw [hL] at h1; rw [hR] at h2
          exact h1.trans (hten.trans h2.symm)
        have hxy_cancel : QEquiv ((x * (a₀ * y) * c) • pfisterForm a')
            ((c * a₀) • pfisterForm a') := by
          have heq1 : (x * (a₀ * y) * c) • pfisterForm a' =
              (c * a₀) • (x • (y • pfisterForm a')) := by
            ext s; simp only [Pi.smul_apply, smul_eq_mul]; ring
          rw [heq1]
          exact ((hyq.scale x).trans hxq).scale (c * a₀)
        have hleft : QEquiv (Sum.elim (pfisterForm a') (a₀ • pfisterForm a'))
            (Sum.elim (x • pfisterForm a') ((a₀ * y) • pfisterForm a')) := by
          refine QEquiv.sum hxq.symm ?_
          have heq : (a₀ * y) • pfisterForm a' = a₀ • (y • pfisterForm a') := by
            ext s; simp [mul_assoc]
          rw [heq]; exact hyq.symm.scale a₀
        have hright : QEquiv (Sum.elim (c • pfisterForm a') ((x * (a₀ * y) * c) • pfisterForm a'))
            (c • Sum.elim (pfisterForm a') (a₀ • pfisterForm a')) := by
          have heq : c • Sum.elim (pfisterForm a') (a₀ • pfisterForm a') =
              Sum.elim (c • pfisterForm a') ((c * a₀) • pfisterForm a') := by
            ext s; cases s <;> simp [mul_assoc]
          rw [heq]
          exact QEquiv.sum (QEquiv.refl _) hxy_cancel
        exact (hsplit.symm.trans (hleft.trans (hmid.trans (hright.trans (hsplit.scale c))))).symm

omit [CharZero K] in
/-- Pfister's pure-subform lemma: if `b₁ ≠ 0` is represented by the pure subform `φ'` of an
`(n + 1)`-fold Pfister form `φ`, then `φ ≅ ⟨1, b₁⟩ ⊗ χ` for an `n`-fold Pfister form `χ`. -/
private lemma pfister_pure_subform :
    ∀ {n : ℕ} {a : Fin (n + 1) → K} (_ha : ∀ i, a i ≠ 0) {b₁ : K} (_hb₁ : b₁ ≠ 0),
      Represents (pfisterPure a) b₁ →
      ∃ b : Fin n → K, (∀ i, b i ≠ 0) ∧ QEquiv (pfisterForm a) (pfisterForm (Fin.cons b₁ b))
  | 0, a, ha, b₁, hb₁, ⟨v, hv⟩ => by
    let s₁ : Fin 1 → Bool := fun _ => true
    have hs₁ : s₁ ≠ fun _ => false := by
      intro h; exact Bool.noConfusion (congrFun h 0)
    have huniq : ∀ s : {s : Fin 1 → Bool // s ≠ fun _ => false}, s = ⟨s₁, hs₁⟩ := by
      rintro ⟨s, hs⟩
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      cases h0 : s 0 with
      | true => exact h0
      | false =>
        exfalso; apply hs; ext j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj; exact h0
    have hval : a 0 * (v ⟨s₁, hs₁⟩) ^ 2 = b₁ := by
      rw [← hv]
      simp only [evalDiag]
      rw [Finset.sum_eq_single ⟨s₁, hs₁⟩]
      · simp [pfisterPure, pfisterForm, s₁]
      · intro s _ hs; exact (hs (huniq s)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    let t := v ⟨s₁, hs₁⟩
    have ht : t ≠ 0 := by
      intro h0; rw [show v ⟨s₁, hs₁⟩ = 0 from h0, zero_pow two_ne_zero, mul_zero] at hval
      exact hb₁ hval.symm
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    let e : ((Fin 1 → Bool) → K) ≃ₗ[K] ((Fin 1 → Bool) → K) :=
      { toFun := fun w s => if s 0 then t⁻¹ * w s else w s
        invFun := fun w s => if s 0 then t * w s else w s
        map_add' := fun w₁ w₂ => by ext s; cases hs : s 0 <;> simp [hs]; ring
        map_smul' := fun r w => by ext s; cases hs : s 0 <;> simp [hs]; ring
        left_inv := fun w => by ext s; cases hs : s 0 <;> simp [hs, ht]
        right_inv := fun w => by ext s; cases hs : s 0 <;> simp [hs, ht] }
    refine ⟨e, fun w => ?_⟩
    simp only [evalDiag]
    refine Finset.sum_congr rfl fun s _ => ?_
    cases hs : s 0 with
    | false =>
      simp [e, hs, pfisterForm]
    | true =>
      simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hs, ↓reduceIte,
        pfisterForm, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        Fin.cons_zero]
      rw [← hval]
      change a 0 * t ^ 2 * (t⁻¹ * w s) ^ 2 = a 0 * w s ^ 2
      field_simp [ht]
  | n + 1, a, ha, b₁, hb₁, hrep => by
    let a₀ := a 0
    let a' : Fin (n + 1) → K := Fin.tail a
    have ha₀ : a₀ ≠ 0 := ha 0
    have ha' : ∀ i, a' i ≠ 0 := fun i => ha i.succ
    have haeq : Fin.cons a₀ a' = a := Fin.cons_self_tail a
    -- Split `pfisterPure a ≅ pfisterPure a' ⊕ (a₀ • pfisterForm a')`
    let σp : {s : Fin (n + 1) → Bool // s ≠ fun _ => false} ⊕ (Fin (n + 1) → Bool) ≃
        {s : Fin (n + 2) → Bool // s ≠ fun _ => false} :=
      { toFun := Sum.elim
          (fun s => ⟨Fin.cons false s.1, fun h => s.2 (by
            ext i; simpa using congrFun h i.succ)⟩)
          (fun s => ⟨Fin.cons true s, fun h => Bool.noConfusion (congrFun h 0)⟩)
        invFun := fun s =>
          if h0 : s.1 0 then Sum.inr (Fin.tail s.1)
          else Sum.inl ⟨Fin.tail s.1, fun ht => s.2 (by
            ext i; refine Fin.cases ?_ ?_ i
            · simp [h0]
            · intro j; exact congrFun ht j)⟩
        left_inv := fun x => by
          cases x with
          | inl s => simp [Fin.tail_cons]
          | inr s => simp [Fin.tail_cons]
        right_inv := fun s => by
          cases h0 : s.1 0 with
          | false =>
            simp only
            ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
          | true =>
            simp only
            ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail] }
    have hcomp_p : pfisterPure a ∘ σp = Sum.elim (pfisterPure a') (a₀ • pfisterForm a') := by
      ext x
      cases x with
      | inl s =>
        simp [σp, pfisterPure, pfisterForm, ← haeq, Fin.prod_univ_succ]
      | inr s =>
        simp [σp, pfisterPure, pfisterForm, ← haeq, Fin.prod_univ_succ]
    have hpure_eq : QEquiv (Sum.elim (pfisterPure a') (a₀ • pfisterForm a')) (pfisterPure a) := by
      rw [← hcomp_p]; exact QEquiv.reindex _ σp
    obtain ⟨w, hw⟩ := hpure_eq.represents_iff.mpr hrep
    rw [evalDiag_sumElim, evalDiag_scale] at hw
    let u := evalDiag (pfisterPure a') (fun s => w (Sum.inl s))
    let v := evalDiag (pfisterForm a') (fun s => w (Sum.inr s))
    have huv : u + a₀ * v = b₁ := hw
    have hurep : Represents (pfisterPure a') u := ⟨_, rfl⟩
    have hvrep : Represents (pfisterForm a') v := ⟨_, rfl⟩
    have hsplit : QEquiv (Sum.elim (pfisterForm a') (a₀ • pfisterForm a')) (pfisterForm a) := by
      rw [← haeq]; exact pfisterForm_cons_equiv a₀ a'
    by_cases hu0 : u = 0
    · have hv0 : v ≠ 0 := by
        intro hv; rw [hu0, hv, mul_zero, add_zero] at huv; exact hb₁ huv.symm
      have hb1eq : b₁ = a₀ * v := by rw [hu0, zero_add] at huv; exact huv.symm
      have hvq : QEquiv (v • pfisterForm a') (pfisterForm a') :=
        pfister_multiplicative ha' hv0 hvrep
      refine ⟨a', ha', ?_⟩
      have hscale : QEquiv (a₀ • pfisterForm a') (b₁ • pfisterForm a') := by
        have heq : b₁ • pfisterForm a' = a₀ • (v • pfisterForm a') := by
          ext s; simp [hb1eq, mul_assoc]
        rw [heq]; exact hvq.symm.scale a₀
      exact hsplit.symm.trans ((QEquiv.sum (QEquiv.refl _) hscale).trans
        (pfisterForm_cons_equiv b₁ a'))
    · by_cases hv0 : v = 0
      · have hub : u = b₁ := by rw [hv0, mul_zero, add_zero] at huv; exact huv
        obtain ⟨c, hc, hcq⟩ := pfister_pure_subform ha' hb₁ (hub ▸ hurep)
        refine ⟨Fin.cons a₀ c, Fin.forall_fin_succ.mpr ⟨ha₀, hc⟩, ?_⟩
        exact hsplit.symm.trans ((QEquiv.sum hcq (hcq.scale a₀)).trans
          ((pfisterForm_cons_equiv a₀ (Fin.cons b₁ c)).trans
            (pfisterForm_swap_first_two a₀ b₁ c)))
      · -- Both `u ≠ 0` and `v ≠ 0`
        obtain ⟨c, hc, hcq⟩ := pfister_pure_subform ha' hu0 hurep
        have hvq : QEquiv (v • pfisterForm a') (pfisterForm a') :=
          pfister_multiplicative ha' hv0 hvrep
        let d := a₀ * v
        have hd : d ≠ 0 := mul_ne_zero ha₀ hv0
        have hud : u * d ≠ 0 := mul_ne_zero hu0 hd
        refine ⟨Fin.cons (u * d) c, Fin.forall_fin_succ.mpr ⟨hud, hc⟩, ?_⟩
        -- `pfisterForm a ≅ pfisterForm (Fin.cons u c) ⊕ d • pfisterForm (Fin.cons u c)`
        have hstep1 : QEquiv (pfisterForm a)
            (Sum.elim (pfisterForm (Fin.cons u c)) (d • pfisterForm (Fin.cons u c))) := by
          have hd_eq : QEquiv (a₀ • pfisterForm a') (d • pfisterForm (Fin.cons u c)) := by
            have heq : d • pfisterForm a' = a₀ • (v • pfisterForm a') := by
              ext s; simp [d, mul_assoc]
            exact ((hvq.symm.scale a₀).trans (by rw [← heq]; exact hcq.scale d))
          exact hsplit.symm.trans (QEquiv.sum hcq hd_eq)
        -- Express both sides as `4`-fold tensor over `pfisterForm c`
        let f₁ : Fin 4 → K := ![1, u, d, u * d]
        let f₂ : Fin 4 → K := ![1, b₁, u * d, b₁ * (u * d)]
        have hf12 : QEquiv f₁ f₂ := by
          -- Swap middle two entries `u, d` via `binary_equiv` into `b₁, u * d * b₁`
          have hbin : QEquiv (fun x : Bool => if x then d else u)
              (fun x : Bool => if x then u * d * b₁ else b₁) := by
            simpa [d, huv] using binary_equiv (a := u) (b := d) (by rwa [show u + d = b₁ from huv])
          let σ₁ : Bool ⊕ Bool ≃ Fin 4 :=
            { toFun := Sum.elim (fun x => if x then 3 else 0) (fun x => if x then 2 else 1)
              invFun := fun i => match i with
                | ⟨0, _⟩ => Sum.inl false
                | ⟨1, _⟩ => Sum.inr false
                | ⟨2, _⟩ => Sum.inr true
                | ⟨3, _⟩ => Sum.inl true
              left_inv := fun s => by cases s with | inl b => cases b <;> rfl | inr b => cases b <;> rfl
              right_inv := fun i => by fin_cases i <;> rfl }
          let σ₂ : Bool ⊕ Bool ≃ Fin 4 :=
            { toFun := Sum.elim (fun x => if x then 2 else 0) (fun x => if x then 3 else 1)
              invFun := fun i => match i with
                | ⟨0, _⟩ => Sum.inl false
                | ⟨1, _⟩ => Sum.inr false
                | ⟨2, _⟩ => Sum.inl true
                | ⟨3, _⟩ => Sum.inr true
              left_inv := fun s => by cases s with | inl b => cases b <;> rfl | inr b => cases b <;> rfl
              right_inv := fun i => by fin_cases i <;> rfl }
          have hc1 : f₁ ∘ σ₁ = Sum.elim (fun x : Bool => if x then u * d else 1)
              (fun x : Bool => if x then d else u) := by
            ext s; cases s with | inl b => cases b <;> rfl | inr b => cases b <;> rfl
          have hc2 : f₂ ∘ σ₂ = Sum.elim (fun x : Bool => if x then u * d else 1)
              (fun x : Bool => if x then u * d * b₁ else b₁) := by
            ext s; cases s with
            | inl b => cases b <;> rfl
            | inr b => cases b <;> simp [f₂, σ₂, mul_comm]
          have h1 := QEquiv.reindex f₁ σ₁
          have h2 := QEquiv.reindex f₂ σ₂
          rw [hc1] at h1; rw [hc2] at h2
          exact h1.symm.trans ((QEquiv.sum (QEquiv.refl _) hbin).trans h2)
        have hten := hf12.tensor_right (pfisterForm c)
        -- Identify `f₁ ⊗ pfisterForm c` with `pfisterForm (Fin.cons u c) ⊕ d • pfisterForm (Fin.cons u c)`
        let τ₁ : (Fin (n + 1) → Bool) ⊕ (Fin (n + 1) → Bool) ≃ Fin 4 × (Fin n → Bool) :=
          { toFun := Sum.elim
              (fun s => (if s 0 then 1 else 0, Fin.tail s))
              (fun s => (if s 0 then 3 else 2, Fin.tail s))
            invFun := fun p => match p.1 with
              | ⟨0, _⟩ => Sum.inl (Fin.cons false p.2)
              | ⟨1, _⟩ => Sum.inl (Fin.cons true p.2)
              | ⟨2, _⟩ => Sum.inr (Fin.cons false p.2)
              | ⟨3, _⟩ => Sum.inr (Fin.cons true p.2)
            left_inv := fun x => by
              cases x with
              | inl s =>
                cases h0 : s 0 <;> simp only [Sum.elim_inl, h0, ↓reduceIte, Bool.false_eq_true]
                · congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
                · congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
              | inr s =>
                cases h0 : s 0 <;> simp only [Sum.elim_inr, h0, ↓reduceIte, Bool.false_eq_true]
                · congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
                · congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
            right_inv := fun ⟨i, s⟩ => by
              fin_cases i <;> simp [Fin.tail_cons] }
        have hτ₁ : (fun p : Fin 4 × (Fin n → Bool) => f₁ p.1 * pfisterForm c p.2) ∘ τ₁ =
            Sum.elim (pfisterForm (Fin.cons u c)) (d • pfisterForm (Fin.cons u c)) := by
          ext x
          cases x with
          | inl s =>
            cases h0 : s 0 <;>
              simp [τ₁, f₁, pfisterForm, Fin.prod_univ_succ, h0, Fin.tail]
          | inr s =>
            cases h0 : s 0 <;>
              simp [τ₁, f₁, pfisterForm, Fin.prod_univ_succ, h0, Fin.tail]; ring
        -- Identify `f₂ ⊗ pfisterForm c` with `pfisterForm (Fin.cons b₁ (Fin.cons (u * d) c))`
        let τ₂ : (Fin (n + 2) → Bool) ≃ Fin 4 × (Fin n → Bool) :=
          { toFun := fun s =>
              (if s 0 then (if s 1 then 3 else 1) else (if s 1 then 2 else 0),
                Fin.tail (Fin.tail s))
            invFun := fun p => match p.1 with
              | ⟨0, _⟩ => Fin.cons false (Fin.cons false p.2)
              | ⟨1, _⟩ => Fin.cons true (Fin.cons false p.2)
              | ⟨2, _⟩ => Fin.cons false (Fin.cons true p.2)
              | ⟨3, _⟩ => Fin.cons true (Fin.cons true p.2)
            left_inv := fun s => by
              cases h0 : s 0 <;> cases h1 : s 1 <;>
                simp only [h0, h1, ↓reduceIte, Bool.false_eq_true]
              · ext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i <;>
                  simp [h0, h1, Fin.tail]
              · ext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i <;>
                  simp [h0, h1, Fin.tail]
              · ext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i <;>
                  simp [h0, h1, Fin.tail]
              · ext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i <;>
                  simp [h0, h1, Fin.tail]
            right_inv := fun ⟨i, s⟩ => by
              fin_cases i <;> simp [Fin.tail_cons] }
        have hτ₂ : (fun p : Fin 4 × (Fin n → Bool) => f₂ p.1 * pfisterForm c p.2) ∘ τ₂ =
            pfisterForm (Fin.cons b₁ (Fin.cons (u * d) c)) := by
          ext s
          simp only [Function.comp_apply, pfisterForm, Fin.prod_univ_succ, Fin.cons_zero,
            Fin.cons_succ]
          cases h0 : s 0 <;> cases h1 : s 1 <;>
            simp [τ₂, f₂, h0, h1, Fin.tail]; ring
        have hL := QEquiv.reindex (fun p : Fin 4 × (Fin n → Bool) => f₁ p.1 * pfisterForm c p.2) τ₁
        have hR := QEquiv.reindex (fun p : Fin 4 × (Fin n → Bool) => f₂ p.1 * pfisterForm c p.2) τ₂
        rw [hτ₁] at hL; rw [hτ₂] at hR
        exact hstep1.trans (hL.trans (hten.trans hR.symm))

end QuadForms

/- ## Section 2: Pfister's Theorem 2 (1971) -/

section PfisterTheorem2

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

/-- Pfister (1971, Theorem 2): if `K` is formally real, `L = K(I)` (`I^2 = -1`) makes every
`(2 ^ n + 1)`-dimensional diagonal form isotropic, then every `n`-fold Pfister form over `K`
represents every nonzero sum of `k` squares in `K`. -/
private theorem pfister_theorem_2 (n : ℕ)
    (hreal : ∀ (m : ℕ) (v : Fin m → K), (∑ i, v i ^ 2) = 0 → ∀ i, v i = 0)
    (ι : K →+* L) (I : L) (hI : I ^ 2 = -1)
    (hspan : ∀ z : L, ∃ x y : K, z = ι x + I * ι y)
    (hindep : ∀ x y : K, ι x + I * ι y = 0 → x = 0 ∧ y = 0)
    (hiso : ∀ d : Fin (2 ^ n + 1) → L, Isotropic d) :
    ∀ (k : ℕ) (a : Fin n → K), (∀ i, a i ≠ 0) →
      ∀ b : K, b ≠ 0 → IsSumSqOfLength k b → Represents (pfisterForm a) b := by
  have h1_add_sq_ne : ∀ x : K, 1 + x ^ 2 ≠ 0 := by
    intro x h0
    have hsum : (∑ i : Fin 2, (![1, x] i) ^ 2) = 0 := by
      simp [Fin.sum_univ_two, h0]
    have := hreal 2 ![1, x] hsum 0
    simp at this
  -- Part (a): `k = 2` (and `k = 1`)
  have hbase1 : ∀ (a : Fin n → K), (∀ i, a i ≠ 0) →
      ∀ b : K, b ≠ 0 → IsSumSqOfLength 1 b → Represents (pfisterForm a) b := by
    intro a _ b _ ⟨f, hf⟩
    simp only [Fin.sum_univ_one] at hf
    obtain ⟨v, hv⟩ := pfisterForm_represents_one a
    refine ⟨f 0 • v, ?_⟩
    rw [evalDiag_smul, hv, mul_one, hf, sq]
  have hbase2 : ∀ (a : Fin n → K), (∀ i, a i ≠ 0) →
      ∀ b : K, b ≠ 0 → IsSumSqOfLength 2 b → Represents (pfisterForm a) b := by
    intro a ha b hb ⟨f, hf⟩
    simp only [Fin.sum_univ_two] at hf
    let b₁ := f 0
    let b₂ := f 1
    have hbeq : b = b₁ ^ 2 + b₂ ^ 2 := by simpa [b₁, b₂, sq] using hf
    by_cases hb₂ : b₂ = 0
    · exact hbase1 a ha b hb ⟨fun _ => b₁, by simp [hbeq, hb₂, sq]⟩
    by_cases hφ_iso : Isotropic (pfisterForm a)
    · exact universal_of_isotropic (pfisterForm_nondeg ha) hφ_iso b
    -- Over `L = K(I)`, `ι ∘ pfisterForm a` represents `β = ι b₁ + I * ι b₂`
    let β : L := ι b₁ + I * ι b₂
    have hrepL : Represents (ι ∘ pfisterForm a) β := by
      by_cases hφL : Isotropic (ι ∘ pfisterForm a)
      · exact universal_of_isotropic (fun s => by simp [pfisterForm_nondeg ha s]) hφL β
      · apply represents_of_anisotropic_add hφL
        let e : (Fin n → Bool) ⊕ Unit ≃ Fin (2 ^ n + 1) :=
          (Equiv.sumCongr (Fintype.equivFinOfCardEq (by simp)) (Equiv.refl Unit)).trans
            (Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit (Fin 1)).symm |>.trans
              finSumFinEquiv)
        have htr : QEquiv (Sum.elim (ι ∘ pfisterForm a) (fun _ : Unit => -β))
            ((Sum.elim (ι ∘ pfisterForm a) (fun _ : Unit => -β)) ∘ e.symm) :=
          (QEquiv.reindex _ e.symm).symm
        exact htr.isotropic_iff.mpr (hiso _)
    obtain ⟨w, hw⟩ := hrepL
    -- Express each `w s` in the `{1, β}` basis of `L` over `K`
    have hβ_basis : ∀ z : L, ∃ u v : K, z = ι u + β * ι v := by
      intro z
      obtain ⟨x, y, rfl⟩ := hspan z
      refine ⟨x - b₁ * b₂⁻¹ * y, b₂⁻¹ * y, ?_⟩
      simp only [β, map_sub, map_mul, map_inv₀]
      have hb₂L : ι b₂ ≠ 0 := by simp [hb₂]
      field_simp [hb₂L]
      ring
    choose u v huv using fun s => hβ_basis (w s)
    -- `β ^ 2 = ι (2 * b₁) * β - ι b`
    have hβsq : β ^ 2 = ι (2 * b₁) * β - ι b := by
      simp only [β, hbeq, map_add, map_mul, map_ofNat, map_pow]
      calc (ι b₁ + I * ι b₂) ^ 2
          = ι b₁ ^ 2 + 2 * ι b₁ * (I * ι b₂) + I ^ 2 * ι b₂ ^ 2 := by ring
        _ = ι b₁ ^ 2 + 2 * ι b₁ * (I * ι b₂) + (-1) * ι b₂ ^ 2 := by rw [hI]
        _ = 2 * ι b₁ * (ι b₁ + I * ι b₂) - (ι b₁ ^ 2 + ι b₂ ^ 2) := by ring
    -- Expand `evalDiag (ι ∘ pfisterForm a) w = β`
    have hexpand : ι (evalDiag (pfisterForm a) u - b * evalDiag (pfisterForm a) v) +
        β * ι (2 * bilinDiag (pfisterForm a) u v + 2 * b₁ * evalDiag (pfisterForm a) v - 1) = 0 := by
      have hcalc : evalDiag (ι ∘ pfisterForm a) w =
          ι (evalDiag (pfisterForm a) u - b * evalDiag (pfisterForm a) v) +
          β * ι (2 * bilinDiag (pfisterForm a) u v + 2 * b₁ * evalDiag (pfisterForm a) v) := by
        simp only [evalDiag, bilinDiag, Function.comp_apply, map_sub, map_add, map_mul,
          map_ofNat, map_sum, map_pow, mul_add, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [huv s]
        calc ι (pfisterForm a s) * (ι (u s) + β * ι (v s)) ^ 2
            = ι (pfisterForm a s) * ι (u s) ^ 2 +
              2 * ι (pfisterForm a s) * ι (u s) * ι (v s) * β +
              ι (pfisterForm a s) * ι (v s) ^ 2 * β ^ 2 := by ring
          _ = ι (pfisterForm a s) * ι (u s) ^ 2 +
              2 * ι (pfisterForm a s) * ι (u s) * ι (v s) * β +
              ι (pfisterForm a s) * ι (v s) ^ 2 * (ι (2 * b₁) * β - ι b) := by rw [hβsq]
          _ = (ι (pfisterForm a s) * ι (u s) ^ 2 - ι b * (ι (pfisterForm a s) * ι (v s) ^ 2)) +
              (β * (2 * (ι (pfisterForm a s) * ι (u s) * ι (v s))) +
              β * (2 * ι b₁ * (ι (pfisterForm a s) * ι (v s) ^ 2))) := by
                simp only [map_mul, map_ofNat]; ring
      have h1 : ι (evalDiag (pfisterForm a) u - b * evalDiag (pfisterForm a) v) +
          β * ι (2 * bilinDiag (pfisterForm a) u v + 2 * b₁ * evalDiag (pfisterForm a) v) = β := by
        rw [← hcalc, hw]
      have h2 : ι (2 * bilinDiag (pfisterForm a) u v + 2 * b₁ * evalDiag (pfisterForm a) v - 1) =
          ι (2 * bilinDiag (pfisterForm a) u v + 2 * b₁ * evalDiag (pfisterForm a) v) - 1 := by
        rw [map_sub, map_one]
      rw [h2]
      linear_combination h1
    -- `{1, β}` is `K`-linearly independent since `b₂ ≠ 0`
    have hβ_indep : ∀ r t : K, ι r + β * ι t = 0 → r = 0 ∧ t = 0 := by
      intro r t hrt
      have hrt' : ι (r + b₁ * t) + I * ι (b₂ * t) = 0 := by
        simp only [map_add, map_mul]
        linear_combination hrt
      obtain ⟨h1, h2⟩ := hindep _ _ hrt'
      have ht0 : t = 0 := (mul_eq_zero.mp h2).resolve_left hb₂
      exact ⟨by simpa [ht0] using h1, ht0⟩
    have hrel := (hβ_indep _ _ hexpand).1
    have hrel' : evalDiag (pfisterForm a) u = b * evalDiag (pfisterForm a) v := sub_eq_zero.mp hrel
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h2 := (hβ_indep _ _ hexpand).2
      have hb0 : bilinDiag (pfisterForm a) u v = 0 := by simp [bilinDiag, hv0]
      have he0 : evalDiag (pfisterForm a) v = 0 := by simp [evalDiag, hv0]
      rw [hb0, he0] at h2
      norm_num at h2
    have hφv_ne : evalDiag (pfisterForm a) v ≠ 0 := fun h0 => hφ_iso ⟨v, hv_ne, h0⟩
    have hmult : QEquiv (evalDiag (pfisterForm a) v • pfisterForm a) (pfisterForm a) :=
      pfister_multiplicative ha hφv_ne ⟨v, rfl⟩
    have hrep_u : Represents (evalDiag (pfisterForm a) v • pfisterForm a)
        (evalDiag (pfisterForm a) u) := hmult.represents_iff.mpr ⟨u, rfl⟩
    obtain ⟨z, hz⟩ := hrep_u
    rw [evalDiag_scale, hrel'] at hz
    exact ⟨z, mul_left_cancel₀ hφv_ne (by linear_combination hz)⟩
  -- Part (b): induction on `k`
  intro k
  induction k with
  | zero =>
    intro a _ b hb ⟨f, hf⟩
    simp at hf
    exact (hb hf).elim
  | succ k ih =>
    intro a ha c hc ⟨f, hf⟩
    rcases k with _ | _ | k'
    · exact hbase1 a ha c hc ⟨f, hf⟩
    · exact hbase2 a ha c hc ⟨f, hf⟩
    · -- `k + 1 = k' + 3 ≥ 3`, so `k' + 2 ≥ 2`
      by_cases hφ_iso : Isotropic (pfisterForm a)
      · exact universal_of_isotropic (pfisterForm_nondeg ha) hφ_iso c
      rw [Fin.sum_univ_succ] at hf
      by_cases hf0 : f 0 = 0
      · rw [hf0, mul_zero, zero_add] at hf
        exact ih a ha c hc ⟨fun i => f i.succ, hf⟩
      -- Scale by `(f 0)⁻¹` so `c' = 1 + b` where `b` is a sum of `k' + 2` squares
      let c' := (f 0)⁻¹ ^ 2 * c
      let g : Fin (k' + 2) → K := fun i => (f 0)⁻¹ * f i.succ
      let b := ∑ i : Fin (k' + 2), g i * g i
      have hc'eq : c' = 1 + b := by
        simp only [c', b, g, hf, mul_add, Finset.mul_sum]
        have h1 : (f 0)⁻¹ ^ 2 * (f 0 * f 0) = 1 := by field_simp [hf0]
        rw [h1]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      have hc'ne : c' ≠ 0 := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hf0)) hc
      have hscale_back : Represents (pfisterForm a) c' → Represents (pfisterForm a) c := by
        rintro ⟨v, hv⟩
        refine ⟨f 0 • v, ?_⟩
        rw [evalDiag_smul, hv]
        dsimp only [c']
        field_simp [hf0]
      apply hscale_back
      by_cases hb0 : b = 0
      · rw [hc'eq, hb0, add_zero]
        exact pfisterForm_represents_one a
      -- By IH, `pfisterForm a` represents `b`
      have hrep_b : Represents (pfisterForm a) b := ih a ha b hb0 ⟨g, rfl⟩
      obtain ⟨w, hw⟩ := (pfisterForm_split_pure a).represents_iff.mpr hrep_b
      rw [evalDiag_sumElim] at hw
      simp only [evalDiag, Finset.univ_unique, Finset.sum_singleton, one_mul] at hw
      let b₀ := w (Sum.inl ())
      let b₂ := evalDiag (pfisterPure a) (fun s => w (Sum.inr s))
      have hbeq : b₀ ^ 2 + b₂ = b := hw
      by_cases hb₂ : b₂ = 0
      · have hc'2 : IsSumSqOfLength 2 c' :=
          ⟨![1, b₀], by simp [Fin.sum_univ_two, hc'eq, ← hbeq, hb₂, sq]⟩
        exact hbase2 a ha c' hc'ne hc'2
      -- Consider `ψ = pfisterForm (Fin.cons (-c') a)` of fold `n + 1`
      have hψ_ha : ∀ i : Fin (n + 1), (Fin.cons (-c') a : Fin (n + 1) → K) i ≠ 0 := by
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa using neg_ne_zero.mpr hc'ne
        · intro j; simpa using ha j
      -- Show `pfisterPure (Fin.cons (-c') a)` represents `b₂ - c' = -(1 + b₀ ^ 2)`
      have hpure_rep : Represents (pfisterPure (Fin.cons (-c') a)) (-(1 + b₀ ^ 2)) := by
        let v : {s : Fin (n + 1) → Bool // s ≠ fun _ => false} → K := fun s =>
          if h0 : s.1 0 then
            if Fin.tail s.1 = fun _ => false then 1 else 0
          else
            w (Sum.inr ⟨Fin.tail s.1, fun ht => s.2 (by
              ext i; refine Fin.cases ?_ ?_ i
              · simp [h0]
              · intro j; exact congrFun ht j)⟩)
        refine ⟨v, ?_⟩
        -- Split the sum over `s.1 0 = false` and `s.1 0 = true`
        let σp : {s : Fin n → Bool // s ≠ fun _ => false} ⊕ (Fin n → Bool) ≃
            {s : Fin (n + 1) → Bool // s ≠ fun _ => false} :=
          { toFun := Sum.elim
              (fun s => ⟨Fin.cons false s.1, fun h => s.2 (by
                ext i; simpa using congrFun h i.succ)⟩)
              (fun s => ⟨Fin.cons true s, fun h => Bool.noConfusion (congrFun h 0)⟩)
            invFun := fun s =>
              if h0 : s.1 0 then Sum.inr (Fin.tail s.1)
              else Sum.inl ⟨Fin.tail s.1, fun ht => s.2 (by
                ext i; refine Fin.cases ?_ ?_ i
                · simp [h0]
                · intro j; exact congrFun ht j)⟩
            left_inv := fun x => by
              cases x with
              | inl s => simp [Fin.tail_cons]
              | inr s => simp [Fin.tail_cons]
            right_inv := fun s => by
              cases h0 : s.1 0 with
              | false =>
                simp only
                ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
              | true =>
                simp only
                ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail] }
        rw [evalDiag, ← Equiv.sum_comp σp, Fintype.sum_sum_type]
        have hleft : ∑ s : {s : Fin n → Bool // s ≠ fun _ => false},
            pfisterPure (Fin.cons (-c') a) (σp (Sum.inl s)) * (v (σp (Sum.inl s))) ^ 2 = b₂ := by
          dsimp only [b₂, evalDiag]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp [σp, v, pfisterPure, pfisterForm, Fin.prod_univ_succ, Fin.tail_cons]
        have hright : ∑ s : Fin n → Bool,
            pfisterPure (Fin.cons (-c') a) (σp (Sum.inr s)) * (v (σp (Sum.inr s))) ^ 2 = -c' := by
          rw [Finset.sum_eq_single (fun _ : Fin n => false)]
          · simp [σp, v, pfisterPure, pfisterForm, Fin.prod_univ_succ, Fin.tail_cons]
          · intro s _ hs
            simp [σp, v, Fin.tail_cons, hs]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hleft, hright]
        linear_combination hbeq - hc'eq
      -- Apply Pfister's pure-subform lemma to `ψ = pfisterForm (Fin.cons (-c') a)`!
      have hneg_ne : -(1 + b₀ ^ 2) ≠ 0 := neg_ne_zero.mpr (h1_add_sq_ne b₀)
      obtain ⟨d, hd, hψ_eq⟩ := pfister_pure_subform hψ_ha hneg_ne hpure_rep
      -- Apply `k = 2` to `χ = pfisterForm d` and `1 + b₀ ^ 2`
      have hχ_rep : Represents (pfisterForm d) (1 + b₀ ^ 2) :=
        hbase2 d hd (1 + b₀ ^ 2) (h1_add_sq_ne b₀)
          ⟨![1, b₀], by simp [Fin.sum_univ_two, sq]⟩
      -- Hence `pfisterForm (Fin.cons (-(1 + b₀ ^ 2)) d)` is isotropic!
      have hχ_iso : Isotropic (pfisterForm (Fin.cons (-(1 + b₀ ^ 2)) d)) := by
        rw [← (pfisterForm_cons_equiv (-(1 + b₀ ^ 2)) d).isotropic_iff]
        obtain ⟨u₁, hu₁⟩ := hχ_rep
        obtain ⟨u₂, hu₂⟩ := pfisterForm_represents_one d
        refine ⟨Sum.elim u₁ u₂, ?_, ?_⟩
        · intro h0
          have hu₂0 : u₂ = 0 := funext fun s => congrFun h0 (Sum.inr s)
          rw [hu₂0] at hu₂
          simp [evalDiag] at hu₂
        · rw [evalDiag_sumElim, evalDiag_scale]
          simp only [Sum.elim_inl, Sum.elim_inr, hu₁, hu₂]
          ring
      -- Therefore `ψ = pfisterForm (Fin.cons (-c') a)` is isotropic!
      have hψ_iso : Isotropic (Sum.elim (pfisterForm a) ((-c') • pfisterForm a)) :=
        (pfisterForm_cons_equiv (-c') a).isotropic_iff.mpr (hψ_eq.isotropic_iff.mpr hχ_iso)
      obtain ⟨z, hz0, hz⟩ := hψ_iso
      rw [evalDiag_sumElim, evalDiag_scale] at hz
      let u_vec : (Fin n → Bool) → K := fun s => z (Sum.inl s)
      let v_vec : (Fin n → Bool) → K := fun s => z (Sum.inr s)
      have hrel : evalDiag (pfisterForm a) u_vec = c' * evalDiag (pfisterForm a) v_vec := by
        change evalDiag (pfisterForm a) u_vec + (-c') * evalDiag (pfisterForm a) v_vec = 0 at hz
        linear_combination hz
      have hv_ne : v_vec ≠ 0 := by
        intro hv0
        apply hφ_iso
        refine ⟨u_vec, ?_, ?_⟩
        · intro hu0
          apply hz0; ext s; cases s with
          | inl a => exact congrFun hu0 a
          | inr a => exact congrFun hv0 a
        · rw [hrel, show evalDiag (pfisterForm a) v_vec = 0 by simp [evalDiag, hv0], mul_zero]
      have hφv_ne : evalDiag (pfisterForm a) v_vec ≠ 0 := fun h0 => hφ_iso ⟨v_vec, hv_ne, h0⟩
      have hmult : QEquiv (evalDiag (pfisterForm a) v_vec • pfisterForm a) (pfisterForm a) :=
        pfister_multiplicative ha hφv_ne ⟨v_vec, rfl⟩
      obtain ⟨y, hy⟩ := hmult.represents_iff.mpr ⟨u_vec, rfl⟩
      rw [evalDiag_scale, hrel] at hy
      exact ⟨y, mul_left_cancel₀ hφv_ne (by linear_combination hy)⟩

end PfisterTheorem2

/- ## Section 3: Tsen-Lang `C_n` Theorem for `MvRatFunc (Fin n) ℂ` -/

section TsenLang

/-- A field `K` is `C_n` if every system of `r` homogeneous polynomials of degree `d ≥ 1`
in `m > r * d ^ n` variables has a nontrivial common zero in `K ^ m`. -/
def IsCiField (n : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ (r m d : ℕ), 0 < d → r * d ^ n < m →
    ∀ P : Fin r → MvPolynomial (Fin m) K,
      (∀ j, (P j).IsHomogeneous d) →
      ∃ x : Fin m → K, x ≠ 0 ∧ ∀ j, MvPolynomial.eval x (P j) = 0

private lemma isCiField_transfer {n : ℕ} {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (hK : IsCiField n K) : IsCiField n L := by
  intro r m d hd hrm P hP
  let Q : Fin r → MvPolynomial (Fin m) K := fun j => MvPolynomial.map e.symm (P j)
  have hQ : ∀ j, (Q j).IsHomogeneous d := fun j => (hP j).map e.symm.toRingHom
  obtain ⟨x, hx0, hx⟩ := hK r m d hd hrm Q hQ
  refine ⟨fun i => e (x i), ?_, ?_⟩
  · intro h0
    apply hx0; ext i
    exact e.injective (by simpa using congrFun h0 i)
  · intro j
    have hev : MvPolynomial.eval (fun i => e (x i)) (P j) = e (MvPolynomial.eval x (Q j)) := by
      have hcomp : (e.toRingHom.comp (MvPolynomial.eval x)).comp
          (MvPolynomial.map e.symm.toRingHom) = MvPolynomial.eval (fun i => e (x i)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i; simp
      exact (congrFun (congrArg DFunLike.coe hcomp) (P j)).symm
    rw [hev, hx j, map_zero]

/-- Base case `n = 0`: `ℂ` is `C_0` via Hilbert's Nullstellensatz and Krull's height theorem. -/
private lemma isCiField_zero_complex : IsCiField 0 ℂ := by
  intro r m d hd hrm P hP
  rw [pow_zero, mul_one] at hrm
  by_contra hnone
  push Not at hnone
  let S : Finset (MvPolynomial (Fin m) ℂ) := Finset.univ.image P
  let I : Ideal (MvPolynomial (Fin m) ℂ) := Ideal.span (S : Set (MvPolynomial (Fin m) ℂ))
  let m0 : Ideal (MvPolynomial (Fin m) ℂ) := MvPolynomial.vanishingIdeal ℂ ({0} : Set (Fin m → ℂ))
  have hm0_eq_ker : m0 = RingHom.ker (MvPolynomial.eval (0 : Fin m → ℂ)) := by
    ext p
    simp [m0]
  have hm0_prime : m0.IsPrime := by
    rw [hm0_eq_ker]
    exact RingHom.ker_isPrime _
  have hzero_in_P : ∀ j, MvPolynomial.eval (0 : Fin m → ℂ) (P j) = 0 := by
    intro j
    have hcoeff0 : (P j).coeff 0 = 0 := by
      by_contra hne
      have hdeg := hP j hne
      simp at hdeg
      omega
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, hcoeff0]
  have hI_le : I ≤ m0 := by
    rw [Ideal.span_le]
    rintro p hp
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨j, _, rfl⟩
    change P j ∈ m0
    rw [hm0_eq_ker, RingHom.mem_ker]
    exact hzero_in_P j
  have hzeroLocus : MvPolynomial.zeroLocus ℂ I = ({0} : Set (Fin m → ℂ)) := by
    ext x
    simp only [Set.mem_singleton_iff, MvPolynomial.mem_zeroLocus_iff]
    constructor
    · intro hx
      by_contra hx0
      obtain ⟨j, hj⟩ := hnone x hx0
      exact hj (hx (P j) (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem P (Finset.mem_univ j)))))
    · rintro rfl p hp
      have := hI_le hp
      rw [hm0_eq_ker, RingHom.mem_ker] at this
      exact this
  have hrad : I.radical = m0 := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, hzeroLocus]
  have hm0_min : m0 ∈ I.minimalPrimes := by
    refine ⟨⟨hm0_prime, hI_le⟩, fun Q hQ hQm => ?_⟩
    have hQrad : I.radical ≤ Q := by
      have := Ideal.radical_mono hQ.2
      rwa [hQ.1.radical] at this
    rwa [hrad] at hQrad
  have hheight_le : m0.height ≤ (r : ℕ∞) := by
    have h1 : m0.height ≤ (S.card : ℕ∞) :=
      Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm0_min
    have h2 : S.card ≤ r := by
      calc S.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := Fintype.card_fin r
    exact h1.trans (Nat.cast_le.mpr h2)
  -- Lower bound `m ≤ m0.height` via the strict chain of `m + 1` prime ideals `Q 0 < ... < Q m = m0`
  let φ : Fin (m + 1) → MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin m) ℂ :=
    fun k => MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin m => if i.val < k.val then 0 else MvPolynomial.X i)
  let Q : Fin (m + 1) → Ideal (MvPolynomial (Fin m) ℂ) := fun k => RingHom.ker (φ k)
  have hQ_prime : ∀ k, (Q k).IsPrime := fun k => RingHom.ker_isPrime (φ k)
  have hQ_step : ∀ k : Fin m, Q k.castSucc < Q k.succ := by
    intro k
    refine lt_of_le_of_ne ?_ ?_
    · intro p hp
      rw [RingHom.mem_ker] at hp ⊢
      -- `φ k.succ = (eval₂Hom C (fun i => if i = k then 0 else X i)).comp (φ k.castSucc)`
      let ψ : MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin m) ℂ :=
        MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin m => if i = k then 0 else MvPolynomial.X i)
      have hcomp : φ k.succ = ψ.comp (φ k.castSucc) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ, ψ]
        · intro i
          simp only [RingHom.comp_apply, φ, ψ, MvPolynomial.eval₂Hom_X']
          by_cases hlt : i.val < k.val
          · have hlt' : i.val < k.val + 1 := by omega
            simp [hlt, hlt']
          · by_cases heq : i = k
            · subst heq; simp
            · have hne : i.val ≠ k.val := fun h => heq (Fin.ext h)
              have hlt' : ¬ (i.val < k.val + 1) := by omega
              simp [hlt, hlt', heq]
      rw [hcomp, RingHom.comp_apply, hp, map_zero]
    · intro heq
      have hmem : MvPolynomial.X k ∈ Q k.succ := by
        simp [Q, φ]
      rw [← heq] at hmem
      have hx0 : (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) = 0 := by
        simp [Q, φ] at hmem
      exact MvPolynomial.X_ne_zero k hx0
  have hQ_height : ∀ (j : ℕ) (hj : j ≤ m), (j : ℕ∞) ≤ (Q ⟨j, Nat.lt_succ_of_le hj⟩).height := by
    intro j
    induction j with
    | zero => intro _; exact bot_le
    | succ j ih =>
      intro hj
      have hj' : j ≤ m := Nat.le_of_succ_le hj
      have : (Q ⟨j, Nat.lt_succ_of_le hj'⟩).IsPrime := hQ_prime _
      have : (Q ⟨j + 1, Nat.lt_succ_of_le hj⟩).IsPrime := hQ_prime _
      have hlt : Q ⟨j, Nat.lt_succ_of_le hj'⟩ < Q ⟨j + 1, Nat.lt_succ_of_le hj⟩ :=
        hQ_step ⟨j, hj⟩
      have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      have h2 := ih hj'
      calc ((j + 1 : ℕ) : ℕ∞) = (j : ℕ∞) + 1 := by push_cast; rfl
        _ ≤ (Q ⟨j, Nat.lt_succ_of_le hj'⟩).height + 1 := add_le_add_left h2 1
        _ ≤ (Q ⟨j + 1, Nat.lt_succ_of_le hj⟩).height := h1
  have hQ_last : Q (Fin.last m) = m0 := by
    ext p
    rw [hm0_eq_ker, RingHom.mem_ker, RingHom.mem_ker]
    have hφlast : φ (Fin.last m) p = MvPolynomial.C (MvPolynomial.eval (0 : Fin m → ℂ) p) := by
      have heq : φ (Fin.last m) = MvPolynomial.C.comp (MvPolynomial.eval (0 : Fin m → ℂ)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ]
        · intro i; simp [φ]
      exact congrFun (congrArg DFunLike.coe heq) p
    rw [hφlast]
    exact MvPolynomial.C_eq_zero
  have hm_le : (m : ℕ∞) ≤ m0.height := by
    rw [← hQ_last]
    exact hQ_height m le_rfl
  have hmr : (m : ℕ∞) ≤ (r : ℕ∞) := hm_le.trans hheight_le
  have hmr' : m ≤ r := Nat.cast_le.mp hmr
  omega

/-- Helper: clear denominators of finitely many polynomials in `MvPolynomial (Fin m) (RatFunc K)`. -/
private lemma clear_denom_ratFunc {K : Type*} [Field K] {r m : ℕ}
    (P : Fin r → MvPolynomial (Fin m) (RatFunc K)) :
    ∃ (den : K[X]) (Q : Fin r → MvPolynomial (Fin m) K[X]),
      den ≠ 0 ∧
      ∀ j μ, algebraMap K[X] (RatFunc K) ((Q j).coeff μ) =
        algebraMap K[X] (RatFunc K) den * (P j).coeff μ := by
  let supp : Finset (Fin r × (Fin m →₀ ℕ)) :=
    Finset.univ.biUnion fun j => (P j).support.image fun μ => (j, μ)
  have hrep : ∀ p : Fin r × (Fin m →₀ ℕ), ∃ (num : K[X]) (d : nonZeroDivisors K[X]),
      algebraMap K[X] (RatFunc K) (d : K[X]) * (P p.1).coeff p.2 =
        algebraMap K[X] (RatFunc K) num := by
    intro p
    obtain ⟨⟨num, d⟩, hd⟩ := IsLocalization.mk'_surjective (nonZeroDivisors K[X]) ((P p.1).coeff p.2)
    refine ⟨num, d, ?_⟩
    rw [← hd]; dsimp only
    exact IsLocalization.mk'_spec' (RatFunc K) num d
  choose num d hspec using hrep
  let den : K[X] := ∏ p ∈ supp, (d p : K[X])
  have hden : den ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => nonZeroDivisors.ne_zero (d p).2
  let Q : Fin r → MvPolynomial (Fin m) K[X] := fun j =>
    ∑ μ ∈ (P j).support,
      MvPolynomial.monomial μ ((∏ p ∈ supp.erase (j, μ), (d p : K[X])) * num (j, μ))
  refine ⟨den, Q, hden, fun j μ => ?_⟩
  by_cases hμ : μ ∈ (P j).support
  · have hmem : (j, μ) ∈ supp :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hμ⟩
    have hQcoeff : (Q j).coeff μ = (∏ p ∈ supp.erase (j, μ), (d p : K[X])) * num (j, μ) := by
      dsimp only [Q]
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single μ]
      · simp
      · intro ν _ hν; simp [MvPolynomial.coeff_monomial, hν]
      · intro h; exact (h hμ).elim
    rw [hQcoeff, map_mul, ← hspec (j, μ)]
    have hprod : den = (∏ p ∈ supp.erase (j, μ), (d p : K[X])) * (d (j, μ) : K[X]) := by
      dsimp only [den]
      rw [mul_comm, Finset.mul_prod_erase supp (fun p => (d p : K[X])) hmem]
    rw [hprod, map_mul, mul_assoc]
  · have hP0 : (P j).coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hμ
    have hQ0 : (Q j).coeff μ = 0 := by
      dsimp only [Q]
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun ν hν => ?_
      have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
      simp [MvPolynomial.coeff_monomial, hne]
    simp [hP0, hQ0]

private lemma poly_coeff_isHomogeneous_mul {σ K : Type*} [CommSemiring K]
    {f g : Polynomial (MvPolynomial σ K)} {d₁ d₂ : ℕ}
    (hf : ∀ ℓ, (f.coeff ℓ).IsHomogeneous d₁) (hg : ∀ ℓ, (g.coeff ℓ).IsHomogeneous d₂) :
    ∀ ℓ, ((f * g).coeff ℓ).IsHomogeneous (d₁ + d₂) := by
  intro ℓ
  rw [Polynomial.coeff_mul]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun p _ => (hf p.1).mul (hg p.2)

private lemma poly_coeff_isHomogeneous_pow {σ K : Type*} [CommSemiring K]
    {f : Polynomial (MvPolynomial σ K)} {d : ℕ}
    (hf : ∀ ℓ, (f.coeff ℓ).IsHomogeneous d) :
    ∀ t ℓ, ((f ^ t).coeff ℓ).IsHomogeneous (t * d)
  | 0, ℓ => by
    rw [pow_zero, zero_mul, Polynomial.coeff_one]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one σ K
    · exact MvPolynomial.isHomogeneous_zero σ K 0
  | t + 1, ℓ => by
    rw [pow_succ, Nat.succ_mul]
    exact poly_coeff_isHomogeneous_mul (poly_coeff_isHomogeneous_pow hf t) hf ℓ

private lemma poly_coeff_isHomogeneous_prod {α σ K : Type*} [CommSemiring K]
    (S : Finset α) (f : α → Polynomial (MvPolynomial σ K)) (e : α → ℕ)
    (hf : ∀ a, ∀ ℓ, ((f a).coeff ℓ).IsHomogeneous 1) :
    ∀ ℓ, ((∏ a ∈ S, (f a) ^ (e a)).coeff ℓ).IsHomogeneous (∑ a ∈ S, e a) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ℓ
    simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one σ K
    · exact MvPolynomial.isHomogeneous_zero σ K 0
  | insert a S ha ih =>
    intro ℓ
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hpow := poly_coeff_isHomogeneous_pow (hf a) (e a)
    simpa [mul_one] using poly_coeff_isHomogeneous_mul hpow ih ℓ

/-- Inductive step of Tsen-Lang: `IsCiField n K → IsCiField (n + 1) (RatFunc K)`. -/
private lemma isCiField_ratFunc {n : ℕ} {K : Type*} [Field K] (hK : IsCiField n K) :
    IsCiField (n + 1) (RatFunc K) := by
  intro r m d hd hrm P hP
  obtain ⟨den, Q, hden, hQ⟩ := clear_denom_ratFunc P
  have hinj : Function.Injective (algebraMap K[X] (RatFunc K)) :=
    IsFractionRing.injective K[X] (RatFunc K)
  have hQ_hom : ∀ j, (Q j).IsHomogeneous d := by
    intro j μ hμ
    have hPne : (P j).coeff μ ≠ 0 := by
      intro h0
      have := hQ j μ
      rw [h0, mul_zero] at this
      exact hμ (hinj (by simpa using this))
    exact hP j hPne
  -- Common degree bound `e` on coefficients of `Q j` in `K[X]`
  let degSet : Finset ℕ :=
    Finset.univ.biUnion fun j => (Q j).support.image fun μ => ((Q j).coeff μ).natDegree
  let e : ℕ := degSet.sup id
  have hdeg_le : ∀ j μ, ((Q j).coeff μ).natDegree ≤ e := by
    intro j μ
    by_cases hμ : μ ∈ (Q j).support
    · exact Finset.le_sup (f := id)
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hμ⟩)
    · rw [MvPolynomial.notMem_support_iff.mp hμ, Polynomial.natDegree_zero]
      exact Nat.zero_le e
  -- Polynomial substitution parameter `s`
  let s : ℕ := r * (e + 1) * d ^ n
  let R_num : ℕ := r * (d * s + e + 1)
  let M_num : ℕ := m * (s + 1)
  have hRM : R_num * d ^ n < M_num := by
    dsimp only [R_num, M_num]
    have hstep : r * d ^ (n + 1) + 1 ≤ m := hrm
    have hpow : d ^ (n + 1) = d * d ^ n := by rw [pow_succ']
    calc r * (d * s + e + 1) * d ^ n
        = r * d ^ (n + 1) * s + r * (e + 1) * d ^ n := by rw [hpow]; ring
      _ = r * d ^ (n + 1) * s + s := rfl
      _ = (r * d ^ (n + 1) + 1) * s := by ring
      _ ≤ m * s := Nat.mul_le_mul_right s hstep
      _ < m * (s + 1) := by
          have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hrm
          nlinarith
  -- Formal polynomial `Y a = ∑_{k=0}^s X_{(a, k)} t^k` in `Polynomial (MvPolynomial (Fin m × Fin (s+1)) K)`
  let Y : Fin m → Polynomial (MvPolynomial (Fin m × Fin (s + 1)) K) :=
    fun a => ∑ k : Fin (s + 1), Polynomial.monomial k.val (MvPolynomial.X (a, k))
  have hY_hom : ∀ a ℓ, ((Y a).coeff ℓ).IsHomogeneous 1 := by
    intro a ℓ
    simp only [Y, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
    split_ifs
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ 1
  have hY_deg : ∀ a, (Y a).natDegree ≤ s := by
    intro a
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k _ => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ k.isLt)
  let liftC : K[X] →+* Polynomial (MvPolynomial (Fin m × Fin (s + 1)) K) :=
    Polynomial.mapRingHom MvPolynomial.C
  let Rpoly : Fin r → Polynomial (MvPolynomial (Fin m × Fin (s + 1)) K) :=
    fun j => MvPolynomial.eval₂Hom liftC Y (Q j)
  have hRpoly_hom : ∀ j ℓ, ((Rpoly j).coeff ℓ).IsHomogeneous d := by
    intro j ℓ
    have hQsum : Q j = ∑ μ ∈ (Q j).support, MvPolynomial.monomial μ ((Q j).coeff μ) :=
      MvPolynomial.as_sum (Q j)
    have hEval : Rpoly j = ∑ μ ∈ (Q j).support,
        liftC ((Q j).coeff μ) * ∏ a : Fin m, (Y a) ^ (μ a) := by
      dsimp only [Rpoly]
      conv_lhs => rw [hQsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPolynomial.eval₂Hom_monomial]
      congr 1
      rw [Finsupp.prod_fintype]
      intro a; simp
    rw [hEval, Polynomial.finsetSum_coeff]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
    have hdeg_μ : ∑ a : Fin m, μ a = d := by
      have h := hQ_hom j (MvPolynomial.mem_support_iff.mp hμ)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype] at h
      · simpa using h
      · intro a; simp
    have hC0 : ∀ ℓ', ((liftC ((Q j).coeff μ)).coeff ℓ').IsHomogeneous 0 := fun ℓ' => by
      simp [liftC, MvPolynomial.isHomogeneous_C]
    have hprod := poly_coeff_isHomogeneous_prod Finset.univ Y μ hY_hom
    rw [hdeg_μ] at hprod
    simpa [zero_add] using poly_coeff_isHomogeneous_mul hC0 hprod ℓ
  have hRpoly_deg : ∀ j, (Rpoly j).natDegree ≤ d * s + e := by
    intro j
    have hQsum : Q j = ∑ μ ∈ (Q j).support, MvPolynomial.monomial μ ((Q j).coeff μ) :=
      MvPolynomial.as_sum (Q j)
    have hEval : Rpoly j = ∑ μ ∈ (Q j).support,
        liftC ((Q j).coeff μ) * ∏ a : Fin m, (Y a) ^ (μ a) := by
      dsimp only [Rpoly]
      conv_lhs => rw [hQsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPolynomial.eval₂Hom_monomial]
      congr 1
      rw [Finsupp.prod_fintype]
      intro a; simp
    rw [hEval]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun μ hμ => ?_
    have hdeg_μ : ∑ a : Fin m, μ a = d := by
      have h := hQ_hom j (MvPolynomial.mem_support_iff.mp hμ)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype] at h
      · simpa using h
      · intro a; simp
    have h1 : (liftC ((Q j).coeff μ)).natDegree ≤ e :=
      Polynomial.natDegree_map_le.trans (hdeg_le j μ)
    have h2 : (∏ a : Fin m, (Y a) ^ (μ a)).natDegree ≤ d * s := by
      calc (∏ a : Fin m, (Y a) ^ (μ a)).natDegree
          ≤ ∑ a : Fin m, ((Y a) ^ (μ a)).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ a : Fin m, μ a * (Y a).natDegree :=
            Finset.sum_le_sum fun a _ => Polynomial.natDegree_pow_le
        _ ≤ ∑ a : Fin m, μ a * s :=
            Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ (hY_deg a)
        _ = (∑ a : Fin m, μ a) * s := (Finset.sum_mul _ _ _).symm
        _ = d * s := by rw [hdeg_μ]
    calc (liftC ((Q j).coeff μ) * ∏ a : Fin m, (Y a) ^ (μ a)).natDegree
        ≤ (liftC ((Q j).coeff μ)).natDegree + (∏ a : Fin m, (Y a) ^ (μ a)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ e + d * s := Nat.add_le_add h1 h2
      _ = d * s + e := Nat.add_comm _ _
  -- Reindex equations and variables to `Fin R_num` and `Fin M_num`, then apply `hK`
  let eqIdx : Fin R_num ≃ Fin r × Fin (d * s + e + 1) := finProdFinEquiv.symm
  let varIdx : Fin m × Fin (s + 1) ≃ Fin M_num := finProdFinEquiv
  let eqs : Fin R_num → MvPolynomial (Fin M_num) K := fun idx =>
    MvPolynomial.rename varIdx ((Rpoly (eqIdx idx).1).coeff (eqIdx idx).2.val)
  have heqs_hom : ∀ idx, (eqs idx).IsHomogeneous d := by
    intro idx μ hμ
    set p := (Rpoly (eqIdx idx).1).coeff (eqIdx idx).2.val
    have hp : p.IsHomogeneous d := hRpoly_hom (eqIdx idx).1 (eqIdx idx).2.val
    have hsum : eqs idx =
        ∑ ν ∈ p.support, MvPolynomial.monomial (Finsupp.mapDomain varIdx ν) (p.coeff ν) := by
      change MvPolynomial.rename varIdx p = _
      conv_lhs => rw [MvPolynomial.as_sum p]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [MvPolynomial.rename_monomial]
    rw [hsum, MvPolynomial.coeff_sum] at hμ
    obtain ⟨ν, hν, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    rw [MvPolynomial.coeff_monomial] at hne
    have hνμ : Finsupp.mapDomain varIdx ν = μ := by
      by_contra h
      exact hne (if_neg h)
    subst hνμ
    have hdeg := hp (MvPolynomial.mem_support_iff.mp hν)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype] at hdeg ⊢
    · simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
      rw [← hdeg]
      refine (Fintype.sum_equiv varIdx _ _ fun x => ?_).symm
      rw [Finsupp.mapDomain_apply varIdx.injective]
    · intro i; simp
    · intro i; simp
  obtain ⟨y0, hy0_ne, hy0⟩ := hK R_num M_num d hd hRM eqs heqs_hom
  let y : Fin m × Fin (s + 1) → K := fun p => y0 (varIdx p)
  have hy_ne : y ≠ 0 := by
    intro h0; apply hy0_ne; ext i
    have := congrFun h0 (varIdx.symm i)
    simpa [y] using this
  have hy_zero : ∀ j (ℓ : ℕ), MvPolynomial.eval y ((Rpoly j).coeff ℓ) = 0 := by
    intro j ℓ
    by_cases hℓ : ℓ < d * s + e + 1
    · have h := hy0 (eqIdx.symm (j, ⟨ℓ, hℓ⟩))
      simp only [eqs, Equiv.apply_symm_apply, MvPolynomial.eval_rename] at h
      exact h
    · have hcoeff0 : (Rpoly j).coeff ℓ = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hRpoly_deg j) (by omega))
      rw [hcoeff0, map_zero]
  -- Define polynomial solution `x_poly a = ∑ k, y(a, k) t^k ∈ K[X]`
  let x_poly : Fin m → K[X] := fun a => ∑ k : Fin (s + 1), Polynomial.monomial k.val (y (a, k))
  have hx_poly_ne : x_poly ≠ 0 := by
    intro h0
    apply hy_ne
    ext ⟨a, k⟩
    have ha0 := congrFun h0 a
    have hc := congrArg (fun p : K[X] => p.coeff k.val) ha0
    simp only [x_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hc
    rw [Finset.sum_eq_single k] at hc
    · simpa using hc
    · intro k' _ hk'
      have hne : k'.val ≠ k.val := fun h => hk' (Fin.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ k)).elim
  -- Verify `MvPolynomial.eval x_poly (Q j) = 0`
  have hQ_eval : ∀ j, MvPolynomial.eval x_poly (Q j) = 0 := by
    intro j
    have hmap : Polynomial.map (MvPolynomial.eval y) (Rpoly j) = MvPolynomial.eval x_poly (Q j) := by
      dsimp only [Rpoly]
      have hcomp : (Polynomial.mapRingHom (MvPolynomial.eval y)).comp
          (MvPolynomial.eval₂Hom liftC Y) = MvPolynomial.eval x_poly := by
        apply MvPolynomial.ringHom_ext
        · intro p
          simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C, liftC,
            Polynomial.coe_mapRingHom, Polynomial.map_map]
          have hce : (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id K := by
            ext c; simp
          rw [hce, Polynomial.map_id]
        · intro a
          simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X,
            Polynomial.coe_mapRingHom, Y, x_poly, Polynomial.map_sum, Polynomial.map_monomial,
            MvPolynomial.eval_X]
      exact congrFun (congrArg DFunLike.coe hcomp) (Q j)
    rw [← hmap]
    ext ℓ
    simp [Polynomial.coeff_map, hy_zero j ℓ]
  -- Embed into `RatFunc K`
  let x : Fin m → RatFunc K := fun a => algebraMap K[X] (RatFunc K) (x_poly a)
  refine ⟨x, ?_, ?_⟩
  · intro h0
    apply hx_poly_ne
    funext a
    exact hinj (by simpa [x] using congrFun h0 a)
  · intro j
    have hden_ne : algebraMap K[X] (RatFunc K) den ≠ 0 := by
      intro h; exact hden (hinj (by simpa using h))
    apply mul_left_cancel₀ hden_ne
    rw [mul_zero]
    have hmapQ : MvPolynomial.map (algebraMap K[X] (RatFunc K)) (Q j) =
        MvPolynomial.C (algebraMap K[X] (RatFunc K) den) * P j := by
      ext μ
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
      exact hQ j μ
    have hev : MvPolynomial.eval x (MvPolynomial.map (algebraMap K[X] (RatFunc K)) (Q j)) = 0 := by
      have hcomp : (MvPolynomial.eval x).comp (MvPolynomial.map (algebraMap K[X] (RatFunc K))) =
          (algebraMap K[X] (RatFunc K)).comp (MvPolynomial.eval x_poly) := by
        apply MvPolynomial.ringHom_ext
        · intro p; simp
        · intro a; simp [x]
      have heq := congrFun (congrArg DFunLike.coe hcomp) (Q j)
      simp only [RingHom.comp_apply] at heq
      rw [heq, hQ_eval j, map_zero]
    rw [hmapQ, map_mul, MvPolynomial.eval_C] at hev
    exact hev

private lemma mk'_eq_div_field {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (p : R) (q : nonZeroDivisors R) :
    IsLocalization.mk' F p q = algebraMap R F p / algebraMap R F (q : R) := by
  have hq : algebraMap R F (q : R) ≠ 0 :=
    fun h => nonZeroDivisors.ne_zero q.2 (IsFractionRing.injective R F (h.trans (map_zero _).symm))
  rw [eq_div_iff hq, mul_comm]
  exact IsLocalization.mk'_spec' F p q

/-- Ring equivalence `MvRatFunc (Fin (n + 1)) K ≃+* RatFunc (MvRatFunc (Fin n) K)`. -/
private noncomputable def mvRatFuncSuccEquiv (n : ℕ) (K : Type*) [Field K] :
    MvRatFunc (Fin (n + 1)) K ≃+* RatFunc (MvRatFunc (Fin n) K) := by
  let ePoly : MvPolynomial (Fin (n + 1)) K ≃+* Polynomial (MvPolynomial (Fin n) K) :=
    MvPolynomial.finSuccEquiv K n
  let toRat : MvPolynomial (Fin (n + 1)) K →+* RatFunc (MvRatFunc (Fin n) K) :=
    ((algebraMap (Polynomial (MvRatFunc (Fin n) K)) (RatFunc (MvRatFunc (Fin n) K))).comp
      (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)))).comp
      ePoly.toRingHom
  have htoRat_inj : Function.Injective toRat := by
    have h1 : Function.Injective (algebraMap (Polynomial (MvRatFunc (Fin n) K))
        (RatFunc (MvRatFunc (Fin n) K))) := IsFractionRing.injective _ _
    have h2 : Function.Injective (Polynomial.mapRingHom
        (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K))) :=
      Polynomial.map_injective _ (IsFractionRing.injective _ _)
    exact h1.comp (h2.comp ePoly.injective)
  have hunit : ∀ s : nonZeroDivisors (MvPolynomial (Fin (n + 1)) K), IsUnit (toRat s) := fun s =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      nonZeroDivisors.ne_zero s.2 (htoRat_inj (by simpa using h0))
  let φ : MvRatFunc (Fin (n + 1)) K →+* RatFunc (MvRatFunc (Fin n) K) :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin (n + 1)) K)) hunit
  have hφ_inj : Function.Injective φ := φ.injective
  have hφ_surj : Function.Surjective φ := by
    intro z
    obtain ⟨⟨p, q⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial (MvRatFunc (Fin n) K))) z
    have hq_ne : (q : Polynomial (MvRatFunc (Fin n) K)) ≠ 0 := nonZeroDivisors.ne_zero q.2
    -- Clear denominators of coefficients of `p` and `q` in `MvRatFunc (Fin n) K`
    have hclear : ∀ (f : Polynomial (MvRatFunc (Fin n) K)),
        ∃ (d : MvPolynomial (Fin n) K) (f₀ : Polynomial (MvPolynomial (Fin n) K)),
          d ≠ 0 ∧ Polynomial.map (algebraMap _ _) f₀ = Polynomial.C (algebraMap _ _ d) * f := by
      intro f
      have hrep : ∀ k : ℕ, ∃ (num : MvPolynomial (Fin n) K)
          (den : nonZeroDivisors (MvPolynomial (Fin n) K)),
          algebraMap _ (MvRatFunc (Fin n) K) (den : MvPolynomial (Fin n) K) * f.coeff k =
            algebraMap _ (MvRatFunc (Fin n) K) num := by
        intro k
        obtain ⟨⟨num, den⟩, h⟩ :=
          IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin n) K)) (f.coeff k)
        refine ⟨num, den, ?_⟩
        rw [← h]; dsimp only
        exact IsLocalization.mk'_spec' (MvRatFunc (Fin n) K) num den
      choose num den hspec using hrep
      let d : MvPolynomial (Fin n) K := ∏ k ∈ f.support, (den k : MvPolynomial (Fin n) K)
      have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => nonZeroDivisors.ne_zero (den k).2
      let f₀ : Polynomial (MvPolynomial (Fin n) K) :=
        ∑ k ∈ f.support, Polynomial.monomial k
          ((∏ j ∈ f.support.erase k, (den j : MvPolynomial (Fin n) K)) * num k)
      refine ⟨d, f₀, hd, ?_⟩
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hk : k ∈ f.support
      · have hcoeff : f₀.coeff k =
            (∏ j ∈ f.support.erase k, (den j : MvPolynomial (Fin n) K)) * num k := by
          dsimp only [f₀]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
          · simp
          · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
          · intro h; exact (h hk).elim
        rw [hcoeff, map_mul, ← hspec k]
        have hprod : d = (∏ j ∈ f.support.erase k, (den j : MvPolynomial (Fin n) K)) *
            (den k : MvPolynomial (Fin n) K) := by
          dsimp only [d]
          rw [mul_comm, Finset.mul_prod_erase f.support (fun j => (den j : MvPolynomial (Fin n) K)) hk]
        rw [hprod, map_mul, mul_assoc]
      · have hf0 : f.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
        have hf₀0 : f₀.coeff k = 0 := by
          dsimp only [f₀]
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : j ≠ k := fun h => hk (h ▸ hj)
          simp [Polynomial.coeff_monomial, hne]
        simp [hf0, hf₀0]
    obtain ⟨dp, p₀, hdp, hp₀⟩ := hclear p
    obtain ⟨dq, q₀, hdq, hq₀⟩ := hclear q
    let P₁ : MvPolynomial (Fin (n + 1)) K := ePoly.symm (Polynomial.C dq * p₀)
    let Q₁ : MvPolynomial (Fin (n + 1)) K := ePoly.symm (Polynomial.C dp * q₀)
    have hinjM : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)) :=
      IsFractionRing.injective (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)
    have hinjP : Function.Injective (algebraMap (Polynomial (MvRatFunc (Fin n) K))
        (RatFunc (MvRatFunc (Fin n) K))) :=
      IsFractionRing.injective (Polynomial (MvRatFunc (Fin n) K)) (RatFunc (MvRatFunc (Fin n) K))
    have hq₀_ne : q₀ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hq₀
      have hcdq : Polynomial.C (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K) dq) ≠ 0 :=
        Polynomial.C_ne_zero.mpr fun h => hdq (hinjM (h.trans (map_zero _).symm))
      exact hq_ne ((mul_eq_zero.mp hq₀.symm).resolve_left hcdq)
    have hQ₁_ne : Q₁ ≠ 0 := by
      intro h0
      have h1 : Polynomial.C dp * q₀ = 0 := ePoly.symm.injective (by simpa [Q₁] using h0)
      have hcdp : Polynomial.C dp ≠ 0 := Polynomial.C_ne_zero.mpr hdp
      exact hq₀_ne ((mul_eq_zero.mp h1).resolve_left hcdp)
    refine ⟨algebraMap _ _ P₁ / algebraMap _ _ Q₁, ?_⟩
    rw [map_div₀]
    have hφP : φ (algebraMap _ _ P₁) = toRat P₁ := IsLocalization.lift_eq _ P₁
    have hφQ : φ (algebraMap _ _ Q₁) = toRat Q₁ := IsLocalization.lift_eq _ Q₁
    rw [hφP, hφQ]
    simp only [toRat, RingHom.comp_apply, P₁, Q₁, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_mul, Polynomial.map_C, hp₀, hq₀]
    let fM := algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)
    let fP := algebraMap (Polynomial (MvRatFunc (Fin n) K)) (RatFunc (MvRatFunc (Fin n) K))
    have hdpdq : fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) ≠ 0 := by
      intro h0
      have h1 : Polynomial.C (fM dq) * Polynomial.C (fM dp) = 0 :=
        hinjP (h0.trans (map_zero _).symm)
      rcases mul_eq_zero.mp h1 with h | h
      · exact hdq (hinjM ((Polynomial.C_eq_zero.mp h).trans (map_zero _).symm))
      · exact hdp (hinjM ((Polynomial.C_eq_zero.mp h).trans (map_zero _).symm))
    rw [mk'_eq_div_field]
    simp only [map_mul]
    have hcomm : fP (Polynomial.C (fM dp)) * fP (Polynomial.C (fM dq)) =
        fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) := by
      rw [map_mul, mul_comm]
    have hnum : fP (Polynomial.C (fM dq)) * (fP (Polynomial.C (fM dp)) * fP p) =
        fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) * fP p := by
      rw [map_mul, mul_assoc]
    have hden' : fP (Polynomial.C (fM dp)) * (fP (Polynomial.C (fM dq)) * fP q) =
        fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) * fP q := by
      rw [← mul_assoc, hcomm]
    change (fP (Polynomial.C (fM dq)) * (fP (Polynomial.C (fM dp)) * fP p)) /
        (fP (Polynomial.C (fM dp)) * (fP (Polynomial.C (fM dq)) * fP q)) = fP p / fP q
    rw [hnum, hden', mul_div_mul_left _ _ hdpdq]
  exact RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

/-- Tsen-Lang theorem: `MvRatFunc (Fin n) ℂ` is a `C_n` field for every `n : ℕ`. -/
private theorem isCiField_mvRatFunc_complex : ∀ n : ℕ, IsCiField n (MvRatFunc (Fin n) ℂ)
  | 0 => by
    let e0 : MvPolynomial (Fin 0) ℂ ≃+* ℂ := MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)
    let φ : MvRatFunc (Fin 0) ℂ →+* ℂ :=
      IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 0) ℂ)) (g := e0.toRingHom)
        fun s => isUnit_iff_ne_zero.mpr fun h0 =>
          nonZeroDivisors.ne_zero s.2 (e0.injective (h0.trans (map_zero _).symm))
    have hsurj : Function.Surjective φ := fun c =>
      ⟨algebraMap _ _ (e0.symm c), by simp [φ]⟩
    let e : MvRatFunc (Fin 0) ℂ ≃+* ℂ := RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩
    exact isCiField_transfer e.symm isCiField_zero_complex
  | n + 1 =>
    isCiField_transfer (mvRatFuncSuccEquiv n ℂ).symm
      (isCiField_ratFunc (isCiField_mvRatFunc_complex n))

/-- Every `(2 ^ n + 1)`-dimensional diagonal quadratic form over a `C_n` field is isotropic. -/
private lemma isotropic_of_isCiField {n : ℕ} {K : Type*} [Field K] (hK : IsCiField n K)
    (d : Fin (2 ^ n + 1) → K) : Isotropic d := by
  let Q : MvPolynomial (Fin (2 ^ n + 1)) K :=
    ∑ i : Fin (2 ^ n + 1), MvPolynomial.C (d i) * MvPolynomial.X i ^ 2
  have hQ_hom : Q.IsHomogeneous 2 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    have h1 : (MvPolynomial.C (d i) : MvPolynomial (Fin (2 ^ n + 1)) K).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ _
    have h2 : ((MvPolynomial.X i : MvPolynomial (Fin (2 ^ n + 1)) K) ^ 2).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X K i).pow 2
    simpa [zero_add] using h1.mul h2
  have hlt : 1 * 2 ^ n < 2 ^ n + 1 := by simp
  obtain ⟨x, hx0, hx⟩ := hK 1 (2 ^ n + 1) 2 (by norm_num) hlt (fun _ => Q) (fun _ => hQ_hom)
  refine ⟨x, hx0, ?_⟩
  have h0 := hx 0
  simpa [Q, evalDiag] using h0

end TsenLang

/- ## Section 4: `MvRatFunc (Fin n) ℝ` Formally Real and Complexification -/

section RealComplexRatFunc

private lemma real_poly_eq_zero_of_eval_eq_zero (p : ℝ[X]) (h : ∀ x : ℝ, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hsub : (Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ)) ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact h x
  have hcard : p.natDegree + 1 ≤ p.roots.toFinset.card := by
    calc p.natDegree + 1 = (Finset.range (p.natDegree + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ))).card :=
          (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hle : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
  omega

private lemma mvPoly_real_eq_zero_of_eval_eq_zero :
    ∀ {k : ℕ} (p : MvPolynomial (Fin k) ℝ), (∀ x : Fin k → ℝ, MvPolynomial.eval x p = 0) → p = 0
  | 0, p, h => by
    have h0 := h Fin.elim0
    have hp : p = MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) := by
      ext m
      have hm : m = 0 := Finsupp.ext fun i => i.elim0
      subst hm
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; exact (hb (Finsupp.ext fun i => i.elim0)).elim
      · intro hb; simp [MvPolynomial.notMem_support_iff.mp hb]
    rw [hp, h0, map_zero]
  | k + 1, p, h => by
    let q : Polynomial (MvPolynomial (Fin k) ℝ) := MvPolynomial.finSuccEquiv ℝ k p
    have hq0 : q = 0 := by
      refine Polynomial.ext fun d => ?_
      rw [Polynomial.coeff_zero]
      apply mvPoly_real_eq_zero_of_eval_eq_zero (q.coeff d)
      intro y
      let r : ℝ[X] := q.map (MvPolynomial.eval y)
      have hr : ∀ t : ℝ, r.eval t = 0 := by
        intro t
        have hev : r.eval t = MvPolynomial.eval (Fin.cons t y) p := by
          have hcomp : ((Polynomial.evalRingHom t).comp
              (Polynomial.mapRingHom (MvPolynomial.eval y))).comp
              (MvPolynomial.finSuccEquiv ℝ k).toRingHom =
              MvPolynomial.eval (Fin.cons t y) := by
            apply MvPolynomial.ringHom_ext
            · intro c
              have hC : (MvPolynomial.finSuccEquiv ℝ k) (MvPolynomial.C c) =
                  Polynomial.C (MvPolynomial.C c) := by
                rw [← MvPolynomial.algebraMap_eq, (MvPolynomial.finSuccEquiv ℝ k).commutes c,
                  IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin k) ℝ)
                    (Polynomial (MvPolynomial (Fin k) ℝ)),
                  Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
              simp [hC]
            · intro i
              refine Fin.cases ?_ ?_ i
              · simp [MvPolynomial.finSuccEquiv_X_zero]
              · intro j; simp [MvPolynomial.finSuccEquiv_X_succ]
          exact congrFun (congrArg DFunLike.coe hcomp) p
        rw [hev]
        exact h (Fin.cons t y)
      have hr0 := real_poly_eq_zero_of_eval_eq_zero r hr
      have := congrArg (fun f : ℝ[X] => f.coeff d) hr0
      simpa [r, Polynomial.coeff_map] using this
    exact (MvPolynomial.finSuccEquiv ℝ k).injective (by simpa [q] using hq0)

private lemma clear_denom_tuple {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (v : Fin m → FractionRing R) :
    ∃ (d : R) (p : Fin m → R), d ≠ 0 ∧
      ∀ i, algebraMap R (FractionRing R) d * v i = algebraMap R (FractionRing R) (p i) := by
  have hrep : ∀ i : Fin m, ∃ (n : R) (den : nonZeroDivisors R),
      algebraMap R (FractionRing R) (den : R) * v i = algebraMap R (FractionRing R) n := by
    intro i
    obtain ⟨⟨n, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (v i)
    refine ⟨n, den, ?_⟩
    rw [← h]; dsimp only
    exact IsLocalization.mk'_spec' (FractionRing R) n den
  choose num den hspec using hrep
  refine ⟨∏ j : Fin m, (den j : R),
    fun i => (∏ j ∈ univ.erase i, (den j : R)) * num i, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (den j).2
  · intro i
    have hprod : (∏ j : Fin m, (den j : R)) =
        (∏ j ∈ univ.erase i, (den j : R)) * (den i : R) := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j => (den j : R)) (Finset.mem_univ i)]
    rw [hprod, map_mul, mul_assoc, hspec i, ← map_mul]

/-- `MvRatFunc (Fin n) ℝ` is formally real. -/
private lemma mvRatFunc_real_formally_real (n : ℕ) (m : ℕ)
    (v : Fin m → MvRatFunc (Fin n) ℝ) (hv : ∑ i, v i ^ 2 = 0) : ∀ i, v i = 0 := by
  obtain ⟨d, p, hd, hp⟩ := clear_denom_tuple v
  have hinjR : Function.Injective (algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)) :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
  have hsum_poly : ∑ i : Fin m, p i ^ 2 = 0 := by
    apply hinjR
    rw [map_sum, map_zero]
    have hmul : algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) d ^ 2 *
        ∑ i : Fin m, v i ^ 2 = 0 := by rw [hv, mul_zero]
    rw [Finset.mul_sum] at hmul
    convert hmul using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, ← hp i, mul_pow]
  intro i
  have hpi0 : p i = 0 := by
    apply mvPoly_real_eq_zero_of_eval_eq_zero
    intro x
    have hx : ∑ j : Fin m, (MvPolynomial.eval x (p j)) ^ 2 = 0 := by
      have := congrArg (MvPolynomial.eval x) hsum_poly
      simpa [map_sum, map_pow] using this
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hx i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq
  have hdv := hp i
  rw [hpi0, map_zero] at hdv
  have hd_ne : algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) d ≠ 0 :=
    fun h => hd (hinjR (h.trans (map_zero _).symm))
  exact (mul_eq_zero.mp hdv).resolve_left hd_ne

/-- Canonical embedding `MvRatFunc (Fin n) ℝ →+* MvRatFunc (Fin n) ℂ`. -/
private noncomputable def realToComplexRat (n : ℕ) :
    MvRatFunc (Fin n) ℝ →+* MvRatFunc (Fin n) ℂ :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin n) ℝ))
    (g := (algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)).comp
      (MvPolynomial.map (algebraMap ℝ ℂ))) fun s =>
    isUnit_iff_ne_zero.mpr fun h0 => by
      have hinjC : Function.Injective (algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)) :=
        IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)
      have h1 : MvPolynomial.map (algebraMap ℝ ℂ) (s : MvPolynomial (Fin n) ℝ) = 0 :=
        hinjC (h0.trans (map_zero _).symm)
      have h2 : (s : MvPolynomial (Fin n) ℝ) = 0 :=
        MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
          (h1.trans (map_zero _).symm)
      exact nonZeroDivisors.ne_zero s.2 h2

private noncomputable def ratI (n : ℕ) : MvRatFunc (Fin n) ℂ :=
  algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ) (MvPolynomial.C Complex.I)

private lemma ratI_sq (n : ℕ) : ratI n ^ 2 = -1 := by
  dsimp only [ratI]
  rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one]

private lemma realToComplexRat_algebraMap (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    realToComplexRat n (algebraMap _ _ p) =
      algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)
        (MvPolynomial.map (algebraMap ℝ ℂ) p) :=
  IsLocalization.lift_eq _ p

private lemma realToComplexRat_indep (n : ℕ) (x y : MvRatFunc (Fin n) ℝ)
    (h : realToComplexRat n x + ratI n * realToComplexRat n y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨d, p, hd, hp⟩ := clear_denom_tuple ![x, y]
  have hinjR : Function.Injective (algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)) :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
  have hinjC : Function.Injective (algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)) :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)
  have hx := hp 0
  have hy := hp 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  have hmul : realToComplexRat n (algebraMap _ _ d * x) +
      ratI n * realToComplexRat n (algebraMap _ _ d * y) = 0 := by
    rw [map_mul, map_mul]
    linear_combination realToComplexRat n (algebraMap _ _ d) * h
  rw [hx, hy, realToComplexRat_algebraMap, realToComplexRat_algebraMap] at hmul
  dsimp only [ratI] at hmul
  rw [← map_mul, ← map_add] at hmul
  have hpoly0 : MvPolynomial.map (algebraMap ℝ ℂ) (p 0) +
      MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (p 1) = 0 :=
    hinjC (hmul.trans (map_zero _).symm)
  have hp0 : p 0 = 0 ∧ p 1 = 0 := by
    constructor <;> ext μ
    · have hc := congrArg (fun f => (MvPolynomial.coeff μ f).re) hpoly0
      simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] using hc
    · have hc := congrArg (fun f => (MvPolynomial.coeff μ f).im) hpoly0
      simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] using hc
  have hd_real : algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) d ≠ 0 :=
    fun h0 => hd (hinjR (h0.trans (map_zero _).symm))
  rw [hp0.1, map_zero] at hx
  rw [hp0.2, map_zero] at hy
  exact ⟨(mul_eq_zero.mp hx).resolve_left hd_real, (mul_eq_zero.mp hy).resolve_left hd_real⟩

private noncomputable def rePoly {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℝ :=
  ∑ μ ∈ p.support, MvPolynomial.monomial μ (p.coeff μ).re

private noncomputable def imPoly {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℝ :=
  ∑ μ ∈ p.support, MvPolynomial.monomial μ (p.coeff μ).im

private lemma rePoly_coeff {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (μ : Fin n →₀ ℕ) :
    (rePoly p).coeff μ = (p.coeff μ).re := by
  dsimp only [rePoly]
  rw [MvPolynomial.coeff_sum]
  by_cases hμ : μ ∈ p.support
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hν; simp [MvPolynomial.coeff_monomial, hν]
    · intro h; exact (h hμ).elim
  · rw [MvPolynomial.notMem_support_iff.mp hμ, Complex.zero_re]
    refine Finset.sum_eq_zero fun ν hν => ?_
    have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
    simp [MvPolynomial.coeff_monomial, hne]

private lemma imPoly_coeff {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (μ : Fin n →₀ ℕ) :
    (imPoly p).coeff μ = (p.coeff μ).im := by
  dsimp only [imPoly]
  rw [MvPolynomial.coeff_sum]
  by_cases hμ : μ ∈ p.support
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hν; simp [MvPolynomial.coeff_monomial, hν]
    · intro h; exact (h hμ).elim
  · rw [MvPolynomial.notMem_support_iff.mp hμ, Complex.zero_im]
    refine Finset.sum_eq_zero fun ν hν => ?_
    have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
    simp [MvPolynomial.coeff_monomial, hne]

private lemma mvPoly_complex_decomp {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    p = MvPolynomial.map (algebraMap ℝ ℂ) (rePoly p) +
      MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (imPoly p) := by
  ext μ
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, rePoly_coeff, imPoly_coeff]
  apply Complex.ext <;> simp

private lemma realToComplexRat_span (n : ℕ) (z : MvRatFunc (Fin n) ℂ) :
    ∃ x y : MvRatFunc (Fin n) ℝ, z = realToComplexRat n x + ratI n * realToComplexRat n y := by
  obtain ⟨⟨p, q⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin n) ℂ)) z
  let conj : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ :=
    MvPolynomial.map (starRingEnd ℂ)
  let q' : MvPolynomial (Fin n) ℂ := conj q
  have hq_ne : (q : MvPolynomial (Fin n) ℂ) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hq'_ne : q' ≠ 0 := fun h0 =>
    hq_ne (MvPolynomial.map_injective (starRingEnd ℂ) (starRingEnd ℂ).injective (by simpa [q', conj] using h0))
  let denomC : MvPolynomial (Fin n) ℂ := (q : MvPolynomial (Fin n) ℂ) * q'
  have hdenomC_ne : denomC ≠ 0 := mul_ne_zero hq_ne hq'_ne
  have hconj_denom : conj denomC = denomC := by
    dsimp only [denomC, q']
    rw [map_mul]
    have hinv : conj (conj q) = q := by
      ext μ; simp [conj, MvPolynomial.coeff_map]
    rw [hinv, mul_comm]
  have him0 : imPoly denomC = 0 := by
    ext μ
    rw [imPoly_coeff, MvPolynomial.coeff_zero]
    have hc := congrArg (MvPolynomial.coeff μ) hconj_denom
    simp only [conj, MvPolynomial.coeff_map] at hc
    have him := congrArg Complex.im hc
    simp only [Complex.conj_im] at him
    linarith
  have hdenom_eq : denomC = MvPolynomial.map (algebraMap ℝ ℂ) (rePoly denomC) := by
    conv_lhs => rw [mvPoly_complex_decomp denomC]
    rw [him0, map_zero, mul_zero, add_zero]
  have hre_ne : rePoly denomC ≠ 0 := by
    intro h0; rw [h0, map_zero] at hdenom_eq; exact hdenomC_ne hdenom_eq
  let numC : MvPolynomial (Fin n) ℂ := p * q'
  let rx : MvRatFunc (Fin n) ℝ := algebraMap _ _ (rePoly numC) / algebraMap _ _ (rePoly denomC)
  let ry : MvRatFunc (Fin n) ℝ := algebraMap _ _ (imPoly numC) / algebraMap _ _ (rePoly denomC)
  refine ⟨rx, ry, ?_⟩
  dsimp only
  rw [mk'_eq_div_field]
  simp only [rx, ry, map_div₀, realToComplexRat_algebraMap]
  dsimp only [ratI]
  rw [← hdenom_eq]
  have hinjC : Function.Injective (algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)) :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)
  let fC := algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)
  have hq'_rat : fC q' ≠ 0 :=
    fun h0 => hq'_ne (hinjC (h0.trans (map_zero _).symm))
  have hnum_decomp : fC numC =
      fC (MvPolynomial.map (algebraMap ℝ ℂ) (rePoly numC)) +
      fC (MvPolynomial.C Complex.I) *
        fC (MvPolynomial.map (algebraMap ℝ ℂ) (imPoly numC)) := by
    rw [← map_mul, ← map_add, ← mvPoly_complex_decomp numC]
  change fC p / fC (q : MvPolynomial (Fin n) ℂ) =
      fC (MvPolynomial.map (algebraMap ℝ ℂ) (rePoly numC)) / fC denomC +
      fC (MvPolynomial.C Complex.I) *
        (fC (MvPolynomial.map (algebraMap ℝ ℂ) (imPoly numC)) / fC denomC)
  calc fC p / fC (q : MvPolynomial (Fin n) ℂ)
      = (fC p * fC q') / (fC (q : MvPolynomial (Fin n) ℂ) * fC q') :=
        (mul_div_mul_right _ _ hq'_rat).symm
    _ = fC numC / fC denomC := by
        simp only [numC, denomC, map_mul]
    _ = fC (MvPolynomial.map (algebraMap ℝ ℂ) (rePoly numC)) / fC denomC +
        fC (MvPolynomial.C Complex.I) *
          (fC (MvPolynomial.map (algebraMap ℝ ℂ) (imPoly numC)) / fC denomC) := by
        rw [hnum_decomp, add_div, mul_div_assoc]

end RealComplexRatFunc

private lemma isSumSq_exists_length {R : Type*} [CommRing R] {a : R} (ha : IsSumSq a) :
    ∃ k : ℕ, IsSumSqOfLength k a := by
  induction ha with
  | zero => exact ⟨0, ⟨Fin.elim0, by simp⟩⟩
  | sq_add x _ ih =>
    obtain ⟨k, f, hf⟩ := ih
    refine ⟨k + 1, Fin.cons x f, ?_⟩
    rw [Fin.sum_univ_succ]
    simp [hf]

end PfisterUpperBound

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H1.lean#L2001-L2022 (via LTS Wiki)
theorem CubeSum.pfister : ∀ n : ℕ, 2^n ∈ pythagorasBounds (MvRatFunc (Fin n) ℝ) := by
  intro n a ha
  by_cases ha0 : a = 0
  · exact ⟨fun _ => 0, by simp [ha0]⟩
  obtain ⟨k, hk⟩ := PfisterUpperBound.isSumSq_exists_length ha
  have hrep := PfisterUpperBound.pfister_theorem_2 n
    (PfisterUpperBound.mvRatFunc_real_formally_real n)
    (PfisterUpperBound.realToComplexRat n)
    (PfisterUpperBound.ratI n)
    (PfisterUpperBound.ratI_sq n)
    (PfisterUpperBound.realToComplexRat_span n)
    (PfisterUpperBound.realToComplexRat_indep n)
    (PfisterUpperBound.isotropic_of_isCiField (PfisterUpperBound.isCiField_mvRatFunc_complex n))
    k (fun _ => 1) (fun _ => one_ne_zero) a ha0 hk
  obtain ⟨v, hv⟩ := hrep
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => v (e i), ?_⟩
  rw [← hv]
  simp only [PfisterUpperBound.evalDiag, PfisterUpperBound.pfisterForm, ite_self,
    Finset.prod_const_one, one_mul, sq]
  exact (Equiv.sum_comp e (fun s => v s * v s)).symm

/-
## Cassels reflection descent

We use the existing proof of descent over a formally real coefficient field,
including the coefficient and common-denominator lemmas used for that proof.
-/

namespace CubeSum
open Polynomial Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/PfisterPythagorasNumber.pfister_problem.variants.lower_bound.R1.H2.lean#L12-L206 (via LTS Wiki)

-- A zero sum of squares forces all the terms to vanish.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/PfisterPythagorasNumber.pfister_problem.variants.lower_bound.R1.H2.lean#L14-L15 (via LTS Wiki)
def FormReal (R : Type*) [CommRing R] : Prop :=
  ∀ (n : ℕ) (g : Fin n → R), ∑ i, g i * g i = 0 → ∀ i, g i = 0

lemma formReal_real : FormReal ℝ := fun _ g h i =>
  mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (g j)).mp h i (mem_univ i))

lemma formReal_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (hR : FormReal R) :
    FormReal S := fun n g h i => by
  have h' : ∑ j, e.symm (g j) * e.symm (g j) = 0 := e.injective (by simp [map_sum, map_mul, h])
  simpa using congrArg e (hR n _ h' i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/PfisterPythagorasNumber.pfister_problem.variants.lower_bound.R1.H2.lean#L25-L35 (via LTS Wiki)
lemma coeff_sq_2d {R : Type*} [CommRing R] (p : R[X]) (d : ℕ) (hd : p.natDegree ≤ d) :
    (p * p).coeff (d + d) = p.coeff d * p.coeff d := by
  rw [coeff_mul]
  refine sum_eq_single (d, d) (fun ⟨u, v⟩ huv hne => ?_) (fun h => by simp at h)
  have huv' : u + v = d + d := by simpa using huv
  have hlt : d < u ∨ d < v := by
    by_contra h
    exact hne (by ext <;> omega)
  rcases hlt with hu | hv
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hu), zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hv), mul_zero]

lemma formReal_poly {R : Type*} [CommRing R] (hR : FormReal R) : FormReal R[X] := by
  intro n g hsum i₀
  by_contra hi₀
  let fn : Fin n → ℕ := fun j => (g j).natDegree
  let d : ℕ := univ.sup fn
  have hle : ∀ j, (g j).natDegree ≤ d := fun j => le_sup (f := fn) (mem_univ j)
  have h0 : ∀ j, (g j).coeff d = 0 := hR n (fun j => (g j).coeff d) <| by
    have h1 := congrArg (fun p : R[X] => p.coeff (d + d)) hsum
    simp only [finsetSum_coeff, coeff_zero] at h1
    exact (sum_congr rfl fun j _ => coeff_sq_2d (g j) d (hle j)).symm.trans h1
  obtain ⟨j₁, _, hj₁⟩ := exists_mem_eq_sup univ ⟨i₀, mem_univ i₀⟩ fn
  change d = (g j₁).natDegree at hj₁
  by_cases hd0 : d = 0
  · have hdeg0 : (g i₀).natDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hle i₀)
    have hc0 : (g i₀).coeff 0 = 0 := hd0 ▸ h0 i₀
    rw [eq_C_of_natDegree_eq_zero hdeg0, hc0, map_zero] at hi₀
    exact hi₀ rfl
  · have hpos : 0 < (g j₁).natDegree := by omega
    have hnz : g j₁ ≠ 0 := fun h => by simp [h] at hpos
    have hlead : (g j₁).coeff d ≠ 0 := by rw [hj₁]; exact leadingCoeff_ne_zero.mpr hnz
    exact hlead (h0 j₁)

lemma formReal_mv : ∀ k : ℕ, FormReal (MvPolynomial (Fin k) ℝ)
  | 0 => formReal_equiv (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).symm formReal_real
  | k + 1 => formReal_equiv (MvPolynomial.finSuccEquiv ℝ k).symm (formReal_poly (formReal_mv k))

-- Clear a common denominator for finitely many fractions.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/PfisterPythagorasNumber.pfister_problem.variants.lower_bound.R1.H2.lean#L64-L92 (via LTS Wiki)
lemma clear_denom (A K : Type*) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] {n : ℕ} (g : Fin n → K) :
    ∃ (D : A) (B : Fin n → A), D ≠ 0 ∧ (∀ i, B i = 0 → g i = 0) ∧
      algebraMap A K (∑ i, B i * B i) =
        (∑ i, g i * g i) * (algebraMap A K D * algebraMap A K D) := by
  classical
  choose z hz using fun j => IsLocalization.surj (nonZeroDivisors A) (g j)
  let s : Fin n → nonZeroDivisors A := fun j => (z j).2
  let D : A := ∏ j, (s j : A)
  let R : Fin n → A := fun j => ∏ l ∈ univ.erase j, (s l : A)
  have hs : ∀ j, (s j : A) ≠ 0 := fun j => nonZeroDivisors.ne_zero (s j).2
  have hR : ∀ j, R j ≠ 0 := fun j => prod_ne_zero_iff.mpr fun l _ => hs l
  have hmul : ∀ j, g j * algebraMap A K D = algebraMap A K ((z j).1 * R j) := fun j => by
    dsimp only [D]
    rw [← mul_prod_erase univ (fun l => (s l : A)) (mem_univ j), map_mul, ← mul_assoc]
    change (g j * algebraMap A K (z j).2) * _ = _
    rw [hz j, ← map_mul]
  refine ⟨D, fun j => (z j).1 * R j, prod_ne_zero_iff.mpr fun j _ => hs j, fun i hBi => ?_, ?_⟩
  · have ha0 : (z i).1 = 0 := (mul_eq_zero.mp hBi).resolve_right (hR i)
    have hgi : g i * algebraMap A K (s i : A) = 0 := by
      change g i * algebraMap A K (z i).2 = 0
      rw [hz i, ha0, map_zero]
    have hsiK : algebraMap A K (s i : A) ≠ 0 :=
      fun h => hs i (IsFractionRing.injective A K (h.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hgi).resolve_right hsiK
  · rw [map_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, ← hmul j]
    ring

lemma formReal_frac (A K : Type*) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (hA : FormReal A) : FormReal K := fun n g hsum i => by
  obtain ⟨_, B, _, hB0, hK⟩ := clear_denom A K g
  rw [hsum, zero_mul, ← map_zero (algebraMap A K)] at hK
  exact hB0 i (hA n B (IsFractionRing.injective A K hK) i)

lemma two_ne_zero_of_formReal {F : Type*} [Field F] (hF : FormReal F) : (2 : F) ≠ 0 :=
  fun h2 => one_ne_zero <| hF 2 (fun _ => 1) (by rw [Fin.sum_univ_two, mul_one, one_add_one_eq_two, h2]) 0

-- The Cassels reflection identity.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/PfisterPythagorasNumber.pfister_problem.variants.lower_bound.R1.H2.lean#L104-L139 (via LTS Wiki)
lemma refl_id {R : Type*} [CommRing R] {n : ℕ} (P D : R[X]) (A Q : Fin n → R[X])
    (hPD : ∑ i, A i * A i = P * (D * D)) :
    let B := fun i => A i - D * Q i
    let N := ∑ i, B i * B i
    let M := P * D - ∑ i, A i * Q i
    let D' := P * D - 2 * (∑ i, A i * Q i) + D * (∑ i, Q i * Q i)
    let A' := fun j => (P - ∑ i, Q i * Q i) * A j - 2 * M * Q j
    D * D' = N ∧ D ^ 4 * (∑ j, A' j * A' j) = D ^ 4 * (P * (D' * D')) := by
  intro B N M D' A'
  have hDD' : D * D' = N := by
    calc D * D' = (∑ i, A i * A i) - 2 * D * (∑ i, A i * Q i) + D * D * (∑ i, Q i * Q i) := by
          rw [hPD]; dsimp [D']; ring
      _ = ∑ i, (A i * A i - 2 * D * (A i * Q i) + D * D * (Q i * Q i)) := by
          simp only [mul_sum, sum_add_distrib, sum_sub_distrib]
      _ = N := sum_congr rfl fun i _ => by dsimp [B]; ring
  refine ⟨hDD', ?_⟩
  let AB := ∑ i, A i * B i
  have hAB : AB = D * M := by
    calc AB = ∑ i, (A i * A i - D * (A i * Q i)) := sum_congr rfl fun i _ => by dsimp [B]; ring
      _ = P * (D * D) - D * (∑ i, A i * Q i) := by rw [sum_sub_distrib, mul_sum, hPD]
      _ = D * M := by dsimp [M]; ring
  have hDA' : ∀ j, D * D * A' j = 2 * AB * B j - N * A j := fun j => by
    have hDQ : D * Q j = A j - B j := by dsimp [B]; ring
    calc D * D * A' j = D * (D * P - D * (∑ i, Q i * Q i)) * A j - 2 * (D * M) * (D * Q j) := by
          dsimp [A']; ring
      _ = (D * (D * P - D * (∑ i, Q i * Q i)) - 2 * AB) * A j + 2 * AB * B j := by
          rw [← hAB, hDQ]; ring
      _ = (- (D * D')) * A j + 2 * AB * B j := by rw [hAB]; dsimp [M, D']; ring
      _ = 2 * AB * B j - N * A j := by rw [hDD']; ring
  calc D ^ 4 * (∑ j, A' j * A' j) = ∑ j, (D * D * A' j) * (D * D * A' j) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = ∑ j, (4 * AB * AB * (B j * B j) - 4 * AB * N * (A j * B j) + N * N * (A j * A j)) :=
        sum_congr rfl fun j _ => by rw [hDA' j]; ring
    _ = 4 * AB * AB * N - 4 * AB * N * AB + N * N * (∑ j, A j * A j) := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]; rfl
    _ = D ^ 4 * (P * (D' * D')) := by rw [hPD, ← hDD']; ring

-- Strong induction on the degree of the denominator.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/PfisterPythagorasNumber.pfister_problem.variants.lower_bound.R1.H2.lean#L142-L206 (via LTS Wiki)
lemma poly_descent {F : Type*} [Field F] (hF : FormReal F) {n : ℕ} (P : F[X]) :
    ∀ (deg : ℕ) (D : F[X]), D ≠ 0 → D.natDegree = deg →
      (∃ A : Fin n → F[X], ∑ i, A i * A i = P * (D * D)) →
      ∃ f : Fin n → F[X], ∑ i, f i * f i = P := by
  intro deg
  induction deg using Nat.strong_induction_on with
  | h deg ih =>
    intro D hD hdeg ⟨A, hA⟩
    by_cases hdeg0 : deg = 0
    · have hD0 : D.natDegree = 0 := hdeg.trans hdeg0
      have hc0 : D.coeff 0 ≠ 0 := fun hc => hD ((eq_C_of_natDegree_eq_zero hD0).trans (by simp [hc]))
      refine ⟨fun i => C (D.coeff 0)⁻¹ * A i, ?_⟩
      have hDC : D = C (D.coeff 0) := eq_C_of_natDegree_eq_zero hD0
      have hu : C (D.coeff 0)⁻¹ * C (D.coeff 0) = (1 : F[X]) := by
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      calc ∑ i, (C (D.coeff 0)⁻¹ * A i) * (C (D.coeff 0)⁻¹ * A i)
          = (C (D.coeff 0)⁻¹ * C (D.coeff 0)⁻¹) * (P * (C (D.coeff 0) * C (D.coeff 0))) := by
            rw [← hDC, ← hA, mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ = (C (D.coeff 0)⁻¹ * C (D.coeff 0)) * (C (D.coeff 0)⁻¹ * C (D.coeff 0)) * P := by ring
        _ = P := by rw [hu, one_mul, one_mul]
    · let lc := D.leadingCoeff
      have hlc : lc ≠ 0 := leadingCoeff_ne_zero.mpr hD
      let Dm : F[X] := C lc⁻¹ * D
      have hmon : Dm.Monic := by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
      have hDm_nz : Dm ≠ 0 := hmon.ne_zero
      have hDm_deg : Dm.natDegree = deg := by rw [natDegree_C_mul (inv_ne_zero hlc), hdeg]
      have hDm1 : Dm ≠ 1 := fun h1 => hdeg0 (by rw [← hDm_deg, h1, natDegree_one])
      let Am : Fin n → F[X] := fun i => C lc⁻¹ * A i
      have hAm : ∑ i, Am i * Am i = P * (Dm * Dm) := by
        calc ∑ i, (C lc⁻¹ * A i) * (C lc⁻¹ * A i)
            = (C lc⁻¹ * C lc⁻¹) * (P * (D * D)) := by
              rw [← hA, mul_sum]; exact sum_congr rfl fun _ _ => by ring
          _ = P * (Dm * Dm) := by dsimp [Dm]; ring
      let Q : Fin n → F[X] := fun i => Am i /ₘ Dm
      let B : Fin n → F[X] := fun i => Am i - Dm * Q i
      by_cases hallB : ∀ i, B i = 0
      · refine ⟨Q, mul_left_cancel₀ (pow_ne_zero 2 hDm_nz) ?_⟩
        calc Dm ^ 2 * (∑ i, Q i * Q i) = ∑ i, Am i * Am i := by
              rw [mul_sum]
              exact sum_congr rfl fun i _ => by rw [sub_eq_zero.mp (hallB i)]; ring
          _ = Dm ^ 2 * P := by rw [hAm]; ring
      · simp only [not_forall] at hallB
        obtain ⟨i₀, hi₀⟩ := hallB
        let N : F[X] := ∑ i, B i * B i
        have hN_nz : N ≠ 0 := fun hN => hi₀ (formReal_poly hF n B hN i₀)
        have hN_deg : N.natDegree ≤ 2 * (deg - 1) :=
          natDegree_sum_le_of_forall_le univ _ fun i _ => by
            by_cases hBi : B i = 0
            · simp [hBi]
            · have hmod : B i = Am i %ₘ Dm := by
                have hd := modByMonic_add_div (Am i) Dm; dsimp [B, Q]; linear_combination -hd
              have hlt : (B i).natDegree < deg := by
                rw [← hDm_deg, hmod]; exact natDegree_modByMonic_lt (Am i) hmon hDm1
              exact natDegree_mul_le.trans (by omega)
        let M : F[X] := P * Dm - ∑ i, Am i * Q i
        let D' : F[X] := P * Dm - 2 * (∑ i, Am i * Q i) + Dm * (∑ i, Q i * Q i)
        let A' : Fin n → F[X] := fun j => (P - ∑ i, Q i * Q i) * Am j - 2 * M * Q j
        obtain ⟨hDD', hA'sq⟩ := refl_id P Dm Am Q hAm
        change Dm * D' = N at hDD'
        change Dm ^ 4 * (∑ j, A' j * A' j) = Dm ^ 4 * (P * (D' * D')) at hA'sq
        have hD'_nz : D' ≠ 0 := fun h0 => hN_nz (by rw [← hDD', h0, mul_zero])
        have hadd : Dm.natDegree + D'.natDegree = N.natDegree := by
          rw [← hDD', natDegree_mul hDm_nz hD'_nz]
        exact ih D'.natDegree (by omega) D' hD'_nz rfl
          ⟨A', mul_left_cancel₀ (pow_ne_zero 4 hDm_nz) hA'sq⟩

end CubeSum

/-
## The k+1 test and common denominators

Any sum of squares can be built up by adding one square at a time.
Thus k is a bound if and only if one can shorten every k+1 squares.
Both input and output can use a single common denominator.
-/

noncomputable section
namespace CubeSum
open Polynomial
variable {m n k : ℕ} {A B K : Type} [CommRing A] [CommRing B] [Field K]

def gram (a : Fin n → A) := ∑ i, a i * a i

lemma map_gram (f : A →+* B) (a : Fin n → A) :
    f (gram a) = gram (f ∘ a) := by
  simp only [gram,map_sum,map_mul,Function.comp_def]

lemma gram_scale (c : A) (a : Fin n → A) :
    gram (fun i => c * a i) = gram a * (c*c) := by
  simp only [gram,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma next_iff :
    k ∈ pythagorasBounds A ↔
      ∀ a : Fin (k+1) → A, IsSumSqOfLength k (gram a) := by
  constructor
  · exact fun h a => h _ (IsSumSqOfLength.isSumSq (n:=k+1) ⟨a,rfl⟩)
  intro h x hx
  induction hx with
  | zero => exact ⟨fun _ => 0,by simp⟩
  | sq_add b _ ih =>
    obtain ⟨a,ha⟩ := ih
    simpa [gram,Fin.sum_univ_succ,ha] using h (Fin.cons b a)

def Plain (k : ℕ) (x : A) : Prop :=
  ∃ D : A, D ≠ 0 ∧ ∃ b : Fin k → A, gram b = x * (D*D)

lemma plain_map (e : A ≃+* B) (x : A) (h : Plain k x) : Plain k (e x) := by
  obtain ⟨D,hD,b,hb⟩ := h
  refine ⟨e D,by simpa using hD,e ∘ b,?_⟩
  simpa [gram,map_sum,Function.comp_def] using congrArg e hb

lemma plain_iff (e : A ≃+* B) :
    (∀ a : Fin (k+1) → A, Plain k (gram a)) ↔
      ∀ a : Fin (k+1) → B, Plain k (gram a) := by
  constructor
  · intro h a
    simpa [gram,map_sum,Function.comp_def] using plain_map e _ (h (e.symm ∘ a))
  intro h a
  simpa [gram,map_sum,Function.comp_def] using plain_map e.symm _ (h (e ∘ a))

lemma divide_gram {x : K} {d : K} (hd : d ≠ 0) (b : Fin k → K)
    (h : gram b = x * (d*d)) : IsSumSqOfLength k x := by
  refine ⟨fun i => d⁻¹ * b i,?_⟩
  change x = gram _
  rw [gram_scale,h]
  field_simp

lemma fractions (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] :
    k ∈ pythagorasBounds K ↔ ∀ a : Fin (k+1) → A, Plain k (gram a) := by
  let f := algebraMap A K
  have hf : Function.Injective f := IsFractionRing.injective A K
  rw [next_iff]
  constructor
  · intro h a
    obtain ⟨b,hb⟩ := h (f ∘ a)
    obtain ⟨D,B,hD,_,he⟩ := clear_denom A K b
    refine ⟨D,hD,B,hf ?_⟩
    rw [map_mul,map_mul,map_gram f a,hb]
    exact he
  intro h a
  obtain ⟨D,A',hD,_,he⟩ := clear_denom A K a
  obtain ⟨E,hE,b,hb⟩ := h A'
  apply divide_gram ((map_ne_zero_iff f hf).mpr (mul_ne_zero hD hE)) (f ∘ b)
  have hu : f (gram A') = gram a * (f D * f D) := he
  rw [← map_gram,hb,map_mul,hu,map_mul,map_mul]
  ring

abbrev Base (m : ℕ) := MvPolynomial (Fin m) ℝ
abbrev FieldOf (m : ℕ) := MvRatFunc (Fin m) ℝ

theorem criterion :
    k ∈ pythagorasBounds (FieldOf (m+1)) ↔
      ∀ a : Fin (k+1) → (Base m)[X], Plain k (gram a) :=
  (fractions (Base (m+1)) (FieldOf (m+1))).trans
    (plain_iff (MvPolynomial.finSuccEquiv ℝ m).toRingEquiv)

end CubeSum
end

/-
## The degree in the distinguished variable

Looking at the coefficient of twice the largest occurring degree bounds
every polynomial delivered by reflection. Clearing the coefficients over
the smaller rational function field preserves this bound.
-/

noncomputable section
namespace CubeSum
open Polynomial Finset
variable {n k m d : ℕ} {A K : Type} [CommRing A] [Field K]

def flat (a : Fin (d+1) → A) : A[X] := ∑ i, monomial i.val (a i)

lemma flat_degree (a : Fin (d+1) → A) : (flat a).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

lemma flat_coeff (a : Fin (d+1) → A) (i : Fin (d+1)) : (flat a).coeff i.val = a i := by
  simp [flat,finsetSum_coeff,coeff_monomial,Fin.val_inj]

lemma flat_fill {f : A[X]} (h : f.natDegree ≤ d) :
    flat (fun i : Fin (d+1) => f.coeff i.val) = f := by
  ext j
  by_cases hj : j ≤ d
  · exact flat_coeff _ ⟨j,Nat.lt_succ_of_le hj⟩
  rw [coeff_eq_zero_of_natDegree_lt ((flat_degree _).trans_lt (lt_of_not_ge hj)),
    coeff_eq_zero_of_natDegree_lt (h.trans_lt (lt_of_not_ge hj))]

lemma gram_degree {a : Fin n → A[X]} (ha : ∀ i, (a i).natDegree ≤ d) :
    (gram a).natDegree ≤ d+d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_mul_le.trans (Nat.add_le_add (ha i) (ha i))

lemma width (hK : FormReal K) {b : Fin k → K[X]} (h : (gram b).natDegree ≤ d+d)
    (i : Fin k) : (b i).natDegree ≤ d := by
  by_contra! hbad
  let u (j : Fin k) := (b j).natDegree
  let D := univ.sup u
  have hu (j : Fin k) : (b j).natDegree ≤ D := le_sup (f:=u) (mem_univ j)
  have hl : d < D := hbad.trans_le (hu i)
  have hz : ∑ j, (b j).coeff D * (b j).coeff D = 0 := by
    have hh := coeff_eq_zero_of_natDegree_lt (h.trans_lt (by omega : d+d < D+D))
    rw [gram,finsetSum_coeff] at hh
    exact (sum_congr rfl (fun j _ => coeff_sq_2d (b j) D (hu j))).symm.trans hh
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup univ ⟨i,mem_univ _⟩ u
  change D = (b j).natDegree at hj
  have hn : b j ≠ 0 := by
    intro hh
    simp [hh] at hj
    omega
  have he := hK k _ hz j
  rw [hj] at he
  exact leadingCoeff_ne_zero.mpr hn he

lemma clear_coefficients (A : Type) [CommRing A] [IsDomain A] [Algebra A K]
    [IsFractionRing A K] {b : Fin k → K[X]} (h : ∀ i, (b i).natDegree ≤ d) :
    ∃ z : A, z ≠ 0 ∧ ∃ y : Fin k → A[X], (∀ j, (y j).natDegree ≤ d) ∧
      ∀ j, (y j).map (algebraMap A K) = C (algebraMap A K z) * b j := by
  obtain ⟨z,hz⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A)
    (fun t : Fin k × Fin (d+1) => (b t.1).coeff t.2.val)
  choose a ha using hz
  let y (j : Fin k) := flat (fun i : Fin (d+1) => a (j,i))
  refine ⟨z.val,nonZeroDivisors.ne_zero z.property,y,fun _ => flat_degree _,?_⟩
  intro j
  ext t
  rw [coeff_map,coeff_C_mul]
  by_cases ht : t ≤ d
  · let i : Fin (d+1) := ⟨t,Nat.lt_succ_of_le ht⟩
    have hm := ha (j,i)
    change algebraMap A K (a (j,i)) = z.val • _ at hm
    rw [Algebra.smul_def] at hm
    rw [show (y j).coeff t = a (j,i) from flat_coeff _ i]
    exact hm
  rw [coeff_eq_zero_of_natDegree_lt ((flat_degree _).trans_lt (lt_of_not_ge ht)),
    coeff_eq_zero_of_natDegree_lt ((h j).trans_lt (lt_of_not_ge ht)),map_zero,mul_zero]

theorem thin {a : Fin (k+1) → (Base m)[X]} (h : Plain k (gram a))
    (ha : ∀ i, (a i).natDegree ≤ d) :
    ∃ z : Base m, z ≠ 0 ∧ ∃ y : Fin k → (Base m)[X], (∀ j, (y j).natDegree ≤ d) ∧
      gram y = gram a * (C z * C z) := by
  let K := FieldOf m
  let f := algebraMap (Base m) K
  let g := Polynomial.mapRingHom f
  have hg : Function.Injective g := map_injective f (IsFractionRing.injective _ _)
  have hK : FormReal K := formReal_frac _ _ (formReal_mv m)
  obtain ⟨D,hD,u,hu⟩ := h
  obtain ⟨b,hb⟩ := poly_descent hK (n:=k) (g (gram a)) _ (g D)
    ((map_ne_zero_iff g hg).mpr hD) rfl
    ⟨g ∘ u,by change gram (g ∘ u) = _; rw [← map_gram,hu,map_mul,map_mul]⟩
  have hw : (gram b).natDegree ≤ d+d := by
    change (∑ i, b i * b i).natDegree ≤ _
    rw [hb]
    exact natDegree_map_le.trans (gram_degree ha)
  obtain ⟨z,hz,y,hy,he⟩ := clear_coefficients (Base m) (width hK hw)
  refine ⟨z,hz,y,hy,hg ?_⟩
  have hfun : g ∘ y = fun j => C (f z) * b j := funext he
  rw [map_gram,hfun,gram_scale,map_mul,map_mul]
  change gram b * (C (f z) * C (f z)) = g (gram a) * (Polynomial.map f (C z) * Polynomial.map f (C z))
  rw [map_C, ← hb]
  rfl

end CubeSum
end

/-
## Rectangular coefficient blocks

The input has k+1 rows of width d in all variables. The output uses one
common polynomial in m variables and k rows of polynomials of degree at most
d in the remaining variable. Thus the number of scalar unknowns has degree
m in the growing budget e.
-/

namespace CubeSum

abbrev Ex (m e : ℕ) := Fin m → Fin (e+1)
abbrev Slot (m d e : ℕ) := Fin (d+1) × Ex m e
abbrev InSlots (m k d : ℕ) := Fin (k+1) × Slot m d d
abbrev OutSlots (m k d e : ℕ) := Option (Fin k × Fin (d+1)) × Ex m e

lemma unknowns (m k d e : ℕ) :
    Fintype.card (OutSlots m k d e) = (1 + k*(d+1)) * (e+1)^m := by
  simp [OutSlots,Ex,add_comm]

variable {m k d e : ℕ}

def expOf (u : Ex m e) : Fin m → ℕ := fun i => (u i).val

lemma exp_inj : Function.Injective (expOf (m:=m) (e:=e)) := by
  intro a b h
  exact funext fun i => Fin.ext (congrFun h i)

noncomputable section
open Polynomial

def vec (u : Fin m → ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm u

lemma vec_add (u v : Fin m → ℕ) : vec (u+v) = vec u + vec v := by
  ext i
  simp [vec]

lemma vec_inj : Function.Injective (vec (m:=m)) := Finsupp.equivFunOnFinite.symm.injective

def baseRow (x : Ex m e → ℝ) : Base m :=
  ∑ u, MvPolynomial.monomial (vec (expOf u)) (x u)

def readBase (e : ℕ) (P : Base m) : Ex m e → ℝ :=
  fun u => MvPolynomial.coeff (vec (expOf u)) P

lemma read_base (x : Ex m e → ℝ) : readBase e (baseRow x) = x := by
  funext v
  simp [readBase,baseRow,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,
    vec_inj.eq_iff,exp_inj.eq_iff]

lemma base_read {P : Base m} (h : ∀ r, MvPolynomial.degreeOf r P ≤ e) :
    baseRow (readBase e P) = P := by
  apply MvPolynomial.ext
  intro u
  by_cases hu : u ∈ P.support
  · let v : Ex m e := fun r =>
      ⟨u r,Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support r hu).trans (h r))⟩
    have he : u = vec (expOf v) := by ext; simp [v,vec,expOf]
    rw [he]
    exact congrFun (read_base (readBase e P)) v
  rw [baseRow,MvPolynomial.coeff_sum,not_not.mp (mt MvPolynomial.mem_support_iff.mpr hu)]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [MvPolynomial.coeff_monomial]
  split
  · rename_i he
    rw [readBase,he]
    exact not_not.mp (mt MvPolynomial.mem_support_iff.mpr hu)
  rfl

def block (x : Slot m d e → ℝ) : (Base m)[X] :=
  flat (fun i => baseRow fun u => x (i,u))

def inputs (x : InSlots m k d → ℝ) : Fin (k+1) → (Base m)[X] :=
  fun i => block fun s => x (i,s)

def denom (y : OutSlots m k d e → ℝ) : Base m :=
  baseRow fun u => y (none,u)

def rows (y : OutSlots m k d e → ℝ) : Fin k → (Base m)[X] :=
  fun j => block fun s => y (some (j,s.1),s.2)

lemma input_width (x : InSlots m k d → ℝ) (j : Fin (k+1)) : (inputs x j).natDegree ≤ d :=
  flat_degree _

lemma fill_block (P : (Base m)[X]) (ht : P.natDegree ≤ d)
    (h : ∀ i : Fin (d+1), ∀ r, MvPolynomial.degreeOf r (P.coeff i.val) ≤ e) :
    block (fun s : Slot m d e => readBase e (P.coeff s.1.val) s.2) = P := by
  have he (i : Fin (d+1)) :
      baseRow (fun u => readBase e (P.coeff i.val) u) = P.coeff i.val := base_read (h i)
  simp only [block,he]
  exact flat_fill ht

lemma all_inputs (a : Fin (k+1) → (Base m)[X]) :
    ∃ d, ∃ x : InSlots m k d → ℝ, inputs x = a := by
  obtain ⟨T,hT⟩ := Finite.bddAbove_range (fun j => (a j).natDegree)
  obtain ⟨E,hE⟩ := Finite.bddAbove_range (fun z : Fin (k+1) × Fin (T+1) × Fin m =>
    MvPolynomial.degreeOf z.2.2 ((a z.1).coeff z.2.1.val))
  let d := max T E
  refine ⟨d,fun z => readBase d ((a z.1).coeff z.2.1.val) z.2.2,?_⟩
  funext j
  have hj : (a j).natDegree ≤ T := hT ⟨j,rfl⟩
  apply fill_block _ (hj.trans (le_max_left _ _))
  intro i r
  by_cases hi : i.val ≤ T
  · exact (show MvPolynomial.degreeOf r ((a j).coeff i.val) ≤ E from
      hE ⟨(j,⟨i.val,Nat.lt_succ_of_le hi⟩,r),rfl⟩).trans (le_max_right _ _)
  rw [coeff_eq_zero_of_natDegree_lt (hj.trans_lt (lt_of_not_ge hi))]
  simp

lemma all_outputs (z : Base m) (a : Fin k → (Base m)[X]) (h : ∀ j, (a j).natDegree ≤ d) :
    ∃ e, ∃ y : OutSlots m k d e → ℝ, denom y = z ∧ rows y = a := by
  let f : Option (Fin k × Fin (d+1)) → Base m
    | none => z
    | some t => (a t.1).coeff t.2.val
  obtain ⟨e,he⟩ := Finite.bddAbove_range
    (fun t : Option (Fin k × Fin (d+1)) × Fin m => MvPolynomial.degreeOf t.2 (f t.1))
  have hm (u : Option (Fin k × Fin (d+1))) (r : Fin m) :
      MvPolynomial.degreeOf r (f u) ≤ e := he ⟨(u,r),rfl⟩
  let y : OutSlots m k d e → ℝ := fun t => readBase e (f t.1) t.2
  refine ⟨e,y,?_,?_⟩
  · change baseRow (readBase e (f none)) = f none
    exact base_read (hm none)
  funext j
  change block (fun t : Slot m d e => readBase e ((a j).coeff t.1.val) t.2) = a j
  exact fill_block (a j) (h j) (e:=e) (fun i => hm (some (j,i)))

end
end CubeSum

/-
## Compact normalization

Use the unit cube for the input. For the output take the boundary of the
cube so at least one coefficient has absolute value one. A zero denominator
would then contradict formal reality and uniqueness of the coefficients.
-/

noncomputable section
namespace CubeSum
open Polynomial
variable {ι : Type} {m k d e : ℕ}

def cube (ι : Type) : Set (ι → ℝ) := {x | ∀ i, |x i| ≤ 1}

def face (ι : Type) : Set (ι → ℝ) :=
  {x | x ∈ cube ι ∧ ∃ i, |x i| = 1}

lemma compact_cube [Fintype ι] : IsCompact (cube ι) := by
  have he : cube ι = Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp [cube,abs_le,Pi.le_def,forall_and]
  rw [he]
  exact isCompact_univ_pi fun _ => isCompact_Icc

lemma compact_face [Fintype ι] : IsCompact (face ι) := by
  have he : face ι = cube ι ∩ ⋃ i : ι, {x : ι → ℝ | |x i| = 1} := by ext; simp [face]
  rw [he]
  exact compact_cube.inter_right (isClosed_iUnion_of_finite fun _ => isClosed_eq
    (continuous_apply _).abs continuous_const)

lemma face_nonempty [Nonempty ι] : (face ι).Nonempty :=
  ⟨fun _ => 1,fun _ => by simp,by simp⟩

lemma scale_face [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ (fun i => c * x i) ∈ face ι := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let f (j : ι) := |x j|
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' (s:=Finset.univ) ⟨i,Finset.mem_univ _⟩ f
  have hm (l : ι) : |x l| ≤ |x j| := (Finset.le_sup' f (Finset.mem_univ l)).trans_eq hj
  have hp := (abs_pos.mpr (show x i ≠ 0 from hi)).trans_le (hm i)
  refine ⟨|x j|⁻¹,inv_ne_zero hp.ne',fun l => ?_,j,?_⟩
  · rw [abs_mul,abs_inv,abs_abs,inv_mul_le_iff₀ hp,mul_one]
    exact hm _
  rw [abs_mul,abs_inv,abs_abs,inv_mul_cancel₀ hp.ne']

lemma scale_cube [Fintype ι] (x : ι → ℝ) :
    ∃ c : ℝ, c ≠ 0 ∧ (fun i => c * x i) ∈ cube ι := by
  by_cases hx : x = 0
  · exact ⟨1,one_ne_zero,fun i => by simp [hx]⟩
  obtain ⟨c,hc,he,_⟩ := scale_face hx
  exact ⟨c,hc,he⟩

def scalar (m : ℕ) (c : ℝ) : (Base m)[X] := C (MvPolynomial.C c)

lemma scalar_ne {c : ℝ} (hc : c ≠ 0) : scalar m c ≠ 0 := by
  simp [scalar,hc]

lemma scale_base (c : ℝ) (x : Ex m e → ℝ) :
    baseRow (fun u => c*x u) = MvPolynomial.C c * baseRow x := by
  simp [baseRow,Finset.mul_sum,MvPolynomial.C_mul_monomial]

lemma scale_block (c : ℝ) (x : Slot m d e → ℝ) :
    block (fun u => c*x u) = scalar m c * block x := by
  simp only [scalar,block,flat,scale_base,Finset.mul_sum,C_mul_monomial]

lemma scale_inputs (c : ℝ) (x : InSlots m k d → ℝ) :
    gram (inputs fun i => c*x i) = gram (inputs x) * (scalar m c * scalar m c) := by
  have he : inputs (fun i => c*x i) = fun j => scalar m c * inputs x j :=
    funext fun j => scale_block _ (fun s => x (j,s))
  rw [he,gram_scale]

def Match (x : InSlots m k d → ℝ) (y : OutSlots m k d e → ℝ) :=
  gram (rows y) = gram (inputs x) * (C (denom y) * C (denom y))

lemma scale_match (c : ℝ) {x : InSlots m k d → ℝ} {y : OutSlots m k d e → ℝ}
    (h : Match x y) : Match x (fun i => c*y i) := by
  have hr : rows (fun i => c*y i) = fun j => scalar m c * rows y j :=
    funext fun j => scale_block _ (fun s : Slot m d e => y (some (j,s.1),s.2))
  have hd : C (denom fun i => c*y i) = scalar m c * C (denom y) := by
    rw [denom,scale_base,map_mul]
    rfl
  rw [Match,hr,gram_scale,hd,h]
  ring

lemma zero_block {x : Slot m d e → ℝ} (hx : block x = 0) (s : Slot m d e) : x s = 0 := by
  have he : baseRow (fun u => x (s.1,u)) = 0 := by
    rw [← flat_coeff (fun i => baseRow fun u => x (i,u)) s.1]
    rw [← block,hx,coeff_zero]
  have hu := congrFun (read_base (fun u => x (s.1,u))) s.2
  rw [he,readBase,MvPolynomial.coeff_zero] at hu
  exact hu.symm

lemma denom_ne {x : InSlots m k d → ℝ} {y : OutSlots m k d e → ℝ}
    (hy : y ∈ face _) (h : Match x y) : denom y ≠ 0 := by
  intro hz
  have hg : gram (rows y) = 0 := by rw [h,hz,map_zero,mul_zero,mul_zero]
  have hr := formReal_poly (formReal_mv m) k (rows y) hg
  obtain ⟨⟨b,u⟩,hu⟩ := hy.2
  have ha : y (b,u) = 0 := by
    cases b with
    | none =>
      have h0 := congrFun (read_base (fun w => y (none,w))) u
      rw [← denom,hz,readBase,MvPolynomial.coeff_zero] at h0
      exact h0.symm
    | some t =>
      exact zero_block (x:=fun z : Slot m d e => y (some (t.1,z.1),z.2)) (hr t.1) (t.2,u)
  simp [ha] at hu

theorem unit_criterion :
    k ∈ pythagorasBounds (FieldOf (m+1)) ↔
      ∀ d, ∀ x : InSlots m k d → ℝ, x ∈ cube _ →
        ∃ e, ∃ y ∈ face (OutSlots m k d e), Match x y := by
  rw [criterion]
  constructor
  · intro h d x _
    obtain ⟨z,hz,a,ha,he⟩ := thin (h (inputs x)) (input_width x)
    obtain ⟨e,y,rfl,rfl⟩ := all_outputs z a ha
    have hn : y ≠ 0 := by intro hh; apply hz; simp [denom,baseRow,hh]
    obtain ⟨c,_,hc⟩ := scale_face hn
    exact ⟨e,_,hc,scale_match _ he⟩
  intro h a
  obtain ⟨d,x,rfl⟩ := all_inputs a
  obtain ⟨c,hc,hx⟩ := scale_cube x
  obtain ⟨e,y,hy,he⟩ := h d _ hx
  have hz := denom_ne hy he
  refine ⟨scalar m c * C (denom y),mul_ne_zero (scalar_ne hc) (by simp [hz]),rows y,?_⟩
  rw [he,scale_inputs]
  ring

end CubeSum
end

/-
## A finite arithmetic residual

Expand the difference of the two sides into signed terms. A key combines
the distinguished exponent and the remaining exponent tuple. The largest
absolute column sum is the residual. It can be evaluated entirely with
rational arithmetic at rational arguments.
-/

namespace CubeSum

abbrev Key (m : ℕ) := ℕ × (Fin m → ℕ)
abbrev Sq (m k d e : ℕ) := Fin k × Slot m d e × Slot m d e
abbrev Piece (m k d e : ℕ) :=
  Sq m k d e ⊕ (Sq m (k+1) d d × Ex m e × Ex m e)

variable {m k d e : ℕ} {F : Type}

def loc (u : Slot m d e) : Key m := (u.1.val,expOf u.2)
def low (u : Ex m e) : Key m := (0,expOf u)

def key : Piece m k d e → Key m
  | .inl (_,u,v) => loc u + loc v
  | .inr ((_,u,v),a,b) => (loc u + loc v) + (low a + low b)

def pay [Ring F] (x : InSlots m k d → F) (y : OutSlots m k d e → F) :
    Piece m k d e → F
  | .inl (j,u,v) => y (some (j,u.1),u.2) * y (some (j,v.1),v.2)
  | .inr ((j,u,v),a,b) => -(x (j,u) * x (j,v) * (y (none,a) * y (none,b)))

def column [CommRing F] (x : InSlots m k d → F) (y : OutSlots m k d e → F) (g : Key m) : F :=
  ∑ t : Piece m k d e, if key t = g then pay x y t else 0

lemma pieces_nonempty (m k d e : ℕ) : (Finset.univ : Finset (Piece m k d e)).Nonempty :=
  ⟨.inr ((0,(0,fun _ => 0),(0,fun _ => 0)),fun _ => 0,fun _ => 0),Finset.mem_univ _⟩

def score [CommRing F] [LinearOrder F] (x : InSlots m k d → F) (y : OutSlots m k d e → F) :=
  Finset.univ.sup' (pieces_nonempty m k d e) fun t => |column x y (key t)|

abbrev Trim (m k d e : ℕ) :=
  (Fin k × Slot m d e) ⊕ (Sq m (k+1) d d × Ex m e)

def cost (m k d e : ℕ) := 4 * Fintype.card (Trim m k d e)

lemma score_at [CommRing F] [LinearOrder F] (x : InSlots m k d → F)
    (y : OutSlots m k d e → F) (t : Piece m k d e) : |column x y (key t)| ≤ score x y :=
  Finset.le_sup' (fun w => |column x y (key w)|) (Finset.mem_univ t)

lemma score_nonneg (x : InSlots m k d → ℝ) (y : OutSlots m k d e → ℝ) :
    0 ≤ score x y := by
  obtain ⟨t,_⟩ := pieces_nonempty m k d e
  exact (abs_nonneg _).trans (score_at x y t)

lemma score_eq_zero (x : InSlots m k d → ℝ) (y : OutSlots m k d e → ℝ) :
    score x y = 0 ↔ ∀ g, column x y g = 0 := by
  constructor
  · intro h g
    by_cases hg : ∃ t : Piece m k d e, key t = g
    · obtain ⟨t,rfl⟩ := hg
      exact abs_eq_zero.mp (le_antisymm ((score_at x y t).trans_eq h) (abs_nonneg _))
    exact Finset.sum_eq_zero fun t _ => if_neg (fun ht => hg ⟨t,ht⟩)
  intro h
  exact le_antisymm (Finset.sup'_le _ _ (fun t _ => by rw [h,abs_zero])) (score_nonneg x y)

lemma score_cast (x : InSlots m k d → ℚ) (y : OutSlots m k d e → ℚ) :
    ((score x y : ℚ) : ℝ) = score (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) := by
  let X := fun i => (x i : ℝ)
  let Y := fun i => (y i : ℝ)
  have he (t : Piece m k d e) : ((pay x y t : ℚ) : ℝ) = pay X Y t := by
    rcases t with ⟨a,b,c⟩|⟨⟨a,b,c⟩,u,v⟩ <;> simp [pay,X,Y]
  have hc (g : Key m) : ((|column x y g| : ℚ) : ℝ) = |column X Y g| := by
    simp [column,Rat.cast_sum,he,apply_ite]
  change ((score x y : ℚ) : ℝ) = score X Y
  apply le_antisymm
  · obtain ⟨t,_,ht⟩ := Finset.exists_mem_eq_sup' (pieces_nonempty m k d e)
      (fun t => |column x y (key t)|)
    change score x y = _ at ht
    rw [ht,hc]
    exact score_at X Y t
  apply Finset.sup'_le
  intro t _
  rw [← hc]
  exact_mod_cast score_at x y t

end CubeSum

/-
## Correctness of column sums
-/

noncomputable section
namespace CubeSum
open Polynomial
variable {m k d e : ℕ}

def cell (g : Key m) (c : ℝ) : (Base m)[X] :=
  monomial g.1 (MvPolynomial.monomial (vec g.2) c)

lemma cell_mul (g h : Key m) (a b : ℝ) :
    cell g a * cell h b = cell (g+h) (a*b) := by
  simp only [cell,monomial_mul_monomial,MvPolynomial.monomial_mul,
    Prod.fst_add,Prod.snd_add,vec_add]

lemma cell_neg (g : Key m) (a : ℝ) : cell g (-a) = -cell g a := by
  simp [cell]

def takeCoeff (g : Key m) (P : (Base m)[X]) : ℝ :=
  MvPolynomial.coeff (vec g.2) (P.coeff g.1)

lemma take_cell (g u : Key m) (a : ℝ) :
    takeCoeff g (cell u a) = if u = g then a else 0 := by
  by_cases h : u.1 = g.1
  · simp [takeCoeff,cell,h,MvPolynomial.coeff_monomial,vec_inj.eq_iff,Prod.ext_iff]
  simp [takeCoeff,cell,coeff_monomial,h,Prod.ext_iff]

lemma take_all {P : (Base m)[X]} : (∀ g, takeCoeff g P = 0) ↔ P = 0 := by
  constructor
  · intro h
    ext i u
    obtain ⟨v,rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective u
    rw [coeff_zero,MvPolynomial.coeff_zero]
    exact h (i,v)
  rintro rfl g
  simp [takeCoeff]

lemma expand_block (x : Slot m d e → ℝ) :
    block x = ∑ u : Slot m d e, cell (loc u) (x u) := by
  simp only [block,flat,baseRow,map_sum,Fintype.sum_prod_type,loc,cell]

lemma expand_denom (y : OutSlots m k d e → ℝ) :
    C (denom y) = ∑ u, cell (low u) (y (none,u)) := by
  simp only [denom,baseRow,map_sum,low,cell,monomial_zero_left]

lemma expand_rows (x : InSlots m k d → ℝ) (y : OutSlots m k d e → ℝ) :
    gram (rows y) = ∑ t : Sq m k d e, cell (key (.inl t)) (pay x y (.inl t)) := by
  rw [gram,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,rows,expand_block,Finset.sum_mul]
  simp only [Finset.mul_sum,cell_mul,key,pay]

lemma expand_inputs (x : InSlots m k d → ℝ) (y : OutSlots m k d e → ℝ) :
    -(gram (inputs x) * (C (denom y) * C (denom y))) =
      ∑ t : Sq m (k+1) d d × Ex m e × Ex m e,
        cell (key (.inr t)) (pay x y (.inr t)) := by
  have hX : gram (inputs x) =
      ∑ t : Sq m (k+1) d d, cell (loc t.2.1 + loc t.2.2)
        (x (t.1,t.2.1) * x (t.1,t.2.2)) := by
    rw [gram,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type,inputs,expand_block,Finset.sum_mul]
    simp only [Finset.mul_sum,cell_mul]
  rw [Fintype.sum_prod_type,hX,expand_denom,Finset.sum_mul,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum,cell_mul,key,pay,cell_neg,Finset.sum_neg_distrib]

lemma expand (x : InSlots m k d → ℝ) (y : OutSlots m k d e → ℝ) (g : Key m) :
    column x y g =
      takeCoeff g (gram (rows y) - gram (inputs x) * (C (denom y) * C (denom y))) := by
  have hh : gram (rows y) - gram (inputs x) * (C (denom y) * C (denom y)) =
      ∑ t : Piece m k d e, cell (key t) (pay x y t) := by
    rw [sub_eq_add_neg,expand_rows x y,expand_inputs,Fintype.sum_sum_type]
  rw [hh,takeCoeff,finsetSum_coeff,MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun t _ => (take_cell g (key t) _).symm

theorem correct (x : InSlots m k d → ℝ) (y : OutSlots m k d e → ℝ) :
    score x y = 0 ↔ Match x y := by
  rw [score_eq_zero]
  simp only [expand,take_all,sub_eq_zero,Match]

end CubeSum
end

/-
## A sharper column bound

Once the key is fixed, one exponent in each term can be recovered from
the others. Deleting it bounds the number of terms that can affect a
single residual coefficient. In particular the precision factor grows
like (e+1)^m, even though the number of terms grows like (e+1)^(2m).
-/

namespace CubeSum
variable {m k d e : ℕ}

def trim : Piece m k d e → Trim m k d e
  | .inl (i,s,_) => .inl (i,s)
  | .inr (t,a,_) => .inr (t,a)

lemma loc_inj : Function.Injective (loc (m:=m) (d:=d) (e:=e)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (exp_inj (congrArg Prod.snd h))

lemma low_inj : Function.Injective (low (m:=m) (e:=e)) :=
  fun _ _ h => exp_inj (congrArg Prod.snd h)

lemma key_trim {u v : Piece m k d e} (hk : key u = key v) (ht : trim u = trim v) : u = v := by
  rcases u with ⟨i,a,b⟩|⟨⟨i,a,b⟩,s,t⟩ <;>
    rcases v with ⟨j,c,f⟩|⟨⟨j,c,f⟩,p,q⟩ <;> simp [trim] at ht
  · obtain ⟨rfl,rfl⟩ := ht
    have := loc_inj (add_left_cancel (show loc a + loc b = loc a + loc f from hk))
    rw [this]
  obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := ht
  rw [key,key] at hk
  rw [low_inj (add_left_cancel (add_left_cancel hk))]

theorem column_size (m k d e : ℕ) (g : Key m) :
    (Finset.univ.filter (fun t : Piece m k d e => key t = g)).card ≤
      Fintype.card (Trim m k d e) := by
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn trim (fun _ _ => Finset.mem_univ _) ?_
  intro u hu v hv h
  exact key_trim ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) h

theorem cost_formula (m k d e : ℕ) :
    cost m k d e =
      4 * (k*(d+1) + (k+1)*((d+1)*(d+1)^m)^2) * (e+1)^m := by
  simp [cost,Trim,Sq,Slot,Ex]
  ring

end CubeSum

/-
## Perturbation cost

Changing every input and every output by at most h changes a product of four
coordinates by at most 4h. We may charge each term once in a single column.
-/

noncomputable section
namespace CubeSum
variable {m k d e : ℕ} {ι : Type} {r : ℝ}
  {x u : InSlots m k d → ℝ} {y v : OutSlots m k d e → ℝ}

lemma term_continuous (t : Piece m k d e) :
    Continuous (fun p : (InSlots m k d → ℝ) × (OutSlots m k d e → ℝ) =>
      pay p.1 p.2 t) := by
  rcases t with ⟨a,b,c⟩|⟨⟨a,b,c⟩,u,v⟩ <;> simp only [pay] <;> fun_prop

lemma score_continuous (m k d e : ℕ) :
    Continuous (fun p : (InSlots m k d → ℝ) × (OutSlots m k d e → ℝ) =>
      score p.1 p.2) := by
  apply Continuous.finset_sup'_apply
  intro t _
  apply Continuous.abs
  apply continuous_finsetSum
  intro w _
  by_cases h : key w = key t
  · simp only [if_pos h]
    exact term_continuous w
  simp only [if_neg h]
  exact continuous_const

lemma close_at [Fintype ι] {a b : ι → ℝ} (h : dist a b ≤ r) (j : ι) :
    |a j - b j| ≤ r := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist a b _).trans h

lemma prod_unit {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma prod_error {a b c d : ℝ} (ha : |a| ≤ 1) (hd : |d| ≤ 1) :
    |a*b - c*d| ≤ |a-c| + |b-d| := by
  rw [show a*b - c*d = (a-c)*d + a*(b-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hd)
    (mul_le_of_le_one_left (abs_nonneg _) ha)

lemma term_error (hx : x ∈ cube _) (hu : u ∈ cube _) (hy : y ∈ cube _) (hv : v ∈ cube _)
    (h1 : dist x u ≤ r) (h2 : dist y v ≤ r) (t : Piece m k d e) :
    |pay x y t - pay u v t| ≤ 4*r := by
  rcases t with ⟨i,a,b⟩|⟨⟨i,a,b⟩,s,t⟩
  · rw [pay,pay]
    have hr := dist_nonneg.trans h1
    exact (prod_error (hy _) (hv _)).trans ((add_le_add (close_at h2 _)
      (close_at h2 _)).trans (by linarith))
  rw [pay,pay,neg_sub_neg,abs_sub_comm]
  refine (prod_error (prod_unit (hx _) (hx _)) (prod_unit (hv _) (hv _))).trans ?_
  rw [show 4*r = (r+r)+(r+r) by ring]
  exact add_le_add ((prod_error (hx _) (hu _)).trans
    (add_le_add (close_at h1 _) (close_at h1 _)))
    ((prod_error (hy _) (hv _)).trans (add_le_add (close_at h2 _) (close_at h2 _)))

lemma column_error (hx : x ∈ cube _) (hu : u ∈ cube _) (hy : y ∈ cube _) (hv : v ∈ cube _)
    (h1 : dist x u ≤ r) (h2 : dist y v ≤ r) (g : Key m) :
    |column x y g - column u v g| ≤ cost m k d e * r := by
  have hr := dist_nonneg.trans h1
  let b := Finset.univ.filter (fun t : Piece m k d e => key t = g)
  rw [column,column,← Finset.sum_filter,← Finset.sum_filter,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ b, 4*r := Finset.sum_le_sum fun t _ => term_error hx hu hy hv h1 h2 t
    _ = b.card * (4*r) := by simp
    _ ≤ (Fintype.card (Trim m k d e):ℝ) * (4*r) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast column_size m k d e g
    _ = _ := by simp [cost]; ring

theorem perturb (hx : x ∈ cube _) (hu : u ∈ cube _) (hy : y ∈ cube _) (hv : v ∈ cube _)
    (h1 : dist x u ≤ r) (h2 : dist y v ≤ r) :
    score x y ≤ score u v + cost m k d e * r := by
  apply Finset.sup'_le
  intro t _
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans
    (column_error hx hu hy hv h1 h2 (key t)))).trans (add_le_add_left (score_at u v t) _)

end CubeSum
end

/-
## Finite rational grids

Resolution R gives 2R+1 possible coordinate values. The face grid keeps
only the points with at least one endpoint. Downward rounding preserves
both endpoints.
-/

namespace CubeSum
variable {ι : Type} {R m k d e : ℕ}

abbrev Mesh (ι : Type) (R : ℕ) := ι → Fin (2*R+1)

def point (a : Mesh ι R) : ι → ℚ := fun i => ((a i).val : ℚ) / R - 1

noncomputable def center (a : Mesh ι R) : ι → ℝ := fun i => point a i

def boundary (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℕ) : Finset (Mesh ι R) :=
  Finset.univ.filter fun a => ∃ i, (a i).val = 0 ∨ (a i).val = 2*R

lemma boundary_nonempty (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : ℕ) :
    (boundary ι R).Nonempty :=
  ⟨fun _ => 0,by simp [boundary]⟩

theorem grid_size (m k d e R : ℕ) :
    Fintype.card (Mesh (OutSlots m k d e) R) =
      (2*R+1) ^ ((1+k*(d+1)) * (e+1)^m) := by
  rw [Fintype.card_fun,Fintype.card_fin,unknowns]

lemma center_at (a : Mesh ι R) (i : ι) : center a i = ((a i).val : ℝ) / R - 1 := by
  simp [center,point]

lemma center_in (hR : 0 < R) (a : Mesh ι R) : center a ∈ cube _ := by
  have hp : 0 < (R:ℝ) := by exact_mod_cast hR
  intro i
  rw [center_at,abs_le]
  have hu : ((a i).val:ℝ) ≤ 2*R := by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
  constructor
  · exact sub_le_sub_right (by positivity : (0:ℝ) ≤ ((a i).val:ℝ) / R) 1 |>.trans' (by simp)
  exact sub_le_iff_le_add.mpr ((div_le_iff₀ hp).mpr (by linarith))

lemma center_face [Fintype ι] [DecidableEq ι] (hR : 0 < R)
    {a : Mesh ι R} (ha : a ∈ boundary ι R) : center a ∈ face _ := by
  have hp : 0 < (R:ℝ) := by exact_mod_cast hR
  obtain ⟨i,hi⟩ := (Finset.mem_filter.mp ha).2
  refine ⟨center_in hR a,i,?_⟩
  rw [center_at]
  rcases hi with hi|hi
  · simp [hi]
  rw [hi,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ hp.ne']
  norm_num

lemma nearby (hR : 0 < R) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ j : Fin (2*R+1), |x - ((j.val:ℝ) / R - 1)| ≤ 1 / R ∧
      (|x| = 1 → j.val = 0 ∨ j.val = 2*R) := by
  have hp : 0 < (R:ℝ) := by exact_mod_cast hR
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have h : 0 ≤ (x+1)*R := mul_nonneg (by linarith) hp.le
  have hj : ⌊(x+1)*R⌋₊ ≤ 2*R :=
    (Nat.floor_mono (show (x+1)*R ≤ ((2*R : ℕ):ℝ) by push_cast; nlinarith)).trans_eq
      (Nat.floor_natCast _)
  refine ⟨⟨_,Nat.lt_succ_of_le hj⟩,?_,?_⟩
  · have ha := Nat.floor_le h
    have hb := Nat.lt_floor_add_one ((x+1)*R)
    dsimp only
    generalize ⌊(x+1)*R⌋₊ = n at ha hb ⊢
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  intro he
  rcases (abs_eq (by norm_num)).mp he with rfl|rfl
  · right
    change ⌊((1:ℝ)+1)*R⌋₊ = 2*R
    rw [one_add_one_eq_two,← Nat.cast_ofNat (n:=2),← Nat.cast_mul,Nat.floor_natCast]
  left
  simp

lemma mesh_close [Fintype ι] (hR : 0 < R) {x : ι → ℝ} (hx : x ∈ cube _) :
    ∃ a : Mesh ι R, dist x (center a) ≤ 1 / R ∧
      ∀ i, |x i| = 1 → (a i).val = 0 ∨ (a i).val = 2*R := by
  choose a ha hb using fun i => nearby hR (hx i)
  refine ⟨a,(dist_pi_le_iff (by positivity : (0:ℝ) ≤ 1/R)).mpr ?_,hb⟩
  intro i
  rw [Real.dist_eq,center_at]
  exact ha i

lemma face_close [Fintype ι] [DecidableEq ι] (hR : 0 < R) {x : ι → ℝ} (hx : x ∈ face _) :
    ∃ a ∈ boundary ι R, dist x (center a) ≤ 1 / R := by
  obtain ⟨a,ha,hb⟩ := mesh_close hR hx.1
  obtain ⟨i,hi⟩ := hx.2
  exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hb i hi⟩,ha⟩

end CubeSum

/-
## The least residual and the finite computation

The real minimum is only used to prove the estimates. The arithmetic
test computes gridValue, a finite minimum of rational numbers.
-/

namespace CubeSum
variable {m k d e R : ℕ}

def gridValue (e R : ℕ) (x : InSlots m k d → ℚ) : ℚ :=
  (boundary (OutSlots m k d e) R).inf' (boundary_nonempty _ _) fun a =>
    score x (point a)

noncomputable section

lemma attained (e : ℕ) (x : InSlots m k d → ℝ) :
    ∃ y ∈ face (OutSlots m k d e), IsMinOn (score x) (face _) y := by
  have hc : Continuous (score x (e:=e)) := by
    have hp : Continuous (fun y : OutSlots m k d e → ℝ => (x,y)) :=
      continuous_const.prodMk continuous_id
    have hh := (score_continuous m k d e).comp hp
    rw [Function.comp_def] at hh
    exact hh
  exact compact_face.exists_isMinOn face_nonempty hc.continuousOn

def value (e : ℕ) (x : InSlots m k d → ℝ) : ℝ := score x (attained e x).choose

lemma get_value (e : ℕ) (x : InSlots m k d → ℝ) :
    ∃ y ∈ face (OutSlots m k d e), value e x = score x y :=
  ⟨_,(attained e x).choose_spec.1,rfl⟩

lemma value_le (x : InSlots m k d → ℝ) {y : OutSlots m k d e → ℝ} (hy : y ∈ face _) :
    value e x ≤ score x y := isMinOn_iff.mp (attained e x).choose_spec.2 y hy

lemma value_nonneg (e : ℕ) (x : InSlots m k d → ℝ) : 0 ≤ value e x := score_nonneg _ _

lemma value_zero (e : ℕ) (x : InSlots m k d → ℝ) :
    value e x = 0 ↔ ∃ y ∈ face (OutSlots m k d e), Match x y := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := get_value e x
    exact ⟨y,hy,(correct x y).mp (he.symm.trans h)⟩
  rintro ⟨y,hy,h⟩
  exact le_antisymm ((value_le x hy).trans_eq ((correct x y).mpr h)) (value_nonneg e x)

lemma value_pos_iff (e : ℕ) (x : InSlots m k d → ℝ) :
    0 < value e x ↔ ¬∃ y ∈ face (OutSlots m k d e), Match x y := by
  rw [← value_zero]
  exact (value_nonneg _ _).lt_iff_ne'

lemma get_grid (e R : ℕ) (a : Mesh (InSlots m k d) R) :
    ∃ b ∈ boundary (OutSlots m k d e) R,
      (gridValue e R (point a):ℝ) = score (center a) (center b) := by
  obtain ⟨b,hb,he⟩ := Finset.exists_mem_eq_inf' (boundary_nonempty (OutSlots m k d e) R)
    (fun t => score (point a) (point t))
  refine ⟨b,hb,?_⟩
  rw [gridValue,he,score_cast]
  rfl

lemma grid_le (a : Mesh (InSlots m k d) R) {b : Mesh (OutSlots m k d e) R}
    (hb : b ∈ boundary _ R) :
    (gridValue e R (point a):ℝ) ≤ score (center a) (center b) := by
  have hh : gridValue e R (point a) ≤ score (point a) (point b) :=
    Finset.inf'_le (fun t => score (point a) (point t)) hb
  exact (Rat.cast_le.mpr hh).trans_eq (score_cast _ _)

theorem error_bound (hR : 0 < R) {x : InSlots m k d → ℝ} (hx : x ∈ cube _)
    (e : ℕ) {a : Mesh (InSlots m k d) R} {r : ℝ}
    (hr : 1 / (R:ℝ) ≤ r) (ha : dist x (center a) ≤ r) :
    |(gridValue e R (point a) : ℝ) - value e x| ≤ cost m k d e * r := by
  have hn := dist_nonneg.trans ha
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨y,hy,he⟩ := get_value e x
    obtain ⟨b,hb,hd⟩ := face_close hR hy
    rw [he,sub_le_iff_le_add']
    exact (grid_le a hb).trans (perturb (center_in hR a) hx (center_in hR b) hy.1
      (by rwa [dist_comm]) (by rw [dist_comm]; exact hd.trans hr))
  obtain ⟨b,hb,he⟩ := get_grid e R a
  have hy := center_face hR hb
  rw [he,sub_le_iff_le_add']
  exact (value_le x hy).trans (perturb hx (center_in hR a) hy.1 hy.1 ha (by simpa))

end
end CubeSum

/-
## Certified rational boxes

A node consists of a resolution R and a mesh point a. It witnesses a
strict obstruction at budget e throughout the closed box of radius 2/R
about a. Every point with a strict obstruction lies inside such boxes
at arbitrarily fine resolutions.
-/

namespace CubeSum

abbrev Node (m k d : ℕ) := Σ R : ℕ, Mesh (InSlots m k d) R

variable {m k d e : ℕ}

def certified (e : ℕ) (a : Node m k d) : Bool :=
  decide (0 < a.1 ∧ (cost m k d e : ℚ) * (2 / a.1) < gridValue e a.1 (point a.2))

def follows (a b : Node m k d) : Bool :=
  decide (4*a.1 ≤ b.1 ∧ ∀ i, |point b.2 i - point a.2 i| + 2 / b.1 ≤ 2 / a.1)

noncomputable section
variable {a b : Node m k d} {x : InSlots m k d → ℝ}

def box (a : Node m k d) :=
  cube _ ∩ Metric.closedBall (center a.2) (2 / a.1)

lemma certified_iff :
    certified e a = true ↔ 0 < a.1 ∧
      (cost m k d e : ℝ) * (2 / a.1) < gridValue e a.1 (point a.2) := by
  rw [certified,decide_eq_true_eq]
  apply and_congr_right
  intro _
  rw [← Rat.cast_lt (K:=ℝ)]
  push_cast
  rfl

lemma follows_iff :
    follows a b = true ↔ 4*a.1 ≤ b.1 ∧ ∀ i,
      |center b.2 i - center a.2 i| + 2 / b.1 ≤ 2 / a.1 := by
  rw [follows,decide_eq_true_eq]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  rw [← Rat.cast_le (K:=ℝ)]
  push_cast
  rfl

lemma box_compact (a : Node m k d) : IsCompact (box a) :=
  compact_cube.inter_right Metric.isClosed_closedBall

lemma box_nonempty (h : certified e a = true) : (box a).Nonempty := by
  have hR := (certified_iff.mp h).1
  exact ⟨center a.2,center_in hR _,Metric.mem_closedBall_self (by positivity)⟩

theorem obstruct (h : certified e a = true) (hx : x ∈ box a) : 0 < value e x := by
  obtain ⟨hp,hg⟩ := certified_iff.mp h
  have he := error_bound hp hx.1 e (show 1 / (a.1:ℝ) ≤ 2 / a.1 from
    div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) (Metric.mem_closedBall.mp hx.2)
  have ht := (abs_sub_le_iff.mp he).1
  linarith

lemma nested (h : follows a b = true) : box b ⊆ box a := by
  intro x hx
  refine ⟨hx.1,Metric.mem_closedBall.mpr ?_⟩
  refine (dist_pi_le_iff (by positivity)).mpr ?_
  intro i
  have hu := close_at (Metric.mem_closedBall.mp hx.2) i
  have hv := (follows_iff.mp h).2 i
  rw [Real.dist_eq]
  exact (abs_sub_le _ (center b.2 i) _).trans
    ((add_le_add_left hu _).trans (by rwa [add_comm]))

lemma find_node (hx : x ∈ cube _) (he : 0 < value e x) (M : ℕ) :
    ∃ a : Node m k d, M < a.1 ∧ certified e a = true ∧ dist x (center a.2) ≤ 1 / a.1 := by
  obtain ⟨R,hR⟩ := exists_nat_gt (max (M:ℝ) (3 * cost m k d e / value e x))
  obtain ⟨hM,hc⟩ := max_lt_iff.mp hR
  have hl : M < R := by exact_mod_cast hM
  have h0 : 0 < R := by omega
  have hp : 0 < (R:ℝ) := by exact_mod_cast h0
  obtain ⟨u,hu,_⟩ := mesh_close h0 hx
  refine ⟨⟨R,u⟩,hl,certified_iff.mpr ⟨h0,?_⟩,hu⟩
  have hh := (abs_sub_le_iff.mp (error_bound h0 hx e le_rfl hu)).2
  have hq : 3 * cost m k d e / (R:ℝ) < value e x :=
    (div_lt_iff₀ hp).mpr (by rw [mul_comm (value e x)]; exact (div_lt_iff₀ he).mp hc)
  dsimp only
  field_simp at hh hq ⊢
  linarith

lemma link (ha : 0 < a.1) (hb : 4*a.1 ≤ b.1)
    (hu : dist x (center a.2) ≤ 1 / a.1) (hv : dist x (center b.2) ≤ 1 / b.1) :
    follows a b = true := by
  have hA : 0 < (a.1:ℝ) := by exact_mod_cast ha
  have hB : 0 < (b.1:ℝ) := by exact_mod_cast (show 0 < b.1 by omega)
  have hc : 4*(a.1:ℝ) ≤ b.1 := by exact_mod_cast hb
  refine follows_iff.mpr ⟨hb,fun i => ?_⟩
  have ht : |center b.2 i - center a.2 i| ≤ 1 / (b.1:ℝ) + 1 / (a.1:ℝ) :=
    (abs_sub_le _ (x i) _).trans (add_le_add
      (by rw [abs_sub_comm]; exact close_at hv i) (close_at hu i))
  apply (add_le_add_left ht _).trans
  field_simp
  linarith

end
end CubeSum

/-
## Infinite descent through certified boxes

Only natural numbers occur in the edge predicate. A path specifies a
counterexample by nested compact boxes. Conversely each counterexample
admits a path with an arbitrary prescribed initial precision.
-/

namespace CubeSum
variable {m k d : ℕ}

def read (m k d t : ℕ) : Node m k d :=
  (Encodable.decode t).getD ⟨0,fun _ => 0⟩

def edge (m k d e a b : ℕ) : Bool :=
  certified e (read m k d a) && follows (read m k d a) (read m k d b)

def Path (m k d : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ e, edge m k d e (f e) (f (e+1)) = true

def Bad (m k : ℕ) : Prop := ∃ d, ∃ f : ℕ → ℕ, Path m k d f

lemma read_code (a : Node m k d) : read m k d (Encodable.encode a) = a := by
  simp [read,Encodable.encodek]

theorem of_path {f : ℕ → ℕ} (h : Path m k d f) :
    ∃ x ∈ cube (InSlots m k d), ∀ e, 0 < value e x := by
  let a (e : ℕ) := read m k d (f e)
  have hh (e : ℕ) : certified e (a e) = true ∧ follows (a e) (a (e+1)) = true :=
    Bool.and_eq_true _ _ |>.mp (h e)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun e => box (a e)) (fun e => nested (hh e).2)
    (fun e => box_nonempty (hh e).1) (box_compact _) (fun _ => (box_compact _).isClosed)
  have ht (e : ℕ) : x ∈ box (a e) := Set.mem_iInter.mp hx e
  exact ⟨x,(ht 0).1,fun e => obstruct (hh e).1 (ht e)⟩

theorem make_path {x : InSlots m k d → ℝ} (hx : x ∈ cube _) (h : ∀ e, 0 < value e x)
    (M : ℕ) :
    ∃ f : ℕ → ℕ, Path m k d f ∧ M < (read m k d (f 0)).1 ∧
      ∀ e, x ∈ box (read m k d (f e)) := by
  choose g hg hc hu using fun e r => find_node hx (h e) r
  let a : ℕ → Node m k d := Nat.rec (motive:=fun _ => Node m k d)
    (g 0 M) (fun e b => g (e+1) (4*b.1))
  have hv (e : ℕ) : certified e (a e) = true ∧ dist x (center (a e).2) ≤ 1 / (a e).1 := by
    cases e with
    | zero => exact ⟨hc 0 M,hu 0 M⟩
    | succ i => exact ⟨hc _ (4*(a i).1),hu _ (4*(a i).1)⟩
  refine ⟨fun e => Encodable.encode (a e),?_,by rw [read_code]; exact hg 0 M,?_⟩
  · intro e
    rw [edge,read_code,read_code,Bool.and_eq_true]
    have hR := (certified_iff.mp (hv e).1).1
    exact ⟨(hv e).1,link hR (hg (e+1) (4*(a e).1)).le (hv e).2 (hv (e+1)).2⟩
  intro e
  rw [read_code]
  exact ⟨hx,Metric.mem_closedBall.mpr ((hv e).2.trans
    (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)))⟩

theorem bad_iff : Bad m k ↔ k ∉ pythagorasBounds (FieldOf (m+1)) := by
  constructor
  · rintro ⟨d,f,hf⟩ hk
    obtain ⟨x,hx,h⟩ := of_path hf
    obtain ⟨e,he⟩ := unit_criterion.mp hk d x hx
    exact (value_pos_iff e x).mp (h e) he
  intro hk
  rw [unit_criterion] at hk
  push Not at hk
  obtain ⟨d,x,hx,h⟩ := hk
  have hv (e : ℕ) : 0 < value e x := (value_pos_iff _ _).mpr (by
    rintro ⟨y,hy,he⟩
    exact h e y hy he)
  obtain ⟨f,hf,_⟩ := make_path hx hv 0
  exact ⟨d,f,hf⟩

end CubeSum

/-
## Uniformity on coefficient families

A fixed output budget works on the entire input cube if and only if a
sequence of finite Boolean tests never fails. Even without a single budget
for the full cube, a valid length bound gives local uniform budgets on a
dense open subset of every closed input family.
-/

noncomputable section
namespace CubeSum
variable {m k d e : ℕ}

def Solves (e : ℕ) (x : InSlots m k d → ℝ) :=
  ∃ y ∈ face (OutSlots m k d e), Match x y

theorem budget_iff (m k d e : ℕ) :
    (∀ x ∈ cube (InSlots m k d), Solves e x) ↔
      ∀ R : ℕ, ∀ a : Mesh (InSlots m k d) R, certified e ⟨R,a⟩ = false := by
  constructor
  · intro h R a
    by_contra hn
    simp only [Bool.not_eq_false] at hn
    have hp := (certified_iff.mp hn).1
    have hc : center a ∈ box ⟨R,a⟩ :=
      ⟨center_in hp a,Metric.mem_closedBall_self (by dsimp; positivity)⟩
    exact (value_pos_iff _ _).mp (obstruct hn hc) (h _ hc.1)
  intro h x hx
  by_contra hn
  obtain ⟨a,_,ha,_⟩ := find_node hx ((value_pos_iff _ _).mpr hn) 0
  rw [h a.1 a.2] at ha
  contradiction

lemma compact_solutions (m k d e : ℕ) :
    IsCompact {x ∈ cube (InSlots m k d) | Solves e x} := by
  let S := (cube (InSlots m k d) ×ˢ face (OutSlots m k d e)) ∩
    {p | score p.1 p.2 = 0}
  have hs : IsCompact S := (compact_cube.prod compact_face).inter_right
    (isClosed_eq (score_continuous _ _ _ _) continuous_const)
  have he : {x ∈ cube (InSlots m k d) | Solves e x} = Prod.fst '' S := by
    ext x
    constructor
    · rintro ⟨hx,y,hy,hh⟩
      exact ⟨(x,y),⟨⟨hx,hy⟩,(correct x y).mpr hh⟩,rfl⟩
    rintro ⟨⟨a,b⟩,⟨⟨ha,hb⟩,h⟩,rfl⟩
    exact ⟨ha,b,hb,(correct a b).mp h⟩
  rw [he]
  exact hs.image continuous_fst

theorem dense_local (hk : k ∈ pythagorasBounds (FieldOf (m+1)))
    {s : Set (InSlots m k d → ℝ)} (hs : IsClosed s) (hc : s ⊆ cube _) :
    Dense (⋃ e : ℕ, interior {x : s | Solves e x.val}) := by
  let _ : CompleteSpace s := hs.completeSpace_coe
  apply dense_iUnion_interior_of_closed
  · intro e
    have he : {x : s | Solves e x.val} =
        Subtype.val ⁻¹' {x ∈ cube (InSlots m k d) | Solves e x} := by
      ext x
      exact (and_iff_right (hc x.property) (b:=Solves e x.val)).symm
    rw [he]
    exact (compact_solutions _ _ _ _).isClosed.preimage continuous_subtype_val
  apply Set.univ_subset_iff.mp
  intro x _
  obtain ⟨e,he⟩ := unit_criterion.mp hk d x.val (hc x.property)
  exact Set.mem_iUnion.mpr ⟨e,he⟩

end CubeSum
end

/-
## Estimating the least feasible degree from noisy observations

The sample at resolution R can be any mesh point within 1/R of the true
input. No consistency between different samples is required. At each stage
use the first budget below R not ruled out by that sample, defaulting to R.
For every representable input the estimate eventually equals its least
feasible budget. On all other inputs it tends to infinity.
-/

namespace CubeSum
open Filter
variable {m k d e : ℕ}

def candidates (a : Node m k d) : Finset ℕ :=
  insert a.1 ((Finset.range a.1).filter fun b => certified b a = false)

def estimate (a : Node m k d) := (candidates a).min' ⟨a.1,Finset.mem_insert_self _ _⟩

abbrev Samples (m k d : ℕ) := ∀ R : ℕ, Mesh (InSlots m k d) R

def Accurate (x : InSlots m k d → ℝ) (u : Samples m k d) :=
  ∀ R : ℕ, 0 < R → dist x (center (u R)) ≤ 1 / R

def guess (u : Samples m k d) (R : ℕ) := estimate (m:=m) (k:=k) (d:=d) ⟨R,u R⟩

variable {x : InSlots m k d → ℝ} {u : Samples m k d}

lemma no_rejection (hx : x ∈ cube _) (hu : Accurate x u) (he : Solves e x)
    (R : ℕ) (hR : 0 < R) : certified e (m:=m) (k:=k) (d:=d) ⟨R,u R⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro hn
  have hh : x ∈ box (m:=m) (k:=k) (d:=d) ⟨R,u R⟩ := by
    refine ⟨hx,Metric.mem_closedBall.mpr ((hu R hR).trans ?_)⟩
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  exact (value_pos_iff _ _).mp (obstruct hn hh) he

lemma rejection (hx : x ∈ cube _) (hu : Accurate x u) (he : ¬ Solves e x)
    {R : ℕ} (hR : 0 < R) (ht : 3 * cost m k d e / value e x < (R:ℝ)) :
    certified e (m:=m) (k:=k) (d:=d) ⟨R,u R⟩ = true := by
  have hv := (value_pos_iff _ _).mpr he
  have hh := (abs_sub_le_iff.mp (error_bound hR hx e le_rfl (hu R hR))).2
  refine certified_iff.mpr ⟨hR,?_⟩
  have ht' := (div_lt_iff₀ hv).mp ht
  dsimp only
  field_simp at hh ⊢
  linarith

lemma always_below (hx : x ∈ cube _) (hu : Accurate x u) (he : Solves e x) (R : ℕ) :
    guess u R ≤ e := by
  let a : Node m k d := ⟨R,u R⟩
  rcases le_or_gt R e with h|h
  · exact (Finset.min'_le (candidates a) R (Finset.mem_insert_self _ _)).trans h
  exact Finset.min'_le (candidates a) e (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr h,no_rejection hx hu he R (by omega)⟩))

lemma eventually_above (hx : x ∈ cube _) (hu : Accurate x u)
    (he : ∀ j < e, ¬ Solves j x) : ∀ᶠ R in atTop, e ≤ guess u R := by
  have hv (j : Fin e) : ∀ᶠ R : ℕ in atTop,
      certified j.val (m:=m) (k:=k) (d:=d) ⟨R,u R⟩ = true := by
    obtain ⟨M,hM⟩ := exists_nat_gt (3 * cost m k d j.val / value j.val x)
    filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0] with R hR hp
    exact rejection hx hu (he _ j.isLt) hp (hM.trans_le (by exact_mod_cast hR))
  filter_upwards [eventually_all.mpr hv,eventually_ge_atTop e] with R hR hp
  refine Finset.le_min' (candidates (m:=m) (k:=k) (d:=d) ⟨R,u R⟩)
    ⟨R,Finset.mem_insert_self _ _⟩ e ?_
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|hh
  · exact hp
  by_contra! h
  have he' := hR ⟨j,h⟩
  exact Bool.noConfusion (he'.symm.trans (Finset.mem_filter.mp hh).2)

theorem stabilizes (hx : x ∈ cube _) (hu : Accurate x u) :
    (∀ᶠ R in atTop, guess u R = e) ↔ IsLeast {j | Solves j x} e := by
  constructor
  · intro h
    have hm : ∀ j, Solves j x → e ≤ j := by
      intro j hj
      obtain ⟨R,hR⟩ := h.exists
      exact hR ▸ always_below hx hu hj R
    refine ⟨?_,fun j hj => hm j hj⟩
    by_contra hn
    have hh : ∀ j < e+1, ¬ Solves j x := by
      intro j hj hs
      have hle := hm _ hs
      exact hn ((show j = e by omega) ▸ hs)
    obtain ⟨R,hR,he⟩ := (h.and (eventually_above hx hu hh)).exists
    omega
  intro he
  have hh := eventually_above hx hu (e:=e) (fun j hj hs => hj.not_ge (he.2 hs))
  exact hh.mono fun R hR => le_antisymm (always_below hx hu he.1 R) hR

theorem escapes (hx : x ∈ cube _) (hu : Accurate x u) :
    Tendsto (guess u) atTop atTop ↔ ∀ j, ¬ Solves j x := by
  constructor
  · intro h j hj
    obtain ⟨R,hR⟩ := (tendsto_atTop.mp h (j+1)).exists
    exact (Nat.not_succ_le_self _) (hR.trans (always_below hx hu hj R))
  exact fun h => tendsto_atTop.mpr (fun _ => eventually_above hx hu (fun j _ => h j))

end CubeSum

/-
## Removing one square with controlled denominators

An affine-in-X representation of P+X² yields three Gram equations. Clearing
a Householder reflection in these equations costs at most a factor two in
each of the other degree budgets. This controls the common denominator
and every numerator at the same time.
-/

noncomputable section
namespace CubeSum
open Polynomial Finset
variable {A : Type} [CommRing A] {m k e : ℕ}

def affine (a b : Fin (k+1) → A) (i : Fin (k+1)) : A[X] := C (a i) * X + C (b i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/PfisterPythagorasNumber.pfister_problem.variants.lower_bound.R1.H2.lean#L208-L216 (via LTS Wiki)
lemma affine_sq (a b : A) :
    ((C a * X + C b) * (C a * X + C b)).coeff 2 = a * a ∧
    ((C a * X + C b) * (C a * X + C b)).coeff 1 = a * b + b * a ∧
    ((C a * X + C b) * (C a * X + C b)).coeff 0 = b * b := by
  have h : (C a * X + C b) * (C a * X + C b) =
      C (a * a) * X ^ 2 + C (a*b + b*a) * X ^ 1 + C (b*b) * X ^ 0 := by
    simp only [map_mul,map_add,pow_zero,pow_one]
    ring
  rw [h]
  refine ⟨?_,?_,?_⟩ <;> simp only [coeff_add,coeff_C_mul_X_pow] <;> simp

lemma affine_equations {a b : Fin (k+1) → A} {P z : A}
    (h : gram (affine a b) = (C P + X^2) * (C z * C z)) :
    gram a = z*z ∧ ∑ i, (a i * b i + b i * a i) = 0 ∧ gram b = P*(z*z) := by
  rw [← map_mul,mul_comm] at h
  have he (n : ℕ) := congrArg (fun p : A[X] => p.coeff n) h
  simp only [gram,affine,finsetSum_coeff,coeff_C_mul,coeff_add,coeff_C,coeff_X_pow] at he
  refine ⟨?_,?_,?_⟩
  · simpa [gram,fun a b => (affine_sq a b).1] using he 2
  · simpa [fun a b => (affine_sq a b).2.1] using he 1
  simpa [gram,fun a b => (affine_sq a b).2.2,mul_comm (z*z)] using he 0

lemma gram_cancel {a b : Fin (k+1) → A} {P z w : A}
    (ha : gram a = z*z) (hc : ∑ i, (a i * b i + b i * a i) = 0)
    (hb : gram b = P*(z*z)) (hw : w*w = z*z) :
    gram (fun j : Fin k => (a 0+w)*b j.succ - b 0*a j.succ) =
      P * ((z*(a 0+w))*(z*(a 0+w))) := by
  let D := a 0 + w
  let v (i : Fin (k+1)) := D*b i - b 0*a i
  have hv : gram v =
      D*D*gram b - D*b 0*(∑ i, (a i*b i+b i*a i)) + b 0*b 0*gram a := by
    simp only [gram,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by dsimp [v]; ring
  rw [hb,hc,ha] at hv
  have hz : v 0 * v 0 = b 0*b 0*(z*z) := by
    rw [← hw]
    dsimp [D,v]
    ring
  rw [gram,Fin.sum_univ_succ,hz] at hv
  change (∑ j : Fin k, v j.succ * v j.succ) = P * ((z*D)*(z*D))
  apply add_left_cancel (a:=b 0*b 0*(z*z))
  rw [hv]
  ring

def Width (e : ℕ) (a : Base m) := ∀ r, MvPolynomial.degreeOf r a ≤ e

variable {z u : Base m}

lemma width_zero : Width e (0 : Base m) := by intro r; simp

lemma Width.neg (h : Width e z) : Width e (-z) :=
  fun r => (MvPolynomial.degreeOf_neg r z).le.trans (h r)

lemma Width.add (h : Width e z) (g : Width e u) : Width e (z+u) :=
  fun r => (MvPolynomial.degreeOf_add_le r z u).trans (max_le (h r) (g r))

lemma Width.mul (h : Width e z) (g : Width e u) : Width (e+e) (z*u) :=
  fun r => (MvPolynomial.degreeOf_mul_le r z u).trans (Nat.add_le_add (h r) (g r))

lemma signed_choice (a : Base m) (hz : z ≠ 0) (h : Width e z) :
    ∃ w, Width e w ∧ w*w = z*z ∧ a+w ≠ 0 := by
  by_cases he : a+z = 0
  · refine ⟨-z,h.neg,by ring,?_⟩
    intro hf
    have hu : (2:Base m)*z = 0 := by linear_combination he - hf
    exact hz ((mul_eq_zero.mp hu).resolve_left (by norm_num))
  exact ⟨z,h,rfl,he⟩

def ShortAt (k e : ℕ) (P : Base m) :=
  ∃ z : Base m, z ≠ 0 ∧ Width e z ∧ ∃ b : Fin k → Base m,
    (∀ i, Width e (b i)) ∧ gram b = P*(z*z)

def LiftAt (k e : ℕ) (P : Base m) :=
  ∃ z : Base m, z ≠ 0 ∧ Width e z ∧ ∃ a b : Fin (k+1) → Base m,
    (∀ i, Width e (a i)) ∧ (∀ i, Width e (b i)) ∧
    gram (affine a b) = (C P + X^2) * (C z * C z)

theorem shorten_lift {P : Base m} (h : LiftAt k e P) : ShortAt k (e+e) P := by
  obtain ⟨z,hz,hw,a,b,ha,hb,h⟩ := h
  obtain ⟨w,hw,he,hn⟩ := signed_choice (a 0) hz hw
  have hd := (ha 0).add hw
  obtain ⟨hu,hv,ht⟩ := affine_equations h
  refine ⟨_,mul_ne_zero hz hn,?_,_,?_,gram_cancel hu hv ht he⟩
  · exact (show Width e z by assumption).mul hd
  intro j
  rw [sub_eq_add_neg]
  exact (hd.mul (hb j.succ)).add ((hb 0).mul (ha j.succ)).neg

end CubeSum
end

/-
## Lifting obstructions to the next dimension
-/

noncomputable section
namespace CubeSum
open Polynomial
variable {m k e : ℕ}

theorem add_lift {P : Base m} (h : ShortAt k e P) : LiftAt k e P := by
  obtain ⟨z,hz,hw,b,hb,he⟩ := h
  let u : Fin (k+1) → Base m := Fin.cons z (fun _ => 0)
  let v : Fin (k+1) → Base m := Fin.cons 0 b
  refine ⟨z,hz,hw,u,v,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hw
    | succ j => exact width_zero
  · intro i
    cases i using Fin.cases with
    | zero => exact width_zero
    | succ j => exact hb j
  have hm : ∑ j, C (b j) * C (b j) = C (P*(z*z)) := by
    simpa [gram,map_sum] using congrArg (Polynomial.C : Base m →+* (Base m)[X]) he
  rw [gram,Fin.sum_univ_succ]
  simp only [affine,u,v,Fin.cons_zero,Fin.cons_succ,map_zero,zero_mul,zero_add,add_zero,hm,map_mul]
  ring

theorem factor_two {P : Base m} :
    (ShortAt k e P → LiftAt k e P) ∧ (LiftAt k e P → ShortAt k (2*e) P) := by
  rw [two_mul]
  exact ⟨add_lift,shorten_lift⟩

lemma affine_budget {P z : Base m} (hz : z ≠ 0) (y : Fin (k+1) → (Base m)[X])
    (hy : ∀ i, (y i).natDegree ≤ 1)
    (he : gram y = (C P + X^2) * (C z * C z)) : ∃ e, LiftAt k e P := by
  let a (i : Fin (k+1)) := (y i).coeff 1
  let b (i : Fin (k+1)) := (y i).coeff 0
  let w : Option (Bool × Fin (k+1)) → Base m
    | none => z
    | some (false,i) => a i
    | some (true,i) => b i
  obtain ⟨e,he'⟩ := Finite.exists_le (fun t : Option (Bool × Fin (k+1)) × Fin m =>
    MvPolynomial.degreeOf t.2 (w t.1))
  have hh (u : Option (Bool × Fin (k+1))) : Width e (w u) := fun r => he' (u,r)
  refine ⟨e,z,hz,hh none,a,b,fun i => hh (some (false,i)),fun i => hh (some (true,i)),?_⟩
  have hf : y = affine a b := funext fun i => eq_X_add_C_of_natDegree_le_one (hy i)
  rwa [← hf]

theorem drop_variable (hk : k+1 ∈ pythagorasBounds (FieldOf (m+1))) :
    k ∈ pythagorasBounds (FieldOf m) := by
  apply (fractions (Base m) (FieldOf m)).mpr
  intro a
  let w : Fin (k+1+1) → (Base m)[X] := Fin.cons X (fun j => C (a j))
  have hw (i : Fin (k+1+1)) : (w i).natDegree ≤ 1 := by
    cases i using Fin.cases <;> simp [w]
  have hg : gram w = C (gram a) + X^2 := by
    rw [gram,Fin.sum_univ_succ]
    simp only [w,Fin.cons_zero,Fin.cons_succ,gram,map_sum,map_mul,pow_two,add_comm]
  obtain ⟨z,hz,y,hy,he⟩ := thin (criterion.mp hk w) hw
  rw [hg] at he
  obtain ⟨e,h⟩ := affine_budget hz y hy he
  obtain ⟨D,hD,_,v,_,hv⟩ := shorten_lift h
  exact ⟨D,hD,v,hv⟩

theorem lift_path (h : Bad m k) : Bad (m+1) (k+1) :=
  bad_iff.mpr fun hk => bad_iff.mp h (drop_variable hk)

lemma not_zero (m : ℕ) : 0 ∉ pythagorasBounds (FieldOf m) := by
  intro h
  obtain ⟨x,hx⟩ := h _ (IsSumSq.sq_add 1 IsSumSq.zero)
  simp at hx

theorem lower_bound {n : ℕ} (h : k ∈ pythagorasBounds (FieldOf n)) : n+1 ≤ k := by
  induction n generalizing k with
  | zero => exact Nat.pos_of_ne_zero (fun he => not_zero 0 (he ▸ h))
  | succ n ih =>
    cases k with
    | zero => exact (not_zero _ h).elim
    | succ j => exact Nat.succ_le_succ (ih (drop_variable h))

end CubeSum
end


/-
## Count the obstruction graphs

In dimension n we start at n+1 and count the graphs with an infinite
path for k in the half-open interval [n+1,2^n). For n = 0 the interval
is empty, so the same formula works without a special convention.
-/

noncomputable section
namespace CubeSum

open scoped Classical in
def count (n : ℕ) : ℕ :=
  n + 1 + ((Finset.Ico (n+1) (2^n)).filter (Bad (n-1))).card

lemma count_zero : count 0 = 1 := by simp [count]
lemma count_one : count 1 = 2 := by norm_num [count]

theorem exact_value (n : ℕ) : IsLeast (pythagorasBounds (FieldOf n)) (count n) := by
  classical
  have he : ∃ k, k ∈ pythagorasBounds (FieldOf n) := ⟨2^n,pfister n⟩
  let L := Nat.find he
  have hl : IsLeast (pythagorasBounds (FieldOf n)) L :=
    ⟨Nat.find_spec he,fun _ h => Nat.find_min' he h⟩
  have lo := lower_bound hl.1
  have hi : L ≤ 2^n := hl.2 (pfister n)
  have hs : (Finset.Ico (n+1) (2^n)).filter (Bad (n-1)) = Finset.Ico (n+1) L := by
    ext k
    rw [Finset.mem_filter,Finset.mem_Ico,Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h,hk⟩,hb⟩
      have hn : 0 < n := Nat.pos_of_ne_zero (by intro en; simp [en] at h hk; omega)
      have ht := bad_iff.mp hb
      rw [Nat.sub_add_cancel hn] at ht
      exact ⟨h,lt_of_not_ge (fun hg => ht (mem_pythagorasBounds_of_le hg hl.1))⟩
    rintro ⟨hk,hk'⟩
    have hn : 0 < n := Nat.pos_of_ne_zero (by intro en; simp [en] at hk hi; omega)
    refine ⟨⟨hk,hk'.trans_le hi⟩,bad_iff.mpr ?_⟩
    rw [Nat.sub_add_cancel hn]
    exact fun h => hk'.not_ge (hl.2 h)
  rwa [count,hs,Nat.card_Ico,Nat.add_sub_cancel' lo]

theorem growth (n : ℕ) : count n < count (n+1) := by
  have h := (exact_value (n+1)).1
  generalize he : count (n+1) = k at h ⊢
  cases k with
  | zero => exact (not_zero _ h).elim
  | succ k => exact Nat.lt_succ_of_le ((exact_value n).2 (drop_variable h))

end CubeSum
end

noncomputable def OMA.answer : ℕ → ℕ := CubeSum.count

theorem OMA.solution : PfisterPythagorasNumber.pfister_problem.answer = OMA.answer →
    type_of% @PfisterPythagorasNumber.pfister_problem := by
  intro h
  rw [h]
  exact CubeSum.exact_value
