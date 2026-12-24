import Mathlib

/-!
MathOverflow 35280
Source: https://mathoverflow.net/questions/35280/isomorphism-of-categories-of-rigged-modules-via-completely-bounded-isomorphism-o
Credit: @asieke

Question: let `A`, `B` be complex algebras with matrix norms satisfying the hypotheses of the
Blecher-Ruan-Sinclair theorem, and let `f : A → B` be a completely bounded isomorphism with
completely bounded inverse.  Are the categories of rigged modules over `A` and `B` isomorphic?

`main` is the affirmative claim: a literal isomorphism of categories, for every complex linear
bijection `f` such that `f` and its inverse are completely bounded.  Rigged modules are those of
Blecher (https://www.math.uh.edu/~dblecher/Isibang3.pdf, section 3, p. 35): the identity is
approximated by *completely contractive* module maps factoring through the columns `C_n(A)`.
-/

open CategoryTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_35280

/-- A sequence of real functions `‖·‖_n` on the matrix spaces `M_n(V)`. -/
structure MatrixNorms (V : Type) where
  /-- the function `‖·‖_n` on `M_n(V)` -/
  nrm : ∀ n : ℕ, Matrix (Fin n) (Fin n) V → ℝ

/-- The norm of a vector, i.e. of the corresponding `1 × 1` matrix. -/
def MatrixNorms.one {V : Type} (N : MatrixNorms V) (v : V) : ℝ :=
  N.nrm 1 (Matrix.of fun _ _ => v)

/-- The product `α x β` with `α, β` scalar matrices and `x` a matrix over `V`. -/
def scalarMul {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (α : Matrix (Fin n) (Fin n) ℂ) (x : Matrix (Fin n) (Fin n) V)
    (β : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) V :=
  Matrix.of fun i j => ∑ k, ∑ l, (α i k * β l j) • x k l

/-- The block diagonal matrix `x ⊕ y`. -/
def directSum {V : Type} [Zero V] {m n : ℕ}
    (x : Matrix (Fin m) (Fin m) V) (y : Matrix (Fin n) (Fin n) V) :
    Matrix (Fin (m + n)) (Fin (m + n)) V :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x 0 0 y)

/-- Abstract (complete) operator spaces: matrix norms satisfying Ruan's axioms.  Norms of scalar
matrices are operator norms on `ℓ²`. -/
structure IsOperatorSpace {V : Type} [AddCommGroup V] [Module ℂ V] (N : MatrixNorms V) :
    Prop where
  eq_zero : ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) V), N.nrm n x = 0 → x = 0
  add_le : ∀ (n : ℕ) (x y : Matrix (Fin n) (Fin n) V),
    N.nrm n (x + y) ≤ N.nrm n x + N.nrm n y
  smul_eq : ∀ (n : ℕ) (c : ℂ) (x : Matrix (Fin n) (Fin n) V),
    N.nrm n (c • x) = ‖c‖ * N.nrm n x
  ruan_mul : ∀ (n : ℕ) (α β : Matrix (Fin n) (Fin n) ℂ) (x : Matrix (Fin n) (Fin n) V),
    N.nrm n (scalarMul α x β) ≤ ‖α‖ * N.nrm n x * ‖β‖
  ruan_sum : ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin m) V) (y : Matrix (Fin n) (Fin n) V),
    N.nrm (m + n) (directSum x y) = max (N.nrm m x) (N.nrm n y)
  complete : ∀ u : ℕ → V,
    (∀ ε > 0, ∃ K, ∀ m ≥ K, ∀ n ≥ K, N.one (u m - u n) < ε) →
    ∃ v, ∀ ε > 0, ∃ K, ∀ n ≥ K, N.one (u n - v) < ε

/-- The hypotheses of the Blecher-Ruan-Sinclair theorem: an operator space structure for which
every `M_n(A)` is a contractive algebra, together with a two-sided contractive approximate identity.
A unit of norm one is the special case of a constant net, so both usual conventions are covered. -/
structure IsOperatorAlgebra {A : Type} [NonUnitalRing A] [Module ℂ A] (N : MatrixNorms A) :
    Prop where
  isOperatorSpace : IsOperatorSpace N
  mul_le : ∀ (n : ℕ) (x y : Matrix (Fin n) (Fin n) A),
    N.nrm n (x * y) ≤ N.nrm n x * N.nrm n y
  approx_unit : ∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
    (e : ι → A), (∀ i, N.one (e i) ≤ 1) ∧
      ∀ a, Tendsto (fun i => N.one (e i * a - a)) atTop (𝓝 0) ∧
        Tendsto (fun i => N.one (a * e i - a)) atTop (𝓝 0)

/-- Complete boundedness: the amplifications `M_n(V) → M_n(W)` are uniformly bounded. -/
def IsCompletelyBounded {V W : Type} (N : MatrixNorms V) (M : MatrixNorms W) (T : V → W) :
    Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) V),
    M.nrm n (x.map T) ≤ C * N.nrm n x

/-- Complete contractivity: every amplification `M_n(V) → M_n(W)` is a contraction. -/
def IsCompletelyContractive {V W : Type} (N : MatrixNorms V) (M : MatrixNorms W) (T : V → W) :
    Prop :=
  ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) V), M.nrm n (x.map T) ≤ N.nrm n x

/-- The column space `C_n(A) = M_{n,1}(A)`, realised as `Fin n → A`.  A matrix in
`M_k(C_n(A)) = M_{nk,k}(A)` is normed as an element of `M_{nk}(A)`, after adding zero columns. -/
def columnNorms {A : Type} [Zero A] (N : MatrixNorms A) (n : ℕ) : MatrixNorms (Fin n → A) where
  nrm k x := N.nrm (n * k) (Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.of fun (a b : Fin n × Fin k) => if (b.1 : ℕ) = 0 then x a.2 b.2 a.1 else 0))

/-- Right rigged modules (Blecher, https://www.math.uh.edu/~dblecher/Isibang3.pdf, section 3,
p. 35) over an algebra `A` with matrix norms `NA`: a right
`A`-operator module `Y` for which there are a net of positive integers `n i` and completely
contractive right `A`-module maps `φ i : Y → C_{n i}(A)` and `ψ i : C_{n i}(A) → Y` with
`ψ i (φ i y) → y` in norm for every `y`. -/
structure RiggedModule (A : Type) [NonUnitalRing A] [Module ℂ A] (NA : MatrixNorms A) where
  /-- the underlying set -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℂ carrier]
  /-- the matrix norms -/
  norms : MatrixNorms carrier
  isOperatorSpace : IsOperatorSpace norms
  /-- the right action `y ↦ y a` -/
  act : carrier →ₗ[ℂ] A →ₗ[ℂ] carrier
  act_act : ∀ y a b, act (act y a) b = act y (a * b)
  norm_act_le : ∀ (n : ℕ) (y : Matrix (Fin n) (Fin n) carrier) (a : Matrix (Fin n) (Fin n) A),
    norms.nrm n (Matrix.of fun i j => ∑ k, act (y i k) (a k j)) ≤ norms.nrm n y * NA.nrm n a
  rigged : ∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
    (n : ι → ℕ) (φ : ∀ i, carrier →ₗ[ℂ] (Fin (n i) → A))
    (ψ : ∀ i, (Fin (n i) → A) →ₗ[ℂ] carrier),
    (∀ i, 0 < n i) ∧
    (∀ i y a, φ i (act y a) = fun k => φ i y k * a) ∧
    (∀ i c a, ψ i (fun k => c k * a) = act (ψ i c) a) ∧
    (∀ i, IsCompletelyContractive norms (columnNorms NA (n i)) (φ i)) ∧
    (∀ i, IsCompletelyContractive (columnNorms NA (n i)) norms (ψ i)) ∧
    ∀ y, Tendsto (fun i => norms.one (ψ i (φ i y) - y)) atTop (𝓝 0)

instance {A : Type} [NonUnitalRing A] [Module ℂ A] {NA : MatrixNorms A} (Y : RiggedModule A NA) :
    AddCommGroup Y.carrier := Y.addCommGroup

instance {A : Type} [NonUnitalRing A] [Module ℂ A] {NA : MatrixNorms A} (Y : RiggedModule A NA) :
    Module ℂ Y.carrier := Y.module

/-- Morphisms of rigged modules: completely bounded right `A`-module maps. -/
structure RiggedModule.Hom {A : Type} [NonUnitalRing A] [Module ℂ A] {NA : MatrixNorms A}
    (Y Z : RiggedModule A NA) where
  /-- the underlying linear map -/
  toLin : Y.carrier →ₗ[ℂ] Z.carrier
  map_act : ∀ y a, toLin (Y.act y a) = Z.act (toLin y) a
  cb : IsCompletelyBounded Y.norms Z.norms toLin

/-- The category of right rigged modules and completely bounded module maps. -/
instance {A : Type} [NonUnitalRing A] [Module ℂ A] {NA : MatrixNorms A} :
    Category (RiggedModule A NA) where
  Hom := RiggedModule.Hom
  id Y := ⟨LinearMap.id, fun _ _ => rfl, 1, zero_le_one, fun n x => by
    rw [one_mul]; exact le_of_eq (congrArg _ (by ext i j; rfl))⟩
  comp {X Y Z} f g := ⟨g.toLin ∘ₗ f.toLin, fun y a => by
      simp only [LinearMap.comp_apply, f.map_act, g.map_act], by
    obtain ⟨C, hC, h⟩ := f.cb
    obtain ⟨D, hD, k⟩ := g.cb
    refine ⟨D * C, mul_nonneg hD hC, fun n x => ?_⟩
    have h1 := k n (x.map f.toLin)
    have h2 := mul_le_mul_of_nonneg_left (h n x) hD
    rw [mul_assoc]
    exact le_trans (le_of_eq (congrArg _ (by ext i j; rfl))) (h1.trans h2)⟩

/-- Affirmative answer to the question: if `f : A → B` is a complex linear bijection between operator
algebras such that `f` and `f⁻¹` are completely bounded, then the categories of rigged modules over
`A` and `B` are isomorphic (isomorphism in the category `Cat` of categories and functors). -/
theorem main :
    ∀ (A B : Type) [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
      [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
      (NA : MatrixNorms A) (NB : MatrixNorms B),
      IsOperatorAlgebra NA → IsOperatorAlgebra NB →
      ∀ f : A ≃ₗ[ℂ] B,
        IsCompletelyBounded NA NB f → IsCompletelyBounded NB NA f.symm →
        Nonempty (Cat.of (RiggedModule A NA) ≅ Cat.of (RiggedModule B NB)) := by
  sorry

end OMA.S_mo_35280
