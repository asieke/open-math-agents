import Mathlib

/-!
# Eigenfunctions of polygon kernels by a finite determinant

Source: https://mathoverflow.net/questions/117674
Credit: @asieke. Question by John Mangual, inspired by Noam Elkies'
calculation for the right triangle. The construction uses the Neumann
series, finite-rank reduction and von Neumann's mean ergodic theorem.

Use real L² on [-1,1]. A symmetric polygon gives a self-adjoint operator,
so real eigenvalues and real eigenspaces suffice (complexify the latter).
Present the polygon by its horizontal slices, unions of at most d intervals
(aᵢ(y), bᵢ(y)] with disjoint interiors, padding with empty intervals.
The choice of boundary is immaterial in L². Polygon endpoints are piecewise
affine, with special values allowed at vertices. The result even permits
arbitrary measurable endpoints, multiplicities and signed overlaps.

At λ ≠ 0 choose a uniform grid with 8d √(2/N) ≤ |λ|. Sample the primitive
of f there by U, then use rounded endpoints to reconstruct by V. For
B = (T - VU)/λ and W = ∑ Bᵐ V/λ the characteristic equation is

                         det(I - UW) = 0.

The theorem gives the entire eigenspace, and a geometric error bound for
W in operator norm. Each term starts from step functions and uses only
integration, evaluation of primitives and arithmetic. For polygon data
these operations preserve piecewise polynomial functions.

At λ = 0 a separate sequence of averages gives all eigenfunctions, with
a countable test on half-intervals for the existence of any. For the
proposed triangle with vertices (-1,-1), (1,0), (0,1), zero is never an
eigenvalue.
-/

open Set Filter Topology MeasureTheory

noncomputable section
namespace OMA.S_mo_117674

abbrev μ : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)
abbrev H := Lp ℝ 2 μ
abbrev Vec (N : ℕ) := Fin (N+1) → ℝ

structure Slices (d : ℕ) where
  a : Fin d → ℝ → ℝ
  b : Fin d → ℝ → ℝ
  ma : ∀ i, Measurable (a i)
  mb : ∀ i, Measurable (b i)
  ha : ∀ i, MapsTo (a i) (Icc (-1) 1) (Icc (-1) 1)
  hb : ∀ i, MapsTo (b i) (Icc (-1) 1) (Icc (-1) 1)

def triangle : Slices 1 where
  a := fun _ y => (y-1)/2
  b := fun _ y => min (2*y+1) (1-y)
  ma := by intro i; fun_prop
  mb := by intro i; fun_prop
  ha := by
    intro i x hx
    obtain ⟨h,k⟩ := hx
    constructor <;> dsimp <;> linarith
  hb := by
    intro i x hx
    obtain ⟨h,k⟩ := hx
    constructor
    · exact le_min (by linarith) (by linarith)
    · rcases le_total x 0 with h'|h'
      · exact min_le_of_left_le (by linarith)
      · exact min_le_of_right_le (by linarith)

def primitive (f : H) (t : ℝ) : ℝ := ∫ x in Iic t, f x ∂μ

def cut (t : ℝ) : H :=
  indicatorConstLp 2 measurableSet_Iic (measure_ne_top μ (Iic t)) (1 : ℝ)

def represents {d : ℕ} (s : Slices d) (T : H →L[ℝ] H) : Prop :=
  ∀ f : H, ∀ᵐ y ∂μ, T f y =
    ∑ i, (primitive f (s.b i y) - primitive f (s.a i y))

def idx (N : ℕ) (t : ℝ) : Fin (N+1) :=
  ⟨min ⌊(t+1)*N/2⌋₊ N, Nat.lt_succ_of_le (min_le_right _ _)⟩

def node (N : ℕ) (i : Fin (N+1)) : ℝ := 2 * (i.val : ℝ) / N - 1

def U (N : ℕ) : H →L[ℝ] Vec N :=
  ContinuousLinearMap.pi (fun j => innerSL ℝ (cut (node N j)))

def reconstructs {d N : ℕ} (s : Slices d) (V : Vec N →L[ℝ] H) : Prop :=
  ∀ u : Vec N, ∀ᵐ y ∂μ, V u y =
    ∑ i, (u (idx N (s.b i y)) - u (idx N (s.a i y)))

def remainderMap {N : ℕ} (T : H →L[ℝ] H) (V : Vec N →L[ℝ] H) (r : ℝ) :=
  r⁻¹ • (T - V.comp (U N))

def term {N : ℕ} (T : H →L[ℝ] H) (V : Vec N →L[ℝ] H) (r : ℝ) (m : ℕ) :=
  (remainderMap T V r ^ m).comp (r⁻¹ • V)

def liftMap {N : ℕ} (T : H →L[ℝ] H) (V : Vec N →L[ℝ] H) (r : ℝ) :=
  ∑' m, term T V r m

def difference {N : ℕ} (W : Vec N →L[ℝ] H) : Vec N →L[ℝ] Vec N :=
  1 - (U N).comp W

def step (d : ℕ) (T : H →L[ℝ] H) : H →L[ℝ] H :=
  1 - (1 + (8*(d:ℝ))^2)⁻¹ • (ContinuousLinearMap.adjoint T).comp T

def zeroRule (d : ℕ) (T : H →L[ℝ] H) : Prop :=
  ∃ P : H →L[ℝ] H,
    (∀ f : H, Tendsto (fun n => birkhoffAverage ℝ (step d T) id n f) atTop (𝓝 (P f))) ∧
    (∀ f : H, T f = 0 ↔ P f = f) ∧ (∀ f, T (P f) = 0) ∧
    ((∃ f : H, f ≠ 0 ∧ T f = 0) ↔ ∃ q : ℚ, P (cut q) ≠ 0)

def nonzeroRule (d : ℕ) (T : H →L[ℝ] H) (N : ℕ) (V : Vec N →L[ℝ] H) : Prop :=
  ∀ r : ℝ, r ≠ 0 → 8 * d * Real.sqrt (2/N) ≤ |r| →
    let W := liftMap T V r
    let D := difference W
    HasSum (term T V r) W ∧
    (∀ n : ℕ, ‖W - ∑ m ∈ Finset.range n, term T V r m‖ ≤
      2 * (1/2 : ℝ)^n * ‖r⁻¹ • V‖) ∧
    ((∃ f : H, f ≠ 0 ∧ T f = r • f) ↔
      (LinearMap.toMatrix' D.toLinearMap).det = 0) ∧
    (∀ f : H, T f = r • f ↔ ∃ u : Vec N, D u = 0 ∧ W u = f) ∧
    (∀ u : Vec N, D u = 0 → U N (W u) = u)

theorem main :
    (∀ (d : ℕ) (s : Slices d), ∃ T : H →L[ℝ] H,
      represents s T ∧ ‖T‖ ≤ 8*d ∧ zeroRule d T ∧
      (∀ r : ℝ, r ≠ 0 → ∃ N : ℕ, 0 < N ∧ 8 * d * Real.sqrt (2/N) ≤ |r|) ∧
      ∀ N : ℕ, 0 < N → ∃ V : Vec N →L[ℝ] H,
        reconstructs s V ∧ ‖T - V.comp (U N)‖ ≤ 4 * d * Real.sqrt (2/N) ∧
        nonzeroRule d T N V) ∧
    (∀ T : H →L[ℝ] H, represents triangle T → ∀ f : H, T f = 0 → f = 0) := by
  sorry

end OMA.S_mo_117674
end
