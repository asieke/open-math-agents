import Mathlib

/-!
# Certifying the first zero of interval pressure using only the generators

Source: https://mathoverflow.net/questions/76890
Credit: @asieke. Question by Danny Calegari. Background on parabolic systems
in Mauldin and Urbański, Parabolic iterated function systems (2000), and
on numerical transfer operators in Falk and Nussbaum, J. Fractal Geom.
5 (2018), 279–337. The answer on MathOverflow discusses word-sum estimates.

For the pressure question we give two local inequalities and a worked
polynomial example with a neutral fixed point. The tests have one summand
per generator. Once verified they enclose the least nonnegative zero,
so the midpoint error is at most half the interval length. For rational
trial exponents and rational functions the tests can use real algebraic
inequalities. The upper function can diverge near an omitted neutral point.

Words are indexed by strings as in the question, with the first entry
applied first. For disjoint images these enumerate distinct maps at each
length. We use differentiable extensions at the endpoints and only require
that the limit set contain no interval, as holds for a Cantor set. The
certificate works also without disjointness for pressure counted by strings.
The result concerns the pressure zero itself, whose identification with
Hausdorff dimension under suitable hypotheses is stated in the question.
-/

open Set Filter Topology

noncomputable section
namespace OMA.S_mo_76890

abbrev segment := Icc (0 : ℝ) 1

variable {ι : Type*}

structure Regular (g : ι → ℝ → ℝ) : Prop where
  maps : ∀ i, MapsTo (g i) segment segment
  diff : ∀ i, ∀ x ∈ segment, DifferentiableAt ℝ (g i) x
  smooth : ∀ i, ContinuousOn (deriv (g i)) segment
  nz : ∀ i, ∀ x ∈ segment, deriv (g i) x ≠ 0

def word (g : ι → ℝ → ℝ) {n : ℕ} (w : Fin n → ι) : ℝ → ℝ :=
  (List.ofFn w).foldr (fun i h => h ∘ g i) id

def limitSet (g : ι → ℝ → ℝ) : Set ℝ :=
  ⋂ n : ℕ, ⋃ w : Fin n → ι, word g w '' segment

def slope (g : ι → ℝ → ℝ) {n : ℕ} (w : Fin n → ι) : ℝ :=
  sSup ((fun x => |deriv (word g w) x|) '' segment)

variable [Fintype ι]

def partitionSum (g : ι → ℝ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ w : Fin n → ι, slope g w ^ t

def pressure (g : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf ((fun n : ℕ => Real.log (partitionSum g t n) / n) '' Ici 1)

def Lower (g : ι → ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ v : ℝ → ℝ, ContinuousOn v segment ∧ ∀ x ∈ segment, 0 < v x ∧
    v x < ∑ i, min 1 (|deriv (g i) x| ^ a) * v (g i x)

def Upper (g : ι → ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ (D : Set ℝ) (u : ℝ → ℝ), D.Nonempty ∧ D ⊆ segment ∧
    (∀ i, MapsTo (g i) D D) ∧ ∀ x ∈ D, 1 ≤ u x ∧
      (∑ i, |deriv (g i) x| ^ b * u (g i x)) ≤ u x

def Bracket (g : ι → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ d : ℝ, IsLeast {s : ℝ | 0 ≤ s ∧ pressure g s = 0} d ∧ a < d ∧ d ≤ b

def demo : Bool → ℝ → ℝ
  | false => fun x => x - x^2 / 500
  | true => fun x => 999/1000 + x/1250

theorem main :
    (∀ (A : Type) [Fintype A] [Nonempty A] (g : A → ℝ → ℝ), Regular g →
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun n : ℕ => Real.log (partitionSum g t n) / n)
        atTop (𝓝 (pressure g t))) ∧
      ContinuousOn (pressure g) (Ici 0) ∧
      ((∀ x y : ℝ, x < y → ¬ Icc x y ⊆ limitSet g) →
        ∀ a b : ℝ, 0 ≤ a → a ≤ b → Lower g a → Upper g b → Bracket g a b)) ∧
    (Regular demo ∧ Disjoint (demo false '' segment) (demo true '' segment) ∧
      demo false 0 = 0 ∧ deriv (demo false) 0 = 1 ∧
      Lower demo (9/10) ∧ Upper demo (37/41) ∧ Bracket demo (9/10) (37/41)) := by
  sorry

end OMA.S_mo_76890
end
