import Mathlib

/-!
# Two truncation tests for a singular half-line problem

Source https://mathoverflow.net/questions/277737 by Zinkin, CC BY-SA.
Use the usual square-integrable eigenfunction interpretation.
For a real spectral parameter it suffices to test real solutions,
since real and imaginary parts solve the same equation separately.

These tests use only solution data at positive arguments. At the
singular end one can halve a until a ≤ 1/4 and a² |λ| ≤ 1/16.
The first inequality in the theorem is a necessary boundary test.
For the second, take a uniform mesh from a to a fixed admissible
positive b. Start at zero and apply the displayed recursion using
only addition, multiplication, division and sinh at positive nodes.
The value after n steps is a lower bound on f(b)/f′(b) when the
ratio is defined. Adding 2a+2h gives an upper bound, where h is
the mesh width. Both error terms can be made arbitrarily small.
For rounded data take a = h = b/(n+1). Start at zero, keep
iterates nonnegative, and add 2h to the last iterate. The absolute
error in the ratio is at most 2h plus the sum of the absolute
one-step residuals, which can be bounded using interval arithmetic.
The homogeneous inequalities remain meaningful at a zero derivative.
For a trial solution in a right-hand window of length L, the next
inequality certifies a lower bound on its squared mass using only
the data at the start of the window. When the local energy is positive
the bound grows without limit as L increases.

Together these tests exclude every real parameter. Modes seen after
imposing an artificial right boundary are not half-line eigenfunctions.
The question does not ask for generalized scattering states.
-/

namespace OMA.S_mo_277737

open Set MeasureTheory
noncomputable section

def pot (x : ℝ) := 1 / Real.sinh x ^ 2

def Solves (r : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → HasDerivAt f (g x) x ∧ HasDerivAt g ((pot x-r)*f x) x

def energy (r : ℝ) (f g : ℝ → ℝ) (x : ℝ) := g x ^ 2 + (r-pot x)*f x ^ 2

def mass (f : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, f x ^ 2

def shoot (r a h : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 =>
    let z := shoot r a h n + h
    z / (1+h*(pot (a+n*h)-r)*z)

def defect (r h : ℝ) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  |z (i+1) - (z i+h)/(1+h*(pot (h+i*h)-r)*(z i+h))|

theorem main :
    ∀ (r : ℝ) (f g : ℝ → ℝ), Solves r f g →
      (∀ a : ℝ, 0 < a → a ≤ 1/4 → a^2*|r| ≤ 1/16 →
        IntegrableOn (fun x => f x ^ 2) (Ioc 0 a) →
        f a ^ 2 ≤ 2*a*f a*g a) ∧
      (∀ (a h b : ℝ) (n : ℕ), 0 < a → 0 < h → b = a+n*h →
        b ≤ 1/4 → b^2*|r| ≤ 1/16 → IntegrableOn (fun x => f x^2) (Ioc 0 b) →
        shoot r a h n * |g b| ≤ |f b| ∧
          |f b| ≤ (shoot r a h n + 2*a + 2*h) * |g b|) ∧
      (∀ (b : ℝ) (n : ℕ) (z : ℕ → ℝ), 0 < b → b ≤ 1/4 → b^2*|r| ≤ 1/16 →
        IntegrableOn (fun x => f x^2) (Ioc 0 b) → z 0 = 0 → (∀ i ≤ n, 0 ≤ z i) →
        let h := b/((n:ℝ)+1)
        |(|f b| - (z n+2*h)*|g b|)| ≤
          (2*h + ∑ i ∈ Finset.range n, defect r h z i) * |g b|) ∧
      (∀ b L : ℝ, 0 < b → 0 ≤ L →
        L*f b ^ 2 + L^2*f b*g b + L^3*energy r f g b/3 ≤
          (1 + 2*max r 0*L^2)*mass f b (b+L)) ∧
      (IntegrableOn (fun x => f x ^ 2) (Ioi 0) → ∀ x, 0 < x → f x = 0) := by
  sorry

end
end OMA.S_mo_277737
