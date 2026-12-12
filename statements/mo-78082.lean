import Mathlib

/-!
# A uniform small-R estimate and recursive corrections for the scalar TBA

Source: https://mathoverflow.net/questions/78082
Credit: @asieke. Question by Pavel Safronov. See Al. B. Zamolodchikov,
Nucl. Phys. B 342 (1990), 695–720, and A. Fring and C. Korff,
Nucl. Phys. B 579 (2000), 617–631, for the physical background
and density approximations.

Write R = exp(-2H) and y = exp(-ε), the bounded continuous variable
used in the question. Pair the two arguments β+t and β-t of the
convolution and integrate their average against twice the positive
half of the sech kernel. In this convention the equation is y = step H y.

The theorem gives a unique solution in this class for small R. Throughout
|β| ≤ H/2 the pseudoenergy is -2 log log(1/R) + O(1), uniformly.
The profile is even and decreasing with |β|. For every β the deviation
ε(β) - ε(0) lies between zero and (cosh β - 1) / y(0), of order at most
H⁻² on any compact interval.
To resolve the bounded correction and smaller terms, the recursion gives
a pointwise lower bound and a uniform relative error for 1+y. In particular
the log error is at most C H² (C H² / (1 + C H²))^n. Taking n of order
H² log H with sufficiently large coefficient resolves any prescribed
inverse power of H. This is a convergent correction procedure, without
a claim that the correction has a power series in 1/H.
-/

open MeasureTheory Set Real
noncomputable section
namespace OMA.S_mo_78082

def density (t : ℝ) := 2 / (π * cosh t)

def kernel : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (density t))

def pairLog (y : ℝ → ℝ) (x t : ℝ) :=
  (log (1 + y (x+t)) + log (1 + y (x-t))) / 2

def step (H : ℝ) (y : ℝ → ℝ) (x : ℝ) :=
  exp ((∫ t, pairLog y x t ∂kernel) - exp (-2*H) * cosh x)

def approx (H : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => step H (approx H n)

def Solves (H : ℝ) (y : ℝ → ℝ) :=
  Continuous y ∧ (∀ x, 0 < y x) ∧ (∃ B, ∀ x, y x ≤ B) ∧ y = step H y

theorem main :
    ∃ c C H₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < H₀ ∧
      ∀ H : ℝ, H₀ ≤ H → ∃ y, Solves H y ∧
        (∀ z, Solves H z → z = y) ∧
        (∀ x, y x ≤ C * H^2) ∧
        (∀ x, |x| ≤ H/2 → c * H^2 ≤ y x) ∧
        (∀ u v, |u| ≤ |v| → y v ≤ y u) ∧
        (∀ x, 0 ≤ log (y 0) - log (y x) ∧
          log (y 0) - log (y x) ≤ (cosh x - 1) / y 0) ∧
        ∀ (n : ℕ) (x : ℝ), approx H n x ≤ y x ∧
          1 + y x ≤ (1 + C * H^2 * (C * H^2 / (1 + C * H^2))^n) *
            (1 + approx H n x) := by
  sorry

end OMA.S_mo_78082
end
