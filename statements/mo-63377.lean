import Mathlib

/-!
# Certified negative norm quadrature without a Poisson solve

Source: https://mathoverflow.net/questions/63377
Credit: @asieke. The question by Nilima Nigam asks for nonperiodic
compact domains, with the follow-up requesting fewer than quadratically
many interactions without FFTs. For background on the use of the
cosine transform with Neumann conditions see B. Zhu, J. Hu, Y. Lou
and Y. Yang, Implicit Regularization Effects of the Sobolev Norms
in Image Processing, arXiv:2109.06255.

Take the closed unit cube of any positive dimension with Neumann
boundary conditions. Use the homogeneous H⁻¹ norm on the mean-zero
subspace, dual to the gradient seminorm. The first assertion identifies
the exact spectral norm with the optimal constant on all finite cosine
tests. These form the usual spectral core of the Neumann energy space.
The zero frequency is omitted in all weighted sums by the convention
of zero division, and the mean-zero hypothesis handles constant tests.

The finite input is a list of representative points and signed cell masses.
The cells may be irregular and their masses may have total absolute
error ε. The error estimate accounts for cell radius h in the max norm,
mass errors and the unobserved frequencies separately. The last part
chooses m² frequencies per coordinate. At fixed d it gives O(m⁻²) error
and at most N^((d+4)/(d+2)) cell-mode terms at the indicated sampling
scale. The count is for the direct formula given these N input masses.
No linear system or Fourier transform algorithm is needed.
-/

open MeasureTheory
open scoped Real
noncomputable section
namespace OMA.S_mo_63377

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Mode (d : ℕ) := Fin d → ℕ
abbrev cube (d : ℕ) : Measure (Point d) := volume.restrict (Set.Icc 0 1)

variable {d N : ℕ}

def atom (k : ℕ) (x : ℝ) :=
  (if k = 0 then 1 else Real.sqrt 2) * Real.cos (x * ((k:ℝ) * π))

def phi (k : Mode d) (x : Point d) : ℝ := ∏ i, atom (k i) (x i)

def freq (k : Mode d) : ℝ := π * Real.sqrt (∑ i, (k i : ℝ)^2)

def coeff (f : Point d → ℝ) (k : Mode d) := ∫ x, f x * phi k x ∂cube d

def negNorm (f : Point d → ℝ) := Real.sqrt (∑' k, (coeff f k / freq k)^2)

def radiusBox (d m : ℕ) : Finset (Mode d) :=
  Fintype.piFinset (fun _ => Finset.range (m^2))

def exactMass (f : Point d → ℝ) (cell : Point d → Fin N) (j : Fin N) :=
  ∫ x in {x | cell x = j}, f x ∂cube d

def sample (p : Fin N → Point d) (b : Fin N → ℝ) (k : Mode d) :=
  ∑ j, b j * phi k (p j)

def estimate (m : ℕ) (p : Fin N → Point d) (b : Fin N → ℝ) :=
  Real.sqrt (∑ k ∈ radiusBox d m, (sample p b k / freq k)^2)

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ f : Point d → ℝ, MemLp f 2 (cube d) →
    (∫ x, f x ∂cube d) = 0 →
      (∀ C : ℝ, 0 ≤ C → (negNorm f ≤ C ↔
        ∀ (s : Finset (Mode d)) (a : Mode d → ℝ),
          |∫ x, f x * (∑ k ∈ s, a k * phi k x) ∂cube d| ≤
            C * Real.sqrt (∑ k ∈ s, (freq k * a k)^2))) ∧
      ∀ B : ℝ, 0 ≤ B → (∫ x, f x ^ 2 ∂cube d) ≤ B^2 →
      ∀ (N m : ℕ), 0 < m → ∀ (cell : Point d → Fin N), Measurable cell →
      ∀ (p : Fin N → Point d) (b : Fin N → ℝ) (h ε : ℝ), 0 ≤ h → 0 ≤ ε →
        (∀ᵐ x ∂cube d, ∀ i, |p (cell x) i - x i| ≤ h) →
        (∑ j, |b j - exactMass f cell j|) ≤ ε →
        |estimate m p b - negNorm f| ≤ B / (π * (m:ℝ)^2) +
          (m:ℝ)^d * 2^d * ((d:ℝ)*h*B + ε/π) ∧
        (h ≤ 1/(m:ℝ)^(d+2) → ε ≤ B/(m:ℝ)^(d+2) → m^(d*(d+2)) ≤ N →
          |estimate m p b - negNorm f| ≤ (1 + 2^d*((d:ℝ)+1)) * B / (m:ℝ)^2 ∧
          (N * (radiusBox d m).card)^(d+2) ≤ N^(d+4)) := by
  sorry

end OMA.S_mo_63377
end
