import Mathlib

/-!
# When equivalent Mellin inverses give different numerical answers

Source: https://mathoverflow.net/questions/114832
Credit: @asieke. W. G. Hawkins, International Journal of Pure and Applied
Mathematics 108 (2016), https://ijpam.eu/contents/2016-108-3/17/17.pdf,
establishes equivalences of harmonic Radon inverses. Here the question
about numerical stability is made quantitative on a logarithmic mesh.

Use the degree-two spherical harmonic in dimension three. Its radial
Radon transform divided by 2π is ∫ₛ¹ r P₂(s/r) f(r) dr. In t = -log s,
put F(u) = exp(-2u) f(exp(-u)). Then G = radon F below is convolution
on the half-line with P₂(exp(-v)) = (3 exp(-2v) - 1)/2. The symbol
(z-1)/(z(z+2)) has reciprocal z+3+3/(z-1). Left and right integration
of the pole part give equivalent exact inverses on the range.

We compare two algorithms. Both take a forward difference and sample
the remaining integral by left rectangles. One sums from 0 to the
evaluation point. The other starts m steps further out and marches
backward without subtracting nearly equal prefix sums. Their gap is
exactly one amplified discrete Mellin moment. The backward error
estimate includes noise, differentiation and finite truncation.

The final example isolates a failure with exact samples. It gives a
nonzero radial signal and its data, both supported on 0 ≤ t ≤ 1 on the
half-line, with an explicit spurious tail and a necessary and sufficient
condition for uniform convergence of the forward method on growing grids.
The stability estimate is in the stated weighted radial coordinate F.
-/

open Filter Topology
noncomputable section
namespace OMA.S_mo_114832

def radon (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  (3 * Real.exp (-2*t) * (∫ u in (0:ℝ)..t, Real.exp (2*u) * F u) -
    ∫ u in (0:ℝ)..t, F u) / 2

def regular (F : ℝ → ℝ) (M : ℝ) : Prop :=
  0 < M ∧ Continuous F ∧
  (∀ t, 0 ≤ t → |F t| ≤ M ∧ |radon F t| ≤ M ∧ |deriv (radon F) t| ≤ M) ∧
  ∀ t, 0 ≤ t → ∀ u, t ≤ u →
    |deriv (radon F) u - deriv (radon F) t| ≤ M * (u-t)

def exactLeft (G : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv G t + 3 * G t + 3 * Real.exp t * ∫ u in (0:ℝ)..t, Real.exp (-u) * G u

def exactRight (G : ℝ → ℝ) (t b : ℝ) : ℝ :=
  deriv G t + 3 * G t - 3 * Real.exp t * ∫ u in t..b, Real.exp (-u) * G u

def moment (h : ℝ) (D : ℕ → ℝ) (n : ℕ) : ℝ :=
  h * ∑ k ∈ Finset.range n, Real.exp (-(k:ℝ)*h) * D k

def localTerm (h : ℝ) (D : ℕ → ℝ) (j : ℕ) : ℝ :=
  (D (j+1) - D j) / h + 3 * D j

def forward (h : ℝ) (D : ℕ → ℝ) (j : ℕ) : ℝ :=
  localTerm h D j + 3 * Real.exp (j*h) * moment h D j

def sweep (h : ℝ) (D : ℕ → ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => Real.exp (-h) * sweep h D (j+1) m - h * D j

def backward (h : ℝ) (D : ℕ → ℝ) (j m : ℕ) : ℝ :=
  localTerm h D j + 3 * sweep h D j m

def mesh (N : ℕ) : ℝ := 1 / (N:ℝ)

def samples (F : ℝ → ℝ) (N j : ℕ) : ℝ := radon F (j * mesh N)

theorem main :
    (∀ (F : ℝ → ℝ) (M : ℝ), regular F M →
      (∀ t : ℝ, 0 ≤ t → exactLeft (radon F) t = F t ∧
        Tendsto (exactRight (radon F) t) atTop (𝓝 (F t))) ∧
      ∀ (h δ : ℝ), 0 < h → h ≤ 1 → 0 ≤ δ →
        ∀ (D : ℕ → ℝ) (j m : ℕ),
          (∀ i, j ≤ i → i ≤ j+m+1 → |D i - radon F (i*h)| ≤ δ) →
          |backward h D j m - F (j*h)| ≤
            13 * (M * (h + Real.exp (-(m:ℝ)*h)) + δ/h)) ∧
    (∀ (h : ℝ) (D : ℕ → ℝ) (j m : ℕ),
      forward h D j - backward h D j m =
        3 * Real.exp (j*h) * moment h D (j+m)) ∧
    ∃ (F : ℝ → ℝ) (M : ℝ), regular F M ∧ F 0 = 2 ∧
      (∀ t, 1 ≤ t → F t = 0) ∧
      (∀ t, 0 ≤ t → radon F t = if t ≤ 1 then
        Real.exp t * (2*t - 9*t^2 + 12*t^3 - 5*t^4) else 0) ∧
      (∀ N j : ℕ, 0 < N → N ≤ j →
        (∀ m, backward (mesh N) (samples F N) j m = 0) ∧
        forward (mesh N) (samples F N) j =
          -(Real.exp (j * mesh N) * (1 - (mesh N)^2) * (mesh N)^2 / 2)) ∧
      ∀ J : ℕ → ℕ, (∀ N, N ≤ J N) →
        ((∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ j, j ≤ J N →
          |forward (mesh N) (samples F N) j - F (j * mesh N)| < ε) ↔
        Tendsto (fun N => Real.exp (J N * mesh N) * (mesh N)^2) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_114832
end
