import Mathlib

/-!
# Continuous Lᵖ functions in the Triebel–Lizorkin scale

Source: https://mathoverflow.net/questions/134444
Credit: @asieke. Question by Jason. We use the compactly supported
Daubechies wavelet description of Triebel–Lizorkin spaces, as in
H. Triebel, Theory of Function Spaces III, Theorem 1.64, and the
identity F⁰_{p,2} = Lᵖ from the question (thus 1 < p < ∞).

Here are the coordinate conventions. Use sufficiently regular wavelets
for the two indices being compared. A coefficient at level j multiplies
ψ(2ʲx-k), with no L² normalization. Enumerate the unit cubes and the
finitely many wavelet types together by r. At level zero enumerate
independently, including the scaling functions. This changes the norm
only up to equivalence since the level zero term can be split off as
a single ℓᵖ norm. The b = 2^d children of a cube are
ordered consecutively, so leaf i at level n has ancestor i / b^(n-j)
at level j. Separate types give equivalent finite sums in the norm.

Write w = 2^α and encode q = ∞ by q = 0. On each leaf, M bounds the ℓ^q
norm of the weighted coefficients on its branch. TL is the usual wavelet
sequence space, integrating the p-th powers with leaf volume b^(-n).
Taking all finite root sets and depths gives the full norm by monotonicity.

Use ordinary wavelet projections in order of scale for continuity.
A continuous Lᵖ function has projections converging locally uniformly,
since the scaling kernels reproduce constants, have uniformly bounded L¹
norms and support shrinking to the diagonal. Conversely a continuous
pointwise limit represents the Lᵖ class by Lᵖ convergence of the projections.
Thus V uses ordinary partial sums, without any absolute convergence condition.

The theorem works for every level synthesis with the elementary properties
below. Bounded overlap gives the uniform estimate, and compact support gives
locality in the root index. Normalize one mother at the origin and number
the corresponding nested cubes first. Such a translate exists since the
sum of squared wavelets at zero is the difference of the scaling projection
diagonals there, positive by reproduction of constants and dyadic scaling.
One can translate the mother by an integer in the wavelet convention.

The thresholds are w < 1 or w = 1 and q ≥ 2 for V to TL, and w^p > 2^d
for TL to V. In particular continuity alone buys no extra inclusion into
this scale, and the reverse inclusion always fails at α = d/p.
-/

open Filter Topology Finset

noncomputable section
namespace OMA.S_mo_134444

abbrev Space (d : ℕ) := Fin d → ℝ
abbrev Level := ℕ → ℕ → ℝ
abbrev Code := ℕ → Level

def spike (a : ℝ) : Level := fun r i => if r = 0 ∧ i = 0 then a else 0

structure Wave (d : ℕ) where
  level : ℕ → Level →ₗ[ℝ] C(Space d, ℝ)
  bounded : ∃ A : ℝ, 0 < A ∧ ∀ j a M, 0 ≤ M →
    (∀ r i, i < (2^d)^j → |a r i| ≤ M) → ∀ x, |level j a x| ≤ A*M
  localRoots : ∀ R : ℝ, ∃ S : Finset ℕ, ∀ j a,
    (∀ r ∈ S, ∀ i < (2^d)^j, a r i = 0) → ∀ x, ‖x‖ ≤ R → level j a x = 0
  atOrigin : ∀ j t, level j (spike t) 0 = t

def Fits (q : ℝ) (n : ℕ) (v : ℕ → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ (q = 0 → ∀ j ≤ n, |v j| ≤ M) ∧
    (0 < q → ∑ j ∈ range (n+1), |v j| ^ q ≤ M ^ q)

def branch (b : ℕ) (w : ℝ) (c : Code) (n r i j : ℕ) : ℝ :=
  w ^ j * c j r (i / b^(n-j))

def TL (b : ℕ) (p q w : ℝ) (c : Code) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (S : Finset ℕ), ∃ M : ℕ → ℕ → ℝ,
    (∀ r ∈ S, ∀ i < b^n, Fits q n (branch b w c n r i) (M r i)) ∧
    ∑ r ∈ S, ∑ i ∈ range (b^n), (M r i)^p ≤ C * (b:ℝ)^n

def V {d : ℕ} (W : Wave d) (p : ℝ) (c : Code) : Prop :=
  TL (2^d) p 2 1 c ∧ ∃ f : C(Space d, ℝ), ∀ x,
    Tendsto (fun n => ∑ j ∈ range n, W.level j (c j) x) atTop (𝓝 (f x))

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (W : Wave d) (p q α : ℝ), 1 < p → 0 ≤ q →
      ((∀ c : Code, V W p c → TL (2^d) p q ((2:ℝ)^α) c) ↔
        α < 0 ∨ α = 0 ∧ (q = 0 ∨ 2 ≤ q)) ∧
      ((∀ c : Code, TL (2^d) p q ((2:ℝ)^α) c → V W p c) ↔
        (d:ℝ) / p < α) := by
  sorry

end OMA.S_mo_134444
end
