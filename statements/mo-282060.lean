import Mathlib

/-!
# Direct positive evaluation of a half-integral ₂F₀

Source https://mathoverflow.net/questions/282060 (eyeballfrog)

For the family in the question take r = m+1 and u = (1−t)/ε.
We cover the whole real nonpositive argument axis including zero.
The generally divergent ₂F₀ series is interpreted by the standard
Gamma integral, with its parameters interchanged so the Gamma shape
is r+1. Thus the value evaluated is ₂F₀(−ℓ−1/2,r+1;−u).

With precision parameter p the rule uses 2(r+ℓ+p+3) unit panels,
and p+3 Taylor terms per panel. With n = r+ℓ+p+4 the three-point
recurrence takes n steps per panel on rows of length at most 2n+1.
Tabulating factorials and binomial coefficients gives O(n²) arithmetic
operations per panel. This is a direct finite expression involving
only nonnegative sums, products, quotients, square roots and the
constant exp (−1). The relative error bound concerns truncation in exact
arithmetic and does not include floating-point roundoff.
-/

open Real MeasureTheory Finset
namespace OMA.S_mo_282060
noncomputable section

def weight (r ℓ : ℕ) (u x : ℝ) := x^r * (√(1+u*x))^(2*ℓ+1)

def exactValue (r ℓ : ℕ) (u : ℝ) :=
  (∫ x in Set.Ioi (0:ℝ), exp (-x) * weight r ℓ u x) / r.factorial

def betaMoment (i k : ℕ) : ℝ :=
  (i.factorial:ℝ) * k.factorial / (i+k+1).factorial

abbrev Row := Array ℝ

def seed (n : ℕ) : Row := Array.ofFn (fun i : Fin (n+1) => betaMoment i (n-i))

def readAt (v : Row) (i : ℕ) := v[i]?.getD 0

/-- A multiplication by a quadratic consumes two degrees of the row. -/
def step (a b c : ℝ) (v : Row) : Row :=
  Array.ofFn fun i : Fin (v.size-2) =>
    a*readAt v i + b*readAt v (i.val+1) + c*readAt v (i.val+2)

def value (v : Row) : ℝ :=
  ∑ i ∈ range v.size, ((v.size-1).choose i:ℝ) * readAt v i

def collect (d : ℝ) : ℕ → ℕ → Row → ℝ
  | 0, _, _ => 0
  | n+1, k, v => value v / k.factorial + collect d n (k+1) (step 1 (1+d) 0 v)

def fastPanel (r ℓ p j : ℕ) (u : ℝ) : ℝ :=
  let a := √(1+u*j)
  let s := a + √(1+u*(j+1))
  let d := u/s
  let v := seed (2*(p+3) + 2*(ℓ+1) + 2*r)
  let w := (step j (2*j + 2*a/s) (j+(2*a+d)/s))^[r] v
  let z := (step (a^2) (2*a*(a+d)) ((a+d)^2))^[ℓ+1] w
  exp (-(j+1:ℝ)) * (2/s * collect (d/s) (p+3) 0 z)

def fastRule (r ℓ p : ℕ) (u : ℝ) : ℝ :=
  (∑ j ∈ range (2*(r+ℓ+p+3)), fastPanel r ℓ p j u) / r.factorial

theorem main : ∀ (r ℓ p : ℕ) (u : ℝ), 0 ≤ u →
    IntegrableOn (fun x => exp (-x) * weight r ℓ u x) (Set.Ioi 0) volume ∧
    1 ≤ exactValue r ℓ u ∧ 0 ≤ fastRule r ℓ p u ∧
    0 ≤ exactValue r ℓ u - fastRule r ℓ p u ∧
    exactValue r ℓ u - fastRule r ℓ p u ≤ exactValue r ℓ u / 2^p := by
  sorry

end
end OMA.S_mo_282060
