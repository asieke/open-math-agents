import Mathlib

/-!
# Cone-sector overlap and the half-maximum volume claim

Source: https://mathoverflow.net/questions/508711 (Patrick Li)
Credit: @asieke
Paper discussed there: Mockenhaupt, Seeger and Sogge, Wave Front Sets,
Local Smoothing and Bourgain's Circular Maximal Theorem, Annals of
Mathematics 136 (1992), appendix.

For the sectors and indicator sum as stated in the question, the pointwise
overlap bound holds. The proposed lower bound on the volume of the
half-maximum set fails. We prove both facts quantitatively.

Put h = 2^(-j/2), m = 2^k and take dyadic separation in [m,2m).
Number the sectors starting at zero. A label (i,g) means the pair
(i,i+m+g), with 0 ≤ g < m. The cutoff N can be any upper bound on the
number of sectors. The radial lower endpoints a,b are 1+n h, 1+n' h.
We count first the pairs in increasing angular order. For the full
ordered sum add the count with a and b interchanged. In the equal-bin
counterexample this doubles both the count and the essential maximum
and leaves the half-maximum set unchanged.

The sum of two Euclidean balls of radius h² is a ball of radius 2h².
Thus the squared error condition describes the actual Minkowski sum in
ℂ × ℝ with its Euclidean volume. We use Lebesgue outer measure, which
also works without a separate measurability argument for the superlevel
set. The essential maximum is defined by the least a.e. integer bound.

For the volume take j = 4k, i.e. h = m⁻², and n = n' = 0. Then
N = 2m² covers the whole quarter circle. The claimed lower bound would
be a positive constant times m² h³ = m⁻⁴. We obtain O(m⁻⁵).
The obstruction comes from the very thin overlaps near sector edges.
-/

namespace OMA.S_mo_508711

open Real Set MeasureTheory

abbrev Point := ℂ × ℝ
abbrev Label := ℕ × ℕ

noncomputable def ray (u : ℝ) := Complex.exp ((u:ℂ) * Complex.I)
noncomputable def center (r s u v : ℝ) : ℂ := r • ray u + s • ray v

def Sector (h a : ℝ) (i : ℕ) (r u : ℝ) : Prop :=
  a ≤ r ∧ r ≤ a+h ∧ (i:ℝ)*h ≤ u ∧ u ≤ ((i:ℝ)+1)*h ∧ ((i:ℝ)+1)*h ≤ π/2

def Near (h : ℝ) (z : Point) (r s u v : ℝ) : Prop :=
  ‖z.1 - center r s u v‖^2 + (z.2 - (r+s))^2 ≤ (2*h^2)^2

def upper (m : ℕ) (p : Label) := p.1 + m + p.2

def Meets (h a b : ℝ) (m : ℕ) (p : Label) (z : Point) : Prop :=
  ∃ r s u v, Sector h a p.1 r u ∧ Sector h b (upper m p) s v ∧ Near h z r s u v

def labels (N m : ℕ) := Finset.range N ×ˢ Finset.range m

noncomputable def hits (h a b : ℝ) (N m : ℕ) (z : Point) : Finset Label := by
  classical
  exact (labels N m).filter fun p => Meets h a b m p z

noncomputable def F (h a b : ℝ) (N m : ℕ) (z : Point) := (hits h a b N m z).card

noncomputable def scale (m : ℕ) : ℝ := 1/(m:ℝ)

noncomputable def height (m : ℕ) := F (scale m ^ 2) 1 1 (2*m^2) m

noncomputable def peak (m : ℕ) := sInf {q : ℕ | ∀ᵐ z ∂volume, height m z ≤ q}

def Omega (m : ℕ) := {z : Point | peak m ≤ 2 * height m z}

theorem main :
    (∀ h a b : ℝ, 0 < h → h ≤ 1 → a ∈ Icc 1 2 → b ∈ Icc 1 2 →
      ∀ N m : ℕ, 0 < m → ∀ z : Point, F h a b N m z ≤ 10^10) ∧
    ∀ m : ℕ, 4 ≤ m → 4 ≤ peak m ∧
      volume (Omega m) ≤ ENNReal.ofReal (10^12 * scale m ^ 5) := by
  sorry

end OMA.S_mo_508711
