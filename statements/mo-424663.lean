import Mathlib

/-!
# An explicit kernel test for the Orlicz integral in MO 424663

Source: https://mathoverflow.net/questions/424663
Question by user124297 (CC BY-SA). Credit: @asieke

We answer the last sentence, about finiteness of (1), with Q exactly as
printed in the post. The post leaves S undefined. We use the usual tail
term in O'Neil's convolution inequality, Sₖg(t) = ∫ₜ^∞ k(u)g(u) du.
Here k denotes the decreasing rearrangement k* itself, so its initial
averages are k**. This also avoids choosing an ambient dimension.
The proposed operator-space identification in the motivation is not
needed for (1).

We use a nonnegative density g with primitive Q. The identity
Ψ(1/Q(t)) = 1/t specifies the inverse since ψ is positive increasing
(in the non-strict sense). All data live on the positive half-line.
We take Borel representatives. For k we handle the nontrivial case
of finite initial integrals. Otherwise k** is infinite everywhere
by monotonicity, so both tests diverge.

The supremum in the integrand implements the extended nonnegative
integral by increasing truncations, including divergent tails.
For every s > 0 the test on the right is the same. It uses only
the initial averages of k and elementary logarithms, with no
dependence on the interpolation between the two regimes of ψ.
-/

namespace OMA.S_mo_424663

open MeasureTheory Set Real
open scoped ENNReal

noncomputable def LocalData (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ u, 0 < u → 0 ≤ f u) ∧
    ∀ r, 0 < r → IntegrableOn f (Ioc 0 r)

noncomputable def prim (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in Ioc 0 t, f u

noncomputable def avgK (k : ℝ → ℝ) (t : ℝ) : ℝ := prim k t / t

noncomputable def Phi (x : ℝ) : ℝ := ∫ u in Ioc 0 x, log (1 + u)

noncomputable def tail (k g : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ u in Ioc t (16^n * t), k u * g u

noncomputable def source (k g : ℝ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ⨆ n : ℕ,
    ENNReal.ofReal (Phi (s * (prim g t * avgK k t + tail k g n t)))

noncomputable def weight (t : ℝ) : ℝ := (1 + max (log t) 0) / (1 + max (-log t) 0)

noncomputable def test (k : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
    ((weight t * avgK k t) * log (1 + weight t * avgK k t))

theorem main : ∀ (ψ g k : ℝ → ℝ) (s : ℝ) (hs : 0 < s)
    (hψ : LocalData ψ) (hm : MonotoneOn ψ (Ioi 0))
    (hsml : ∃ a > (0 : ℝ), ∀ u ∈ Ioc 0 a, ψ u = exp (-1/u))
    (hbig : ∃ b > (0 : ℝ), ∀ u ≥ b, ψ u = exp u)
    (hg : LocalData g) (hQ : ∀ t > 0, prim ψ (prim g t)⁻¹ = t⁻¹)
    (hk : LocalData k) (hdec : AntitoneOn k (Ioi 0)),
    source k g s < ⊤ ↔ test k < ⊤ := by
  sorry

end OMA.S_mo_424663
