import OMAStatements.S_arxiv_2309_01594

/-!
Disproof, valid for every choice of scalar weights `a r` in the series (so it does not
depend on how the individual terms are normalised).

Three diagonal identities, in which the connection plays no part, force the weights:
* `θ_(0,0) ↦ θ_(0,0)`:  `2 a₀ = 1`
* `θ_(1,0) ↦ θ_(1,0)`:  `3 a₀ + 6 a₁ = 1`
* `θ_(2,0) ↦ θ_(2,0)`:  `4 a₀ + 16 a₁ + 48 a₂ = 1`

so `a₀ = 1/2`, `a₁ = -1/12`, `a₂ = 1/144`.  The curvature of the connection then shows up
in the `θ_(0,0)` component of the image of `dₕ θ_(0,2)`, which would have to vanish:
* `θ_(0,2) ↦ θ_(0,0)`:  `(1/3) a₀ + 10 a₁ + 48 a₂ = 0`

but the forced weights give `1/6 - 5/6 + 1/3 = -1/3`.

The nine coefficients are closed rational computations, checked by kernel evaluation.
-/

namespace OMA.S_arxiv_2309_01594

lemma c00_0 : coefficient (0, 0) (0, 0) 0 = 2 := by decide +kernel

lemma c10_0 : coefficient (1, 0) (1, 0) 0 = 3 := by decide +kernel
lemma c10_1 : coefficient (1, 0) (1, 0) 1 = 6 := by decide +kernel

lemma c20_0 : coefficient (2, 0) (2, 0) 0 = 4 := by decide +kernel
lemma c20_1 : coefficient (2, 0) (2, 0) 1 = 16 := by decide +kernel
lemma c20_2 : coefficient (2, 0) (2, 0) 2 = 48 := by decide +kernel

lemma c02_0 : coefficient (0, 2) (0, 0) 0 = 1 / 3 := by decide +kernel
lemma c02_1 : coefficient (0, 2) (0, 0) 1 = 10 := by decide +kernel
lemma c02_2 : coefficient (0, 2) (0, 0) 2 = 48 := by decide +kernel

/-- No choice of scalar weights turns the series into a homotopy on the contact generators. -/
theorem no_weights (a : ℕ → ℚ) : ¬ IsHomotopyOnContactGenerators a := by
  intro H
  have h0 := H (0, 0) (0, 0)
  have h1 := H (1, 0) (1, 0)
  have h2 := H (2, 0) (2, 0)
  have h3 := H (0, 2) (0, 0)
  simp [Index.order, List.range_succ, c00_0] at h0
  simp [Index.order, List.range_succ, c10_0, c10_1] at h1
  simp [Index.order, List.range_succ, c20_0, c20_1, c20_2] at h2
  simp [Index.order, List.range_succ, c02_0, c02_1, c02_2] at h3
  linarith

end OMA.S_arxiv_2309_01594

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_01594.main) := by
  exact OMA.S_arxiv_2309_01594.no_weights _
