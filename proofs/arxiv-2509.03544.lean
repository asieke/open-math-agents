import OMAStatements.S_arxiv_2509_03544

/-
The four relations force `x₃` to commute with `x₁` and `x₄`, and then `x₂ = x₃`.
So the number of solutions is `∑_{g ∈ D₅} |C(g)|² = 10² + 4 · 5² + 5 · 2² = 220`, not `160`.
The kernel checks this by enumerating all `10⁴` quadruples.
-/

/-- The true count of solution quadruples is `220`. -/
theorem OMA.S_arxiv_2509_03544.card_eq_220 :
    ((Finset.univ : Finset (DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 ×
        DihedralGroup 5)).filter
      (fun x : DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 =>
        x.2.1 = x.1⁻¹ * x.2.2.1 * x.1 ∧ x.2.2.1 = x.2.2.2⁻¹ * x.2.1 * x.2.2.2 ∧
        x.1 = x.2.2.1⁻¹ * x.1 * x.2.2.1 ∧ x.2.2.2 = x.2.2.1⁻¹ * x.2.2.2 * x.2.2.1)).card = 220 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_03544.main) := by
  intro h
  have h220 := OMA.S_arxiv_2509_03544.card_eq_220
  rw [h] at h220
  exact absurd h220 (by decide)
