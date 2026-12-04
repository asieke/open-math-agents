import OMAStatements.S_arxiv_2404_17458

open scoped BigOperators
open OMA.S_arxiv_2404_17458

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_17458.main := by
  intro F E _ _ edge a b
  have shear_eq (x y : E → ℝ) :
      faceForm edge x y = 2 * ∑ e : E, x e * shear edge y e := by
    let term : E × Bool → ℝ := fun q =>
      let p := edge.symm q
      x q.1 * (y (edge (p.1, p.2 + 2)).1 - y (edge (p.1, p.2 + 1)).1)
    have reindex :
        (∑ f : F, ∑ j : Fin 3, term (edge (f, j))) =
          ∑ e : E, ∑ side : Bool, term (e, side) := by
      simpa only [Fintype.sum_prod_type] using edge.sum_comp term
    calc
      faceForm edge x y =
          2 * ∑ f : F, ∑ j : Fin 3, term (edge (f, j)) := by
        simp only [faceForm, term, Equiv.symm_apply_apply, neg_mul,
          ← Finset.sum_neg_distrib, ← mul_neg, neg_sub]
      _ = 2 * ∑ e : E, x e * shear edge y e := by
        rw [reindex]
        simp only [shear, Finset.mul_sum, term]
  have face_skew (x y : Fin 3 → ℝ) :
      (∑ j : Fin 3, x j * (y (j + 1) - y (j + 2))) =
        -(∑ j : Fin 3, y j * (x (j + 1) - x (j + 2))) := by
    simp only [Fin.sum_univ_three]
    change x 0 * (y 1 - y 2) + x 1 * (y 2 - y 0) + x 2 * (y 0 - y 1) =
      -(y 0 * (x 1 - x 2) + y 1 * (x 2 - x 0) + y 2 * (x 0 - x 1))
    ring
  have skew : faceForm edge a b = -faceForm edge b a := by
    unfold faceForm
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    apply congrArg ((-2 : ℝ) * ·)
    apply Finset.sum_congr rfl
    intro f _
    exact face_skew (fun j => a (edge (f, j)).1) (fun j => b (edge (f, j)).1)
  refine ⟨shear_eq a b, ?_⟩
  rw [skew, shear_eq b a, ← neg_mul]
