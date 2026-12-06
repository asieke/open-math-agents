import OMAStatements.S_mo_268475

theorem OMA.solution : type_of% @OMA.S_mo_268475.main := by
  intro k _ _ _
  refine ⟨LinearMap.proj 1, ?_, ?_⟩
  · -- the functional `f ↦ f 1` is nonzero: it sends `e₀e₁ = ![0, 1, 0]` to `1`
    intro h
    have h1 := congrArg (fun φ : (Fin 3 → k) →ₗ[k] k => φ ![0, 1, 0]) h
    simp at h1
  · intro g f f' h
    -- evaluate the functional identity at `(1,0)`, `(0,1)` and `(1,1)`
    have h0 := h ![1, 0]
    have h1 := h ![0, 1]
    have h2 := h ![1, 1]
    have hdet : (g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 1
        - (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 1 := by
      have hd := g.det_coe
      rw [Matrix.det_fin_two] at hd
      exact hd
    have two : (2 : k) = 0 := CharP.ofNat_eq_zero k 2
    simp only [OMA.S_mo_268475.quad, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    simp only [LinearMap.proj_apply]
    linear_combination h2 - h0 - h1
      + f 1 * hdet
      + (f 0 * (g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 0
          + f 2 * (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (g : Matrix (Fin 2) (Fin 2) k) 1 1
          + f 1 * (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (g : Matrix (Fin 2) (Fin 2) k) 1 0) * two
