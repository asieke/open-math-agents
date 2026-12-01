import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R2

/-! Tuples of points marked by zeros of the polynomial have singular evaluation matrices. -/

open EuclideanGeometry MvPolynomial
open scoped Classical

namespace OMA.Erdos101Sample

lemma det_of_vanishing {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F ≠ 0) (hd : F.totalDegree ≤ d)
    (p : Fin (d + 1) × Fin (d + 1) → ℝ²)
    (hp : ∀ i, eval (fun k => p i k) F = 0) :
    (Matrix.of (fun i j : Fin (d + 1) × Fin (d + 1) =>
      (p i 0) ^ j.1.val * (p i 1) ^ j.2.val)).det = 0 := by
  classical
  let I := Fin (d + 1) × Fin (d + 1)
  let m (j : I) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![j.1.val, j.2.val]
  have hm0 (j : I) : m j 0 = j.1.val := rfl
  have hm1 (j : I) : m j 1 = j.2.val := rfl
  have hinj : Function.Injective m := by
    intro a b hab
    exact Prod.ext (Fin.ext (congrArg (fun e : Fin 2 →₀ ℕ => e 0) hab))
      (Fin.ext (congrArg (fun e : Fin 2 →₀ ℕ => e 1) hab))
  have hsub : F.support ⊆ Finset.univ.image m := by
    intro e he
    have hbound (k : Fin 2) : e k < d + 1 :=
      Nat.lt_succ_of_le (((monomial_le_degreeOf k he).trans (degreeOf_le_totalDegree F k)).trans hd)
    let j : I := (⟨e 0, hbound 0⟩, ⟨e 1, hbound 1⟩)
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
    ext k
    fin_cases k <;> rfl
  let v (j : I) : ℝ := F.coeff (m j)
  have hv : v ≠ 0 := by
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hF
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hsub he)
    intro hv0
    exact MvPolynomial.mem_support_iff.mp he (congrFun hv0 j)
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv, ?_⟩
  funext i
  change (∑ j : I, (p i 0) ^ j.1.val * (p i 1) ^ j.2.val * v j) = 0
  let term (e : Fin 2 →₀ ℕ) := F.coeff e * ((p i 0) ^ e 0 * (p i 1) ^ e 1)
  calc
    _ = ∑ j : I, term (m j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [term, hm0, hm1, v, mul_comm (F.coeff (m j))]
    _ = ∑ e ∈ Finset.univ.image m, term e := (Finset.sum_image hinj.injOn).symm
    _ = ∑ e ∈ F.support, term e := by
      apply (Finset.sum_subset hsub ?_).symm
      intro e _ he
      simp [term, MvPolynomial.notMem_support_iff.mp he]
    _ = eval (fun k => p i k) F := by
      simp only [eval_eq', Fin.prod_univ_two, term]
    _ = 0 := hp i

end OMA.Erdos101Sample

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R2.H3 := by
  classical
  intro d ε c hε hc
  let s := d + 1
  let I := Fin s × Fin s
  refine ⟨(c * ε) ^ (s * s), pow_pos (mul_pos hc hε) _, ?_⟩
  intro U Q T f F hfour hf hF hd hz
  let Z := T.filter (fun a => eval (fun k => a k) F = 0)
  let G := Q.filter (fun q => f q ∈ Z)
  have hQnat : Q.card ≤ U.card * U.card :=
    OMA.R_Erdos101_erdos_101_R6_H2_R2.dual_card_le_sq (fun q hq => by rw [hfour q hq]; decide)
  have hQ : (Q.card : ℝ) ≤ (U.card : ℝ) * U.card := by exact_mod_cast hQnat
  have hG : c * ε * Q.card ≤ (G.card : ℝ) := by
    calc
      c * ε * Q.card ≤ c * ε * ((U.card : ℝ) * U.card) :=
        mul_le_mul_of_nonneg_left hQ (mul_pos hc hε).le
      _ = (c * U.card) * (ε * U.card) := by ring
      _ ≤ (Z.card : ℝ) * (ε * U.card) :=
        mul_le_mul_of_nonneg_right hz (by positivity)
      _ = ∑ _a ∈ Z, ε * U.card := by simp
      _ ≤ ∑ a ∈ Z, ((Q.filter (fun q => f q = a)).card : ℝ) := by
        exact Finset.sum_le_sum fun a ha => hf a (Finset.mem_filter.mp ha).1
      _ = G.card := by
        exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter Q Z f
  let sing := Finset.univ.filter (fun t : I → {q // q ∈ Q} =>
    (Matrix.of (fun i j : I => (f (t i).val 0) ^ j.1.val * (f (t i).val 1) ^ j.2.val)).det = 0)
  let liftSample (t : I → {q // q ∈ G}) : I → {q // q ∈ Q} :=
    fun i => ⟨(t i).val, (Finset.mem_filter.mp (t i).property).1⟩
  have hsing (t : I → {q // q ∈ G}) : liftSample t ∈ sing := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, OMA.Erdos101Sample.det_of_vanishing hF hd
      (fun i => f (t i).val) ?_⟩
    intro i
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (t i).property).2).2
  let g (t : I → {q // q ∈ G}) : {t // t ∈ sing} := ⟨liftSample t, hsing t⟩
  have hg : Function.Injective g := by
    intro t u h
    funext i
    exact Subtype.ext (congrArg (fun w : {t // t ∈ sing} => (w.val i).val) h)
  have hcard : G.card ^ (s * s) ≤ sing.card := by
    simpa [I, Fintype.card_fun] using Fintype.card_le_of_injective g hg
  change (c * ε) ^ (s * s) * (Q.card : ℝ) ^ (s * s) ≤ (sing.card : ℝ)
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hG _).trans (by exact_mod_cast hcard)
