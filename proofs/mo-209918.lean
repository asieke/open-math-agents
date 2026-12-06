import OMAStatements.S_mo_209918

open scoped InnerProductSpace ComplexConjugate

namespace OMA.S_mo_209918

noncomputable def minorD {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (n : ℕ)
    (A : H →L[ℂ] H) (x y : Fin (n+1) → H) : ℂ :=
  Matrix.det (Matrix.of fun i j => (inner ℂ (y i) (A (x j)) : ℂ))

lemma minorD_eq_zero_of_finrank {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (A : H →L[ℂ] H) [FiniteDimensional ℂ (LinearMap.range (A : H →ₗ[ℂ] H))]
    (h : Module.finrank ℂ (LinearMap.range (A : H →ₗ[ℂ] H)) ≤ n) (x y : Fin (n+1) → H) :
    minorD n A x y = 0 := by
  classical
  unfold minorD
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  let v : Fin (n+1) → LinearMap.range (A : H →ₗ[ℂ] H) := fun j => ⟨A (x j), ⟨x j, rfl⟩⟩
  have hdep : ¬ LinearIndependent ℂ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hc, i, hi⟩ := hdep
  refine ⟨c, fun h0 => hi (by simp [h0]), ?_⟩
  ext k
  have : ∑ j, c j • A (x j) = 0 := by
    have := congrArg Subtype.val hc
    simpa [v] using this
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  have h2 := congrArg (fun w => (inner ℂ (y k) w : ℂ)) this
  simp only [inner_sum, inner_smul_right, inner_zero_right] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma exists_minorD_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (A : H →L[ℂ] H) [FiniteDimensional ℂ (LinearMap.range (A : H →ₗ[ℂ] H))]
    (h : n < Module.finrank ℂ (LinearMap.range (A : H →ₗ[ℂ] H))) :
    ∃ x y : Fin (n+1) → H, minorD n A x y ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ℂ)
    (M := LinearMap.range (A : H →ₗ[ℂ] H)) (n := n+1) h
  have hv' : LinearIndependent ℂ (fun j => ((v j : LinearMap.range (A : H →ₗ[ℂ] H)) : H)) :=
    hv.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have hx : ∀ j, ∃ w, A w = (v j : H) := fun j => (v j).2
  choose x hx using hx
  refine ⟨x, fun j => (v j : H), ?_⟩
  have := Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℂ)
    (v := fun j => ((v j : LinearMap.range (A : H →ₗ[ℂ] H)) : H)) |>.mpr hv'
  have heq : (Matrix.of fun i j => (inner ℂ ((v i : H)) (A (x j)) : ℂ)) =
      Matrix.gram ℂ (fun j => ((v j : LinearMap.range (A : H →ₗ[ℂ] H)) : H)) := by
    ext i j
    simp [Matrix.gram, hx]
  unfold minorD
  rw [heq]
  exact this

lemma analytic_minorD {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (W : ℂ → (H →L[ℂ] H)) (U : Set ℂ) (hW : AnalyticOnNhd ℂ W U)
    (x y : Fin (n+1) → H) :
    AnalyticOnNhd ℂ (fun z => minorD n (W z) x y) U := by
  classical
  have hent : ∀ i j, AnalyticOnNhd ℂ (fun z => (inner ℂ (y i) (W z (x j)) : ℂ)) U := by
    intro i j
    let L : (H →L[ℂ] H) →L[ℂ] ℂ :=
      (innerSL ℂ (y i)).comp (ContinuousLinearMap.apply ℂ H (x j))
    intro z hz
    exact (L.analyticAt (W z)).comp (hW z hz)
  unfold minorD
  simp only [Matrix.det_apply, Matrix.of_apply]
  refine Finset.analyticOnNhd_fun_sum _ fun σ _ => ?_
  have hp : AnalyticOnNhd ℂ (fun z => ∏ i, (inner ℂ (y (σ i)) (W z (x i)) : ℂ)) U :=
    Finset.analyticOnNhd_fun_prod _ fun i _ => hent (σ i) i
  intro z hz
  have := (analyticAt_const (v := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ))).fun_mul (hp z hz)
  simpa [Units.smul_def] using this

theorem key : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : Set ℂ) (W : ℂ → (H →L[ℂ] H)),
    IsOpen U → IsPreconnected U → AnalyticOnNhd ℂ W U →
    (∀ z ∈ U, FiniteDimensional ℂ (LinearMap.range (W z : H →ₗ[ℂ] H))) →
    ∃ N : ℕ, ∀ z ∈ U, Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)) ≤ N := by
  intro H _ _ _ U W hUo hUc hW hfin
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  have : Nonempty U := hne.to_subtype
  have : LocallyCompactSpace U := hUo.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let S : ℕ → Set U := fun n => {z | ∀ x y : Fin (n+1) → H, minorD n (W z) x y = 0}
  have hclosed : ∀ n, IsClosed (S n) := by
    intro n
    have : S n = ⋂ (p : (Fin (n+1) → H) × (Fin (n+1) → H)),
        {z : U | minorD n (W z) p.1 p.2 = 0} := by
      ext z; simp [S]
    rw [this]
    refine isClosed_iInter fun p => ?_
    have hc : Continuous (fun z : U => minorD n (W z) p.1 p.2) :=
      ((analytic_minorD n W U hW p.1 p.2).continuousOn).comp_continuous
        continuous_subtype_val (fun z => z.2)
    exact isClosed_eq hc continuous_const
  have hcover : ⋃ n, S n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    rw [Set.mem_iUnion]
    have := hfin z z.2
    exact ⟨Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)),
      fun x y => minorD_eq_zero_of_finrank _ _ le_rfl x y⟩
  obtain ⟨n, z₀, hz₀⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  refine ⟨n, fun z hz => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have := hfin z hz
  obtain ⟨x, y, hxy⟩ := exists_minorD_ne_zero n (W z) hlt
  apply hxy
  -- interior of S n in U gives a neighborhood in ℂ
  have hmem : (S n) ∈ nhds z₀ := mem_interior_iff_mem_nhds.mp hz₀
  have hev : ∀ᶠ w in nhds (z₀ : ℂ), minorD n (W w) x y = 0 := by
    have h1 : ∀ᶠ w : U in nhds z₀, minorD n (W w) x y = 0 := by
      filter_upwards [hmem] with w hw using hw x y
    have h2 : nhds (z₀ : ℂ) = Filter.map Subtype.val (nhds z₀) := by
      rw [(hUo.isOpenEmbedding_subtypeVal).map_nhds_eq]
    rw [h2, Filter.eventually_map]
    exact h1
  have := (analytic_minorD n W U hW x y).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc
    z₀.2 hev
  exact this hz

end OMA.S_mo_209918

theorem OMA.solution : type_of% @OMA.S_mo_209918.main := by
  exact OMA.S_mo_209918.key
