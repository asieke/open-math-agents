import OMAStatements.S_mo_114156
import Mathlib.Topology.UrysohnsLemma

open OMA.S_mo_114156

theorem OMA.solution : type_of% @OMA.S_mo_114156.main := by
  intro 𝕜 _ X K _ _ _ _ _ _ p σ ρ hp hσ hσfree hρ hρfree h Z _ _ r hr hiso
  refine AddMonoidHomClass.isometry_of_norm r (fun g => le_antisymm ?_ ?_)
  · exact (r.le_opNorm g).trans (by nlinarith [norm_nonneg g])
  -- lower bound
  by_cases hX : Nonempty X
  swap
  · have : ‖g‖ = 0 := by
      rw [Submodule.coe_norm]
      refine le_antisymm ((ContinuousMap.norm_le _ le_rfl).2 fun x => (hX ⟨x⟩).elim) (norm_nonneg _)
    rw [this]; exact norm_nonneg _
  obtain ⟨x0, -, hx0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_norm.comp (g : C(X, 𝕜)).continuous).continuousOn
  set c : 𝕜 := (g : C(X, 𝕜)) x0 with hc
  set M : ℝ := ‖c‖ with hM
  have hgM : ‖g‖ ≤ M := by
    rw [Submodule.coe_norm]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => hx0 (Set.mem_univ x)
  have hgx : ∀ x, ‖(g : C(X, 𝕜)) x‖ ≤ M := fun x => hx0 (Set.mem_univ x)
  have hgodd : ∀ x, (g : C(X, 𝕜)) (ρ x) = - (g : C(X, 𝕜)) x := g.property
  refine hgM.trans ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- open set U
  set U : Set X := {x | ‖(g : C(X, 𝕜)) x - c‖ < ε} with hU
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hx0U : x0 ∈ U := by
    show ‖_ - c‖ < ε
    rw [hc, sub_self, norm_zero]; exact hε
  have hW : p '' Uᶜ ≠ Set.univ := by
    intro hh
    have := hp.2.2 _ hUo.isClosed_compl hh
    have : x0 ∈ Uᶜ := by rw [this]; trivial
    exact this hx0U
  obtain ⟨k, hk⟩ : ∃ k, k ∉ p '' Uᶜ := by
    by_contra hh
    exact hW (Set.eq_univ_of_forall fun k => by by_contra hk; exact hh ⟨k, hk⟩)
  have hWo : IsOpen (p '' Uᶜ)ᶜ :=
    ((hUo.isClosed_compl.isCompact).image p.continuous).isClosed.isOpen_compl
  obtain ⟨A, B, hA, hB, hkA, hkB, hAB⟩ := t2_separation (hσfree k).symm
  set V : Set K := (p '' Uᶜ)ᶜ ∩ A ∩ σ ⁻¹' B with hV
  have hVo : IsOpen V := (hWo.inter hA).inter (hB.preimage σ.continuous)
  have hkV : k ∈ V := ⟨⟨hk, hkA⟩, hkB⟩
  have hVσ : ∀ y ∈ V, σ y ∉ V := by
    intro y hy hy'
    exact Set.disjoint_left.1 hAB hy'.1.2 hy.2
  have hVU : ∀ x, p x ∈ V → x ∈ U := by
    intro x hx
    by_contra hxU
    exact hx.1.1 ⟨x, hxU, rfl⟩
  obtain ⟨f0, hf0V, hf0k, hf01⟩ := exists_continuous_zero_one_of_isClosed hVo.isClosed_compl
    (isClosed_singleton (x := k)) (Set.disjoint_singleton_right.2 (fun h => h hkV))
  have hf0 : ∀ y, f0 y ≠ 0 → y ∈ V := by
    intro y hy; by_contra hh; exact hy (hf0V hh)
  have hf0σ : ∀ y, f0 y ≠ 0 → f0 (σ y) = 0 := by
    intro y hy; exact hf0V (hVσ y (hf0 y hy))
  let F : C(K, 𝕜) := ⟨fun y => c * (((f0 y - f0 (σ y) : ℝ)) : 𝕜), by fun_prop⟩
  have hFodd : F ∈ odd 𝕜 σ := by
    intro y
    simp only [F, ContinuousMap.coe_mk, hσ y]
    push_cast; ring
  let φ : odd 𝕜 σ := ⟨F, hFodd⟩
  set ψ := pullback 𝕜 p σ ρ h φ with hψ
  have hψx : ∀ x, ((ψ : odd 𝕜 ρ) : C(X, 𝕜)) x = c * (((f0 (p x) - f0 (σ (p x)) : ℝ)) : 𝕜) :=
    fun x => rfl
  have hnormψ : ‖r ψ‖ = ‖φ‖ := by
    have := hiso.dist_eq φ 0
    simpa [dist_zero_right] using this
  have hφ : M ≤ ‖φ‖ := by
    rw [Submodule.coe_norm]
    refine le_trans ?_ ((F).norm_coe_le_norm k)
    have h1 : f0 k = 1 := hf0k rfl
    have h2 : f0 (σ k) = 0 := hf0σ k (by rw [h1]; norm_num)
    simp [F, h1, h2, hM]
  have hbound : ‖(2 : 𝕜) • ψ - g‖ ≤ M + ε := by
    rw [Submodule.coe_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    simp only [Submodule.coe_sub, Submodule.coe_smul, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, hψx, smul_eq_mul]
    have aux : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → ‖c * ((2 * t - 1 : ℝ) : 𝕜)‖ ≤ M := by
      intro t ht
      rw [norm_mul, RCLike.norm_ofReal, hM]
      have : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      nlinarith [norm_nonneg c, abs_nonneg (2 * t - 1)]
    by_cases h1 : f0 (p x) = 0
    · by_cases h2 : f0 (σ (p x)) = 0
      · rw [h1, h2]; simp only [sub_self, RCLike.ofReal_zero, mul_zero, zero_sub, norm_neg]
        linarith [hgx x]
      · have hxU : ρ x ∈ U := hVU _ (by rw [h]; exact hf0 _ h2)
        have hxU' : ‖(g : C(X, 𝕜)) (ρ x) - c‖ < ε := hxU
        rw [hgodd] at hxU'
        have e : (2 : 𝕜) * (c * (((f0 (p x) - f0 (σ (p x)) : ℝ)) : 𝕜)) - (g : C(X, 𝕜)) x
            = -(c * ((2 * f0 (σ (p x)) - 1 : ℝ) : 𝕜) + (c - -(g : C(X, 𝕜)) x)) := by
          rw [h1]; push_cast; ring
        rw [e, norm_neg]
        refine (norm_add_le _ _).trans ?_
        rw [norm_sub_rev] at hxU'
        linarith [aux _ (hf01 (σ (p x)))]
    · have hxU : ‖(g : C(X, 𝕜)) x - c‖ < ε := hVU _ (hf0 _ h1)
      have h2 := hf0σ _ h1
      have e : (2 : 𝕜) * (c * (((f0 (p x) - f0 (σ (p x)) : ℝ)) : 𝕜)) - (g : C(X, 𝕜)) x
          = c * ((2 * f0 (p x) - 1 : ℝ) : 𝕜) + (c - (g : C(X, 𝕜)) x) := by
        rw [h2]; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_sub_rev] at hxU
      linarith [aux _ (hf01 (p x))]
  have h2ψ : ‖r ((2 : 𝕜) • ψ)‖ = 2 * ‖φ‖ := by
    rw [map_smul, norm_smul, hnormψ, RCLike.norm_two]
  have htri : ‖r ((2 : 𝕜) • ψ)‖ ≤ ‖r ((2 : 𝕜) • ψ - g)‖ + ‖r g‖ := by
    have := norm_add_le (r ((2 : 𝕜) • ψ - g)) (r g)
    rwa [← map_add, sub_add_cancel] at this
  have hop : ‖r ((2 : 𝕜) • ψ - g)‖ ≤ ‖(2 : 𝕜) • ψ - g‖ :=
    (r.le_opNorm _).trans (by nlinarith [norm_nonneg ((2 : 𝕜) • ψ - g)])
  linarith
