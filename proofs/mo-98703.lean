import OMAStatements.S_mo_98703

namespace OMAmo98703

theorem farkasAux {V ι : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq ι]
    (a : ι → V →ₗ[ℝ] ℝ) (Z : Finset ι) :
    ∀ (M : Submodule ℝ V) (g : V →ₗ[ℝ] ℝ), (∀ H ∈ M, (∀ z ∈ Z, 0 ≤ a z H) → g H ≤ 0) →
    ∃ μ : ι → ℝ, (∀ z, 0 ≤ μ z) ∧ ∀ H ∈ M, g H + ∑ z ∈ Z, μ z * a z H = 0 := by
  induction Z using Finset.induction_on with
  | empty =>
    intro M g hg
    refine ⟨0, fun _ => le_rfl, fun H hH => ?_⟩
    have h1 := hg H hH (by simp)
    have h2 := hg (-H) (M.neg_mem hH) (by simp)
    simp at h2 ⊢
    linarith
  | insert z0 Z hz0 ih =>
    intro M g hg
    by_cases hc : ∀ H ∈ M, (∀ z ∈ Z, 0 ≤ a z H) → g H ≤ 0
    · obtain ⟨μ, hμ0, hμ⟩ := ih M g hc
      refine ⟨Function.update μ z0 0, ?_, ?_⟩
      · intro z
        by_cases hz : z = z0
        · subst hz; simp
        · simp [Function.update_of_ne hz, hμ0]
      · intro H hH
        rw [Finset.sum_insert hz0]
        rw [Finset.sum_congr rfl (fun z hz => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hz hz0)])]
        simpa using hμ H hH
    · push Not at hc
      obtain ⟨H0, hH0M, hH0Z, hgH0⟩ := hc
      have ha0 : a z0 H0 < 0 := by
        by_contra hge
        push Not at hge
        have := hg H0 hH0M (by
          intro z hz
          rw [Finset.mem_insert] at hz
          rcases hz with rfl | hz
          · exact hge
          · exact hH0Z z hz)
        linarith
      obtain ⟨μ, hμ0, hμ⟩ := ih (M ⊓ LinearMap.ker (a z0)) g (by
        intro H hH hZ
        have hH' := Submodule.mem_inf.1 hH
        apply hg H hH'.1
        intro z hz
        rw [Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · rw [LinearMap.mem_ker.1 hH'.2]
        · exact hZ z hz)
      set S0 := ∑ z ∈ Z, μ z * a z H0 with hS0
      have hS0nn : 0 ≤ S0 := Finset.sum_nonneg (fun z hz => mul_nonneg (hμ0 z) (hH0Z z hz))
      set s := (g H0 + S0) / a z0 H0 with hs
      have hsneg : s < 0 := div_neg_of_pos_of_neg (by linarith) ha0
      refine ⟨Function.update μ z0 (-s), ?_, ?_⟩
      · intro z
        by_cases hz : z = z0
        · subst hz; simp; linarith
        · simp [Function.update_of_ne hz, hμ0]
      · intro H hH
        rw [Finset.sum_insert hz0]
        rw [Finset.sum_congr rfl (fun z hz => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hz hz0)])]
        simp only [Function.update_self]
        set k := a z0 H / a z0 H0 with hk
        have hmem : H - k • H0 ∈ M ⊓ LinearMap.ker (a z0) := by
          refine Submodule.mem_inf.2 ⟨M.sub_mem hH (M.smul_mem _ hH0M), ?_⟩
          rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hk,
            div_mul_cancel₀ _ ha0.ne, sub_self]
        have h1 := hμ _ hmem
        simp only [map_sub, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib] at h1
        have h2 : ∑ z ∈ Z, μ z * (k * a z H0) = k * S0 := by
          rw [hS0, Finset.mul_sum]; exact Finset.sum_congr rfl (fun z _ => by ring)
        rw [h2] at h1
        have h3 : k * (g H0 + S0) = s * a z0 H := by
          have hne := ha0.ne
          rw [hk, hs]; field_simp
        linarith


open OMA.S_mo_98703

theorem lik_eq {n : ℕ} (c D : Matrix (Fin n) (Fin n) ℝ) :
    emissionLikelihood c D = ∏ i, ∏ j, D i j ^ c i j := rfl

theorem suffKKT {n : ℕ} (c E D : Matrix (Fin n) (Fin n) ℝ)
    (hE : E ∈ doublyStochastic ℝ (Fin n)) (hD : D ∈ doublyStochastic ℝ (Fin n))
    (α β : Fin n → ℝ) (h : ∀ i j, 0 ≤ α i + β j ∧ c i j = E i j * (α i + β j)) :
    emissionLikelihood c D ≤ emissionLikelihood c E := by
  rw [mem_doublyStochastic_iff_sum] at hE hD
  obtain ⟨hE0, hEr, hEc⟩ := hE
  obtain ⟨hD0, hDr, hDc⟩ := hD
  have pw : ∀ i j, D i j ^ c i j ≤ E i j ^ c i j * Real.exp ((α i + β j) * (D i j - E i j)) := by
    intro i j
    obtain ⟨hw, hcw⟩ := h i j
    by_cases hc0 : c i j = 0
    · rw [hc0, Real.rpow_zero, Real.rpow_zero, one_mul]
      apply Real.one_le_exp
      have : E i j * (α i + β j) = 0 := by rw [← hcw, hc0]
      nlinarith [mul_nonneg (hD0 i j) hw]
    · by_cases hDz : D i j = 0
      · rw [hDz, Real.zero_rpow hc0]
        exact mul_nonneg (Real.rpow_nonneg (hE0 i j) _) (Real.exp_pos _).le
      · have hDp : 0 < D i j := lt_of_le_of_ne (hD0 i j) (Ne.symm hDz)
        have hEp : 0 < E i j := by
          rcases lt_or_eq_of_le (hE0 i j) with h' | h'
          · exact h'
          · exfalso; apply hc0; rw [hcw, ← h', zero_mul]
        have hsplit : D i j = E i j * (D i j / E i j) := by field_simp
        rw [hsplit, Real.mul_rpow (hE0 i j) (div_pos hDp hEp).le, ← hsplit]
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hE0 i j) _)
        rw [Real.rpow_def_of_pos (div_pos hDp hEp), Real.exp_le_exp]
        have hl := Real.log_le_sub_one_of_pos (div_pos hDp hEp)
        have hcpos : 0 ≤ c i j := by rw [hcw]; exact mul_nonneg hEp.le hw
        calc Real.log (D i j / E i j) * c i j ≤ (D i j / E i j - 1) * c i j :=
              mul_le_mul_of_nonneg_right hl hcpos
          _ = (α i + β j) * (D i j - E i j) := by
              rw [hcw]; field_simp
  have hsum : ∑ i, ∑ j, (α i + β j) * (D i j - E i j) = 0 := by
    have e1 : ∀ i, ∑ j, α i * (D i j - E i j) = 0 := by
      intro i; rw [← Finset.mul_sum, Finset.sum_sub_distrib, hDr, hEr]; ring
    have e2 : ∀ j, ∑ i, β j * (D i j - E i j) = 0 := by
      intro j; rw [← Finset.mul_sum, Finset.sum_sub_distrib, hDc, hEc]; ring
    simp only [add_mul, Finset.sum_add_distrib, e1, zero_add]
    rw [Finset.sum_comm]
    simp [e2]
  rw [lik_eq, lik_eq]
  calc ∏ i, ∏ j, D i j ^ c i j
      ≤ ∏ i, ∏ j, (E i j ^ c i j * Real.exp ((α i + β j) * (D i j - E i j))) := by
        apply Finset.prod_le_prod (fun i _ => Finset.prod_nonneg
          (fun j _ => Real.rpow_nonneg (hD0 i j) _))
        intro i _
        exact Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (hD0 i j) _) (fun j _ => pw i j)
    _ = (∏ i, ∏ j, E i j ^ c i j) *
          Real.exp (∑ i, ∑ j, (α i + β j) * (D i j - E i j)) := by
        simp only [Finset.prod_mul_distrib, Real.exp_sum]
    _ = ∏ i, ∏ j, E i j ^ c i j := by rw [hsum, Real.exp_zero, mul_one]

theorem isCompact_ds (n : ℕ) :
    IsCompact (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have hK : IsCompact (Set.univ.pi (fun _ : Fin n => Set.univ.pi (fun _ : Fin n => Set.Icc (0:ℝ) 1))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  apply hK.of_isClosed_subset
  · have hset : (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) =
        (⋂ i, ⋂ j, {M : Matrix (Fin n) (Fin n) ℝ | 0 ≤ M i j}) ∩
        ((⋂ i, {M : Matrix (Fin n) (Fin n) ℝ | ∑ j, M i j = 1}) ∩
         (⋂ j, {M : Matrix (Fin n) (Fin n) ℝ | ∑ i, M i j = 1})) := by
      ext M
      simp only [SetLike.mem_coe, mem_doublyStochastic_iff_sum, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    have hel : ∀ i j, Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) :=
      fun i j => continuous_id.matrix_elem i j
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (hel i j)) (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun i => isClosed_eq
        (continuous_finsetSum _ (fun j _ => hel i j)) continuous_const
    · exact isClosed_iInter fun j => isClosed_eq
        (continuous_finsetSum _ (fun i _ => hel i j)) continuous_const
  · intro M hM
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i j
    exact ⟨nonneg_of_mem_doublyStochastic hM, le_one_of_mem_doublyStochastic hM⟩

theorem existsMax {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hc : ∀ i j, 0 ≤ c i j) :
    ∃ E ∈ doublyStochastic ℝ (Fin n), ∀ D ∈ doublyStochastic ℝ (Fin n),
      emissionLikelihood c D ≤ emissionLikelihood c E := by
  have hcont : Continuous (fun D : Matrix (Fin n) (Fin n) ℝ => emissionLikelihood c D) := by
    simp only [lik_eq]
    exact continuous_finsetProd _ (fun i _ => continuous_finsetProd _ (fun j _ =>
      (Real.continuous_rpow_const (hc i j)).comp (continuous_id.matrix_elem i j)))
  obtain ⟨E, hE, hmax⟩ := (isCompact_ds n).exists_isMaxOn
    ⟨1, (doublyStochastic ℝ (Fin n)).one_mem⟩ hcont.continuousOn
  exact ⟨E, hE, fun D hD => isMaxOn_iff.1 hmax D hD⟩


def entryLM {n : ℕ} (z : Fin n × Fin n) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun := fun H => H z.1 z.2
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem entryLM_apply {n : ℕ} (z : Fin n × Fin n) (H : Matrix (Fin n) (Fin n) ℝ) :
    entryLM z H = H z.1 z.2 := rfl

def pairLM {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun := fun H => ∑ i, ∑ j, W i j * H i j
  map_add' := by
    intro x y
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def zeroSums (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {H | (∀ i, ∑ j, H i j = 0) ∧ ∀ j, ∑ i, H i j = 0}
  add_mem' := by
    intro x y hx hy
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp only [Matrix.add_apply, Finset.sum_add_distrib, hx.1 i, hy.1 i, add_zero]
    · simp only [Matrix.add_apply, Finset.sum_add_distrib, hx.2 j, hy.2 j, add_zero]
  zero_mem' := by
    refine ⟨fun i => ?_, fun j => ?_⟩ <;> simp
  smul_mem' := by
    intro r x hx
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx.1 i, mul_zero]
    · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx.2 j, mul_zero]

theorem firstOrder {n : ℕ} (c E : Matrix (Fin n) (Fin n) ℝ) (hc : ∀ i j, 0 ≤ c i j)
    (hE : E ∈ doublyStochastic ℝ (Fin n))
    (hmax : ∀ D ∈ doublyStochastic ℝ (Fin n), emissionLikelihood c D ≤ emissionLikelihood c E)
    (hpos : 0 < emissionLikelihood c E)
    (hcE : ∀ i j, E i j = 0 → c i j = 0)
    (H : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ j, H i j = 0) (hcl : ∀ j, ∑ i, H i j = 0)
    (hz : ∀ i j, E i j = 0 → 0 ≤ H i j) :
    ∑ i, ∑ j, c i j / E i j * H i j ≤ 0 := by
  have hE' := (mem_doublyStochastic_iff_sum).1 hE
  obtain ⟨hE0, hEr, hEc⟩ := hE'
  by_contra hgt
  push Not at hgt
  set h : Fin n → Fin n → ℝ := fun i j => H i j / E i j with hh
  set φ : ℝ → ℝ := fun t => ∑ i, ∑ j, c i j * h i j / (1 + t * h i j) with hφ
  have hφ0 : φ 0 = ∑ i, ∑ j, c i j / E i j * H i j := by
    simp only [hφ, hh, zero_mul, add_zero, div_one]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcont : ContinuousAt φ 0 := by
    simp only [hφ]
    show Filter.Tendsto _ _ _
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact ContinuousAt.div continuousAt_const (by fun_prop) (by simp)
  have ev1 : ∀ᶠ t in nhds (0:ℝ), 0 < φ t :=
    hcont.eventually (lt_mem_nhds (by rw [hφ0]; exact hgt))
  have ev2 : ∀ᶠ t in nhds (0:ℝ), ∀ i j, 0 < 1 + t * h i j := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have : ContinuousAt (fun t : ℝ => 1 + t * h i j) 0 := by fun_prop
    exact this.eventually (lt_mem_nhds (by simp))
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ :=
    (((ev1.and ev2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0))).exists
  have htpos : (0:ℝ) < t := ht
  set D : Matrix (Fin n) (Fin n) ℝ := E + t • H with hDdef
  have hDapp : ∀ i j, D i j = E i j + t * H i j := fun i j => by
    simp [hDdef, Matrix.add_apply, Matrix.smul_apply]
  have hDsplit : ∀ i j, E i j ≠ 0 → D i j = E i j * (1 + t * h i j) := by
    intro i j hne
    rw [hDapp, hh]
    field_simp
  have hD : D ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · by_cases he : E i j = 0
      · rw [hDapp, he, zero_add]; exact mul_nonneg htpos.le (hz i j he)
      · rw [hDsplit i j he]
        exact mul_nonneg (hE0 i j) (h2 i j).le
    · simp only [hDapp, Finset.sum_add_distrib, ← Finset.mul_sum, hEr, hr, mul_zero, add_zero]
    · simp only [hDapp, Finset.sum_add_distrib, ← Finset.mul_sum, hEc, hcl, mul_zero, add_zero]
  have pw : ∀ i j, D i j ^ c i j = E i j ^ c i j * (1 + t * h i j) ^ c i j := by
    intro i j
    by_cases hc0 : c i j = 0
    · simp [hc0]
    · have he : E i j ≠ 0 := fun he => hc0 (hcE i j he)
      rw [hDsplit i j he, Real.mul_rpow (hE0 i j) (h2 i j).le]
  have hP : 1 < ∏ i, ∏ j, (1 + t * h i j) ^ c i j := by
    have hexp : ∏ i, ∏ j, (1 + t * h i j) ^ c i j =
        Real.exp (∑ i, ∑ j, Real.log (1 + t * h i j) * c i j) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun j _ => Real.rpow_def_of_pos (h2 i j) _
    rw [hexp, Real.one_lt_exp_iff]
    have hlow : t * φ t ≤ ∑ i, ∑ j, Real.log (1 + t * h i j) * c i j := by
      simp only [hφ, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hl := Real.one_sub_inv_le_log_of_pos (h2 i j)
      have hne : 1 + t * h i j ≠ 0 := (h2 i j).ne'
      calc t * (c i j * h i j / (1 + t * h i j))
          = (1 - (1 + t * h i j)⁻¹) * c i j := by field_simp; ring
        _ ≤ Real.log (1 + t * h i j) * c i j := mul_le_mul_of_nonneg_right hl (hc i j)
    have : 0 < t * φ t := mul_pos htpos h1
    linarith
  have hLD : emissionLikelihood c D = emissionLikelihood c E * ∏ i, ∏ j, (1 + t * h i j) ^ c i j := by
    rw [lik_eq, lik_eq]
    simp only [pw, Finset.prod_mul_distrib]
  have := hmax D hD
  rw [hLD] at this
  nlinarith

theorem necKKT {n : ℕ} (c E : Matrix (Fin n) (Fin n) ℝ) (hc : ∀ i j, 0 ≤ c i j)
    (hE : E ∈ doublyStochastic ℝ (Fin n))
    (hmax : ∀ D ∈ doublyStochastic ℝ (Fin n), emissionLikelihood c D ≤ emissionLikelihood c E) :
    ∃ α β : Fin n → ℝ, ∀ i j, 0 ≤ α i + β j ∧ c i j = E i j * (α i + β j) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨0, 0, fun i => Fin.elim0 i⟩
  have hE0 : ∀ i j, 0 ≤ E i j := fun i j => nonneg_of_mem_doublyStochastic hE
  -- positivity of the likelihood
  set U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (n:ℝ)⁻¹ with hU
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hUds : U ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · simp [hU]
    · simp [hU, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; field_simp
    · simp [hU, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; field_simp
  have hUpos : 0 < emissionLikelihood c U := by
    rw [lik_eq]
    apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j _
    apply Real.rpow_pos_of_pos
    simp [hU]; exact_mod_cast hn
  have hpos : 0 < emissionLikelihood c E := lt_of_lt_of_le hUpos (hmax U hUds)
  have hcE : ∀ i j, E i j = 0 → c i j = 0 := by
    intro i j he
    by_contra hc0
    have : emissionLikelihood c E = 0 := by
      rw [lik_eq]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [he, Real.zero_rpow hc0]))
    linarith
  -- Farkas
  set W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => c i j / E i j with hW
  obtain ⟨μ, hμ0, hμ⟩ := farkasAux (entryLM (n := n))
    (Finset.univ.filter (fun z : Fin n × Fin n => E z.1 z.2 = 0)) (zeroSums n) (pairLM W) (by
      intro H hH hZ
      have := firstOrder c E hc hE hmax hpos hcE H hH.1 hH.2 (fun i j he =>
        hZ (i, j) (by simp [he]))
      simpa [pairLM, hW] using this)
  set G : Fin n → Fin n → ℝ := fun i j => c i j / E i j + if E i j = 0 then μ (i, j) else 0
    with hG
  have hGorth : ∀ H ∈ zeroSums n, ∑ i, ∑ j, G i j * H i j = 0 := by
    intro H hH
    have h1 := hμ H hH
    rw [Finset.sum_filter, Fintype.sum_prod_type] at h1
    simp only [pairLM, entryLM_apply, LinearMap.coe_mk, AddHom.coe_mk, hW, Matrix.of_apply] at h1
    rw [← Finset.sum_add_distrib] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hG]
    split_ifs <;> ring
  set i0 : Fin n := ⟨0, hn⟩
  have key : ∀ i j, G i j = G i i0 + (G i0 j - G i0 i0) := by
    intro i j
    set u : Fin n → ℝ := fun a => (if a = i then 1 else 0) - (if a = i0 then 1 else 0) with hu
    set v : Fin n → ℝ := fun b => (if b = j then 1 else 0) - (if b = i0 then 1 else 0) with hv
    have hmem : (Matrix.of fun a b => u a * v b) ∈ zeroSums n := by
      refine ⟨fun a => ?_, fun b => ?_⟩
      · simp only [Matrix.of_apply, ← Finset.mul_sum, hv, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self, mul_zero]
      · simp only [Matrix.of_apply, ← Finset.sum_mul, hu, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self, zero_mul]
    have h0 := hGorth _ hmem
    simp only [Matrix.of_apply, hu, hv, mul_sub, mul_ite, mul_one,
      mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h0
    linarith
  refine ⟨fun i => G i i0, fun j => G i0 j - G i0 i0, fun i j => ?_⟩
  rw [← key i j]
  by_cases he : E i j = 0
  · have hG' : G i j = μ (i, j) := by simp [hG, he]
    rw [hG', he, hcE i j he, zero_mul]
    exact ⟨hμ0 _, rfl⟩
  · have hG' : G i j = c i j / E i j := by simp [hG, he]
    rw [hG']
    refine ⟨div_nonneg (hc i j) (hE0 i j), ?_⟩
    field_simp

end OMAmo98703

theorem OMA.solution : type_of% @OMA.S_mo_98703.main := by
  intro n c hc
  refine ⟨OMAmo98703.existsMax c hc, fun E hE => ⟨fun hmax => OMAmo98703.necKKT c E hc hE hmax, ?_⟩⟩
  rintro ⟨α, β, h⟩ D hD
  exact OMAmo98703.suffKKT c E D hE hD α β h
