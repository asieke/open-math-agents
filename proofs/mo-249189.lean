import OMAStatements.S_mo_249189

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology RealInnerProductSpace

namespace MO249189
open OMA.S_mo_249189

noncomputable def fgMap {H B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {n : ℕ} (i : H →L[ℝ] B) (u : Fin n → H) : (Fin n → ℝ) →L[ℝ] B :=
  ∑ j : Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).smulRight
          (i (u j))

theorem fgMap_apply {H B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {n : ℕ} (i : H →L[ℝ] B) (u : Fin n → H) (z : Fin n → ℝ) :
    fgMap i u z = ∑ j, z j • i (u j) := by
  simp [fgMap]

theorem fg_coe {H B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    {n : ℕ} (i : H →L[ℝ] B) (u : Fin n → H) :
    (finiteGaussian i u : Measure B) =
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (fgMap i u) := by
  have h : (finiteGaussian i u : Measure B) =
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (fun z => ∑ j, z j • i (u j)) := rfl
  rw [h]
  congr 1
  ext z
  simp [fgMap_apply]

theorem charFunDual_real_clm (μ : Measure ℝ) (M : StrongDual ℝ ℝ) :
    charFunDual μ M = charFun μ (M 1) := by
  rw [charFunDual_apply, charFun_apply_real]
  congr 1
  ext v
  have : M v = M 1 * v := by
    have h := M.map_smul v (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at h
    rw [h]; ring
  rw [this]
  push_cast
  ring_nf

theorem charFunDual_fg {H B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    {n : ℕ} (i : H →L[ℝ] B) (u : Fin n → H) (L : StrongDual ℝ B) :
    charFunDual (finiteGaussian i u : Measure B) L =
      Complex.exp (-((∑ j, (L (i (u j))) ^ 2 : ℝ) : ℂ) / 2) := by
  rw [fg_coe, charFunDual_map, charFunDual_pi]
  simp_rw [charFunDual_real_clm, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  simp only [ContinuousLinearMap.comp_apply]
  push_cast
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [fgMap_apply, Pi.single_apply]

noncomputable def sbasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Submodule ℝ H) [FiniteDimensional ℝ S] : Fin (Module.finrank ℝ S) → H :=
  fun j => ((stdOrthonormalBasis ℝ S j : S) : H)

theorem sbasis_orthonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Submodule ℝ H) [FiniteDimensional ℝ S] : Orthonormal ℝ (sbasis S) :=
  (stdOrthonormalBasis ℝ S).orthonormal.comp_linearIsometry S.subtypeₗᵢ

theorem sbasis_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Submodule ℝ H) [FiniteDimensional ℝ S] (j : Fin (Module.finrank ℝ S)) :
    sbasis S j ∈ S := (stdOrthonormalBasis ℝ S j).2

theorem span_range_sbasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Submodule ℝ H) [FiniteDimensional ℝ S] :
    Submodule.span ℝ (Set.range (sbasis S)) = S := by
  have h2 : Submodule.span ℝ (Set.range ⇑(stdOrthonormalBasis ℝ S)) = ⊤ :=
    (stdOrthonormalBasis ℝ S).toBasis.span_eq
  have h1 : Set.range (sbasis S) = Subtype.val '' Set.range (stdOrthonormalBasis ℝ S) := by
    rw [← Set.range_comp]; rfl
  rw [h1]
  exact (Submodule.span_val_image_eq_iff S _).2 h2

theorem sum_sq_sbasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Submodule ℝ H) [FiniteDimensional ℝ S] (h : H) :
    ∑ j, ⟪sbasis S j, h⟫ ^ 2 = ‖S.starProjection h‖ ^ 2 := by
  have h1 : ∀ j, ⟪sbasis S j, h⟫ =
      ⟪stdOrthonormalBasis ℝ S j, S.orthogonalProjectionOnto h⟫ := fun j =>
    (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (stdOrthonormalBasis ℝ S j) h).symm
  simp_rw [h1]
  rw [(stdOrthonormalBasis ℝ S).sum_sq_inner_right]
  rw [Submodule.starProjection_apply, Submodule.coe_norm]

theorem proj_decomp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S T : Submodule ℝ H) [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] (hST : S ≤ T) (h : H) :
    ‖T.starProjection h‖ ^ 2 = ‖S.starProjection h‖ ^ 2 + ‖(Sᗮ ⊓ T).starProjection h‖ ^ 2 := by
  have hy : T.starProjection h ∈ T := Submodule.starProjection_apply_mem T h
  have ha : S.starProjection h ∈ S := Submodule.starProjection_apply_mem S h
  have hg : (Sᗮ ⊓ T).starProjection h = T.starProjection h - S.starProjection h := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · refine Submodule.mem_inf.2 ⟨?_, T.sub_mem hy (hST ha)⟩
      refine (Submodule.mem_orthogonal' S _).2 fun u hu => ?_
      have e1 := Submodule.starProjection_inner_eq_zero (K := S) h u hu
      have e2 := Submodule.starProjection_inner_eq_zero (K := T) h u (hST hu)
      rw [inner_sub_left] at e1 e2 ⊢
      linarith
    · intro w hw
      have e2 := Submodule.starProjection_inner_eq_zero (K := T) h w hw.2
      have e3 : ⟪S.starProjection h, w⟫ = 0 := Submodule.inner_right_of_mem_orthogonal ha hw.1
      rw [inner_sub_left] at e2 ⊢
      rw [inner_sub_left]
      linarith
  have hT : T.starProjection h = S.starProjection h + (Sᗮ ⊓ T).starProjection h := by
    rw [hg]; abel
  have horth : ⟪S.starProjection h, (Sᗮ ⊓ T).starProjection h⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal ha
      (Submodule.starProjection_apply_mem (Sᗮ ⊓ T) h).1
  rw [hT, norm_add_sq_real, horth]
  ring

theorem exists_orth_complement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S T : Submodule ℝ H) [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] (hST : S ≤ T) :
    ∃ (m : ℕ) (v : Fin m → H), Orthonormal ℝ v ∧ (∀ j, v j ∈ Sᗮ) ∧
      ∀ h : H, ∑ j, ⟪sbasis T j, h⟫ ^ 2 = ∑ j, ⟪sbasis S j, h⟫ ^ 2 + ∑ j, ⟪v j, h⟫ ^ 2 := by
  refine ⟨_, sbasis (Sᗮ ⊓ T), sbasis_orthonormal _, fun j => (sbasis_mem (Sᗮ ⊓ T) j).1, ?_⟩
  intro h
  rw [sum_sq_sbasis, sum_sq_sbasis, sum_sq_sbasis, proj_decomp S T hST h]

noncomputable def rz {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (i : H →L[ℝ] B) (L : StrongDual ℝ B) : H :=
  (InnerProductSpace.toDual ℝ H).symm (L.comp i)

theorem rz_inner {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (i : H →L[ℝ] B) (L : StrongDual ℝ B) (w : H) : ⟪w, rz i L⟫ = L (i w) := by
  rw [real_inner_comm, rz, InnerProductSpace.toDual_symm_apply]
  rfl

theorem rz_norm {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (i : H →L[ℝ] B) (L : StrongDual ℝ B) : ‖rz i L‖ = ‖L.comp i‖ := by
  rw [rz, LinearIsometryEquiv.norm_map]

theorem charFunDual_fg_sbasis {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    (i : H →L[ℝ] B) (S : Submodule ℝ H) [FiniteDimensional ℝ S] (L : StrongDual ℝ B) :
    charFunDual (finiteGaussian i (sbasis S) : Measure B) L =
      Complex.exp (-((‖S.starProjection (rz i L)‖ ^ 2 : ℝ) : ℂ) / 2) := by
  rw [charFunDual_fg, ← sum_sq_sbasis]
  simp_rw [rz_inner]

theorem fg_conv {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    (i : H →L[ℝ] B) (S T : Submodule ℝ H) [FiniteDimensional ℝ S] [FiniteDimensional ℝ T]
    (hST : S ≤ T) :
    ∃ (m : ℕ) (v : Fin m → H), Orthonormal ℝ v ∧ (∀ j, v j ∈ Sᗮ) ∧
      (finiteGaussian i (sbasis T) : Measure B) =
        (finiteGaussian i (sbasis S) : Measure B) ∗ (finiteGaussian i v : Measure B) := by
  obtain ⟨m, v, hv, hvS, hsum⟩ := exists_orth_complement S T hST
  refine ⟨m, v, hv, hvS, Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  rw [charFunDual_conv, charFunDual_fg, charFunDual_fg, charFunDual_fg, ← Complex.exp_add]
  congr 1
  have h := hsum (rz i L)
  simp_rw [rz_inner] at h
  rw [h]
  push_cast
  ring

theorem conv_cthickening_compl_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    (μ ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (C : Set B) (δ : ℝ) :
    (μ ∗ ν) (Metric.cthickening δ C)ᶜ ≤ μ Cᶜ + ν {b | δ < ‖b‖} := by
  have hmeas : MeasurableSet (Metric.cthickening δ C)ᶜ :=
    Metric.isClosed_cthickening.measurableSet.compl
  rw [Measure.conv, Measure.map_apply measurable_add hmeas]
  calc (μ.prod ν) ((fun p : B × B => p.1 + p.2) ⁻¹' (Metric.cthickening δ C)ᶜ)
      ≤ (μ.prod ν) (Cᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ {b | δ < ‖b‖}) := by
        refine measure_mono fun p hp => ?_
        by_contra hcon
        simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true,
          true_and, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hcon
        apply hp
        refine Metric.closedBall_subset_cthickening hcon.1 δ ?_
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact hcon.2
    _ ≤ (μ.prod ν) (Cᶜ ×ˢ Set.univ) + (μ.prod ν) (Set.univ ×ˢ {b | δ < ‖b‖}) :=
        measure_union_le _ _
    _ = μ Cᶜ + ν {b | δ < ‖b‖} := by
        rw [Measure.prod_prod, Measure.prod_prod]
        simp

theorem tight_of_seq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    (μ : ℕ → Measure B) [∀ n, IsProbabilityMeasure (μ n)]
    (hconv : ∀ k n, k ≤ n → ∃ ν : Measure B, IsProbabilityMeasure ν ∧ μ n = μ k ∗ ν ∧
      ν {b | (2⁻¹ : ℝ) ^ k < ‖b‖} ≤ (2⁻¹ : ℝ≥0∞) ^ k) :
    IsTightMeasureSet (Set.range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hC : ∀ k : ℕ, ∃ C : Set B, IsCompact C ∧ ∀ n ≤ k, μ n Cᶜ ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have h1 : ∀ n, ∃ K : Set B, IsCompact K ∧ μ n Kᶜ ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
      intro n
      obtain ⟨K, hK, hK'⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
        (isTightMeasureSet_singleton (μ := μ n)) ((2⁻¹ : ℝ≥0∞) ^ k) (ENNReal.pow_pos (by simp) k)
      exact ⟨K, hK, hK' _ rfl⟩
    choose K hK hK' using h1
    refine ⟨⋃ n ∈ Finset.range (k + 1), K n,
      (Finset.range (k + 1)).isCompact_biUnion (fun n _ => hK n), fun n hn => ?_⟩
    refine le_trans (measure_mono ?_) (hK' n)
    exact Set.compl_subset_compl.2
      (Set.subset_biUnion_of_mem (u := K) (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
  choose C hC hC' using hC
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, 4 * (2⁻¹ : ℝ≥0∞) ^ k0 ≤ ε := by
    obtain ⟨k0, hk0⟩ := ENNReal.exists_inv_two_pow_lt (a := ε / 4) (by simp [hε.ne'])
    exact ⟨k0, ENNReal.mul_le_of_le_div' hk0.le⟩
  refine ⟨⋂ k : ℕ, Metric.cthickening ((2⁻¹ : ℝ) ^ (k0 + k)) (C (k0 + k)), ?_, ?_⟩
  · refine TotallyBounded.isCompact_of_isClosed ?_
      (isClosed_iInter fun k => Metric.isClosed_cthickening)
    refine Metric.totallyBounded_iff.2 fun δ hδ => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (2⁻¹ : ℝ) < 1)
    have hk' : (2⁻¹ : ℝ) ^ (k0 + k) < δ / 2 :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left k k0)) hk
    obtain ⟨t, ht, hCt⟩ := Metric.totallyBounded_iff.1 (hC (k0 + k)).totallyBounded (δ / 2)
      (half_pos hδ)
    refine ⟨t, ht, fun x hx => ?_⟩
    have hx' : x ∈ Metric.cthickening ((2⁻¹ : ℝ) ^ (k0 + k)) (C (k0 + k)) := Set.mem_iInter.1 hx k
    rw [(hC _).cthickening_eq_biUnion_closedBall (by positivity)] at hx'
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx'
    obtain ⟨y, hy, hcy⟩ := Set.mem_iUnion₂.1 (hCt hc)
    refine Set.mem_iUnion₂.2 ⟨y, hy, ?_⟩
    rw [Metric.mem_ball] at hcy ⊢
    rw [Metric.mem_closedBall] at hxc
    calc dist x y ≤ dist x c + dist c y := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := by linarith
      _ = δ := by ring
  · rintro _ ⟨n, rfl⟩
    rw [Set.compl_iInter]
    calc μ n (⋃ k, (Metric.cthickening ((2⁻¹ : ℝ) ^ (k0 + k)) (C (k0 + k)))ᶜ)
        ≤ ∑' k, μ n (Metric.cthickening ((2⁻¹ : ℝ) ^ (k0 + k)) (C (k0 + k)))ᶜ :=
          measure_iUnion_le _
      _ ≤ ∑' k : ℕ, 2 * (2⁻¹ : ℝ≥0∞) ^ (k0 + k) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          by_cases hnk : n ≤ k0 + k
          · calc μ n (Metric.cthickening ((2⁻¹ : ℝ) ^ (k0 + k)) (C (k0 + k)))ᶜ
                ≤ μ n (C (k0 + k))ᶜ :=
                  measure_mono (Set.compl_subset_compl.2 (Metric.self_subset_cthickening _))
              _ ≤ (2⁻¹ : ℝ≥0∞) ^ (k0 + k) := hC' _ _ hnk
              _ ≤ 2 * (2⁻¹ : ℝ≥0∞) ^ (k0 + k) := by
                  rw [two_mul]; exact le_self_add
          · obtain ⟨ν, hν, hconv', hνb⟩ := hconv (k0 + k) n (le_of_lt (not_le.1 hnk))
            rw [hconv']
            calc (μ (k0 + k) ∗ ν) (Metric.cthickening ((2⁻¹ : ℝ) ^ (k0 + k)) (C (k0 + k)))ᶜ
                ≤ μ (k0 + k) (C (k0 + k))ᶜ + ν {b | (2⁻¹ : ℝ) ^ (k0 + k) < ‖b‖} :=
                  conv_cthickening_compl_le _ _ _ _
              _ ≤ (2⁻¹ : ℝ≥0∞) ^ (k0 + k) + (2⁻¹ : ℝ≥0∞) ^ (k0 + k) :=
                  add_le_add (hC' _ _ le_rfl) hνb
              _ = 2 * (2⁻¹ : ℝ≥0∞) ^ (k0 + k) := (two_mul _).symm
      _ = 4 * (2⁻¹ : ℝ≥0∞) ^ k0 := by
          simp_rw [pow_add]
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
            ENNReal.one_sub_inv_two, inv_inv]
          ring
      _ ≤ ε := hk0

theorem charFunDual_iff {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    (i : H →L[ℝ] B) (μ : Measure B) [IsProbabilityMeasure μ] :
    (∀ ℓ : B →L[ℝ] ℝ, μ.map ℓ = gaussianReal 0 ((‖ℓ.comp i‖ ^ 2 : ℝ).toNNReal)) ↔
      ∀ L : StrongDual ℝ B,
        charFunDual μ L = Complex.exp (-((‖L.comp i‖ ^ 2 : ℝ) : ℂ) / 2) := by
  constructor
  · intro h L
    rw [charFunDual_eq_charFun_map_one, h L, charFun_gaussianReal]
    congr 1
    have hv : (((‖L.comp i‖ ^ 2 : ℝ).toNNReal : ℝ)) = ‖L.comp i‖ ^ 2 :=
      Real.coe_toNNReal _ (sq_nonneg _)
    have hv' : (((‖L.comp i‖ ^ 2 : ℝ).toNNReal : NNReal) : ℂ) = ((‖L.comp i‖ ^ 2 : ℝ) : ℂ) :=
      congrArg (fun r : ℝ => (r : ℂ)) hv
    rw [hv']
    push_cast
    ring
  · intro h ℓ
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_map_eq_charFunDual_smul, h, charFun_gaussianReal]
    congr 1
    have hv : (((‖ℓ.comp i‖ ^ 2 : ℝ).toNNReal : ℝ)) = ‖ℓ.comp i‖ ^ 2 :=
      Real.coe_toNNReal _ (sq_nonneg _)
    have hv' : (((‖ℓ.comp i‖ ^ 2 : ℝ).toNNReal : NNReal) : ℂ) = ((‖ℓ.comp i‖ ^ 2 : ℝ) : ℂ) :=
      congrArg (fun r : ℝ => (r : ℂ)) hv
    rw [hv']
    have hn : ‖(t • ℓ).comp i‖ ^ 2 = t ^ 2 * ‖ℓ.comp i‖ ^ 2 := by
      rw [ContinuousLinearMap.smul_comp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hn]
    push_cast
    ring

theorem charFunDual_clusterPt {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B]
    (seq : ℕ → ProbabilityMeasure B) (L : StrongDual ℝ B) (c : ℂ)
    (hlim : Tendsto (fun n => charFunDual (seq n : Measure B) L) atTop (𝓝 c))
    (μ : ProbabilityMeasure B) (hμ : MapClusterPt μ atTop seq) :
    charFunDual (μ : Measure B) L = c := by
  have hcont : Tendsto (fun ν : ProbabilityMeasure B => charFunDual (ν : Measure B) L) (𝓝 μ)
      (𝓝 (charFunDual (μ : Measure B) L)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 tendsto_id
      (BoundedContinuousFunction.probCharDual L)
  have h1 : MapClusterPt (charFunDual (μ : Measure B) L) atTop
      ((fun ν : ProbabilityMeasure B => charFunDual (ν : Measure B) L) ∘ seq) :=
    hμ.tendsto_comp hcont
  have h2 : ClusterPt (charFunDual (μ : Measure B) L) (𝓝 c) := ClusterPt.mono h1 hlim
  exact eq_of_nhds_neBot h2

theorem main_of_subspaces {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    (i : H →L[ℝ] B) (S : ℕ → Submodule ℝ H) [∀ n, FiniteDimensional ℝ (S n)]
    (hmono : Monotone S) (hdense : Dense (⋃ n, (S n : Set H)))
    (htail : ∀ (k m : ℕ) (v : Fin m → H), Orthonormal ℝ v → (∀ j, v j ∈ (S k)ᗮ) →
      (finiteGaussian i v : Measure B) {b | (2⁻¹ : ℝ) ^ k < ‖b‖} ≤
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ k)) :
    ∃ dim : ℕ → ℕ, ∃ basis : (n : ℕ) → (Fin (dim n) → H),
      (∀ n, Orthonormal ℝ (basis n)) ∧
      Monotone (fun n => Submodule.span ℝ (Set.range (basis n))) ∧
      Dense (⋃ n, (Submodule.span ℝ (Set.range (basis n)) : Set H)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ (m : ℕ) (v : Fin m → H), Orthonormal ℝ v →
        (∀ j k, ⟪v j, basis n k⟫ = 0) →
        (finiteGaussian i v : Measure B) {b | ε < ‖b‖} ≤ ENNReal.ofReal ε) ∧
      IsTightMeasureSet (Set.range (fun n => (finiteGaussian i (basis n) : Measure B))) ∧
      IsCompact (closure (Set.range (fun n => finiteGaussian i (basis n)))) ∧
      (∃! μ : ProbabilityMeasure B,
        ∀ ℓ : B →L[ℝ] ℝ,
          (μ : Measure B).map ℓ = gaussianReal 0 ((‖ℓ.comp i‖ ^ 2 : ℝ).toNNReal)) ∧
      (∀ μ : ProbabilityMeasure B,
        (∀ ℓ : B →L[ℝ] ℝ,
          (μ : Measure B).map ℓ = gaussianReal 0 ((‖ℓ.comp i‖ ^ 2 : ℝ).toNNReal)) →
        Tendsto (fun n => finiteGaussian i (basis n)) atTop (𝓝 μ)) := by
  -- the orthonormal bases
  have htight : IsTightMeasureSet
      (Set.range (fun n => (finiteGaussian i (sbasis (S n)) : Measure B))) := by
    refine tight_of_seq (fun n => (finiteGaussian i (sbasis (S n)) : Measure B)) ?_
    intro k n hkn
    obtain ⟨m, v, hv, hvS, heq⟩ := fg_conv i (S k) (S n) (hmono hkn)
    refine ⟨(finiteGaussian i v : Measure B), inferInstance, heq, ?_⟩
    have h := htail k m v hv hvS
    have he : ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) = (2⁻¹ : ℝ≥0∞) ^ k := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    rwa [he] at h
  have hcompact : IsCompact (closure (Set.range (fun n => finiteGaussian i (sbasis (S n))))) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    convert htight using 1
    ext ν
    constructor
    · rintro ⟨μ, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨n, rfl⟩, rfl⟩
  have hSdense : ⊤ ≤ (⨆ t, S t).topologicalClosure := by
    have h1 : Dense ((⨆ t, S t : Submodule ℝ H) : Set H) :=
      hdense.mono (Set.iUnion_subset fun n => le_iSup S n)
    exact ((Submodule.dense_iff_topologicalClosure_eq_top).1 h1).ge
  have hlim : ∀ L : StrongDual ℝ B,
      Tendsto (fun n => charFunDual (finiteGaussian i (sbasis (S n)) : Measure B) L) atTop
        (𝓝 (Complex.exp (-((‖L.comp i‖ ^ 2 : ℝ) : ℂ) / 2))) := by
    intro L
    simp_rw [charFunDual_fg_sbasis]
    have h1 : Tendsto (fun n => (S n).starProjection (rz i L)) atTop (𝓝 (rz i L)) :=
      Submodule.starProjection_tendsto_self S hmono (rz i L) hSdense
    have h2 : Tendsto (fun n => ‖(S n).starProjection (rz i L)‖ ^ 2) atTop
        (𝓝 (‖L.comp i‖ ^ 2)) := by
      rw [← rz_norm]
      exact (h1.norm).pow 2
    have hg : Continuous (fun r : ℝ => Complex.exp (-(r : ℂ) / 2)) := by fun_prop
    exact (hg.tendsto _).comp h2
  have hcl : ∀ μ : ProbabilityMeasure B,
      MapClusterPt μ atTop (fun n => finiteGaussian i (sbasis (S n))) →
      ∀ L : StrongDual ℝ B,
        charFunDual (μ : Measure B) L = Complex.exp (-((‖L.comp i‖ ^ 2 : ℝ) : ℂ) / 2) :=
    fun μ hμ L => charFunDual_clusterPt _ L _ (hlim L) μ hμ
  have huniq : ∀ μ ν : ProbabilityMeasure B,
      (∀ L : StrongDual ℝ B,
        charFunDual (μ : Measure B) L = Complex.exp (-((‖L.comp i‖ ^ 2 : ℝ) : ℂ) / 2)) →
      (∀ L : StrongDual ℝ B,
        charFunDual (ν : Measure B) L = Complex.exp (-((‖L.comp i‖ ^ 2 : ℝ) : ℂ) / 2)) →
      μ = ν := fun μ ν h1 h2 =>
    ProbabilityMeasure.toMeasure_injective
      (Measure.ext_of_charFunDual (funext fun L => by rw [h1 L, h2 L]))
  refine ⟨fun n => Module.finrank ℝ (S n), fun n => sbasis (S n),
    fun n => sbasis_orthonormal _, ?_, ?_, ?_, htight, hcompact, ?_, ?_⟩
  · simpa only [span_range_sbasis] using hmono
  · simpa only [span_range_sbasis] using hdense
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨k, fun m v hv hvb => ?_⟩
    have hvS : ∀ j, v j ∈ (S k)ᗮ := by
      intro j
      have h1 : Submodule.span ℝ (Set.range (sbasis (S k))) ≤ (ℝ ∙ v j)ᗮ :=
        Submodule.span_le.2 (by
          rintro _ ⟨l, rfl⟩
          exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hvb j l))
      rw [span_range_sbasis] at h1
      exact (Submodule.mem_orthogonal' _ _).2 fun u hu =>
        Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h1 hu)
    calc (finiteGaussian i v : Measure B) {b | ε < ‖b‖}
        ≤ (finiteGaussian i v : Measure B) {b | (2⁻¹ : ℝ) ^ k < ‖b‖} :=
          measure_mono fun b hb => lt_trans hk hb
      _ ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) := htail k m v hv hvS
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hk.le
  · obtain ⟨μ0, -, hμ0⟩ := hcompact.exists_mapClusterPt_of_frequently
      (l := atTop) (f := fun n => finiteGaussian i (sbasis (S n)))
      (Frequently.of_forall fun n => subset_closure ⟨n, rfl⟩)
    refine ⟨μ0, (charFunDual_iff i (μ0 : Measure B)).2 (hcl μ0 hμ0), fun ν hν => ?_⟩
    exact huniq ν μ0 ((charFunDual_iff i (ν : Measure B)).1 hν) (hcl μ0 hμ0)
  · intro μ hμ
    refine hcompact.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun n => subset_closure ⟨n, rfl⟩) (fun ν _ hν => ?_)
    exact huniq ν μ (hcl ν hν) ((charFunDual_iff i (μ : Measure B)).1 hμ)

end MO249189

open MO249189

theorem OMA.solution : type_of% @OMA.S_mo_249189.main := by
  intro H B _ _ _ _ _ _ _ _ _ _ i _ _ hmn
  have : SecondCountableTopology B := UniformSpace.secondCountable_of_separable B
  have hw : ∀ k : ℕ, ∃ n : ℕ, ∃ u : Fin n → H, Orthonormal ℝ u ∧
      ∀ (m : ℕ) (v : Fin m → H), Orthonormal ℝ v → (∀ j l, ⟪v j, u l⟫ = 0) →
        (OMA.S_mo_249189.finiteGaussian i v : Measure B) {b | (2⁻¹ : ℝ) ^ k < ‖b‖} ≤
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) := fun k => hmn _ (by positivity)
  choose N U _ hUtail using hw
  let S : ℕ → Submodule ℝ H := fun n =>
    Submodule.span ℝ (⋃ k ∈ Set.Iic n, (Set.range (U k) ∪ {TopologicalSpace.denseSeq H k}))
  have hSfin : ∀ n, FiniteDimensional ℝ (S n) := fun n =>
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iic n).biUnion fun k _ =>
      (Set.finite_range _).union (Set.finite_singleton _))
  have hSmono : Monotone S := fun a b hab =>
    Submodule.span_mono (Set.biUnion_subset_biUnion_left (Set.Iic_subset_Iic.2 hab))
  have hUS : ∀ k l, U k l ∈ S k := fun k l =>
    Submodule.subset_span (Set.mem_biUnion (Set.mem_Iic.2 le_rfl) (Or.inl ⟨l, rfl⟩))
  have hxS : ∀ k, TopologicalSpace.denseSeq H k ∈ S k := fun k =>
    Submodule.subset_span (Set.mem_biUnion (Set.mem_Iic.2 le_rfl) (Or.inr rfl))
  have hSdense : Dense (⋃ n, (S n : Set H)) :=
    (TopologicalSpace.denseRange_denseSeq H).mono (by
      rintro _ ⟨k, rfl⟩
      exact Set.mem_iUnion.2 ⟨k, hxS k⟩)
  exact main_of_subspaces i S hSmono hSdense fun k m v hv hvS =>
    hUtail k m v hv fun j l => Submodule.inner_left_of_mem_orthogonal (hUS k l) (hvS j)
