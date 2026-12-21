import OMAStatements.S_mo_384321
import Mathlib

namespace OMA.S_mo_384321

open Filter Set Topology MeasureTheory
open scoped ENNReal

noncomputable section

lemma main_aux : ∀ (p : ℝ≥0∞), 1 ≤ p →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
      (l : Fin k → E →L[ℝ] ℝ) (f : E → I → ℝ),
    f 0 = 0 → (∀ x, DifferentiableAt ℝ (fun z => f z x) 0) →
    (∀ᶠ z in 𝓝 (0 : E), z ∈ corner l → f z ∈ maps p) →
    ¬ (∀ u ∈ maps p, ∃ (c : ℝ → E) (v : E), c 0 = 0 ∧
      HasDerivWithinAt c v (Set.Ici 0) 0 ∧
      ∀ᶠ s in 𝓝[≥] 0, c s ∈ corner l ∧ ∀ x, f (c s) x = s * u x) := by
  intro p hp E _ _ k l f hf0 hdiff hnear hall
  -- the derivative of `f · x` at the base point
  set A : I → (E →L[ℝ] ℝ) := fun x => fderiv ℝ (fun z => f z x) 0 with hAdef
  have hfx0 : ∀ x : I, f 0 x = 0 := fun x => by rw [hf0]; rfl
  have hAhas : ∀ x : I, HasFDerivAt (fun z => f z x) (A x) 0 := fun x => (hdiff x).hasFDerivAt
  have hud : UniqueDiffWithinAt ℝ (Set.Ici (0:ℝ)) 0 := uniqueDiffOn_Ici 0 0 (by simp)
  -- Step 1: every realizable `u` is a directional derivative.
  have key : ∀ u ∈ maps p, ∃ v : E, ∀ x : I, A x v = u x := by
    intro u hu
    obtain ⟨c, v, hc0, hcd, hev⟩ := hall u hu
    refine ⟨v, fun x => ?_⟩
    have h1 : HasDerivWithinAt (fun s => f (c s) x) (A x v) (Set.Ici 0) (0:ℝ) := by
      have hg : HasFDerivAt (fun z => f z x) (A x) (c 0) := by rw [hc0]; exact hAhas x
      exact hg.comp_hasDerivWithinAt 0 hcd
    have h1' : HasDerivWithinAt (fun s : ℝ => s * u x) (A x v) (Set.Ici 0) (0:ℝ) := by
      refine h1.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hev] with s hs using (hs.2 x).symm
      · simp [hc0, hfx0 x]
    have h2 : HasDerivWithinAt (fun s : ℝ => s * u x) (u x) (Set.Ici 0) (0:ℝ) := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (u x)).hasDerivWithinAt
    rw [← h1'.derivWithin hud]
    exact h2.derivWithin hud
  -- Step 2: the derivative kills the common kernel of the `l j`.
  have hW : ∀ z : E, (∀ j, l j z = 0) → ∀ x : I, A x z = 0 := by
    intro z hz x
    have hc : HasDerivAt (fun s : ℝ => s • z) z (0:ℝ) := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const z
    have hcomp : HasDerivAt (fun s : ℝ => f (s • z) x) (A x z) (0:ℝ) := by
      have hg : HasFDerivAt (fun w => f w x) (A x) ((fun s : ℝ => s • z) 0) := by
        simpa using hAhas x
      exact hg.comp_hasDerivAt 0 hc
    have hmin : IsLocalMin (fun s : ℝ => f (s • z) x) 0 := by
      have hcontf : Continuous (fun s : ℝ => s • z) := continuous_id.smul continuous_const
      have hcont : Filter.Tendsto (fun s : ℝ => s • z) (𝓝 (0:ℝ)) (𝓝 (0:E)) := by
        simpa using hcontf.tendsto (0:ℝ)
      filter_upwards [hcont.eventually hnear] with s hs
      have hcorner : (s • z) ∈ corner l := by
        intro j
        simp [hz j]
      have hv := ((hs hcorner).1 x).1
      simpa [hfx0 x] using hv
    simpa using hmin.hasDerivAt_eq_zero hcomp
  -- Step 3: `k + 1` independent test maps.
  set U : Fin (k+1) → (I → ℝ) := fun j x => ((x : ℝ)) ^ ((j : ℕ) + 1) / 2 with hUdef
  have hUmem : ∀ j, U j ∈ maps p := by
    intro j
    have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := by
      constructor
      simp [Real.volume_Icc]
    refine ⟨fun x => ⟨?_, ?_⟩, ⟨fun t => ((((j:ℕ) : ℝ) + 1) / 2) * t ^ (j:ℕ), ?_, ?_⟩⟩
    · have hx0 : (0:ℝ) ≤ (x:ℝ) := x.2.1
      simp only [hUdef]
      positivity
    · have hx1 : (x:ℝ) ≤ 1 := x.2.2
      have hx0 : (0:ℝ) ≤ (x:ℝ) := x.2.1
      have hle : (x:ℝ) ^ ((j:ℕ)+1) ≤ 1 := pow_le_one₀ hx0 hx1
      simp only [hUdef]
      linarith
    · refine MemLp.of_bound ?_ (((((j:ℕ) : ℝ) + 1) / 2) * 1) ?_
      · exact Continuous.aestronglyMeasurable (by fun_prop)
      · rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards with t ht
        have h0 : (0:ℝ) ≤ t := ht.1
        have h1 : t ≤ 1 := ht.2
        have hpow : t ^ (j:ℕ) ≤ 1 := pow_le_one₀ h0 h1
        have hpow0 : (0:ℝ) ≤ t ^ (j:ℕ) := pow_nonneg h0 _
        have hc0 : (0:ℝ) ≤ (((j:ℕ) : ℝ) + 1) / 2 := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith
    · intro x
      have hz : (U j) ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by simp [hUdef]
      rw [hz, intervalIntegral.integral_const_mul, integral_pow]
      have hne : (((j:ℕ) : ℝ) + 1) ≠ 0 := by positivity
      simp only [hUdef]
      field_simp
      ring
  choose V hV using fun j => key (U j) (hUmem j)
  -- `k + 1` vectors in the `k`-dimensional image of `z ↦ (l j z)` are dependent.
  have hdep : ¬ LinearIndependent ℝ (fun j : Fin (k+1) => (fun i : Fin k => l i (V j))) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp at hcard
  obtain ⟨g, hgsum, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hdep
  set z : E := ∑ j, g j • V j with hzdef
  have hzW : ∀ i, l i z = 0 := by
    intro i
    have h := congrFun hgsum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    simpa [hzdef, map_sum, map_smul, smul_eq_mul] using h
  have hzero : ∀ x : I, ∑ j, g j * U j x = 0 := by
    intro x
    have h1 : A x z = 0 := hW z hzW x
    rw [hzdef] at h1
    simpa [map_sum, map_smul, smul_eq_mul, hV] using h1
  -- A polynomial vanishing on `[0,1]` is zero.
  set Q : Polynomial ℝ := ∑ j : Fin (k+1), Polynomial.C (g j) * Polynomial.X ^ ((j:ℕ)+1)
    with hQdef
  have hroot : Set.Icc (0:ℝ) 1 ⊆ {y | Q.IsRoot y} := by
    intro y hy
    have h2 : ∑ j : Fin (k+1), g j * ((y:ℝ)^((j:ℕ)+1)/2) = 0 := by
      have := hzero ⟨y, hy⟩
      simpa [hUdef] using this
    have h3 : ∑ j : Fin (k+1), g j * ((y:ℝ)^((j:ℕ)+1)) = 0 := by
      have : (2:ℝ) * ∑ j : Fin (k+1), g j * ((y:ℝ)^((j:ℕ)+1)/2)
          = ∑ j : Fin (k+1), g j * ((y:ℝ)^((j:ℕ)+1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [← this, h2, mul_zero]
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hQdef, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact h3
  have hQ0 : Q = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot Q
      (Set.Infinite.mono hroot (Set.Icc_infinite (by norm_num)))
  have hgi : g i0 = 0 := by
    have h := congrArg (fun q : Polynomial ℝ => Polynomial.coeff q ((i0:ℕ)+1)) hQ0
    simp only [hQdef, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single i0] at h
    · simpa using h
    · intro b _ hb
      simp only [mul_ite, mul_one, mul_zero, ite_eq_right_iff]
      exact fun hh => absurd (Fin.ext (by omega : (i0:ℕ) = (b:ℕ))).symm hb
    · simp
  exact hi0 hgi

end

end OMA.S_mo_384321

theorem OMA.solution : type_of% @OMA.S_mo_384321.main := by
  exact OMA.S_mo_384321.main_aux
