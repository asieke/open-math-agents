import OMAStatements.S_arxiv_2010_02981

open MeasureTheory Set OMA.S_arxiv_2010_02981

lemma stepB (γ : ℝ) (d : ℕ) (hd : 0 < d) :
    ∫ r in Ioi (0:ℝ), r ^ (d - 1) * negativeMoment γ (r ^ 2) =
      (1/2) * ∫ u in Ioi (0:ℝ), u ^ ((d:ℝ) / 2 - 1) * negativeMoment γ u := by
  have h := integral_comp_rpow_Ioi (fun u : ℝ => u ^ ((d:ℝ) / 2 - 1) * negativeMoment γ u)
    (p := 2) two_ne_zero
  rw [← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x (hx : 0 < x) => ?_)
  simp only [smul_eq_mul]
  have e1 : x ^ (2:ℝ) = x ^ (2:ℕ) := by exact_mod_cast Real.rpow_natCast x 2
  rw [e1]
  have e2 : (x ^ (2:ℕ)) ^ ((d:ℝ) / 2 - 1) = x ^ ((d:ℝ) - 2) := by
    rw [← e1, ← Real.rpow_mul hx.le]; ring_nf
  have e3 : x ^ (d - 1) = x ^ ((2:ℝ) - 1) * x ^ ((d:ℝ) - 2) := by
    rw [← Real.rpow_add hx, ← Real.rpow_natCast]; congr 1
    rw [Nat.cast_sub hd]; push_cast; ring
  rw [e2, e3]; norm_num; ring

lemma stepA (γ : ℝ) (d : ℕ) (hd : 0 < d) :
    ∫ p : EuclideanSpace ℝ (Fin d), negativeMoment γ (‖p‖ ^ 2) =
      d * (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1)) *
        ∫ r in Ioi (0:ℝ), r ^ (d - 1) * negativeMoment γ (r ^ 2) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [integral_fun_norm_addHaar volume (fun r => negativeMoment γ (r ^ 2))]
  rw [finrank_euclideanSpace_fin, Measure.real, EuclideanSpace.volume_ball]
  simp only [nsmul_eq_mul, smul_eq_mul, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

lemma stepC (γ a : ℝ) (hγ : 0 ≤ γ) (ha : 0 < a) :
    ∫ u in Ioi (0:ℝ), u ^ (a - 1) * negativeMoment γ u =
      Real.Gamma a * Real.Gamma (γ + 1) / Real.Gamma (a + (γ + 1)) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioo_subset_Ioi_self : Ioo (0:ℝ) 1 ⊆ Ioi 0)]
  swap
  · intro x hx
    have : ¬ x < 1 := fun h => hx.2 ⟨hx.1, h⟩
    simp [negativeMoment, this]
  have h1 : ∫ u in Ioo (0:ℝ) 1, u ^ (a - 1) * negativeMoment γ u =
      ∫ u in (0:ℝ)..1, u ^ (a - 1) * (1 - u) ^ γ := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
    simp [negativeMoment, hx.2]
  rw [h1]
  have h2 := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) ((γ + 1 : ℝ) : ℂ)
    (by simpa using ha) (by simp; linarith)
  have h3 : Complex.betaIntegral (a : ℂ) ((γ + 1 : ℝ) : ℂ) =
      ((∫ u in (0:ℝ)..1, u ^ (a - 1) * (1 - u) ^ γ : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le zero_le_one] at hx
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (by linarith [hx.2])]
    push_cast
    ring_nf
  rw [h3, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at h2
  exact_mod_cast h2

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_02981.main := by
  intro d γ hd hγ _ _
  rw [stepA γ d hd, stepB γ d hd, stepC γ _ hγ (by positivity)]
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  set s := Real.pi ^ ((d:ℝ) / 2) with hs
  have h1 : Real.sqrt Real.pi ^ d = s := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, hs]; ring_nf
  have h2 : Real.pi ^ d = s * s := by
    rw [hs, ← Real.rpow_add Real.pi_pos, ← Real.rpow_natCast]; ring_nf
  have h3 : Real.Gamma ((d:ℝ) / 2 + 1) = (d / 2) * Real.Gamma (d / 2) :=
    Real.Gamma_add_one (by positivity)
  have hG : 0 < Real.Gamma ((d:ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (γ + (d:ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hspos : 0 < s := by positivity
  rw [h1, h3, mul_pow, h2,
    show (d:ℝ) / 2 + (γ + 1) = γ + d / 2 + 1 by ring]
  field_simp
