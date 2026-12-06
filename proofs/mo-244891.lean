import OMAStatements.S_mo_244891
import Mathlib

open MeasureTheory ProbabilityTheory Matrix

theorem key_trunc {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (f : α → ℝ) (hm : Measurable f) (hpos : ∀ x, 0 ≤ f x) (hint : Integrable f ν)
    (n : ℕ) (hn : 0 < n) (R t : ℝ) (hR : 0 < R) (ht : 0 < t) :
    (Measure.pi (fun _ : Fin n => ν)).real
      {s | t ≤ |(∑ i, f (s i)) / (n : ℝ) - ∫ x, f x ∂ν|} ≤
      R ^ 2 / ((n : ℝ) * t ^ 2) + 4 * (∫ x, max (f x - R) 0 ∂ν) / t := by
  set μ := Measure.pi (fun _ : Fin n => ν) with hμ
  set g : α → ℝ := fun x => min (f x) R with hg
  set h : α → ℝ := fun x => max (f x - R) 0 with hh
  have hfgh : ∀ x, f x = g x + h x := by
    intro x; simp only [hg, hh]
    rcases le_total (f x) R with H | H
    · simp [H, min_eq_left, max_eq_right (by linarith : f x - R ≤ 0)]
    · simp [H, min_eq_right, max_eq_left (by linarith : 0 ≤ f x - R)]
  have hgm : Measurable g := hm.min measurable_const
  have hhm : Measurable h := (hm.sub_const R).max measurable_const
  have hg0 : ∀ x, 0 ≤ g x := fun x => le_min (hpos x) hR.le
  have hgR : ∀ x, g x ≤ R := fun x => min_le_right _ _
  have hh0 : ∀ x, 0 ≤ h x := fun x => le_max_right _ _
  have hhf : ∀ x, h x ≤ f x := fun x => max_le (by linarith [hpos x]) (hpos x)
  have hgi : Integrable g ν :=
    Integrable.mono' (integrable_const R) hgm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hg0 x)]; exact hgR x)
  have hhi : Integrable h ν :=
    Integrable.mono' hint hhm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hh0 x)]; exact hhf x)
  set a := ∫ x, g x ∂ν with ha
  set e := ∫ x, h x ∂ν with he
  have hmae : ∫ x, f x ∂ν = a + e := by
    rw [ha, he, ← integral_add hgi hhi]; exact integral_congr_ae (ae_of_all _ hfgh)
  have he0 : 0 ≤ e := integral_nonneg hh0
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set A : Set (Fin n → α) := {s | t / 2 ≤ |(∑ i, g (s i)) / (n : ℝ) - a|} with hA
  set B : Set (Fin n → α) := {s | t / 2 ≤ (∑ i, h (s i)) / (n : ℝ) + e} with hB
  have hsub : {s : Fin n → α | t ≤ |(∑ i, f (s i)) / (n : ℝ) - ∫ x, f x ∂ν|} ⊆ A ∪ B := by
    intro s hs
    simp only [Set.mem_setOf_eq] at hs
    by_contra hcon
    simp only [Set.mem_union, hA, hB, Set.mem_setOf_eq, not_or, not_le] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hU : 0 ≤ (∑ i, h (s i)) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ => hh0 _) hnpos.le
    have hsum : (∑ i, f (s i)) / (n : ℝ) = (∑ i, g (s i)) / (n : ℝ) + (∑ i, h (s i)) / (n : ℝ) := by
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => hfgh _
    rw [hmae, hsum] at hs
    rw [abs_lt] at h1
    have : |(∑ i, g (s i)) / (n : ℝ) + (∑ i, h (s i)) / (n : ℝ) - (a + e)| < t := by
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]
    linarith
  have hgL2 : MemLp g 2 ν := memLp_of_bounded (a := 0) (b := R)
    (ae_of_all _ fun x => ⟨hg0 x, hgR x⟩) hgm.aestronglyMeasurable 2
  have hvar : Var[∑ i : Fin n, fun s : Fin n → α => g (s i); μ] = ∑ i : Fin n, Var[g; ν] :=
    variance_sum_pi (μ := fun _ : Fin n => ν) (X := fun _ => g) (fun _ => hgL2)
  have hvg : Var[g; ν] ≤ R ^ 2 / 4 := by
    have := variance_le_sq_of_bounded (μ := ν) (a := 0) (b := R) (X := g)
      (ae_of_all _ fun x => ⟨hg0 x, hgR x⟩) hgm.aemeasurable
    calc Var[g; ν] ≤ ((R - 0) / 2) ^ 2 := this
      _ = R ^ 2 / 4 := by ring
  have hvar' : Var[∑ i : Fin n, fun s : Fin n → α => g (s i); μ] ≤ n * (R ^ 2 / 4) := by
    rw [hvar]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hvg hnpos.le
  have hLp : MemLp (∑ i : Fin n, fun s : Fin n → α => g (s i)) 2 μ := by
    refine memLp_finset_sum' _ (fun i _ => ?_)
    exact hgL2.comp_measurePreserving (measurePreserving_eval _ i)
  have hmean : μ[∑ i : Fin n, fun s : Fin n → α => g (s i)] = n * a := by
    have : (∑ i : Fin n, fun s : Fin n → α => g (s i)) = fun s => ∑ i : Fin n, g (s i) := by
      ext s; simp
    rw [this, integral_finset_sum]
    · simp only [hμ]
      rw [Finset.sum_congr rfl (fun i _ => integral_comp_eval (μ := fun _ : Fin n => ν) (i := i) (f := g) hgm.aestronglyMeasurable)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    · intro i _; exact integrable_comp_eval (μ := fun _ : Fin n => ν) hgi
  have hcheb : μ.real A ≤ R ^ 2 / ((n : ℝ) * t ^ 2) := by
    have hc : 0 < (n : ℝ) * (t / 2) := by positivity
    have := meas_ge_le_variance_div_sq hLp hc
    rw [hmean] at this
    have hAeq : A = {ω | (n : ℝ) * (t / 2) ≤ |(∑ i : Fin n, fun s : Fin n → α => g (s i)) ω - n * a|} := by
      ext s
      simp only [hA, Set.mem_setOf_eq, Finset.sum_apply]
      have : (∑ i, g (s i)) - n * a = n * ((∑ i, g (s i)) / n - a) := by field_simp
      rw [this, abs_mul, abs_of_pos hnpos]
      constructor
      · intro H; exact mul_le_mul_of_nonneg_left H hnpos.le
      · intro H; exact le_of_mul_le_mul_left H hnpos
    rw [hAeq, measureReal_def]
    refine (ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) this).trans ?_
    calc Var[∑ i : Fin n, fun s : Fin n → α => g (s i); μ] / ((n : ℝ) * (t / 2)) ^ 2
        ≤ ((n : ℝ) * (R ^ 2 / 4)) / ((n : ℝ) * (t / 2)) ^ 2 :=
          div_le_div_of_nonneg_right hvar' (by positivity)
      _ = R ^ 2 / ((n : ℝ) * t ^ 2) := by field_simp; ring
  have hmarkov : μ.real B ≤ 4 * e / t := by
    set Y : (Fin n → α) → ℝ := fun s => (∑ i, h (s i)) / (n : ℝ) + e with hY
    have hY0 : 0 ≤ᵐ[μ] Y := ae_of_all _ fun s =>
      add_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => hh0 _) hnpos.le) he0
    have hYi : Integrable Y μ := by
      refine Integrable.add ?_ (integrable_const e)
      refine Integrable.div_const ?_ _
      exact integrable_finsetSum _ fun i _ => integrable_comp_eval (μ := fun _ : Fin n => ν) hhi
    have hYint : ∫ s, Y s ∂μ = 2 * e := by
      simp only [hY]
      rw [integral_add (Integrable.div_const (integrable_finsetSum _ fun i _ =>
        integrable_comp_eval (μ := fun _ : Fin n => ν) hhi) _) (integrable_const e),
        integral_div, integral_finsetSum _ (fun i _ =>
        integrable_comp_eval (μ := fun _ : Fin n => ν) hhi)]
      rw [Finset.sum_congr rfl (fun i _ => integral_comp_eval (μ := fun _ : Fin n => ν) (i := i) (f := h) hhm.aestronglyMeasurable)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      change (n : ℝ) * e / n + e = 2 * e
      field_simp; ring
    have := mul_meas_ge_le_integral_of_nonneg hY0 hYi (t / 2)
    rw [hYint] at this
    have hBeq : B = {s | t / 2 ≤ Y s} := rfl
    rw [← hBeq] at this
    rw [le_div_iff₀ ht]
    nlinarith
  calc μ.real {s : Fin n → α | t ≤ |(∑ i, f (s i)) / (n : ℝ) - ∫ x, f x ∂ν|}
      ≤ μ.real (A ∪ B) := measureReal_mono hsub
    _ ≤ μ.real A + μ.real B := measureReal_union_le _ _
    _ ≤ _ := by linarith

theorem OMA.solution : type_of% @OMA.S_mo_244891.main := by
  intro d n P Q hP hQ hn ν μ m hmean R t hR ht
  have hm : Measurable (OMA.S_mo_244891.weight P Q) := by
    unfold OMA.S_mo_244891.weight
    apply Continuous.measurable
    fun_prop
  have hpos : ∀ x, 0 ≤ OMA.S_mo_244891.weight P Q x := fun x => by
    unfold OMA.S_mo_244891.weight; exact (Real.exp_pos _).le
  have hmpos : 0 < m := by
    have h1 : 0 < P.det := hP.det_pos
    have h2 : 0 < Q.det := hQ.det_pos
    exact div_pos (Real.sqrt_pos.2 h1) (Real.sqrt_pos.2 h2)
  have hint : Integrable (OMA.S_mo_244891.weight P Q) ν := by
    by_contra hni
    rw [integral_undef hni] at hmean
    linarith
  exact key_trunc ν _ hm hpos hint n hn R t hR ht |> fun H => by rw [hmean] at H; exact H
