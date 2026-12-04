import OMAStatements.S_mo_258235

open MeasureTheory ProbabilityTheory Set OMA.S_mo_258235
open scoped BigOperators

private theorem beta_cdf_at_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cdf (betaMeasure a b) 1 = 1 := by
  let _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have hzero : betaMeasure a b ((Iic (1 : ℝ))ᶜ) = 0 := by
    rw [compl_Iic, betaMeasure, withDensity_apply _ measurableSet_Ioi]
    exact setLIntegral_eq_zero measurableSet_Ioi fun x hx =>
      betaPDF_eq_zero_of_one_le (le_of_lt hx)
  rw [cdf_eq_real, measureReal_def, measure_of_measure_compl_eq_zero hzero,
    measure_univ, ENNReal.toReal_one]

private theorem beta_quantile_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ t ∈ Icc (0 : ℝ) 1, quantile a b t ∈ Icc (0 : ℝ) 1) ∧
      MonotoneOn (quantile a b) (Icc (0 : ℝ) 1) := by
  let s (t : ℝ) : Set ℝ := {x | x ∈ Icc 0 1 ∧ t ≤ cdf (betaMeasure a b) x}
  have hone : ∀ t ∈ Icc (0 : ℝ) 1, (1 : ℝ) ∈ s t := by
    intro t ht
    exact ⟨by simp, (beta_cdf_at_one ha hb).symm ▸ ht.2⟩
  have hbelow (t : ℝ) : BddBelow (s t) := ⟨0, fun _ hx => hx.1.1⟩
  constructor
  · intro t ht
    change sInf (s t) ∈ Icc (0 : ℝ) 1
    exact ⟨le_csInf ⟨1, hone t ht⟩ (fun _ hx => hx.1.1), csInf_le (hbelow t) (hone t ht)⟩
  · intro u hu v hv huv
    change sInf (s u) ≤ sInf (s v)
    exact csInf_le_csInf (hbelow u) ⟨1, hone v hv⟩ fun x hx => ⟨hx.1, huv.trans hx.2⟩

private theorem uniform_grid_bounds {f : ℝ → ℝ} (hf : MonotoneOn f (Icc (0 : ℝ) 1))
    (h₀ : 0 ≤ f 0) (h₁ : f 1 ≤ 1) {n : ℕ} (hn : 0 < n) :
    let L := (∑ i ∈ Finset.range n, f ((i : ℝ) / n)) / n
    let R := (∑ i ∈ Finset.range n, f ((↑(i + 1) : ℝ) / n)) / n
    L ≤ (∫ t in (0 : ℝ)..1, f t) ∧ (∫ t in (0 : ℝ)..1, f t) ≤ R ∧ R - L ≤ 1 / n := by
  let p (i : ℕ) : ℝ := (i : ℝ) / n
  change (∑ i ∈ Finset.range n, f (p i)) / n ≤ (∫ t in (0 : ℝ)..1, f t) ∧
    (∫ t in (0 : ℝ)..1, f t) ≤ (∑ i ∈ Finset.range n, f (p (i + 1))) / n ∧
    (∑ i ∈ Finset.range n, f (p (i + 1))) / n - (∑ i ∈ Finset.range n, f (p i)) / n ≤ 1 / n
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hp₀ : p 0 = 0 := by simp [p]
  have hp₁ : p n = 1 := div_self hpos.ne'
  have hp : Monotone p := fun _ _ hij =>
    div_le_div_of_nonneg_right (by exact_mod_cast hij) hpos.le
  have hmem (i : ℕ) (hi : i ≤ n) : p i ∈ Icc (0 : ℝ) 1 :=
    ⟨by simpa only [hp₀] using hp (Nat.zero_le i), by simpa only [hp₁] using hp hi⟩
  have hsub (i : ℕ) (hi : i < n) : Icc (p i) (p (i + 1)) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (hmem i hi.le).1 (hmem (i + 1) (Nat.succ_le_of_lt hi)).2
  have hInt (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (p i) (p (i + 1)) := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le (hp (Nat.le_succ i))]
    exact hf.mono (hsub i hi)
  have hsum : (∑ i ∈ Finset.range n, ∫ t in p i..p (i + 1), f t) =
      ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hInt, hp₀, hp₁]
  have hpiece (i : ℕ) (hi : i < n) :
      f (p i) / n ≤ (∫ t in p i..p (i + 1), f t) ∧
        (∫ t in p i..p (i + 1), f t) ≤ f (p (i + 1)) / n := by
    have hwidth : p (i + 1) - p i = 1 / (n : ℝ) := by
      simp only [p, Nat.cast_succ, ← sub_div, add_sub_cancel_left]
    have hconst (c : ℝ) : (∫ _ in p i..p (i + 1), c) = c / n := by
      simp only [intervalIntegral.integral_const, hwidth, smul_eq_mul, div_eq_mul_inv, one_mul]
      exact mul_comm _ _
    constructor
    · rw [← hconst (f (p i))]
      refine intervalIntegral.integral_mono_on (hp (Nat.le_succ i))
        intervalIntegrable_const (hInt i hi) ?_
      intro t ht
      exact hf (hmem i hi.le) (hsub i hi ht) ht.1
    · rw [← hconst (f (p (i + 1)))]
      refine intervalIntegral.integral_mono_on (hp (Nat.le_succ i))
        (hInt i hi) intervalIntegrable_const ?_
      intro t ht
      exact hf (hsub i hi ht) (hmem (i + 1) (Nat.succ_le_of_lt hi)) ht.2
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsum, Finset.sum_div]
    exact Finset.sum_le_sum fun i hi => (hpiece i (Finset.mem_range.mp hi)).1
  · rw [← hsum, Finset.sum_div]
    exact Finset.sum_le_sum fun i hi => (hpiece i (Finset.mem_range.mp hi)).2
  · rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => f (p i)), hp₁, hp₀]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le

theorem OMA.solution : type_of% @OMA.S_mo_258235.main := by
  intro a₁ b₁ a₂ b₂ n ha₁ hb₁ ha₂ hb₂ hn
  dsimp only
  obtain ⟨hbound₁, hmono₁⟩ := beta_quantile_bounds ha₁ hb₁
  obtain ⟨hbound₂, hmono₂⟩ := beta_quantile_bounds ha₂ hb₂
  let f (t : ℝ) : ℝ := quantile a₁ b₁ t * quantile a₂ b₂ t
  have hf : MonotoneOn f (Icc (0 : ℝ) 1) := by
    intro u hu v hv huv
    exact mul_le_mul (hmono₁ hu hv huv) (hmono₂ hu hv huv) (hbound₂ u hu).1 (hbound₁ v hv).1
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h₁₀, h₁₁⟩ := hbound₁ t ht
    obtain ⟨h₂₀, h₂₁⟩ := hbound₂ t ht
    exact ⟨mul_nonneg h₁₀ h₂₀, mul_le_one₀ h₁₁ h₂₀ h₂₁⟩
  simpa only [Nat.cast_succ, f] using
    uniform_grid_bounds hf (hbound 0 (by simp)).1 (hbound 1 (by simp)).2 hn
