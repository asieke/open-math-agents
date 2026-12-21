import OMAStatements.S_mo_353374
import Mathlib

open MeasureTheory ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_353374.main := by
  intro Ω _ μ _ X p r hp hpr C hC hX f hf hfr
  have hr : 0 < r := hp.trans hpr
  set I := ∫⁻ ω, (ENNReal.ofReal |f ω|) ^ r ∂μ with hIdef
  let B : ℕ → Set Ω := fun n => Nat.casesOn n Set.univ (fun m => {ω | (2:ℝ) ^ m ≤ |f ω|})
  let g : ℕ → Ω → ℝ := fun n ω => (2:ℝ) ^ n * (B n).indicator (fun _ => (1:ℝ)) ω
  have hBm : ∀ n, MeasurableSet (B n) := by
    intro n; cases n with
    | zero => exact MeasurableSet.univ
    | succ m => exact measurableSet_le measurable_const (continuous_abs.measurable.comp hf)
  -- pointwise domination
  have hdom : ∀ ω, ENNReal.ofReal |f ω| ≤ ∑' n, ENNReal.ofReal |g n ω| := by
    intro ω
    have hex : ∃ M : ℕ, |f ω| < (2:ℝ) ^ M := pow_unbounded_of_one_lt _ one_lt_two
    classical
    set M := Nat.find hex with hM
    have hMspec : |f ω| < 2 ^ M := Nat.find_spec hex
    refine le_trans ?_ (ENNReal.le_tsum M)
    apply ENNReal.ofReal_le_ofReal
    cases hMc : M with
    | zero =>
      rw [hMc] at hMspec
      simp only [g, B, pow_zero, one_mul]
      simp at hMspec ⊢
      linarith
    | succ m =>
      have hmin : ¬ |f ω| < 2 ^ m := Nat.find_min hex (by omega)
      have hmem : ω ∈ B (m + 1) := by simp only [B, Set.mem_ofPred_eq]; linarith
      simp only [g, Set.indicator_of_mem hmem, mul_one]
      rw [hMc] at hMspec
      rw [abs_of_pos (show (0:ℝ) < 2 ^ (m + 1) by positivity)]
      exact hMspec.le
  have h1 := X.countable_subadd f g hdom
  have hI : I ≠ ⊤ := hfr
  set J : ℝ≥0∞ := 2 ^ r * (1 + I) with hJ
  have hJt : J ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr.le ENNReal.ofNat_ne_top)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hI⟩)
  have h2pow : ∀ x : ℝ, (2:ℝ≥0∞) ^ x * 2 ^ (-x) = 1 := by
    intro x
    rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, add_neg_cancel, ENNReal.rpow_zero]
  -- measure bound
  have hmeas : ∀ n : ℕ, μ (B n) * 2 ^ (r * n) ≤ J := by
    intro n
    cases n with
    | zero =>
      show μ Set.univ * 2 ^ (r * ((0:ℕ):ℝ)) ≤ J
      have h2r : (1:ℝ≥0∞) ≤ 2 ^ r := by
        simpa using ENNReal.rpow_le_rpow (show (1:ℝ≥0∞) ≤ 2 by norm_num) hr.le
      simp only [measure_univ, Nat.cast_zero, mul_zero, ENNReal.rpow_zero, mul_one, hJ]
      calc (1:ℝ≥0∞) = 1 * 1 := (mul_one 1).symm
        _ ≤ 2 ^ r * (1 + I) := mul_le_mul' h2r le_self_add
    | succ m =>
      have hF : AEMeasurable (fun ω => (ENNReal.ofReal |f ω|) ^ r) μ :=
        ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)).pow_const r).aemeasurable
      have hcheb := mul_meas_ge_le_lintegral₀ hF ((2:ℝ≥0∞) ^ (r * m))
      have hsub : B (m + 1) ⊆ {ω | (2:ℝ≥0∞) ^ (r * m) ≤ (ENNReal.ofReal |f ω|) ^ r} := by
        intro ω hω
        simp only [B, Set.mem_ofPred_eq] at hω ⊢
        have : (2:ℝ≥0∞) ^ (r * m) = (ENNReal.ofReal ((2:ℝ) ^ m)) ^ r := by
          rw [mul_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast, ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_ofNat]
        rw [this]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hω) hr.le
      have hle : μ (B (m + 1)) * 2 ^ (r * m) ≤ I := by
        rw [mul_comm]; exact le_trans (mul_le_mul' le_rfl (measure_mono hsub)) hcheb
      calc μ (B (m + 1)) * 2 ^ (r * ((m + 1 : ℕ) : ℝ))
          = 2 ^ r * (μ (B (m + 1)) * 2 ^ (r * m)) := by
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one,
              ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]; ring
        _ ≤ 2 ^ r * (1 + I) := mul_le_mul' le_rfl (hle.trans le_add_self)
  set ρ : ℝ≥0∞ := (2:ℝ≥0∞) ^ (1 - r / p) with hρdef
  have hρ : ρ < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by have := (one_lt_div hp).mpr hpr; linarith)
  have hq : 0 ≤ 1 / p := by positivity
  have hterm : ∀ n : ℕ, X.norm (g n) ≤ C * J ^ (1 / p) * ρ ^ n := by
    intro n
    have hs := X.scale ((2:ℝ) ^ n) ((B n).indicator (fun _ => (1:ℝ)))
    have hg : X.norm (g n) = (2:ℝ≥0∞) ^ n * X.norm ((B n).indicator (fun _ => (1:ℝ))) := by
      rw [show g n = fun ω => (2:ℝ) ^ n * (B n).indicator (fun _ => (1:ℝ)) ω from rfl, hs,
        abs_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have hmu : μ (B n) ≤ J * 2 ^ (-(r * n)) := by
      calc μ (B n) = μ (B n) * 2 ^ (r * n) * 2 ^ (-(r * n)) := by rw [mul_assoc, h2pow, mul_one]
        _ ≤ J * 2 ^ (-(r * n)) := mul_le_mul' (hmeas n) le_rfl
    have hmu' : μ (B n) ^ (1 / p) ≤ J ^ (1 / p) * 2 ^ (-(r * n) * (1 / p)) := by
      calc μ (B n) ^ (1 / p) ≤ (J * 2 ^ (-(r * n))) ^ (1 / p) := ENNReal.rpow_le_rpow hmu hq
        _ = J ^ (1 / p) * 2 ^ (-(r * n) * (1 / p)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul]
    have hkey : (2:ℝ≥0∞) ^ n * 2 ^ (-(r * n) * (1 / p)) = ρ ^ n := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
        ← ENNReal.rpow_natCast ρ, hρdef, ← ENNReal.rpow_mul]
      congr 1
      field_simp
      ring
    calc X.norm (g n) = (2:ℝ≥0∞) ^ n * X.norm ((B n).indicator (fun _ => (1:ℝ))) := hg
      _ ≤ (2:ℝ≥0∞) ^ n * (C * (J ^ (1 / p) * 2 ^ (-(r * n) * (1 / p)))) :=
          mul_le_mul' le_rfl ((hX _ (hBm n)).trans (mul_le_mul' le_rfl hmu'))
      _ = C * J ^ (1 / p) * ((2:ℝ≥0∞) ^ n * 2 ^ (-(r * n) * (1 / p))) := by ring
      _ = C * J ^ (1 / p) * ρ ^ n := by rw [hkey]
  have hfin : ∑' n, C * J ^ (1 / p) * ρ ^ n ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg hq hJt))
      (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hρ).ne')
  exact ne_top_of_le_ne_top hfin (h1.trans (ENNReal.tsum_le_tsum hterm))
