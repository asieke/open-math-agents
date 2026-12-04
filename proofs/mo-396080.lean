import OMAStatements.S_mo_396080
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped BigOperators NNReal ENNReal Polynomial Topology
open Finset Metric

namespace OMA.Mo396080Proof

open OMA.S_mo_396080

lemma scalarSeriesAt {f : ℂ → ℂ} {d : ℕ → ℂ}
    (hs : ∀ t : ℂ, ‖t‖ < 1 → HasSum (fun n => d n * t ^ n) (f t)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ d) 0 := by
  let r : ℝ≥0 := 1 / 2
  let p := FormalMultilinearSeries.ofScalars ℂ d
  have hr : 0 < (r : ℝ≥0∞) := ENNReal.coe_pos.2 (by norm_num [r])
  have hrlt : (r : ℝ) < 1 := by norm_num [r]
  have hn : ‖(1 / 2 : ℂ)‖ = (r : ℝ) := by norm_num [norm_div, r]
  have hsum := hs (1 / 2) (by rw [hn]; exact hrlt)
  have ht := hsum.summable.norm.tendsto_atTop_zero
  have hrad : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_tendsto
    simpa only [p, FormalMultilinearSeries.ofScalars, norm_mul, norm_pow, norm_smul,
      ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one, hn] using ht
  refine ⟨r, hrad, hr, ?_⟩
  intro t ht
  have ht' : ‖t‖ < (r : ℝ) := by
    simpa only [mem_eball_zero_iff, enorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnnorm] using ht
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq', smul_eq_mul, zero_add] using
    hs t (ht'.trans hrlt)

lemma scalarCauchy {f : ℂ → ℂ} {d : ℕ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hs : ∀ t : ℂ, ‖t‖ < 1 → HasSum (fun n => d n * t ^ n) (f t)) :
    cauchyPowerSeries f 0 1 = FormalMultilinearSeries.ofScalars ℂ d := by
  have h := hf.hasFPowerSeriesOnBall (R := 1) (by norm_num)
  exact h.hasFPowerSeriesAt.eq_formalMultilinearSeries (scalarSeriesAt hs)

lemma scalarCoeffNorm {f : ℂ → ℂ} {d : ℕ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hs : ∀ t : ℂ, ‖t‖ < 1 → HasSum (fun n => d n * t ^ n) (f t)) (n : ℕ) :
    ‖d n‖ ≤ Real.circleAverage (fun t => ‖f t‖) 0 1 := by
  simpa only [FormalMultilinearSeries.norm_apply_eq_norm_coef, scalarCauchy hf hs,
    FormalMultilinearSeries.coeff_ofScalars, Real.circleAverage, smul_eq_mul,
    abs_one, inv_one, one_pow, mul_one] using norm_cauchyPowerSeries_le f 0 1 n

lemma scalarCoeffAverage {f : ℂ → ℂ} {d : ℕ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hs : ∀ t : ℂ, ‖t‖ < 1 → HasSum (fun n => d n * t ^ n) (f t)) (n : ℕ) :
    Real.circleAverage (fun t => t⁻¹ ^ n * f t) 0 1 = d n := by
  have h := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n fun _ => 1)
    (scalarCauchy hf hs)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at h
  rw [← h, cauchyPowerSeries_apply, Real.circleAverage_eq_circleIntegral (by norm_num : (1:ℝ) ≠ 0)]
  congr 1
  apply circleIntegral.integral_congr (by norm_num)
  intro t _
  simp only [sub_zero, one_div, smul_eq_mul]
  ring

lemma scalarCoeffUnit {f : ℂ → ℂ} {d : ℕ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hs : ∀ t : ℂ, ‖t‖ < 1 → HasSum (fun n => d n * t ^ n) (f t))
    (hb : ∀ t ∈ sphere (0 : ℂ) 1, ‖f t‖ ≤ 1) (n : ℕ) : ‖d n‖ ≤ 1 := by
  refine (scalarCoeffNorm hf hs n).trans (Real.circleAverage_mono_on_of_le_circle ?_ ?_)
  · exact (hf.continuousOn.mono sphere_subset_closedBall).norm.circleIntegrable zero_le_one
  · simpa only [abs_one] using hb

lemma hasSumPolynomial (p : ℂ[X]) (t : ℂ) :
    HasSum (fun n => p.coeff n * t ^ n) (p.eval t) := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [Polynomial.notMem_support_iff.mp hn, zero_mul]

lemma groupAntidiagonal {g : ℕ × ℕ → ℂ} {y : ℂ} (h : HasSum g y) :
    HasSum (fun n => ∑ mn ∈ antidiagonal n, g mn) y := by
  have hh := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr h
  refine hh.sigma ?_
  intro n
  change HasSum (fun mn : ↥(antidiagonal n) => g mn) _
  rw [← Finset.sum_finset_coe]
  exact hasSum_fintype _

lemma hasSumWeightedAntidiagonal {g : ℕ × ℕ → ℂ} {t y : ℂ}
    (h : HasSum (fun mn => g mn * t ^ (mn.1 + mn.2)) y) :
    HasSum (fun n => (∑ mn ∈ antidiagonal n, g mn) * t ^ n) y := by
  convert groupAntidiagonal h using 1
  funext n
  rw [sum_mul]
  exact sum_congr rfl fun mn hm => by rw [Finset.mem_antidiagonal.mp hm]

lemma hasSumProduct {a b : ℕ → ℂ} {s t : ℂ} (ha : HasSum a s) (hb : HasSum b t) :
    HasSum (fun mn : ℕ × ℕ => a mn.1 * b mn.2) (s * t) := by
  have hna : Summable (fun n => ‖a n‖) := ha.summable.norm
  have hnb : Summable (fun n => ‖b n‖) := hb.summable.norm
  have hab : Summable (fun mn : ℕ × ℕ => a mn.1 * b mn.2) :=
    summable_mul_of_summable_norm (f := a) (g := b) hna hnb
  exact HasSum.mul (f := a) (g := b) ha hb hab

lemma hasSumPolynomialMul {d : ℕ → ℂ} {t s : ℂ}
    (h : HasSum (fun n => d n * t ^ n) s) (p : ℂ[X]) :
    HasSum (fun n => (∑ mn ∈ antidiagonal n, d mn.1 * p.coeff mn.2) * t ^ n)
      (s * p.eval t) := by
  let a (n : ℕ) : ℂ := d n * t ^ n
  let b (n : ℕ) : ℂ := p.coeff n * t ^ n
  have ha : HasSum a s := h
  have hb : HasSum b (p.eval t) := hasSumPolynomial p t
  have hm : HasSum (fun mn : ℕ × ℕ => a mn.1 * b mn.2) (s * p.eval t) :=
    hasSumProduct ha hb
  refine hasSumWeightedAntidiagonal (g := fun mn => d mn.1 * p.coeff mn.2) ?_
  have he : (fun mn : ℕ × ℕ => d mn.1 * p.coeff mn.2 * t ^ (mn.1 + mn.2)) =
      (fun mn => a mn.1 * b mn.2) := by
    funext mn
    dsimp [a, b]
    rw [pow_add]
    ring
  rw [he]
  exact hm

noncomputable def testPoly : ℂ[X] :=
  Polynomial.monomial 0 1 + Polynomial.monomial 1 (1 / 2) + Polynomial.monomial 2 (3 / 8)

noncomputable def reversePoly : ℂ[X] :=
  Polynomial.monomial 0 (3 / 8) + Polynomial.monomial 1 (1 / 2) + Polynomial.monomial 2 1

lemma reverseOnCircle {t : ℂ} (ht : ‖t‖ = 1) :
    reversePoly.eval t = t ^ 2 * (starRingEnd ℂ) (testPoly.eval t) := by
  have ht0 : t ≠ 0 := by
    intro h
    simp [h] at ht
  norm_num [reversePoly, testPoly, ← Complex.inv_eq_conj ht, map_div₀, map_ofNat]
  field_simp
  ring

lemma testPolyMean :
    Real.circleAverage (fun t => ‖testPoly.eval t‖ ^ 2) 0 1 = 89 / 64 := by
  let p := testPoly * reversePoly
  have hc := scalarCoeffAverage p.differentiable.differentiableOn
    (fun t _ => hasSumPolynomial p t) 2
  have hpoint : Set.EqOn (fun t => t⁻¹ ^ 2 * p.eval t)
      (fun t => (↑(‖testPoly.eval t‖ ^ 2) : ℂ)) (sphere 0 |(1 : ℝ)|) := by
    intro t ht
    have hn : ‖t‖ = 1 := by simpa [mem_sphere, dist_zero_right] using ht
    have ht0 : t ≠ 0 := by
      intro h
      simp [h] at hn
    change t⁻¹ ^ 2 * p.eval t = Complex.ofReal (‖testPoly.eval t‖ ^ 2)
    rw [show p.eval t = testPoly.eval t * reversePoly.eval t by simp [p],
      reverseOnCircle hn, Complex.ofReal_pow, ← Complex.mul_conj']
    field_simp
  rw [Real.circleAverage_congr_sphere hpoint] at hc
  have hi : CircleIntegrable (fun t => ‖testPoly.eval t‖ ^ 2) 0 1 :=
    (testPoly.differentiable.continuous.norm.pow 2).continuousOn.circleIntegrable zero_le_one
  have hmap := Complex.ofRealCLM.circleAverage_comp_comm hi
  change Real.circleAverage (fun t => (↑(‖testPoly.eval t‖ ^ 2) : ℂ)) 0 1 =
    (↑(Real.circleAverage (fun t => ‖testPoly.eval t‖ ^ 2) 0 1) : ℂ) at hmap
  rw [hmap] at hc
  have hcoef : p.coeff 2 = Complex.ofReal (89 / 64) := by
    norm_num [p, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, testPoly, reversePoly, Polynomial.coeff_monomial,
      Polynomial.coeff_one]
  exact Complex.ofReal_injective (hc.trans hcoef)

lemma testPolySquareLow (n : ℕ) (hn : n ≤ 2) :
    (testPoly ^ 2).coeff n = 1 := by
  interval_cases n <;>
    norm_num [pow_two, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, testPoly, Polynomial.coeff_monomial, Polynomial.coeff_one]

lemma diskDataBound {c : ℕ → ℂ} {z : ℂ} (hc : Admissible c) (hz : z ∈ disk) :
    ‖∑ n ∈ range 3, c n * z ^ n‖ ≤ 89 / 64 := by
  rcases hc with ⟨f, hf, hvalues⟩
  let p := testPoly ^ 2
  let F : ℂ → ℂ := fun t => f (z * t) * p.eval t
  let d : ℕ → ℂ := fun n =>
    ∑ mn ∈ antidiagonal n, (c mn.1 * z ^ mn.1) * p.coeff mn.2
  have hscale : ∀ t ∈ closedBall (0 : ℂ) 1, z * t ∈ disk := by
    intro t ht
    have ht' : ‖t‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using ht
    change ‖z‖ < 1 at hz
    change ‖z * t‖ < 1
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ht').trans_lt hz
  have hF : DifferentiableOn ℂ F (closedBall 0 1) := by
    intro t ht
    have hzt : DifferentiableAt ℂ (fun s : ℂ => z * s) t := by fun_prop
    exact (((hf _ (hscale t ht)).differentiableAt.comp t hzt).mul
      (p.differentiable t)).differentiableWithinAt
  have hd : ∀ t : ℂ, ‖t‖ < 1 → HasSum (fun n => d n * t ^ n) (F t) := by
    intro t ht
    have h := (hvalues _ (hscale t (by simpa [mem_closedBall, dist_zero_right] using ht.le))).2
    simp only [mul_pow, ← mul_assoc] at h
    exact hasSumPolynomialMul h p
  have hd2 : d 2 = ∑ n ∈ range 3, c n * z ^ n := by
    rw [show d 2 = ∑ mn ∈ antidiagonal 2, (c mn.1 * z ^ mn.1) * p.coeff mn.2 by rfl,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro n _
    rw [testPolySquareLow (2 - n) (Nat.sub_le _ _), mul_one]
  rw [← hd2, ← testPolyMean]
  refine (scalarCoeffNorm hF hd 2).trans (Real.circleAverage_mono ?_ ?_ ?_)
  · exact (hF.continuousOn.mono sphere_subset_closedBall).norm.circleIntegrable zero_le_one
  · exact (testPoly.differentiable.continuous.norm.pow 2).continuousOn.circleIntegrable zero_le_one
  · intro t ht
    have ht' : t ∈ closedBall (0 : ℂ) 1 :=
      sphere_subset_closedBall (by simpa only [abs_one] using ht)
    dsimp [F, p]
    rw [norm_mul, Polynomial.eval_pow, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (hvalues _ (hscale t ht')).1

lemma sampleFloor : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
  apply (Nat.floor_eq_iff (by norm_num : 0 ≤ (5 / 2 : ℝ))).2
  norm_num

lemma diskUpper : truncNorm (5 / 2) ≤ 89 / 64 := by
  unfold truncNorm
  apply csSup_le
  · refine ⟨0, (fun _ => 0), 0, ?_, ?_, ?_⟩
    · refine ⟨fun _ => 0, fun _ _ => analyticAt_const, fun t _ => ?_⟩
      simp
    · simp [disk]
    · simp [trunc]
  · rintro r ⟨c, z, hc, hz, rfl⟩
    simpa [trunc, sampleFloor] using diskDataBound hc hz

lemma scaledDisk {z t : ℂ} (hz : z ∈ disk) (ht : ‖t‖ ≤ 1) : z * t ∈ disk := by
  change ‖z‖ < 1 at hz
  change ‖z * t‖ < 1
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans_lt hz

noncomputable def homogeneousPart (c : ℕ × ℕ → ℂ) (z w : ℂ) (k : ℕ) : ℂ :=
  ∑ mn ∈ antidiagonal k, c mn * z ^ mn.1 * w ^ mn.2

lemma homogeneousBound {c : ℕ × ℕ → ℂ} (hc : Admissible₂ c)
    {z w : ℂ} (hz : z ∈ disk) (hw : w ∈ disk) (k : ℕ) :
    ‖homogeneousPart c z w k‖ ≤ 1 := by
  rcases hc with ⟨f, hf, hvalues⟩
  let F : ℂ → ℂ := fun t => f (z * t, w * t)
  have hscale : ∀ t : ℂ, ‖t‖ ≤ 1 → (z * t, w * t) ∈ bidisk :=
    fun t ht => ⟨scaledDisk hz ht, scaledDisk hw ht⟩
  have hF : DifferentiableOn ℂ F (closedBall 0 1) := by
    intro t ht
    have ha : AnalyticAt ℂ (fun s : ℂ => z * s) t := analyticAt_const.mul analyticAt_id
    have hb : AnalyticAt ℂ (fun s : ℂ => w * s) t := analyticAt_const.mul analyticAt_id
    have hft : AnalyticAt ℂ f (z * t, w * t) :=
      hf _ (hscale t (by simpa [mem_closedBall, dist_zero_right] using ht))
    have hcomp : AnalyticAt ℂ F t :=
      AnalyticAt.fun_comp (g := f) (f := fun s : ℂ => (z * s, w * s)) hft (ha.prod hb)
    exact hcomp.differentiableAt.differentiableWithinAt
  apply scalarCoeffUnit hF (d := homogeneousPart c z w) _ _ k
  · intro t ht
    have hs := (hvalues _ (hscale t ht.le)).2
    unfold homogeneousPart
    apply hasSumWeightedAntidiagonal
    have he : (fun mn : ℕ × ℕ => c mn * z ^ mn.1 * w ^ mn.2 * t ^ (mn.1 + mn.2)) =
        (fun mn => c mn * (z * t) ^ mn.1 * (w * t) ^ mn.2) := by
      funext mn
      rw [pow_add, mul_pow, mul_pow]
      ring
    rw [he]
    exact hs
  · intro t ht
    have ht' : ‖t‖ = 1 := by simpa [mem_sphere, dist_zero_right] using ht
    exact (hvalues _ (hscale t ht'.le)).1

lemma bidiskTermBound {c : ℕ × ℕ → ℂ} (hc : Admissible₂ c)
    {z w : ℂ} (hz : z ∈ disk) (hw : w ∈ disk) (m n : ℕ) :
    ‖c (m, n) * z ^ m * w ^ n‖ ≤ 1 := by
  let k := m + n
  let p : ℂ[X] := ∑ j ∈ range (k + 1),
    Polynomial.monomial j (c (j, k - j) * z ^ j * w ^ (k - j))
  have he (t : ℂ) : p.eval t = homogeneousPart c (z * t) w k := by
    rw [show p.eval t = ∑ j ∈ range (k + 1),
        (Polynomial.monomial j (c (j, k - j) * z ^ j * w ^ (k - j))).eval t by
      exact Polynomial.eval_finsetSum _ _ _,
      homogeneousPart, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_monomial, mul_pow]
    ring
  have hcoeff : p.coeff m = c (m, n) * z ^ m * w ^ n := by
    have hm : m ∈ range (k + 1) := mem_range.mpr (by dsimp [k]; omega)
    simp [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hm, k]
  rw [← hcoeff]
  refine scalarCoeffUnit p.differentiable.differentiableOn
    (fun t _ => hasSumPolynomial p t) ?_ m
  intro t ht
  rw [he]
  have ht' : ‖t‖ = 1 := by simpa [mem_sphere, dist_zero_right] using ht
  exact homogeneousBound hc (scaledDisk hz ht'.le) hw k

noncomputable def sampleIndices : Finset (ℕ × ℕ) := by
  classical
  exact (range 3 ×ˢ range 3).filter (fun mn : ℕ × ℕ =>
    (1 : ℝ) * mn.1 + (7 / 5 : ℝ) * mn.2 ≤ 5 / 2)

lemma sampleTrunc (c : ℕ × ℕ → ℂ) (p : ℂ × ℂ) :
    trunc₂ 1 (7 / 5) (5 / 2) c p =
      ∑ mn ∈ sampleIndices, c mn * p.1 ^ mn.1 * p.2 ^ mn.2 := by
  unfold trunc₂ sampleIndices
  rw [sampleFloor]

lemma sampleCutoff : sampleIndices = {(0, 0), (1, 0), (0, 1), (2, 0), (1, 1)} := by
  classical
  unfold sampleIndices
  ext mn
  rcases mn with ⟨m, n⟩
  simp only [mem_filter, mem_product, mem_range, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hm, hn⟩, h⟩
    interval_cases m <;> interval_cases n
    all_goals norm_num at h
    all_goals norm_num
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      norm_num

lemma sampleBddAbove : BddAbove {r : ℝ | ∃ (c : ℕ × ℕ → ℂ) (p : ℂ × ℂ),
    Admissible₂ c ∧ p ∈ bidisk ∧ r = ‖trunc₂ 1 (7 / 5) (5 / 2) c p‖} := by
  classical
  refine ⟨5, ?_⟩
  rintro r ⟨c, ⟨z, w⟩, hc, hp, rfl⟩
  change z ∈ disk ∧ w ∈ disk at hp
  rw [sampleTrunc, sampleCutoff]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _mn ∈ ({(0, 0), (1, 0), (0, 1), (2, 0), (1, 1)} : Finset (ℕ × ℕ)), (1 : ℝ) :=
      sum_le_sum fun mn _ => bidiskTermBound hc hp.1 hp.2 mn.1 mn.2
    _ = 5 := by norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]

noncomputable def mobius (u : ℝ) (z : ℂ) : ℂ := (↑u + z) / (1 + ↑u * z)

noncomputable def mobiusCoeff (u : ℝ) : ℕ → ℂ
  | 0 => ↑u
  | n + 1 => (1 - (u : ℂ) ^ 2) * (-(u : ℂ)) ^ n

lemma mobiusSmall {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) {z : ℂ} (hz : z ∈ disk) :
    ‖(u : ℂ) * z‖ < 1 := by
  change ‖z‖ < 1 at hz
  rw [norm_mul, Complex.norm_of_nonneg hu]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu').trans_lt hz

lemma mobiusDenom {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) {z : ℂ} (hz : z ∈ disk) :
    (1 : ℂ) + ↑u * z ≠ 0 := by
  intro hn
  have he : (u : ℂ) * z = -1 := by linear_combination hn
  simpa [he] using mobiusSmall hu hu' hz

lemma mobiusAnalytic {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    AnalyticOnNhd ℂ (mobius u) disk := by
  intro z hz
  exact (analyticAt_const.add analyticAt_id).div
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (mobiusDenom hu hu' hz)

lemma mobiusBound {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) {z : ℂ} (hz : z ∈ disk) :
    ‖mobius u z‖ ≤ 1 := by
  unfold mobius
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (mobiusDenom hu hu' hz)), one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← Complex.normSq_eq_norm_sq]
  have hdiff : Complex.normSq (1 + (u : ℂ) * z) - Complex.normSq ((u : ℂ) + z) =
      (1 - u ^ 2) * (1 - Complex.normSq z) := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  apply sub_nonneg.mp
  rw [hdiff, Complex.normSq_eq_norm_sq]
  change ‖z‖ < 1 at hz
  exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hu hu')) (sub_nonneg.mpr
    (pow_le_one₀ (norm_nonneg _) hz.le))

lemma mobiusHasSum {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) {z : ℂ} (hz : z ∈ disk) :
    HasSum (fun n => mobiusCoeff u n * z ^ n) (mobius u z) := by
  have hsmall : ‖-(u : ℂ) * z‖ < 1 := by
    rw [neg_mul, norm_neg]
    exact mobiusSmall hu hu' hz
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, mobiusCoeff, pow_zero, mul_one]
  have he : (fun n : ℕ => (1 - (u : ℂ) ^ 2) * (-(u : ℂ)) ^ n * z ^ (n + 1)) =
      (fun n => ((1 - (u : ℂ) ^ 2) * z) * (-(u : ℂ) * z) ^ n) := by
    funext n
    rw [pow_succ, mul_pow]
    ring
  rw [he]
  have hv : ((1 - (u : ℂ) ^ 2) * z) * (1 - (-(u : ℂ) * z))⁻¹ =
      mobius u z - (u : ℂ) := by
    unfold mobius
    rw [neg_mul, sub_neg_eq_add]
    field_simp [mobiusDenom hu hu' hz]
    ring
  rw [← hv]
  exact (hasSum_geometric_of_norm_lt_one hsmall).mul_left _

noncomputable def sampleCoeff (mn : ℕ × ℕ) : ℂ :=
  mobiusCoeff (1 / 2) mn.1 * mobiusCoeff (1 / 3) mn.2

lemma sampleAdmissible : Admissible₂ sampleCoeff := by
  refine ⟨fun p => mobius (1 / 2) p.1 * mobius (1 / 3) p.2, ?_, ?_⟩
  · intro p hp
    change p.1 ∈ disk ∧ p.2 ∈ disk at hp
    exact ((mobiusAnalytic (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) _ hp.1).fun_comp
      analyticAt_fst).mul ((mobiusAnalytic (by norm_num : 0 ≤ (1 / 3 : ℝ)) (by norm_num) _
      hp.2).fun_comp analyticAt_snd)
  · intro p hp
    change p.1 ∈ disk ∧ p.2 ∈ disk at hp
    have h₁ := mobiusHasSum (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) hp.1
    have h₂ := mobiusHasSum (by norm_num : 0 ≤ (1 / 3 : ℝ)) (by norm_num) hp.2
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      exact mul_le_one₀ (mobiusBound (by norm_num) (by norm_num) hp.1) (norm_nonneg _)
        (mobiusBound (by norm_num) (by norm_num) hp.2)
    · have he : (fun mn : ℕ × ℕ => sampleCoeff mn * p.1 ^ mn.1 * p.2 ^ mn.2) =
          (fun mn => (mobiusCoeff (1 / 2) mn.1 * p.1 ^ mn.1) *
            (mobiusCoeff (1 / 3) mn.2 * p.2 ^ mn.2)) := by
        funext mn
        unfold sampleCoeff
        ring
      rw [he]
      exact hasSumProduct
        (a := fun n => mobiusCoeff (1 / 2) n * p.1 ^ n)
        (b := fun n => mobiusCoeff (1 / 3) n * p.2 ^ n) h₁ h₂

noncomputable def samplePoint : ℂ × ℂ :=
  (Complex.ofReal (999 / 1000), Complex.ofReal (999 / 1000))

lemma sampleInside : samplePoint ∈ bidisk := by
  change ‖Complex.ofReal (999 / 1000)‖ < 1 ∧ ‖Complex.ofReal (999 / 1000)‖ < 1
  norm_num [Complex.norm_of_nonneg (by norm_num : 0 ≤ (999 / 1000 : ℝ))]

lemma sampleValue : trunc₂ 1 (7 / 5) (5 / 2) sampleCoeff samplePoint =
    Complex.ofReal (33624013 / 24000000) := by
  classical
  rw [sampleTrunc, sampleCutoff]
  norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    sampleCoeff, mobiusCoeff, samplePoint, Complex.ofReal_div]

lemma bidiskLower : (33624013 / 24000000 : ℝ) ≤ truncNorm₂ 1 (7 / 5) (5 / 2) := by
  apply le_csSup sampleBddAbove
  refine ⟨sampleCoeff, samplePoint, sampleAdmissible, sampleInside, ?_⟩
  rw [sampleValue, Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 33624013 / 24000000)]

end OMA.Mo396080Proof

theorem OMA.solution : type_of% @OMA.S_mo_396080.main := by
  open OMA.Mo396080Proof in
  exact ⟨1, 7 / 5, 5 / 2, le_rfl, by norm_num, by norm_num,
    diskUpper.trans_lt ((by norm_num : (89 / 64 : ℝ) < 33624013 / 24000000).trans_le
      bidiskLower)⟩
