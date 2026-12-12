import FormalConjectures.OptimizationConstants.«1a»

/-!
# A series for Tao's autoconvolution constant 1a with an explicit error bound

Here is the value in terms of finite integer counts. For m ≥ 1 put
N = m², L = m(m+1), K = (m+1)², S = m²(m+1). For each integer
0 ≤ t < L²m² count words v of length L on {0,...,Km} satisfying

  ∑ᵢ vᵢ ≥ S,  and every coefficient of (∑ᵢ vᵢ Xⁱ)² is at most t.

Let M be the number of these t with count zero, and U(m) = 2LM/S².
Start at R₀ = 2, and put Rₙ₊₁ = min(Rₙ, U(2ⁿ)). Then the answer is

    2 − ∑_{n≥0} (Rₙ − Rₙ₊₁).

Every summand is a nonnegative rational given by finite arithmetic.
The remainder after including index n is at most 8/(2ⁿ+1).
The counts are large, with (Km+1)ᴸ candidate words per threshold.
We make no claim of practical efficiency, sharper numerical records
or a simplification to familiar constants.

Why the method works:

* M is the smallest passing threshold. The constant word m ensures the
  finite cutoff is valid. The step-function construction gives C ≤ U(m).
* Divide the original half-unit interval into N cells of width h=1/(2N).
  If aᵢ is the integral of f on cell i and H the continuous peak, each
  sum of aᵢaⱼ along m consecutive antidiagonals is ≤ (m+1)hH. Indeed the
  corresponding convolutions add to at most the full autoconvolution
  and are supported in an interval of this length.
* Spread each cell mass over m consecutive positions by adding m shifts
  of the array. Every convolution coefficient of the new array is then
  at most m(m+1)hH. Multiply by K divided by the original mass and round
  down. At most L units of mass are lost, leaving at least Km−L=S.
* The resulting integer certificate gives the opposite bound
  (m/(m+1))⁴ U(m) ≤ C. The estimates hold simultaneously at every m,
  with no regularity-dependent constant for f.

## Reused upper estimate

The analytic step-function upper argument below comes from
proofs/Constant1a.mem_Ico_c1a.lean (JaviSoto after Willy Nilsson,
using Will Kirschenman's optimization-certificates,
commit c1ead4cfdde623a57d3a60f8b8abe56337095927). No large numerical
witness or packed-digit code is needed.


MIT License

Copyright (c) 2026 Will Kirschenman
Copyright (c) 2026 Josh Hurst

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace C1aUpper

open Finset

/-- Discrete autoconvolution of `a` restricted to indices `< N`. -/
def conv (N : ℕ) (a : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ range N, ∑ j ∈ range N, if i + j = m then a i * a j else 0

end C1aUpper

namespace C1aUpper

open MeasureTheory Set Finset

/-- The `k`-th step cell `(-1/4 + k h, -1/4 + (k + 1) h]`. -/
def cell (h : ℝ) (k : ℕ) : Set ℝ := Ioc (-1 / 4 + k * h) (-1 / 4 + (k + 1) * h)

/-- The step function with heights `a i` on the cells `i < N`. -/
noncomputable def stepF (N : ℕ) (a : ℕ → ℕ) (h : ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range N, (cell h i).indicator (fun _ => (a i : ℝ)) x

lemma cell_meas (h : ℝ) (k : ℕ) : MeasurableSet (cell h k) := measurableSet_Ioc

lemma vol_cell (h : ℝ) (k : ℕ) : volume (cell h k) = ENNReal.ofReal h := by
  rw [cell, Real.volume_Ioc]; congr 1; ring

lemma cell_disj {h : ℝ} (hh : 0 < h) {k l : ℕ} (hkl : k ≠ l) : Disjoint (cell h k) (cell h l) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [cell, Set.mem_Ioc] at hx hx'
  have h1 : (k : ℝ) * h < (l + 1) * h := by linarith
  have h2 : (l : ℝ) * h < (k + 1) * h := by linarith
  have h1' : (k : ℝ) < l + 1 := lt_of_mul_lt_mul_right h1 hh.le
  have h2' : (l : ℝ) < k + 1 := lt_of_mul_lt_mul_right h2 hh.le
  have : k < l + 1 := by exact_mod_cast h1'
  have : l < k + 1 := by exact_mod_cast h2'
  omega

lemma stepF_nonneg (N : ℕ) (a : ℕ → ℕ) (h : ℝ) : 0 ≤ stepF N a h := by
  intro x
  apply Finset.sum_nonneg
  intro i _
  apply Set.indicator_nonneg
  intro _ _; positivity

lemma stepF_meas (N : ℕ) (a : ℕ → ℕ) (h : ℝ) : Measurable (stepF N a h) := by
  unfold stepF
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.indicator (cell_meas h i)

lemma stepF_memLp (N : ℕ) (a : ℕ → ℕ) (h : ℝ) : MemLp (stepF N a h) 2 := by
  unfold stepF
  apply memLp_finsetSum
  intro i _
  apply memLp_indicator_const 2 (cell_meas h i)
  right; rw [vol_cell]; exact ENNReal.ofReal_ne_top

lemma stepF_integral (N : ℕ) (hN : 0 < N) (a : ℕ → ℕ) :
    ∫ x in (-1 / 4)..(1 / 4), stepF N a (1 / (2 * N)) x
      = (1 / (2 * N)) * (∑ i ∈ range N, (a i : ℝ)) := by
  set h : ℝ := 1 / (2 * N) with hdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := by positivity
  have hNh : (N : ℝ) * h = 1 / 2 := by rw [hdef]; field_simp
  rw [intervalIntegral.integral_of_le (by norm_num)]
  unfold stepF
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_indicator_const _ (cell_meas h i)]
    have hsub : cell h i ⊆ Ioc (-1 / 4) (1 / 4) := by
      have hi' : (i : ℝ) + 1 ≤ N := by
        have := Finset.mem_range.mp hi
        exact_mod_cast this
      intro x hx
      simp only [cell, Set.mem_Ioc] at hx ⊢
      constructor
      · have : 0 ≤ (i : ℝ) * h := by positivity
        linarith
      · have : ((i : ℝ) + 1) * h ≤ N * h := mul_le_mul_of_nonneg_right hi' hh.le
        linarith
    rw [Measure.real, Measure.restrict_apply (cell_meas h i), Set.inter_eq_left.mpr hsub,
      vol_cell, ENNReal.toReal_ofReal hh.le, smul_eq_mul]
  · intro i _
    rw [integrable_indicator_iff (cell_meas h i)]
    exact integrableOn_const (by
      rw [Measure.restrict_apply (cell_meas h i)]
      exact ne_top_of_le_ne_top (by rw [vol_cell]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_left))

/-- Pairwise overlap set: `x ∈ cell i` and `t - x ∈ cell j`. -/
def pairSet (h t : ℝ) (i j : ℕ) : Set ℝ := cell h i ∩ {x | t - x ∈ cell h j}

lemma pairSet_meas (h t : ℝ) (i j : ℕ) : MeasurableSet (pairSet h t i j) :=
  (cell_meas h i).inter ((cell_meas h j).preimage (measurable_const.sub measurable_id))

lemma pairSet_shift (h t : ℝ) (i j : ℕ) :
    pairSet h t i j = (fun x => x + (-(i * h))) ⁻¹' pairSet h t 0 (i + j) := by
  ext x
  simp only [pairSet, cell, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
  push_cast
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma vol_pairSet (h t : ℝ) (i j : ℕ) :
    volume (pairSet h t i j) = volume (pairSet h t 0 (i + j)) := by
  rw [pairSet_shift, measure_preimage_add_right]

lemma sum_vol_pairSet {h : ℝ} (hh : 0 < h) (t : ℝ) (K : ℕ) :
    ∑ k ∈ range K, volume (pairSet h t 0 k) ≤ ENNReal.ofReal h := by
  rw [← measure_biUnion_finset]
  · calc volume (⋃ k ∈ range K, pairSet h t 0 k) ≤ volume (cell h 0) := by
          apply measure_mono
          intro x hx
          simp only [mem_iUnion] at hx
          obtain ⟨k, _, hk⟩ := hx
          exact hk.1
      _ = ENNReal.ofReal h := vol_cell h 0
  · intro k _ l _ hkl
    exact Disjoint.mono (fun x hx => hx.2) (fun x hx => hx.2)
      (Disjoint.preimage _ (cell_disj hh hkl))
  · intro k _; exact pairSet_meas h t 0 k

lemma integrand_eq (N : ℕ) (a : ℕ → ℕ) (h t x : ℝ) :
    ENNReal.ofReal (stepF N a h (t - x) * stepF N a h x)
      = ∑ i ∈ range N, ∑ j ∈ range N,
          ((a i * a j : ℕ) : ENNReal) * (pairSet h t i j).indicator 1 x := by
  unfold stepF
  rw [mul_comm, Finset.sum_mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hx : x ∈ cell h i <;> by_cases hy : t - x ∈ cell h j <;>
        simp [Set.indicator, pairSet, hx, hy, ENNReal.ofReal_mul]
    · intro j _
      apply mul_nonneg <;> apply Set.indicator_nonneg <;> intro _ _ <;> positivity
  · intro i _
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg <;> apply Set.indicator_nonneg <;> intro _ _ <;> positivity

lemma autoconv_le (N : ℕ) (a : ℕ → ℕ) {h : ℝ} (hh : 0 < h) (M : ℕ)
    (hM : ∀ m < 2 * N, conv N a m ≤ M) (t : ℝ) :
    ∫ x, stepF N a h (t - x) * stepF N a h x ≤ h * M := by
  have hmeas : Measurable fun x => stepF N a h (t - x) * stepF N a h x :=
    ((stepF_meas N a h).comp (measurable_const.sub measurable_id)).mul (stepF_meas N a h)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => mul_nonneg (stepF_nonneg N a h _) (stepF_nonneg N a h _))
    hmeas.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  simp_rw [integrand_eq]
  rw [lintegral_finsetSum (range N) (f := fun i x => ∑ j ∈ range N,
      ((a i * a j : ℕ) : ENNReal) * (pairSet h t i j).indicator 1 x)
    (fun i _ => Finset.measurable_sum _ (fun j _ =>
      (measurable_one.indicator (pairSet_meas h t i j)).const_mul _))]
  have hL : ∀ i ∈ range N, ∫⁻ x, ∑ j ∈ range N,
        ((a i * a j : ℕ) : ENNReal) * (pairSet h t i j).indicator 1 x
      = ∑ j ∈ range N, ((a i * a j : ℕ) : ENNReal) * volume (pairSet h t 0 (i + j)) := by
    intro i _
    rw [lintegral_finsetSum (range N) (f := fun j x =>
        ((a i * a j : ℕ) : ENNReal) * (pairSet h t i j).indicator 1 x)
      (fun j _ => (measurable_one.indicator (pairSet_meas h t i j)).const_mul _)]
    apply Finset.sum_congr rfl
    intro j _
    rw [lintegral_const_mul _ (measurable_one.indicator (pairSet_meas h t i j)),
      lintegral_indicator_one (pairSet_meas h t i j), vol_pairSet]
  rw [Finset.sum_congr rfl hL]
  set L : ℕ → ENNReal := fun k => volume (pairSet h t 0 k) with hLdef
  have hre : ∑ i ∈ range N, ∑ j ∈ range N, ((a i * a j : ℕ) : ENNReal) * L (i + j)
      = ∑ k ∈ range (2 * N), (conv N a k : ENNReal) * L k := by
    have h1 : ∀ i ∈ range N, ∀ j ∈ range N, ((a i * a j : ℕ) : ENNReal) * L (i + j)
        = ∑ k ∈ range (2 * N), if i + j = k then ((a i * a j : ℕ) : ENNReal) * L k else 0 := by
      intro i hi j hj
      rw [Finset.sum_ite_eq, if_pos (by simp at hi hj ⊢; omega)]
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => h1 i hi j hj))]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [conv, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp
  rw [hre]
  calc ∑ k ∈ range (2 * N), (conv N a k : ENNReal) * L k
      ≤ ∑ k ∈ range (2 * N), (M : ENNReal) * L k := by
        apply Finset.sum_le_sum
        intro k hk
        gcongr
        exact_mod_cast hM k (Finset.mem_range.mp hk)
    _ = (M : ENNReal) * ∑ k ∈ range (2 * N), L k := by rw [Finset.mul_sum]
    _ ≤ (M : ENNReal) * ENNReal.ofReal h := by
        gcongr; exact sum_vol_pairSet hh t _
    _ = ENNReal.ofReal (h * M) := by
        rw [ENNReal.ofReal_mul hh.le, ENNReal.ofReal_natCast, mul_comm]

/-- **Step-function upper bound.** -/
theorem C1a_le_of_steps (N : ℕ) (hN : 0 < N) (a : ℕ → ℕ) (M S0 : ℕ) (hS0 : 0 < S0)
    (hS : S0 ≤ ∑ i ∈ range N, a i) (hM : ∀ m < 2 * N, conv N a m ≤ M) :
    Constant1a.C1a ≤ (2 * N * M : ℝ) / (S0 : ℝ) ^ 2 := by
  set h : ℝ := 1 / (2 * N) with hdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := by positivity
  have hS0r : (0 : ℝ) < S0 := by exact_mod_cast hS0
  have hSr : (S0 : ℝ) ≤ ∑ i ∈ range N, (a i : ℝ) := by exact_mod_cast hS
  set S : ℝ := ∑ i ∈ range N, (a i : ℝ) with hSdef
  unfold Constant1a.C1a
  apply Real.sSup_le _ (by positivity)
  intro C hC
  have hsup : sSup {∫ x, stepF N a h (t - x) * stepF N a h x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)}
      ≤ h * M := by
    apply Real.sSup_le _ (by positivity)
    rintro _ ⟨t, _, rfl⟩
    exact autoconv_le N a hh M hM t
  have key := hC (stepF_nonneg N a h) (stepF_memLp N a h)
  rw [stepF_integral N hN a] at key
  have key2 : C * (h * S) ^ 2 ≤ h * M := le_trans key hsup
  rw [le_div_iff₀ (by positivity)]
  have hMr : (0 : ℝ) ≤ M := by positivity
  rcases le_or_gt C 0 with hC0 | hC0
  · have : C * (S0 : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 (by positivity)
    have : (0 : ℝ) ≤ 2 * N * M := by positivity
    linarith
  · have h2 : C * (S0 : ℝ) ^ 2 ≤ C * S ^ 2 := by
      gcongr
    have h3 : C * S ^ 2 * h ≤ M := by
      have : h * (C * S ^ 2 * h) ≤ h * M := by nlinarith
      exact le_of_mul_le_mul_left this hh
    have h4 : (2 * N : ℝ) * h = 1 := by rw [hdef]; field_simp
    have h5 : C * S ^ 2 ≤ 2 * N * M := by
      have : C * S ^ 2 = (C * S ^ 2 * h) * (2 * N) := by
        rw [mul_assoc (C * S ^ 2), mul_comm h, h4, mul_one]
      rw [this]
      have : (0 : ℝ) ≤ 2 * N := by positivity
      nlinarith
    linarith

end C1aUpper

/- Binning an arbitrary admissible function. -/

noncomputable section
namespace SidonSeries
open MeasureTheory Finset C1aUpper

def mass (f : ℝ → ℝ) : ℝ := ∫ x in (-1/4)..(1/4), f x
def profile (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, f (t-x) * f x
def peak (f : ℝ → ℝ) := sSup {profile f t | t ∈ Set.Icc (-1/2 : ℝ) (1/2)}

variable {f : ℝ → ℝ} {h : ℝ} {N : ℕ}

lemma peak_bdd (hf : MemLp f 2) : BddAbove {profile f t | t ∈ Set.Icc (-1/2 : ℝ) (1/2)} := by
  refine ⟨(∫ x, f x ^ 2) + ∫ x, f x ^ 2,?_⟩
  rintro _ ⟨t,_,rfl⟩
  have h1 : Integrable (fun x => f (t-x)^2) :=
    (hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_sq
  have h2 : Integrable (fun x => f (t-x)*f x) :=
    (hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_mul hf
  apply (integral_mono h2 (h1.add hf.integrable_sq)
    (fun x => by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (f (t-x)-f x),sq_nonneg (f x),sq_nonneg (f (t-x))])).trans_eq
  simp only [Pi.add_apply,integral_add h1 hf.integrable_sq]
  exact congrArg (· + ∫ x, f x^2) (integral_sub_left_eq_self (fun x => f x^2) volume t)

lemma profile_le (hf : MemLp f 2) {t : ℝ} (ht : t ∈ Set.Icc (-1/2 : ℝ) (1/2)) :
    profile f t ≤ peak f := le_csSup (peak_bdd hf) ⟨_,ht,rfl⟩

lemma peak_nn (h0 : 0 ≤ f) (hf : MemLp f 2) : 0 ≤ peak f :=
  (integral_nonneg (fun x => mul_nonneg (h0 (0-x)) (h0 x))).trans
    (profile_le hf (t:=0) (by constructor <;> norm_num))

lemma mass_nn (h0 : 0 ≤ f) : 0 ≤ mass f := by
  rw [mass,intervalIntegral.integral_of_le (by norm_num)]
  exact integral_nonneg h0

def piece (h : ℝ) (f : ℝ → ℝ) (i : ℕ) := (cell h i).indicator f
def weight (h : ℝ) (f : ℝ → ℝ) (i : ℕ) : ℝ := ∫ x, piece h f i x

lemma piece_int (hf : MemLp f 2) (h : ℝ) (i : ℕ) : Integrable (piece h f i) := by
  apply (integrable_indicator_iff (cell_meas h i)).mpr
  unfold cell
  exact (hf.restrict _).integrable (by norm_num)

lemma weight_nn (h0 : 0 ≤ f) (h : ℝ) (i : ℕ) : 0 ≤ weight h f i :=
  integral_nonneg (Set.indicator_nonneg (fun x _ => h0 x))

lemma total_weight (hf : MemLp f 2) (hh : 0 < h) (hn : (N:ℝ)*h = 1/2) :
    ∑ i ∈ range N, weight h f i = mass f := by
  let a (i : ℕ) : ℝ := -1/4 + i*h
  have hi (i : ℕ) : a i ≤ a (i+1) := by unfold a; push_cast; linarith
  have he (i) : cell h i = Set.Ioc (a i) (a (i+1)) := by simp [a,cell]
  have hm (i : ℕ) : IntegrableOn f (Set.Ioc (a i) (a (i+1))) := by
    rw [← he]
    exact (integrable_indicator_iff (cell_meas h i)).mp (piece_int hf h i)
  have hv (i) : weight h f i = ∫ x in a i..a (i+1), f x := by
    rw [weight,piece,integral_indicator (cell_meas h i),he,intervalIntegral.integral_of_le (hi i)]
  simp_rw [hv]
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hi i)).mpr (hm i))]
  have hN : a N = 1/4 := by unfold a; linarith
  rw [hN,show a 0 = -1/4 by simp [a]]
  rfl

def cross (h : ℝ) (f : ℝ → ℝ) (p : ℕ × ℕ) :=
  convolution (piece h f p.1) (piece h f p.2) (ContinuousLinearMap.mul ℝ ℝ) volume

lemma int_cross (hf : MemLp f 2) (h : ℝ) (p : ℕ × ℕ) :
    Integrable (cross h f p) :=
  Integrable.integrable_convolution _ (piece_int hf h _) (piece_int hf h _)

lemma integral_cross (hf : MemLp f 2) (h : ℝ) (p : ℕ × ℕ) :
    (∫ t, cross h f p t) = weight h f p.1 * weight h f p.2 :=
  integral_convolution (ContinuousLinearMap.mul ℝ ℝ) (piece_int hf h _) (piece_int hf h _)

def input (h : ℝ) (f : ℝ → ℝ) (t : ℝ) (p : ℕ × ℕ) (x : ℝ) :=
  piece h f p.1 x * piece h f p.2 (t-x)

lemma int_input (hf : MemLp f 2) (h t : ℝ) (p : ℕ × ℕ) : Integrable (input h f t p) :=
  (hf.indicator (cell_meas h p.1)).integrable_mul
    ((hf.indicator (cell_meas h p.2)).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume t))

lemma active {p : ℕ × ℕ} {t x : ℝ} (hne : input h f t p x ≠ 0) :
    x ∈ cell h p.1 ∧ t-x ∈ cell h p.2 := by
  constructor
  · by_contra ha; simp [input,piece,ha] at hne
  · by_contra ha; simp [input,piece,ha] at hne

lemma pointwise_bound (h0 : 0 ≤ f) (hh : 0 < h) (t x : ℝ) (E : Finset (ℕ × ℕ)) :
    ∑ p ∈ E, input h f t p x ≤ f (t-x)*f x := by
  by_cases ha : ∃ p ∈ E, input h f t p x ≠ 0
  · obtain ⟨p,hp,hn⟩ := ha
    obtain ⟨hx,hy⟩ := active hn
    rw [sum_eq_single_of_mem p hp]
    · simp [input,piece,hx,hy,mul_comm]
    · intro q _ hqp
      by_contra hq
      obtain ⟨hx',hy'⟩ := active hq
      apply hqp
      apply Prod.ext
      · by_contra hne; exact Set.disjoint_left.mp (cell_disj hh hne) hx' hx
      · by_contra hne; exact Set.disjoint_left.mp (cell_disj hh hne) hy' hy
  · push Not at ha
    rw [sum_eq_zero ha]
    exact mul_nonneg (h0 _) (h0 _)

lemma cross_le (h0 : 0 ≤ f) (hf : MemLp f 2) (hh : 0 < h) (t : ℝ) (E : Finset (ℕ × ℕ)) :
    ∑ p ∈ E, cross h f p t ≤ profile f t := by
  have hi := int_input hf h t
  change ∑ p ∈ E, (∫ x, input h f t p x) ≤ _
  rw [← integral_finsetSum E (fun i _ => hi i)]
  have h2 : Integrable (fun x => f (t-x)*f x) :=
    (hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_mul hf
  exact integral_mono (integrable_finsetSum E (fun i _ => hi i)) h2
    (fun x => pointwise_bound h0 hh t x E)

end SidonSeries
end

/- Sums along m consecutive antidiagonals are bounded by an interval of length (m+1)h. -/

noncomputable section
namespace SidonSeries
open MeasureTheory Finset C1aUpper

def band (N m k r : ℕ) : Finset (ℕ × ℕ) :=
  ((range N) ×ˢ (range N)).filter fun p => ∃ s ∈ range m, p.1 + p.2 + r + s = k

def start (h : ℝ) (m k r : ℕ) := -1/2 + ((k:ℝ)-r-m+1)*h

variable {f : ℝ → ℝ} {h t : ℝ} {N m k r : ℕ}

lemma band_support (hh : 0 < h) (hn : (N:ℝ)*h = 1/2) {p : ℕ × ℕ}
    (hp : p ∈ band N m k r) (hne : cross h f p t ≠ 0) :
    t ∈ Set.Icc (-1/2 : ℝ) (1/2) ∧
    t ∈ Set.Ioc (start h m k r) (start h m k r + ((m:ℝ)+1)*h) := by
  have hex : ∃ x, input h f t p x ≠ 0 := by
    by_contra! hall
    apply hne
    change (∫ x, input h f t p x) = 0
    simp [hall]
  obtain ⟨x,hx⟩ := hex
  obtain ⟨h1,h2⟩ := active hx
  simp only [cell,Set.mem_Ioc] at h1 h2
  obtain ⟨hp,s,hs,he⟩ := mem_filter.mp hp
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  have hi' : ((p.1:ℝ)+1)*h ≤ (N:ℝ)*h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi : p.1+1 ≤ N)) hh.le
  have hj' : ((p.2:ℝ)+1)*h ≤ (N:ℝ)*h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj : p.2+1 ≤ N)) hh.le
  constructor
  · constructor
    · linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) p.1) hh.le,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) p.2) hh.le]
    · linarith
  · subst k
    simp only [start,Set.mem_Ioc,Nat.cast_add]
    have hs' : ((s:ℝ)+1)*h ≤ (m:ℝ)*h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hs : s+1 ≤ m)) hh.le
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) hh.le]

lemma band_weight (h0 : 0 ≤ f) (hf : MemLp f 2) (hh : 0 < h) (hn : (N:ℝ)*h = 1/2)
    (m k r : ℕ) :
    ∑ p ∈ band N m k r, weight h f p.1 * weight h f p.2 ≤ ((m:ℝ)+1)*h*peak f := by
  let E := band N m k r
  let I := Set.Ioc (start h m k r) (start h m k r + ((m:ℝ)+1)*h)
  let g (t) := ∑ p ∈ E, cross h f p t
  have hm : MeasurableSet I := measurableSet_Ioc
  have hi : Integrable (I.indicator fun _ => peak f) := by
    rw [integrable_indicator_iff hm]
    unfold I
    exact integrableOn_const (by simp [Real.volume_Ioc])
  have hu (t : ℝ) : g t ≤ I.indicator (fun _ => peak f) t := by
    by_cases hne : ∃ p ∈ E, cross h f p t ≠ 0
    · obtain ⟨p,hp,hp'⟩ := hne
      obtain ⟨ht,ht'⟩ := band_support hh hn hp hp'
      rw [Set.indicator_of_mem (show t ∈ I from ht')]
      exact (cross_le h0 hf hh t E).trans (profile_le hf ht)
    · push Not at hne
      rw [show g t = 0 from sum_eq_zero hne]
      exact Set.indicator_nonneg (fun _ _ => peak_nn h0 hf) _
  have hg : Integrable g := integrable_finsetSum E (fun p _ => int_cross hf h p)
  calc
    _ = ∫ t, g t := by
      unfold g
      rw [integral_finsetSum E (fun p _ => int_cross hf h p)]
      simp_rw [integral_cross hf]
      rfl
    _ ≤ _ := integral_mono hg hi hu
    _ = _ := by
      rw [integral_indicator hm,setIntegral_const,smul_eq_mul]
      unfold I
      rw [Real.volume_real_Ioc_of_le (by apply le_add_of_nonneg_right; positivity)]
      ring

lemma band_sum (h0 : 0 ≤ f) (hf : MemLp f 2) (hh : 0 < h) (hn : (N:ℝ)*h = 1/2)
    (m k r : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, ∑ s ∈ range m,
      if i+j+r+s = k then weight h f i * weight h f j else 0) ≤ ((m:ℝ)+1)*h*peak f := by
  apply le_trans _ (band_weight h0 hf hh hn m k r)
  rw [band,sum_filter,sum_product]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases he : ∃ s ∈ range m, i+j+r+s = k
  · rw [if_pos he]
    obtain ⟨s,hs,rfl⟩ := he
    rw [sum_eq_single_of_mem s hs,if_pos rfl]
    intro u _ hne
    exact if_neg (by omega)
  · rw [if_neg he]
    exact le_of_eq (sum_eq_zero fun s hs => if_neg fun h => he ⟨s,hs,h⟩)

end SidonSeries
end

/- Smooth by all shifts from zero to m−1, before rounding. -/

noncomputable section
namespace SidonSeries
open MeasureTheory Finset

def smooth (N m : ℕ) (a : ℕ → ℝ) (u : ℕ) :=
  ∑ r ∈ range m, ∑ i ∈ range N, if i+r = u then a i else 0

def diagonal (L : ℕ) (b : ℕ → ℝ) (k : ℕ) :=
  ∑ i ∈ range L, ∑ j ∈ range L, if i+j = k then b i * b j else 0

variable {N m L : ℕ} {f : ℝ → ℝ} {h : ℝ}

lemma smooth_nonneg {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (u : ℕ) : 0 ≤ smooth N m a u :=
  sum_nonneg fun _ _ => sum_nonneg fun i _ => by split <;> simp [ha]

lemma pushed (hL : N+m = L) (a g : ℕ → ℝ) :
    ∑ u ∈ range L, smooth N m a u * g u =
      ∑ r ∈ range m, ∑ i ∈ range N, a i * g (i+r) := by
  unfold smooth
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hm : i+r ∈ range L := mem_range.mpr (by
    have := mem_range.mp hr
    have := mem_range.mp hi
    omega)
  rw [sum_eq_single_of_mem (i+r) hm,if_pos rfl]
  intro u _ hne
  rw [if_neg (Ne.symm hne),zero_mul]

lemma smooth_mass (hL : N+m = L) (a : ℕ → ℝ) :
    ∑ u ∈ range L, smooth N m a u = (m:ℝ) * ∑ i ∈ range N, a i := by
  simpa using pushed hL a (fun _ => 1)

lemma diagonal_trans (hL : N+m = L) (a : ℕ → ℝ) (k : ℕ) :
    diagonal L (smooth N m a) k =
    ∑ r ∈ range m, ∑ i ∈ range N, ∑ j ∈ range N, ∑ s ∈ range m,
      if i+j+r+s = k then a i * a j else 0 := by
  let b := smooth N m a
  let g (u : ℕ) := ∑ v ∈ range L, b v * (if u+v = k then 1 else 0)
  have h1 : diagonal L b k = ∑ u ∈ range L, b u * g u := by
    simp [g,diagonal,mul_sum]
  rw [h1,pushed hL a g]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro i _
  unfold g b
  rw [pushed hL a (fun v => if i+r+v = k then 1 else 0),sum_comm]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro s _
  rw [show i+r+(j+s) = i+j+r+s by omega]
  simp

lemma smooth_diagonal_le (h0 : 0 ≤ f) (hf : MemLp f 2) (hh : 0 < h) (hn : (N:ℝ)*h = 1/2)
    (hL : N+m = L) (k : ℕ) :
    diagonal L (smooth N m (weight h f)) k ≤ (m:ℝ) * (((m:ℝ)+1)*h*peak f) := by
  rw [diagonal_trans hL]
  apply (sum_le_sum (s:=range m) fun r _ => band_sum h0 hf hh hn m k r).trans_eq
  simp

lemma smooth_profile (h0 : 0 ≤ f) (hf : MemLp f 2) (hN : 0 < N) (hL : N+m = L) :
    ∃ b : ℕ → ℝ, (∀ i, 0 ≤ b i) ∧ (∑ i ∈ range L, b i) = m * mass f ∧
      ∀ k, diagonal L b k ≤ (m:ℝ) * (((m:ℝ)+1)*(1/(2*N))*peak f) := by
  let h : ℝ := 1/(2*N)
  have hh : 0 < h := by unfold h; positivity
  have hn : (N:ℝ) * h = 1/2 := by unfold h; field_simp
  refine ⟨smooth N m (weight h f),smooth_nonneg (weight_nn h0 h),?_,
    smooth_diagonal_le h0 hf hh hn hL⟩
  rw [smooth_mass hL,total_weight hf hh hn]

end SidonSeries
end

/- Finite counts and an elementary upper estimate. -/

namespace SidonSeries
open Finset C1aUpper

def width (m : ℕ) := m * (m+1)
def scale (m : ℕ) := (m+1)^2
def goal (m : ℕ) := m^2 * (m+1)
def cap (m : ℕ) := scale m * m
abbrev Vec (m : ℕ) := Fin (width m) → Fin (cap m+1)

def readAt {m} (v : Vec m) (i : ℕ) : ℕ := if h : i < width m then (v ⟨i,h⟩).val else 0

def score {m} (v : Vec m) : ℕ :=
  (range (2*width m)).sup fun k => conv (width m) (readAt v) k

def load {m} (v : Vec m) : ℕ := ∑ i ∈ range (width m), readAt v i

def hits (m t : ℕ) : ℕ :=
  (univ.filter fun v : Vec m => goal m ≤ load v ∧ score v ≤ t).card

def cutoff (m : ℕ) := width m * (width m * (m*m))

def tally (m : ℕ) := ((range (cutoff m)).filter fun t => hits m t = 0).card

def upper (m : ℕ) : ℚ := (2 * (width m:ℚ) * tally m) / (goal m : ℚ)^2

lemma hits_pos {m t : ℕ} : 0 < hits m t ↔ ∃ v : Vec m, goal m ≤ load v ∧ score v ≤ t := by
  simp [hits,card_pos,Finset.Nonempty]

lemma width_pos {m : ℕ} (hm : 0 < m) : 0 < width m := by unfold width; positivity
lemma goal_pos {m : ℕ} (hm : 0 < m) : 0 < goal m := by unfold goal; positivity
lemma scale_pos (m : ℕ) : 0 < scale m := by unfold scale; positivity
lemma width_eq (m : ℕ) : m^2 + m = width m := by unfold width; ring
lemma cap_eq (m : ℕ) : cap m = goal m + width m := by unfold cap scale goal width; ring

lemma hits_cutoff (m : ℕ) : 0 < hits m (cutoff m) := by
  have hc : m < cap m + 1 := by rw [cap_eq,← width_eq]; omega
  let v : Vec m := fun _ => ⟨m,hc⟩
  have he (i) (hi : i ∈ range (width m)) : readAt v i = m := dif_pos (mem_range.mp hi)
  refine hits_pos.mpr ⟨v,?_,?_⟩
  · unfold load
    rw [sum_congr rfl he,sum_const,card_range,smul_eq_mul,goal,width]
    exact le_of_eq (by ring)
  · apply Finset.sup_le
    intro k _
    unfold conv
    apply le_trans _ (show (∑ _i ∈ range (width m), ∑ _j ∈ range (width m), m*m) ≤ cutoff m
      by simp [cutoff])
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    rw [he i hi,he j hj]
    split <;> omega

lemma tally_spec (m : ℕ) :
    (∃ v : Vec m, goal m ≤ load v ∧ score v ≤ tally m) ∧
    ∀ v : Vec m, goal m ≤ load v → tally m ≤ score v := by
  have hex : ∃ t, 0 < hits m t := ⟨cutoff m,hits_cutoff m⟩
  let a := Nat.find hex
  have ha : 0 < hits m a := Nat.find_spec hex
  have hle : a ≤ cutoff m := Nat.find_min' hex (hits_cutoff m)
  have hmin (v : Vec m) (h : goal m ≤ load v) : a ≤ score v :=
    Nat.find_min' hex (hits_pos.mpr ⟨v,h,le_rfl⟩)
  have hE : ((range (cutoff m)).filter fun t => hits m t = 0) = range a := by
    ext t
    rw [mem_filter,mem_range,mem_range]
    constructor
    · rintro ⟨_,ht⟩
      by_contra! h
      obtain ⟨v,hv,hs⟩ := hits_pos.mp ha
      exact (hits_pos.mpr ⟨v,hv,hs.trans h⟩).ne' ht
    · intro h
      exact ⟨h.trans_le hle,Nat.eq_zero_of_not_pos (Nat.find_min hex h)⟩
  rw [tally,hE,card_range]
  exact ⟨hits_pos.mp ha,hmin⟩

lemma upper_bound {m : ℕ} (hm : 0 < m) : Constant1a.C1a ≤ (upper m : ℝ) := by
  obtain ⟨v,hload,hscore⟩ := (tally_spec m).1
  unfold upper
  push_cast
  apply C1a_le_of_steps _ (width_pos hm) (readAt v) _ _ (goal_pos hm) hload
  intro k hk
  exact (le_sup (s:=range (2*width m)) (f:=fun j => conv (width m) (readAt v) j)
    (mem_range.mpr hk)).trans hscore

lemma two_bound : Constant1a.C1a ≤ 2 := by
  have h := C1a_le_of_steps 1 (by decide) (fun _ => 1) 1 1
    (by decide) (by decide) (by intro k hk; interval_cases k <;> decide)
  norm_num at h
  exact h

end SidonSeries

/- Integer quantization and the lower estimate valid for every admissible function. -/

noncomputable section
namespace SidonSeries
open MeasureTheory Finset C1aUpper

variable {m : ℕ} {A : ℝ} {b : ℕ → ℝ}

lemma quantize (ha : 0 < A) (hb : ∀ i, 0 ≤ b i)
    (hs : ∑ i ∈ range (width m), b i = m * A) :
    ∃ v : Vec m, goal m ≤ load v ∧
      ∀ i ∈ range (width m), (readAt v i:ℝ) * A ≤ (scale m:ℝ) * b i := by
  let z (i : ℕ) := (scale m:ℝ) * b i / A
  have hz (i) : 0 ≤ z i := div_nonneg (mul_nonneg (by positivity) (hb i)) ha.le
  have htotal : ∑ i ∈ range (width m), z i = (cap m:ℝ) := by
    unfold z
    rw [← sum_div,← mul_sum,hs,cap,Nat.cast_mul]
    field_simp
  have hle (i : Fin (width m)) : ⌊z i⌋₊ < cap m + 1 := by
    have h : z i ≤ (cap m:ℝ) :=
      (single_le_sum (f:=z) (fun j _ => hz j) (mem_range.mpr i.isLt)).trans_eq htotal
    exact Nat.lt_succ_of_le (Nat.cast_le.mp ((Nat.floor_le (hz i)).trans h))
  let v : Vec m := fun i => ⟨⌊z i⌋₊,hle i⟩
  have he (i) (hi : i ∈ range (width m)) : readAt v i = ⌊z i⌋₊ :=
    dif_pos (mem_range.mp hi)
  refine ⟨v,?_,?_⟩
  · have h (i) (hi : i ∈ range (width m)) : z i ≤ (readAt v i : ℝ)+1 := by
      rw [he i hi]; exact (Nat.lt_floor_add_one _).le
    have hl := sum_le_sum h
    rw [htotal,cap_eq,Nat.cast_add,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
      mul_one] at hl
    exact_mod_cast (le_of_add_le_add_right hl)
  · intro i hi
    rw [he i hi]
    exact (le_div_iff₀ ha).mp (Nat.floor_le (hz i))

lemma rounded_diagonal (v : Vec m) (hA : 0 < A)
    (hl : ∀ i ∈ range (width m), (readAt v i:ℝ)*A ≤ (scale m:ℝ)*b i) (k : ℕ) :
    (conv (width m) (readAt v) k : ℝ) * A^2 ≤
      (scale m:ℝ)^2 * diagonal (width m) b k := by
  unfold conv diagonal
  push_cast
  simp_rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  split
  · have h1 := hl i hi
    have h2 := hl j hj
    have h3 := mul_le_mul h1 h2 (by positivity) ((show 0 ≤ (readAt v i:ℝ)*A by positivity).trans h1)
    linarith
  · simp

lemma tally_le_peak {f : ℝ → ℝ} (hm : 0 < m) (h0 : 0 ≤ f) (hf : MemLp f 2) :
    (tally m:ℝ) * (mass f)^2 ≤
      (scale m:ℝ)^2 * ((m:ℝ) * (((m:ℝ)+1)*(1/(2*(m:ℝ)^2))*peak f)) := by
  rcases (mass_nn h0).eq_or_lt with hA|hA
  · rw [← hA]
    have := peak_nn h0 hf
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  obtain ⟨b,hb,hs,hd⟩ := smooth_profile h0 hf (by positivity) (width_eq m)
  obtain ⟨v,hv,hl⟩ := quantize hA hb hs
  have hw := width_pos hm
  obtain ⟨k,_,hk⟩ := exists_mem_eq_sup (range (2*width m)) (nonempty_range_iff.mpr
    (by positivity)) (fun k => conv (width m) (readAt v) k)
  have hmin : tally m ≤ conv (width m) (readAt v) k := ((tally_spec m).2 v hv).trans_eq hk
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmin) (sq_nonneg _)).trans
  apply (rounded_diagonal v hA hl k).trans
  simpa only [Nat.cast_pow] using mul_le_mul_of_nonneg_left (hd k) (sq_nonneg (scale m:ℝ))

def lower (m : ℕ) : ℚ :=
  (2*(m:ℚ)^2*tally m) / ((scale m:ℚ)^2 * m * (m+1:ℚ))

lemma admissible_bdd :
    BddAbove {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 → C * mass f ^ 2 ≤ peak f} := by
  let h : ℝ := 1/(2*(1:ℕ))
  let g := stepF 1 (fun _ => 1) h
  refine ⟨4*peak g,?_⟩
  intro C hC
  have hh : mass g = 1/2 := by
    simpa [mass,g,h] using stepF_integral 1 (by decide) (fun _ => 1)
  have hu : C * (mass g)^2 ≤ peak g := hC (stepF_nonneg _ _ _) (stepF_memLp _ _ _)
  rw [hh] at hu
  linarith

lemma lower_bound (hm : 0 < m) : (lower m : ℝ) ≤ Constant1a.C1a := by
  apply le_csSup admissible_bdd
  intro f h0 hf
  have h := tally_le_peak hm h0 hf
  unfold lower
  push_cast
  have hs := scale_pos m
  field_simp at h ⊢
  linarith

end SidonSeries
end

/- An exact series of rationals with a certified geometric truncation error. -/

namespace SidonSeries
open Filter Finset

def records : ℕ → ℚ
  | 0 => 2
  | n+1 => min (records n) (upper (2^n))

def drop (n : ℕ) : ℚ := records n - records (n+1)

lemma ratio (m : ℕ) (hm : 0 < m) :
    ((m:ℝ)/(m+1:ℝ))^4 * (upper m:ℝ) = (lower m:ℝ) := by
  unfold upper width goal lower scale
  push_cast
  field_simp

lemma records_bound (n : ℕ) : Constant1a.C1a ≤ (records n : ℝ) ∧ (records n : ℝ) ≤ 2 := by
  induction n with
  | zero => simpa [records] using two_bound
  | succ n ih =>
    rw [records,Rat.cast_min]
    exact ⟨le_min ih.1 (upper_bound (by positivity)),(min_le_left _ _).trans ih.2⟩

lemma records_step (n : ℕ) : records (n+1) ≤ records n := by
  rw [records]
  exact min_le_left _ _

lemma quartic (m : ℕ) : 1 - ((m:ℝ)/(m+1:ℝ))^4 ≤ 4 / (m+1:ℝ) := by
  field_simp
  nlinarith [show (0:ℝ) ≤ m by positivity,sq_nonneg (m:ℝ)]

lemma records_accuracy (n : ℕ) :
    (records (n+1):ℝ) - Constant1a.C1a ≤ 8 / ((2:ℝ)^n + 1) := by
  let m : ℕ := 2^n
  have hm : 0 < m := by unfold m; positivity
  let x : ℝ := m / (m+1:ℝ)
  have hx : x ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hx0 : 0 ≤ x := by unfold x; positivity
  have h4 : 0 ≤ 1-x^4 := sub_nonneg.mpr (pow_le_one₀ hx0 hx)
  have hu : (records (n+1):ℝ) ≤ upper m := by
    rw [records,Rat.cast_min]
    exact min_le_right _ _
  have hl : x^4 * (records (n+1):ℝ) ≤ Constant1a.C1a :=
    (mul_le_mul_of_nonneg_left hu (by positivity)).trans
      ((ratio m hm).le.trans (lower_bound hm))
  calc
    _ ≤ (1-x^4)*(records (n+1):ℝ) := by linarith
    _ ≤ (1-x^4)*2 := mul_le_mul_of_nonneg_left (records_bound _).2 h4
    _ ≤ (4/(m+1:ℝ))*2 := mul_le_mul_of_nonneg_right (quartic m) (by norm_num)
    _ = _ := by unfold m; push_cast; ring

lemma records_limit : Tendsto (fun n => (records n:ℝ)) atTop (nhds Constant1a.C1a) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h : Tendsto (fun n : ℕ => (8:ℝ) / (2^n+1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
  have h' : Tendsto (fun n : ℕ => Constant1a.C1a + 8 / (2^n+1)) atTop
      (nhds Constant1a.C1a) := by simpa using h.const_add Constant1a.C1a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => (records_bound _).1) (fun n => by linarith [records_accuracy n])

lemma exact_series : HasSum (fun n => (drop n:ℝ)) (2 - Constant1a.C1a) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by
    unfold drop
    exact_mod_cast sub_nonneg.mpr (records_step n))]
  have hsum (n) : ∑ i ∈ range n, (drop i:ℝ) = 2 - (records n:ℝ) := by
    induction n with
    | zero => simp [records]
    | succ n ih =>
      rw [sum_range_succ,ih,drop,Rat.cast_sub]
      ring
  simp_rw [hsum]
  exact tendsto_const_nhds.sub records_limit

end SidonSeries

noncomputable def OMA.answer : ℝ := 2 - ∑' n, (SidonSeries.drop n : ℝ)

theorem OMA.solution : Constant1a.c1a_eq.answer = OMA.answer →
    type_of% @Constant1a.c1a_eq := by
  intro h
  rw [h,OMA.answer,SidonSeries.exact_series.tsum_eq]
  ring
