import OMAStatements.S_mo_290207
import Mathlib

/-!
# Certified integration by coordinate projections

Question by user119370 (CC BY-SA), https://mathoverflow.net/questions/290207
Proof and implementation by @asieke with GPT-6.3 Astra.

## Algorithm

Use exact real closed field decision on rational coefficients. Decide
whether there is a real box bound. For a yes answer, doubling positive
integers finds B. Dimension is determined by testing whether some
coordinate projection has interior. In dimension zero use counting
measure, also taking the empty set to have integral zero. Check for
poles on D. For pole-free input, compactness similarly gives U by
doubling. All these decisions use only real quantifiers. The last two
coordinate tests for boundedness and dimension are justified below.

Use the layer functions from the statement. They avoid constructing
charts or requiring the user to supply a parametrization. For a point
x, test the tangent cone by the displayed first-order predicate. Ask
for a symmetric idempotent whose fixed space is that cone. When the cone
is a plane this is exactly its unique orthogonal projector. Discard
points where this test fails. No search for a numerical tangent basis
is needed. Each layer predicate, including the square root via a
nonnegative auxiliary variable, is again first-order.

Here is how to obtain the three natural numbers M,q,r used by Lean.
Use cylindrical algebraic decomposition with the parameters first.
In the induced decomposition of a fiber every cell is either a point
or has infinitely many points. A bound M for the number of cells
therefore bounds both finite counts and their difference in modulus.
One can instead increment M until every fiber has either at most M
points or contains infinitely many points. Infinitude here is a
first-order test, since some coordinate projection must contain an
open interval, by semialgebraicity. For each possible count eliminate
quantifiers in the level test (at least j distinct points, with
infinitude handled separately). Collect all weak polynomial inequalities,
writing equality with two inequalities. Use the number of tests for q
and the largest degree for r, maximizing across coordinate choices and
padding by zeroes. Specialization to any line in one coordinate cannot
increase degree. This gives exactly 'Signs', including at exceptional
parameter values. In particular all samples are exact integer queries.
The real closed field algorithms are standard external primitives.

## Why this integral convention gives intrinsic volume

Use the classical area formula on the smooth k-dimensional strata of a
finite semialgebraic stratification, ignoring their lower dimensional
frontiers. Such strata have finite area in a bounded semialgebraic set.
At a regular point let T be the d by k matrix of an orthonormal frame.
For coordinates s the tangential Jacobian is |det T_s|. Its square is
the principal minor of T Tᵀ used in 'sheet'. By Cauchy-Binet the sum of
these squares is det(Tᵀ T) = 1. For this projection integrate the two
height counts, multiplying by U. At almost every projected point this
gives the sum over its fiber of density times |det T_s|. Integrating in
projected coordinates converts the sum to the area integral of density
times |det T_s|². The factor (2B)^k undoes the affine change of variables.
Infinite fibers are immaterial by the area formula, and lower dimensional
strata have null projections. Summation gives the required measure.
The layer functions are bounded Borel functions, so the order of the
unit interval integrals agrees with this computation. This interpretation
relies on the standard area formula, as opposed to a formal derivation
of geometric measure theory in this file.

## Error

On each line count the distinct real roots of the nonzero test
polynomials. Only half-open mesh intervals containing such a root can
give an error at the right endpoint, and each root is charged at most
once. Finite averaging preserves this bound. To iterate, first integrate
the already discretized inner grid in the outer variable. Uniform
approximation of the inner integral also proves measurability. This
gives a bound linear in dimension times the one-dimensional bound,
without a smoothness assumption on the count. Use a positive grid size
at least budget times 2^h for absolute error at most 2^(-h). This is
a terminating method, with no efficiency claim.

## Checks for the two examples

For the unit circle, projecting onto x gives J=|y|. With B=U=1 the
positive height samples satisfy x²+t²<1. For the two closed quarter
circles there is just one sheet at nonzero x. At x=0 the endpoints
have a one-sided cone and are omitted. The y projection gives identical
counts. For all real x,t the signed layer is determined by tests on
both signs of x²+t²−1, the sign of t and, in the second case, equality
of x to zero. Thus M=2, q=5, r=2 work. The bound is 320/N. At N=2^20
the exact grid gives approximately 6.2831814823 and 3.1415869265.
The following companion Python uses integer square roots to sum over
heights. These examples are separate from the general Lean proof.

```python
from math import isqrt
from fractions import Fraction

def grids(N):
    full = pieces = 0
    for j in range(1,N+1):
        u = 2*j - N
        # Count positive integers h with u²+h² < N².
        v = isqrt(max(0,N*N-u*u-1))
        full += 2*v
        pieces += (u!=0)*v
    # Two coordinate projections and a factor of two from the box.
    return Fraction(4*full,N*N), Fraction(4*pieces,N*N)

print(grids(2**20))
```

Related work includes Yoshinaga https://arxiv.org/abs/0805.0349 on
elementary periods, Cho, Park and Ziegler on computing periods, Lairez,
Mezzarobba and Safey El Din https://arxiv.org/abs/1904.11705 on compact
semialgebraic volumes and Breiding and Marigliano
https://arxiv.org/abs/1810.06271 on random linear slices. Here we use
only coordinate projections with a second Jacobian to handle arbitrary
codimension, and deterministic tensor grids.
-/

namespace PeriodGrid
open OMA.S_mo_290207 MeasureTheory Filter Finset Classical
noncomputable section

variable {M q r m N C : ℕ} {f : List ℝ → ℝ}

def Line (M C : ℕ) (g : ℝ → ℝ) : Prop :=
  (∀ x, |g x| ≤ M) ∧ Measurable g ∧ ∃ E : Finset ℝ, E.card ≤ C ∧
    ∀ x y, x ≤ y → g x ≠ g y → ∃ z ∈ E, x ≤ z ∧ z ≤ y

lemma sign_line (g : ℝ → ℝ) (h : ∀ x, |g x| ≤ M)
    (p : Fin q → Polynomial ℝ) (hd : ∀ i, (p i).natDegree ≤ r)
    (hs : ∀ x y, (∀ i, (p i).eval x ≤ 0 ↔ (p i).eval y ≤ 0) → g x = g y) :
    Line M (q*r) g := by
  let a (x : ℝ) (i : Fin q) : Bool := if (p i).eval x ≤ 0 then true else false
  have ha : Measurable a := by
    apply measurable_pi_lambda
    intro i
    exact Measurable.ite (measurableSet_le (p i).continuous.measurable measurable_const)
      measurable_const measurable_const
  let t (b : Fin q → Bool) : ℝ := g (Function.invFun a b)
  have he : g = t ∘ a := by
    funext x
    refine hs _ _ fun i => ?_
    have e := congrFun (Function.invFun_eq ⟨x,rfl⟩ : a (Function.invFun a (a x)) = a x) i
    simpa [a] using e.symm
  refine ⟨h, he.symm ▸ (measurable_of_finite t).comp ha,
    univ.biUnion (fun i => (p i).roots.toFinset),?_,?_⟩
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ : Fin q, r := sum_le_sum fun i _ =>
        (Multiset.toFinset_card_le _).trans ((p i).card_roots'.trans (hd i))
      _ = _ := by simp
  · intro x y hxy hne
    have hn : ¬ ∀ i, (p i).eval x ≤ 0 ↔ (p i).eval y ≤ 0 := fun e => hne (hs x y e)
    obtain ⟨i,hi⟩ := not_forall.mp hn
    have hp : p i ≠ 0 := fun e => hi (by simp [e])
    have : ∃ z ∈ Set.Icc x y, (p i).eval z = 0 := by
      by_cases hx : (p i).eval x ≤ 0
      · have hy := lt_of_not_ge fun hy => hi ⟨fun _ => hy,fun _ => hx⟩
        exact intermediate_value_Icc hxy (p i).continuous.continuousOn ⟨hx,hy.le⟩
      · have hy : (p i).eval y ≤ 0 := by
          by_contra e
          exact hi (iff_of_false hx e)
        exact intermediate_value_Icc' hxy (p i).continuous.continuousOn ⟨hy,(lt_of_not_ge hx).le⟩
    obtain ⟨z,hz,heval⟩ := this
    exact ⟨z,mem_biUnion.mpr ⟨i,mem_univ _,Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hp).mpr heval)⟩,hz⟩

lemma on_line (hf : Signs m M q r f) (l t : List ℝ)
    (hl : l.length + t.length + 1 = m) :
    Line M (q*r) (fun x => f (l ++ x::t)) := by
  obtain ⟨p,hd,hs⟩ := hf.2 l t hl
  exact sign_line _ (fun x => hf.1 _ (by simp; omega)) p hd hs

lemma tail_sign (hf : Signs (m+1) M q r f) (x : ℝ) :
    Signs m M q r (fun l => f (x::l)) := by
  refine ⟨fun w hw => hf.1 _ (by simp [hw]),fun l t h => ?_⟩
  exact hf.2 (x::l) t (by simp; omega)

lemma bounded_integral {g : ℝ → ℝ} (a b : ℝ) (hg : AEStronglyMeasurable g volume)
    (hb : ∀ x, |g x| ≤ M) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  exact (show Integrable (fun _ => (M:ℝ)) (volume.restrict (Set.uIoc a b)) from intervalIntegrable_iff.mp intervalIntegrable_const).mono' (hg.restrict)
    (Eventually.of_forall fun x => by simpa using hb x)

end
end PeriodGrid

namespace PeriodGrid
open OMA.S_mo_290207 MeasureTheory Filter Finset Classical
noncomputable section
variable {M C N : ℕ} {g : ℝ → ℝ}

def node (N j : ℕ) : ℝ := (j:ℝ)/N

def mean (N : ℕ) (g : ℝ → ℝ) := (N:ℝ)⁻¹ * ∑ i ∈ range N, g (node N (i+1))

lemma node_mono (hN : 0 < N) : StrictMono (node N) := fun _ _ h =>
  div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

lemma one (hN : 0 < N) (hg : Line M C g) :
    |mean N g - ∫ x in (0:ℝ)..1, g x| ≤ 2*M*C/N := by
  obtain ⟨hB,hg,E,hE,hcross⟩ := hg
  let bad := (range N).filter fun i => ∃ z ∈ E, z ∈ Set.Ioc (node N i) (node N (i+1))
  have hcount : bad.card ≤ C := by
    have ex (i) (hi : i ∈ bad) : ∃ z ∈ E, z ∈ Set.Ioc (node N i) (node N (i+1)) :=
      (mem_filter.mp hi).2
    choose! z hz hmem using ex
    refine le_trans (card_le_card_of_injOn z (fun i hi => hz i hi) ?_) hE
    intro i hi j hj heq
    have h₁ := hmem i hi
    have h₂ := hmem j hj
    rw [heq] at h₁
    rcases lt_trichotomy i j with h|h|h
    · exact (not_lt_of_ge (h₁.2.trans ((node_mono hN).monotone h)) h₂.1).elim
    · exact h
    · exact (not_lt_of_ge (h₂.2.trans ((node_mono hN).monotone h)) h₁.1).elim
  have hint (i : ℕ) := bounded_integral (node N i) (node N (i+1)) hg.aestronglyMeasurable hB
  let err := fun i => (N:ℝ)⁻¹ * g (node N (i+1)) -
    ∫ x in node N i..node N (i+1), g x
  have hstep (i : ℕ) : node N (i+1) - node N i = (N:ℝ)⁻¹ := by
    simp [node,add_div]
  have he (i : ℕ) : err i =
      ∫ x in node N i..node N (i+1), g (node N (i+1)) - g x := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint i),
      intervalIntegral.integral_const,hstep,smul_eq_mul]
  have heq : mean N g - (∫ x in (0:ℝ)..1, g x) = ∑ i ∈ bad, err i := by
    calc
      _ = ∑ i ∈ range N, err i := by
        simp only [err,sum_sub_distrib,← mul_sum]
        rw [intervalIntegral.sum_integral_adjacent_intervals (a:=node N) (fun k _ => hint k)]
        simp [mean,node,hN.ne']
      _ = _ := by
        symm
        apply sum_subset (filter_subset _ _)
        intro i hi hnot
        rw [he,← intervalIntegral.integral_zero (a:=node N i) (b:=node N (i+1)) (μ:=volume)]
        apply intervalIntegral.integral_congr_ae
        apply Eventually.of_forall
        intro x hx
        rw [Set.uIoc_of_le ((node_mono hN).monotone (Nat.le_succ i))] at hx
        apply sub_eq_zero.mpr
        symm
        by_contra hne
        obtain ⟨z,hz,h₁,h₂⟩ := hcross _ _ hx.2 hne
        exact hnot (mem_filter.mpr ⟨hi,z,hz,hx.1.trans_le h₁,h₂⟩)
  rw [heq]
  calc
    _ ≤ ∑ i ∈ bad, |err i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ bad, 2*(M:ℝ) * (N:ℝ)⁻¹ := by
      refine sum_le_sum fun i _ => ?_
      rw [he, ← Real.norm_eq_abs]
      have e := intervalIntegral.norm_integral_le_of_norm_le_const
        (a:=node N i) (b:=node N (i+1)) (C:=2*(M:ℝ))
        (f:=fun x => g (node N (i+1)) - g x) (by
          intro x _
          rw [Real.norm_eq_abs,two_mul]
          exact (abs_sub _ _).trans (add_le_add (hB _) (hB _)))
      rwa [hstep,abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)⁻¹)] at e
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) (by positivity)).trans
      exact le_of_eq (by ring)

end
end PeriodGrid

namespace PeriodGrid
open OMA.S_mo_290207 MeasureTheory Filter Finset Classical
noncomputable section

variable {M C N m : ℕ}

lemma avg_abs (hN : 0 < N) (v : ℕ → ℝ) {b : ℝ} (h : ∀ i, |v i| ≤ b) :
    |(N:ℝ)⁻¹ * ∑ i ∈ range N, v i| ≤ b := by
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => h i)) (by positivity : (0:ℝ) ≤ (N:ℝ)⁻¹)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

def Good (M C N : ℕ) (g : ℝ → ℝ) : Prop :=
  (∀ x, |g x| ≤ M) ∧ Measurable g ∧ |mean N g - ∫ x in (0:ℝ)..1, g x| ≤ 2*M*C/N

lemma avg_good (hN : 0 < N) (v : ℕ → ℝ → ℝ) (h : ∀ i, Good M C N (v i)) :
    Good M C N (fun x => (N:ℝ)⁻¹ * ∑ i ∈ range N, v i x) := by
  refine ⟨fun x => avg_abs hN (fun i => v i x) (fun i => (h i).1 x),
    measurable_const.mul ((range N).measurable_sum (fun i _ => (h i).2.1)),?_⟩
  have hint (i : ℕ) : IntervalIntegrable (v i) volume 0 1 :=
    bounded_integral _ _ (h i).2.1.aestronglyMeasurable (h i).1
  have hav : mean N (fun x => (N:ℝ)⁻¹ * ∑ i ∈ range N, v i x) =
      (N:ℝ)⁻¹ * ∑ i ∈ range N, mean N (v i) := by
    simp only [mean, ← mul_sum]
    rw [sum_comm]
  rw [hav,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun i _ => hint i),← mul_sub,← sum_sub_distrib]
  exact avg_abs hN (fun i => mean N (v i) - ∫ x in (0:ℝ)..1, v i x) (fun i => (h i).2.2)

lemma cross (hN : 0 < N) (g : ℝ → List ℝ → ℝ)
    (h : ∀ l : List ℝ, l.length = m → Line M C (fun x => g x l)) :
    Good M C N (fun x => grid N m (g x)) := by
  induction m generalizing g with
  | zero =>
    have e := h [] rfl
    exact ⟨e.1,e.2.1,one hN e⟩
  | succ m ih =>
    apply avg_good hN (fun i x => grid N m (fun l => g x (node N (i+1)::l)))
    intro i
    exact ih (fun x l => g x (node N (i+1)::l)) (fun l hl => h _ (by simp [hl]))

lemma first {q r : ℕ} {f : List ℝ → ℝ} (hf : Signs (m+1) M q r f) (hN : 0 < N) :
    Good M (q*r) N (fun x => grid N m (fun l => f (x::l))) :=
  cross hN (fun x l => f (x::l)) fun l hl => on_line hf [] l (by simp [hl])

lemma cube_abs {f : List ℝ → ℝ} (h : ∀ w : List ℝ, w.length = m → |f w| ≤ M) :
    |cube m f| ≤ M := by
  induction m generalizing f with
  | zero => exact h [] rfl
  | succ m ih =>
    rw [cube, ← Real.norm_eq_abs]
    have e := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=1) (C:=(M:ℝ)) (f:=fun x => cube m (fun l => f (x::l))) (by
        intro x _
        rw [Real.norm_eq_abs]
        exact ih (fun w hw => h _ (by simp [hw])))
    simpa using e

end
end PeriodGrid

namespace PeriodGrid
open OMA.S_mo_290207 MeasureTheory Filter Finset Classical
noncomputable section
variable {M q r m : ℕ} {f : List ℝ → ℝ}

lemma converge (u : ℕ → ℝ) {b c : ℝ} (h : ∀ n, 0 < n → |u n - b| ≤ c/n) :
    Tendsto u atTop (nhds b) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have l : Tendsto (fun n : ℕ => c / n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall fun _ => dist_nonneg)
    ((eventually_gt_atTop 0).mono fun n hn => by rw [Real.dist_eq]; exact h n hn)

lemma mesh (hf : Signs m M q r f) (N : ℕ) (hN : 0 < N) :
    |grid N m f - cube m f| ≤ (m:ℝ) * (2*M*(q*r:ℕ)) / N := by
  induction m generalizing N f with
  | zero => simp [grid,cube]
  | succ m ih =>
    let s := fun (x : ℝ) (l : List ℝ) => f (x::l)
    let G := fun (n : ℕ) (x : ℝ) => grid n m (s x)
    let I := fun x => cube m (s x)
    have hg (n : ℕ) (hn : 0 < n) : Good M (q*r) n (G n) := first hf hn
    have hc (x : ℝ) : Tendsto (fun n => G n x) atTop (nhds (I x)) :=
      converge _ (fun n hn => ih (tail_sign hf x) n hn)
    have hm : Measurable I := by
      apply measurable_of_tendsto_metrizable (f:=fun n => G (n+1))
        (fun n => (hg _ (Nat.succ_pos _)).2.1)
      exact tendsto_pi_nhds.mpr fun x => (hc x).comp (tendsto_add_atTop_nat 1)
    have hi : IntervalIntegrable I volume 0 1 :=
      bounded_integral _ _ hm.aestronglyMeasurable (fun x => cube_abs (tail_sign hf x).1)
    have hgn := hg N hN
    have hgN : IntervalIntegrable (G N) volume 0 1 :=
      bounded_integral _ _ hgn.2.1.aestronglyMeasurable hgn.1
    have hdiff : |(∫ x in (0:ℝ)..1, G N x) - ∫ x in (0:ℝ)..1, I x| ≤
        (m:ℝ)*(2*M*(q*r:ℕ))/N := by
      rw [← intervalIntegral.integral_sub hgN hi,← Real.norm_eq_abs]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a:=(0:ℝ)) (b:=1) (C:=(m:ℝ)*(2*M*(q*r:ℕ))/N) (f:=fun x => G N x - I x)
        (fun x _ => by rw [Real.norm_eq_abs]; exact ih (tail_sign hf x) N hN)
      simpa using h
    change |mean N (G N) - ∫ x in (0:ℝ)..1, I x| ≤ _
    apply (abs_sub_le _ (∫ x in (0:ℝ)..1, G N x) _).trans
    apply (add_le_add hgn.2.2 hdiff).trans
    push_cast
    exact le_of_eq (by ring)

end
end PeriodGrid

namespace PeriodGrid
open OMA.S_mo_290207 MeasureTheory Filter Finset Classical
noncomputable section
variable {d : ℕ}

lemma bounded (a : Input d) : Bornology.IsBounded (region a) ↔ ∃ B, boxOK a B := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt t
    refine ⟨n,fun x hx i => ?_⟩
    have hx' : ‖x‖ ≤ t := by simpa [Metric.mem_closedBall] using h hx
    simpa using (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mp (hx'.trans hn.le) i
  · rintro ⟨B,h⟩
    refine ⟨B,fun x hx => ?_⟩
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
    exact fun i => by simpa using h x hx i

lemma dim (a : Input d) : (∀ j, dimTest a j → j ≤ dimension a) ∧
    (dimension a = 0 ∨ dimTest a (dimension a)) := by
  let t := (range (d+1)).filter (dimTest a)
  change (∀ j, dimTest a j → j ≤ t.sup id) ∧ (t.sup id = 0 ∨ dimTest a (t.sup id))
  constructor
  · intro j h
    have hle : j ≤ d := by simpa using Fintype.card_le_of_embedding h.choose
    exact le_sup (f:=id) (b:=j) (s:=t) (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  · by_cases he : t.Nonempty
    · obtain ⟨j,hj,heq⟩ := exists_mem_eq_sup t he id
      rw [heq]
      exact Or.inr (mem_filter.mp hj).2
    · rw [not_nonempty_iff_eq_empty.mp he]
      simp

lemma estimate (a : Input d) (B U M q r : ℕ)
    (hs : ∀ s ∈ axes d (dimension a), Signs (dimension a + 1) M q r (layer a B U s))
    (N : ℕ) (hN : 0 < N) :
    |scaled a B U (grid N) - scaled a B U cube| ≤
      (budget d (dimension a) B U M q r : ℝ) / N := by
  let k := dimension a
  let A := (2*(B:ℝ))^k * U
  have hA : 0 ≤ A := by unfold A; positivity
  simp only [scaled,← mul_sub,← sum_sub_distrib]
  rw [abs_mul,abs_of_nonneg hA]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun s h => mesh (hs s h) N hN)) hA).trans ?_
  rw [sum_const,nsmul_eq_mul]
  unfold A k budget
  push_cast
  exact le_of_eq (by ring)

end
end PeriodGrid

open OMA.S_mo_290207 PeriodGrid

theorem OMA.solution : type_of% @OMA.S_mo_290207.main := by
  intro d a
  refine ⟨bounded a,(dim a).1,(dim a).2,?_⟩
  intro B U M q r _ _ _ hs
  have h := estimate a B U M q r hs
  refine ⟨h,?_⟩
  intro h' N hN hs'
  apply (h _ hN).trans
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hs'
