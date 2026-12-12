import FormalConjectures.ErdosProblems.«1086»
import Mathlib

/-!
# An arithmetic coefficient formula for equal-area triangles

Let C = binom(n,3). Label n formal points by 2n indeterminates.
For each triple T form the product B(T) of (det²−4) over its six
orderings, with det the signed double area. In the formal product
    ∏ T, (1 + B(T)² Y)
take the coefficient of degree C−k. Add the square of
    Z ∏_{i≠j} ((xᵢ−xⱼ)² + (yᵢ−yⱼ)²) − 1.
The answer is the number of k in [0,C) at which the arithmetic
test below gives a positive output. In coeffTest the coefficient
is written as the elementary symmetric sum defining it.

A positive output means the polynomial in 2n+1 variables admits a
real zero. After elimination only finite arithmetic remains. Scale
one coordinate to normalize the common area to 1. At each assignment
the degree of the product in Y counts the unsuccessful triples,
with no internal zeros among the coefficients through that degree.
Thus the indicated coefficient vanishes exactly when more than k
triples succeed. This gives equality for all n, including n < 3.

We prove two additional estimates comparing sizes m ≤ n, m ≥ 3.
Starting with an extremal set on m points we can add at least three
equal-area triangles at every step by completing a parallelogram
beyond a supporting line of the possible third vertices. Conversely
the optimum fraction of successful triples cannot increase, by deletion.
This yields the explicit interval in interpolate using only the test
at size m. The arithmetic formula has very high cost. We make no
claim to sharpen the known power bounds.

Elimination and plane coordinates reuse parts of my earlier proofs
https://github.com/lefttosolve2/open-math-agents/pull/261032
and https://github.com/lefttosolve2/open-math-agents/pull/261151.
-/

/-
# An arithmetic test for real zeros

This proof uses and extends the compact critical-value and grid arguments
of the same author's submission on mutually unbiased bases
(https://github.com/lefttosolve2/open-math-agents/pull/260963).
We need an additional, explicit radius theorem because inverse variables
make the solution sets unbounded.

For a nonnegative integer polynomial P in m variables perturb it by a
positive multiple of the sum of the (D+1)st powers, where D is odd and
larger than all degrees in P and its partial derivatives. We use a
Macaulay matrix on monomials u of degree at most (m+1)D. If u is divisible
by Xᵢ^D, use the first such index and the row Tu + (u/Xᵢ^D) ∂ᵢP.
Otherwise use the row u(Y−Q) for an observable Q. Setting Y=T gives a
monic characteristic polynomial. In the nonzero determinant take the
lowest nonzero coefficient in T, denoted by F(Q).

Use Q=Xᵢ for each coordinate. Perturbed minimizers in a sufficiently
large box stay in its interior, and their cluster points provide a zero
with coordinates among the real roots of the respective F(Xᵢ).
Thus R = 1 + sum of the coefficient norms of the F(Xᵢ) suffices.
Rescale by R and add one unit-circle equation per variable to compactify.
Take P now to be the resulting sum of residuals, Q=P and H=2+‖F(P)‖₁.
On the rational grid in the unit cube with denominator H(1+L), where L
is the degree-weighted coefficient norm, test HP<1. Both directions of
this finite test are proved below. It uses only integers and rationals
but is far too large for most numerical instances.
-/
noncomputable section
namespace RealSieve
open Polynomial Finset Filter Topology

def height (P : ℤ[X]) : ℕ := ∑ i ∈ P.support, (P.coeff i).natAbs

def strip {R : Type} [CommRing R] (P : R[X]) (f : R →+* ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ P.support, f (P.coeff i) * x ^ (i - P.natTrailingDegree)

lemma strip_zero {R : Type} [CommRing R] {P : R[X]} (hP : P ≠ 0) (f : R →+* ℝ) :
    strip P f 0 = f P.trailingCoeff := by
  unfold strip
  rw [sum_eq_single_of_mem P.natTrailingDegree (natTrailingDegree_mem_support_of_nonzero hP)]
  · simp [trailingCoeff]
  · intro i hi hne
    have h := natTrailingDegree_le_of_mem_supp i hi
    rw [zero_pow (by omega : i - P.natTrailingDegree ≠ 0), mul_zero]

lemma strip_root {R : Type} [CommRing R] {P : R[X]} {f : R →+* ℝ} {x : ℝ}
    (hx : x ≠ 0) (he : P.eval₂ f x = 0) : strip P f x = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero P.natTrailingDegree hx)
  rw [mul_zero, ← he, eval₂_eq_sum, sum_def, strip, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (natTrailingDegree_le_of_mem_supp i hi)]

lemma natAbs_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  simp

lemma height_bound {P : ℤ[X]} (hP : P ≠ 0) {x : ℝ}
    (hx : 0 < x) (hu : x ≤ 1) (he : P.eval₂ (Int.castRingHom ℝ) x = 0) :
    1 ≤ (height P : ℝ) * x := by
  let t := P.natTrailingDegree
  let f (i : ℕ) := (P.coeff i : ℝ) * x ^ (i - t)
  have ht : t ∈ P.support := natTrailingDegree_mem_support_of_nonzero hP
  have hsum : ∑ i ∈ P.support, f i = 0 := strip_root hx.ne' he
  have hmain : 1 ≤ |f t| := by
    simp only [f, Nat.sub_self, pow_zero, mul_one]
    exact_mod_cast Int.one_le_abs (mem_support_iff.mp ht)
  have htail : ∑ i ∈ P.support.erase t, f i = -f t :=
    eq_neg_of_add_eq_zero_left (by rw [sum_erase_add _ _ ht, hsum])
  calc
    1 ≤ |f t| := hmain
    _ = |∑ i ∈ P.support.erase t, f i| := by rw [htail, abs_neg]
    _ ≤ ∑ i ∈ P.support.erase t, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P.support.erase t, ((P.coeff i).natAbs : ℝ) * x := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hne, hi⟩ := mem_erase.mp hi
      have h : t ≤ i := natTrailingDegree_le_of_mem_supp _ hi
      rw [natAbs_real, show |f i| = _ from abs_mul _ _, abs_of_nonneg (by positivity : 0 ≤ x^(i-t))]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa using pow_le_pow_of_le_one hx.le hu (show 1 ≤ i-t by omega)
    _ ≤ ∑ i ∈ P.support, ((P.coeff i).natAbs : ℝ) * x :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)
    _ = _ := by rw [← sum_mul, height, Nat.cast_sum]

def specialize (x : ℝ) : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) x

def evaluate (t x : ℝ) : ℤ[X][X] →+* ℝ := eval₂RingHom (specialize x) t

lemma continuous_specialize (P : ℤ[X]) : Continuous fun x => specialize x P := by
  change Continuous fun x => P.eval₂ (Int.castRingHom ℝ) x
  simp only [eval₂_eq_sum, sum_def]
  fun_prop

lemma limiting_root {α : Type} {l : Filter α} [l.NeBot] {P : ℤ[X][X]} (hP : P ≠ 0)
    {y t : α → ℝ} {x : ℝ} (hy : Tendsto y l (𝓝 x)) (ht : Tendsto t l (𝓝 0))
    (h : ∀ᶠ a in l, t a ≠ 0 ∧ evaluate (t a) (y a) P = 0) :
    specialize x P.trailingCoeff = 0 := by
  have hc : Tendsto (fun a => strip P (specialize (y a)) (t a)) l
      (𝓝 (strip P (specialize x) 0)) := by
    apply tendsto_finsetSum
    intro i _
    exact ((continuous_specialize (P.coeff i)).continuousAt.tendsto.comp hy).mul (ht.pow _)
  rw [strip_zero hP] at hc
  apply tendsto_nhds_unique hc
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with a ha
  exact (strip_root ha.1 (f := specialize (y a)) (P := P) ha.2).symm

end RealSieve
end

/- A square Macaulay matrix for the perturbed gradient equations. -/

noncomputable section
namespace RealSieve
open MvPolynomial Finset Matrix

variable {σ : Type} [Fintype σ] [LinearOrder σ]
abbrev Poly (σ : Type) := MvPolynomial σ ℤ

def power (P : Poly σ) : ℕ :=
  2 * (P.totalDegree + univ.sup (fun i => (pderiv i P).totalDegree)) + 1

def bound (P : Poly σ) : ℕ := (Fintype.card σ + 1) * power P

def basis (P : Poly σ) : Finset (σ →₀ ℕ) :=
  ((Fintype.piFinset (fun _ : σ => range (bound P + 1))).image
    Finsupp.equivFunOnFinite.symm).filter fun u => (u.sum fun _ a => a) ≤ bound P

lemma in_basis (P : Poly σ) (u : σ →₀ ℕ) :
    u ∈ basis P ↔ (u.sum fun _ a => a) ≤ bound P := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  refine mem_image.mpr ⟨Finsupp.equivFunOnFinite u, Fintype.mem_piFinset.mpr ?_,
    Finsupp.equivFunOnFinite.symm_apply_apply _⟩
  intro i
  apply mem_range.mpr
  change u i < bound P + 1
  rw [Finsupp.sum_fintype _ _ (by intros; rfl)] at h
  exact Nat.lt_succ_of_le ((single_le_sum (f := u) (by intros; omega) (mem_univ i)).trans h)

def high (P : Poly σ) (u : σ →₀ ℕ) : Finset σ :=
  univ.filter fun i => power P ≤ u i

def pivot (P : Poly σ) (u : σ →₀ ℕ) : Option σ :=
  if h : (high P u).Nonempty then some ((high P u).min' h) else none

lemma pivot_some {P : Poly σ} {u : σ →₀ ℕ} {i : σ} (hi : pivot P u = some i) :
    Finsupp.single i (power P) ≤ u := by
  unfold pivot at hi
  split at hi
  · rename_i h
    cases hi
    exact Finsupp.single_le_iff.mpr (mem_filter.mp ((high P u).min'_mem h)).2
  · contradiction

lemma pivot_none {P : Poly σ} {u : σ →₀ ℕ} (hi : pivot P u = none) :
    (u.sum fun _ a => a) ≤ Fintype.card σ * power P := by
  rw [Finsupp.sum_fintype _ _ (by intros; rfl)]
  calc
    _ ≤ ∑ _i : σ, power P := by
      apply sum_le_sum
      intro i _
      by_contra! h
      have hn : (high P u).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, h.le⟩⟩
      simp [pivot, hn] at hi
    _ = _ := by simp

def observable (P : Poly σ) (b : Option σ) : Poly σ :=
  match b with
  | none => P
  | some i => X i

def row (P : Poly σ) (b : Option σ) (u : σ →₀ ℕ) : Poly σ :=
  match pivot P u with
  | none => monomial u 1 * observable P b
  | some i => -(monomial (u - Finsupp.single i (power P)) 1 * pderiv i P)

lemma row_bound (P : Poly σ) (b : Option σ) (u : σ →₀ ℕ) (hu : u ∈ basis P) :
    (row P b u).totalDegree ≤ bound P := by
  unfold row
  split
  · rename_i hi
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_monomial _ one_ne_zero, bound, add_mul, one_mul]
    apply Nat.add_le_add (pivot_none hi)
    cases b <;> simp only [observable, totalDegree_X, power] <;> omega
  · rename_i i hi
    rw [totalDegree_neg]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_monomial _ one_ne_zero]
    have hv : (pderiv i P).totalDegree ≤ power P := by
      have := le_sup (s := univ) (f := fun j => (pderiv j P).totalDegree) (mem_univ i)
      unfold power
      omega
    have h := (in_basis P u).mp hu
    rw [← tsub_add_cancel_of_le (pivot_some hi),
      Finsupp.sum_add_index' (by intros; rfl) (by intros; rfl),
      Finsupp.sum_single_index (by rfl)] at h
    exact (Nat.add_le_add_left hv _).trans h

abbrev Index (P : Poly σ) := ↥(basis P)

def array (P : Poly σ) (b : Option σ) : Matrix (Index P) (Index P) ℤ :=
  Matrix.of fun u v => (row P b u).coeff v.val

def diagVar (P : Poly σ) (u : σ →₀ ℕ) : Polynomial (Polynomial ℤ) :=
  match pivot P u with
  | none => Polynomial.C Polynomial.X
  | some _ => Polynomial.X

def pencil (P : Poly σ) (b : Option σ) : Matrix (Index P) (Index P) (Polynomial (Polynomial ℤ)) :=
  Matrix.of fun u v =>
    (if u = v then diagVar P u else 0) - Polynomial.C (Polynomial.C (array P b u v))

def eliminant (P : Poly σ) (b : Option σ) := (pencil P b).det

lemma eliminant_ne (P : Poly σ) (b : Option σ) : eliminant P b ≠ 0 := by
  intro h
  let sub := Polynomial.evalRingHom (Polynomial.X : Polynomial ℤ)
  have he : sub.mapMatrix (pencil P b) = (array P b).charmatrix := by
    ext u v : 2
    by_cases huv : u = v
    · subst v
      simp [sub, pencil, diagVar, Matrix.charmatrix, Matrix.scalar_apply]
      split <;> simp
    · simp [sub, pencil, huv, Matrix.charmatrix, Matrix.scalar_apply]
  apply (array P b).charpoly_monic.ne_zero
  change (array P b).charmatrix.det = 0
  rw [← he, ← sub.map_det, show (pencil P b).det = 0 from h, map_zero]

def mon (x : σ → ℝ) (u : σ →₀ ℕ) : ℝ := aeval x (monomial u (1 : ℤ))

lemma array_eval (P : Poly σ) (b : Option σ) (x : σ → ℝ) (u : Index P) :
    ∑ v : Index P, (array P b u v : ℝ) * mon x v = aeval x (row P b u) := by
  unfold array
  simp only [Matrix.of_apply]
  refine (sum_finset_coe (fun v => (((row P b u).coeff v : ℤ) : ℝ) * mon x v) (basis P)).trans ?_
  have hs : (row P b u).support ⊆ basis P := fun v hv =>
    (in_basis P v).mpr ((le_totalDegree hv).trans (row_bound P b u u.property))
  rw [← sum_subset hs, aeval_def, eval₂_eq']
  · simp [mon, aeval_monomial, Finsupp.prod_pow]
  · intro v _ hv
    rw [notMem_support_iff.mp hv]
    simp

lemma critical_row (P : Poly σ) (b : Option σ) (x : σ → ℝ) (t : ℝ)
    (h : ∀ i, aeval x (pderiv i P) + t * x i ^ power P = 0) (u : σ →₀ ℕ) :
    evaluate t (aeval x (observable P b)) (diagVar P u) * mon x u = aeval x (row P b u) := by
  unfold row diagVar
  cases he : pivot P u with
  | none => simp [evaluate, specialize, mon, mul_comm]
  | some i =>
    have hm : mon x u = mon x (u - Finsupp.single i (power P)) * (x i ^ power P) := by
      unfold mon
      conv_lhs => rw [← tsub_add_cancel_of_le (pivot_some he), monomial_add_single]
      rw [map_mul, map_pow, aeval_X]
    have ht : evaluate t (aeval x (observable P b)) Polynomial.X = t := Polynomial.eval₂_X _ _
    rw [ht, hm, map_neg, map_mul, eq_neg_of_add_eq_zero_left (h i)]
    unfold mon
    ring

lemma critical_root (P : Poly σ) (b : Option σ) (x : σ → ℝ) (t : ℝ)
    (h : ∀ i, aeval x (pderiv i P) + t * x i ^ power P = 0) :
    evaluate t (aeval x (observable P b)) (eliminant P b) = 0 := by
  let f := evaluate t (aeval x (observable P b))
  change f (pencil P b).det = 0
  rw [f.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun u => mon x u, ?_, ?_⟩
  · have h0 : (0 : σ →₀ ℕ) ∈ basis P := (in_basis P 0).mpr (by simp)
    intro hz
    have := congrFun hz (⟨0, h0⟩ : Index P)
    simp [mon] at this
  · funext u
    have hc (a : ℤ) : f (Polynomial.C (Polynomial.C a)) = (a : ℝ) := by
      simp [f, evaluate, specialize]
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      pencil, Matrix.of_apply, map_sub, hc, apply_ite f, map_zero, sub_mul, ite_mul,
      zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, Pi.zero_apply]
    rw [array_eval]
    exact sub_eq_zero.mpr (critical_row P b x t h u)

end RealSieve
end

/- Perturb the objective on a compact cube, then pass to the lowest coefficient. -/

noncomputable section
namespace RealSieve
open MvPolynomial Finset Filter Topology

variable {σ : Type} [Fintype σ] [LinearOrder σ]

omit [Fintype σ] [LinearOrder σ] in
lemma poly_cont (P : Poly σ) : Continuous fun x : σ → ℝ => aeval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (continuous_apply i)

omit [Fintype σ] in
lemma poly_diff (P : Poly σ) (x : σ → ℝ) (i : σ) :
    HasDerivAt (fun u => aeval (Function.update x i u) P)
      (aeval x (pderiv i P)) (x i) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [pderiv_C, map_zero, aeval_C]
    exact hasDerivAt_const _ _
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun u => aeval (Function.update x i u) (X j : Poly σ))
        (aeval x (pderiv i (X j : Poly σ))) (x i) := by
      by_cases he : j = i
      · subst j
        simpa using hasDerivAt_id' (x i)
      · simp only [aeval_X, Function.update_of_ne he, pderiv_X_of_ne he, map_zero]
        exact hasDerivAt_const _ _
    simpa only [map_mul, map_add, pderiv_mul, Function.update_eq_self] using hp.fun_mul hj

def penalty (P : Poly σ) : Poly σ := ∑ i : σ, X i ^ (power P + 1)

omit [LinearOrder σ] in
lemma penalty_nonneg (P : Poly σ) (x : σ → ℝ) : 0 ≤ aeval x (penalty P) := by
  simp only [penalty, map_sum, map_pow, aeval_X]
  exact sum_nonneg fun i _ => Even.pow_nonneg (by exact ⟨power P / 2 + 1, by unfold power; omega⟩) _

lemma penalty_partial (P : Poly σ) (x : σ → ℝ) (i : σ) :
    aeval x (pderiv i (penalty P)) = ((power P + 1 : ℕ) : ℝ) * x i ^ power P := by
  rw [penalty, map_sum, sum_eq_single_of_mem i (mem_univ i)]
  · simp
  · intro j _ hji
    rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]

def objective (P : Poly σ) (s : ℝ) (x : σ → ℝ) : ℝ :=
  aeval x P + s * aeval x (penalty P)

def cube (σ : Type) : Set (σ → ℝ) := Set.Icc (fun _ => -2) (fun _ => 2)

omit [LinearOrder σ] in
lemma minimizer (P : Poly σ) (s : ℝ) :
    ∃ x ∈ cube σ, IsMinOn (objective P s) (cube σ) x := by
  have hn : (cube σ).Nonempty := ⟨0, (fun _ => by norm_num), (fun _ => by norm_num)⟩
  apply isCompact_Icc.exists_isMinOn hn
  exact ((poly_cont P).add (continuous_const.mul (poly_cont (penalty P)))).continuousOn

lemma stationary (P : Poly σ) {s : ℝ} {x : σ → ℝ}
    (hx : ∀ i, |x i| < 2) (hm : IsMinOn (objective P s) (cube σ) x) (i : σ) :
    aeval x (pderiv i P) + s * (power P + 1 : ℕ) * x i ^ power P = 0 := by
  have hd := (poly_diff P x i).fun_add ((poly_diff (penalty P) x i).const_mul s)
  rw [penalty_partial, ← mul_assoc] at hd
  apply IsLocalMin.hasDerivAt_eq_zero _ hd
  change ∀ᶠ u in 𝓝 (x i), objective P s (Function.update x i (x i)) ≤
    objective P s (Function.update x i u)
  rw [Function.update_eq_self]
  obtain ⟨hl, hu⟩ := abs_lt.mp (hx i)
  filter_upwards [Icc_mem_nhds hl hu] with u h
  apply isMinOn_iff.mp hm
  have hb (j : σ) : Function.update x i u j ∈ Set.Icc (-2) 2 := by
    by_cases he : j = i
    · subst j; simpa using h
    rw [Function.update_of_ne he]
    exact ⟨(abs_lt.mp (hx j)).1.le, (abs_lt.mp (hx j)).2.le⟩
  exact ⟨fun j => (hb j).1, fun j => (hb j).2⟩

def factor (P : Poly σ) : ℕ := height (eliminant P none).trailingCoeff + 2

lemma factor_ge (P : Poly σ) : 2 ≤ (factor P : ℝ) := by unfold factor; norm_cast; omega

lemma small_value (P : Poly σ)
    (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P)
    (hi : ∀ x : σ → ℝ, aeval x P < 1 → ∀ i, |x i| < 2)
    {z : σ → ℝ} (hz : z ∈ cube σ) (hs : (factor P : ℝ) * aeval z P < 1) :
    ∃ x : σ → ℝ, aeval x P = 0 := by
  choose b hb hmin using minimizer P
  let m := aeval (b 0) P
  have hle (x) (hx : x ∈ cube σ) : m ≤ aeval x P := by
    simpa [objective, m] using isMinOn_iff.mp (hmin 0) x hx
  have h0 : 0 ≤ m := hn _
  have hl : m < 1 := by
    nlinarith [hle z hz, factor_ge P, hn z]
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun s : ℝ => m + s * aeval (b 0) (penalty P)) (𝓝[>] 0) (𝓝 m) := by
    simpa using (tendsto_const_nhds (x := m)).add (hid.mul_const (aeval (b 0) (penalty P)))
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hy : Tendsto (fun s : ℝ => aeval (b s) P) (𝓝[>] 0) (𝓝 m) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall fun s => hle _ (hb s)
    filter_upwards [hp] with s hs'
    exact (le_add_of_nonneg_right (mul_nonneg hs'.le (penalty_nonneg P (b s)))).trans
      (isMinOn_iff.mp (hmin s) _ (hb 0))
  have ht : Tendsto (fun s : ℝ => s * (power P + 1 : ℕ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul_const ((power P + 1 : ℕ) : ℝ)
  have hr : specialize m (eliminant P none).trailingCoeff = 0 := by
    apply limiting_root (eliminant_ne P none) hy ht
    filter_upwards [hp, hy.eventually_lt_const hl] with s hs' hsmall
    exact ⟨by positivity, critical_root P none (b s) _ (stationary P (hi _ hsmall) (hmin s))⟩
  refine ⟨b 0, ?_⟩
  change m = 0
  by_contra hne
  have hh := height_bound (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (eliminant_ne P none))
    (lt_of_le_of_ne h0 (Ne.symm hne)) hl.le hr
  have hmg := mul_le_mul_of_nonneg_left (hle z hz) (by positivity : 0 ≤ (factor P : ℝ))
  unfold factor at hs hmg
  push_cast at hs hmg
  nlinarith

end RealSieve
end

/- The integer coefficient norm supplies an explicit mesh for the unit cube. -/

noncomputable section
namespace RealSieve
open MvPolynomial Finset

variable {σ : Type} [Fintype σ] [LinearOrder σ]

lemma product_err {a b x y ε δ : ℝ} (ha : |a| ≤ 1) (hy : |y| ≤ 1)
    (hab : |a-b| ≤ ε) (hxy : |x-y| ≤ δ) : |a*x-b*y| ≤ ε + δ := by
  calc
    _ = |(a-b)*y + a*(x-y)| := by ring_nf
    _ ≤ |(a-b)*y| + |a*(x-y)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      gcongr
      · exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hab
      · exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hxy

lemma power_err {x y ε : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hd : |x-y| ≤ ε) (n : ℕ) : |x^n-y^n| ≤ (n : ℝ)*ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm]
    exact product_err hx (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy) hd ih

omit [Fintype σ] in
lemma mon_err {x y : σ → ℝ} {ε : ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hd : ∀ i, |x i-y i| ≤ ε) (u : σ →₀ ℕ) (s : Finset σ) :
    |(∏ i ∈ s, x i ^ u i) - ∏ i ∈ s, y i ^ u i| ≤ (∑ i ∈ s, (u i : ℝ)) * ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi, add_mul]
    apply product_err _ _ (power_err (hx i) (hy i) (hd i) _) ih
    · rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i)
    · rw [Finset.abs_prod]
      exact prod_le_one (fun _ _ => abs_nonneg _) fun j _ => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hy j)

def variation (P : Poly σ) : ℕ :=
  ∑ u ∈ P.support, (P.coeff u).natAbs * ∑ i, u i

lemma poly_err (P : Poly σ) {x y : σ → ℝ} {ε : ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (hd : ∀ i, |x i-y i| ≤ ε) :
    |aeval x P - aeval y P| ≤ (variation P : ℝ) * ε := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', ← sum_sub_distrib, variation,
    Nat.cast_sum, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro u _
  rw [← mul_sub, abs_mul, Nat.cast_mul, natAbs_real, Nat.cast_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mon_err hx hy hd _ _) (abs_nonneg _)

def mesh (P : Poly σ) : ℕ := (variation P + 1) * factor P

def grid (σ : Type) [Fintype σ] [LinearOrder σ] (N : ℕ) : Finset (σ → ℚ) :=
  Fintype.piFinset (fun _ =>
    (Icc (-(N : ℤ)) (N : ℤ)).image (fun z : ℤ => (z : ℚ) / N))

def witnesses (P : Poly σ) : ℕ :=
  ((grid σ (mesh P)).filter fun x => (factor P : ℚ) * aeval x P < 1).card

lemma mesh_pos (P : Poly σ) : 0 < mesh P := by unfold mesh factor; positivity

lemma grid_bound {N : ℕ} (hN : 0 < N) {q : σ → ℚ} (hq : q ∈ grid σ N) (i : σ) :
    |(q i : ℝ)| ≤ 1 := by
  obtain ⟨z, hz, he⟩ := mem_image.mp (Fintype.mem_piFinset.mp hq i)
  obtain ⟨hl, hu⟩ := mem_Icc.mp hz
  rw [← he]
  push_cast
  rw [abs_div, (show |(N : ℝ)| = N from abs_of_nonneg (Nat.cast_nonneg N)), div_le_iff₀ (by positivity : 0 < (N : ℝ)), one_mul]
  exact abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

lemma round {N : ℕ} (hN : 0 < N) {x : σ → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    ∃ q ∈ grid σ N, ∀ i, |(q i : ℝ) - x i| ≤ 1 / (N : ℝ) := by
  let a (i : σ) := ⌊x i * N⌋
  have hp : 0 < (N : ℝ) := by positivity
  refine ⟨fun i => (a i : ℚ) / N, Fintype.mem_piFinset.mpr ?_, ?_⟩
  · intro i
    obtain ⟨hl, hu⟩ := abs_le.mp (hx i)
    refine mem_image.mpr ⟨a i, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · apply Int.le_floor.mpr
      push_cast
      nlinarith
    · have h : (a i : ℝ) ≤ (N : ℝ) := (Int.floor_le _).trans (by nlinarith)
      exact_mod_cast h
  · intro i
    push_cast
    rw [show (a i : ℝ) / N - x i = ((a i : ℝ) - x i * N) / N by field_simp, abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp]
    have hl : (a i : ℝ) ≤ x i * N := Int.floor_le _
    have hu : x i * N < (a i : ℝ) + 1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [LinearOrder σ] in
lemma rational_eval (P : Poly σ) (q : σ → ℚ) :
    ((aeval q P : ℚ) : ℝ) = aeval (fun i => (q i : ℝ)) P := by
  simp [aeval_def, eval₂_eq']

theorem grid_test (P : Poly σ)
    (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P)
    (hi : ∀ x : σ → ℝ, aeval x P < 1 → ∀ i, |x i| < 2)
    (hb : ∀ x : σ → ℝ, aeval x P = 0 → ∀ i, |x i| ≤ 1) :
    0 < witnesses P ↔ ∃ x : σ → ℝ, aeval x P = 0 := by
  rw [witnesses, card_pos]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨hg, hs⟩ := mem_filter.mp hq
    have hz (i) : |(q i : ℝ)| ≤ 1 := grid_bound (mesh_pos P) hg i
    apply small_value P hn hi (z := fun i => (q i : ℝ))
    · exact ⟨fun i => by linarith [(abs_le.mp (hz i)).1],
        fun i => by linarith [(abs_le.mp (hz i)).2]⟩
    rw [← rational_eval]
    exact_mod_cast hs
  · rintro ⟨x, hx⟩
    obtain ⟨q, hg, hq⟩ := round (mesh_pos P) (hb x hx)
    refine ⟨q, mem_filter.mpr ⟨hg, ?_⟩⟩
    let z := fun i => (q i : ℝ)
    have h := poly_err P (grid_bound (mesh_pos P) hg) (hb x hx) hq
    rw [hx, sub_zero, abs_of_nonneg (hn z), ← mul_div_assoc, mul_one,
      le_div_iff₀ (by exact_mod_cast mesh_pos P)] at h
    have hc : (factor P : ℝ) * aeval z P < 1 := by
      unfold mesh at h
      push_cast at h
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ (variation P : ℝ) + 1 by positivity)
      change aeval z P * _ ≤ _ at h
      linarith
    change (factor P : ℝ) * aeval (fun i => (q i : ℝ)) P < 1 at hc
    rw [← rational_eval] at hc
    exact_mod_cast hc

end RealSieve
end

noncomputable section
namespace RealSieve
open Polynomial Finset Filter Topology

lemma large_root {P : ℤ[X]} (hP : P ≠ 0) {x : ℝ} (he : specialize x P = 0) :
    |x| ≤ (height P : ℝ) + 1 := by
  by_cases hx : |x| ≤ 1
  · exact hx.trans (le_add_of_nonneg_left (by positivity))
  have h1 := le_of_not_ge hx
  have hx' : 0 < |x| := by linarith
  let t := P.natDegree
  let f (i : ℕ) := (P.coeff i : ℝ) * x ^ i
  have ht : t ∈ P.support := natDegree_mem_support_of_nonzero hP
  have hsum : ∑ i ∈ P.support, f i = 0 := by
    change P.eval₂ (Int.castRingHom ℝ) x = 0 at he
    rw [eval₂_eq_sum] at he
    simpa [Polynomial.sum,f] using he
  have hmain : |x| ^ t ≤ |f t| := by
    rw [show |f t| = _ from abs_mul _ _, abs_pow]
    apply le_mul_of_one_le_left (by positivity)
    exact_mod_cast Int.one_le_abs (mem_support_iff.mp ht)
  have htail : ∑ i ∈ P.support.erase t, f i = -f t :=
    eq_neg_of_add_eq_zero_left (by rw [sum_erase_add _ _ ht, hsum])
  apply le_trans _ (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  apply le_of_mul_le_mul_right _ (pow_pos hx' t)
  calc
    |x| * |x|^t ≤ |x| * |f t| := by gcongr
    _ = |x| * |∑ i ∈ P.support.erase t, f i| := by rw [htail,abs_neg]
    _ ≤ |x| * ∑ i ∈ P.support.erase t, |f i| := by
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hx'.le
    _ ≤ ∑ i ∈ P.support.erase t, ((P.coeff i).natAbs : ℝ) * |x|^t := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      have h : i ≤ t := le_natDegree_of_ne_zero (mem_support_iff.mp hi)
      rw [natAbs_real,show |f i| = _ from abs_mul _ _,abs_pow,mul_left_comm,←pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (abs_nonneg _)
    _ ≤ ∑ i ∈ P.support, ((P.coeff i).natAbs : ℝ) * |x|^t :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)
    _ = _ := by rw [← sum_mul,height,Nat.cast_sum]

variable {σ : Type} [Fintype σ] [LinearOrder σ]
open MvPolynomial

def boxR (σ : Type) (R : ℝ) : Set (σ → ℝ) :=
  Set.Icc (fun _ => -R) (fun _ => R)

omit [LinearOrder σ] in
lemma norm_penalty (P : Poly σ) (x : σ → ℝ) (i : σ) :
    |x i| ≤ aeval x (penalty P) + 1 := by
  by_cases h : |x i| ≤ 1
  · exact h.trans (le_add_of_nonneg_left (penalty_nonneg _ _))
  have he : Even (power P + 1) := ⟨power P / 2 + 1, by unfold power; omega⟩
  apply le_trans _ (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  simp only [penalty,map_sum,map_pow,MvPolynomial.aeval_X]
  apply le_trans _ (single_le_sum (f:=fun j => x j ^ (power P + 1))
    (fun j _ => he.pow_nonneg _) (mem_univ i))
  rw [← he.pow_abs]
  simpa using pow_le_pow_right₀ (le_of_not_ge h) (Nat.le_add_left 1 (power P))

lemma stationaryR {R : ℝ} (P : Poly σ) {s : ℝ} {x : σ → ℝ}
    (hx : ∀ i, |x i| < R) (hm : IsMinOn (objective P s) (boxR σ R) x) (i : σ) :
    aeval x (pderiv i P) + s * (power P + 1 : ℕ) * x i ^ power P = 0 := by
  have hd := (poly_diff P x i).fun_add ((poly_diff (penalty P) x i).const_mul s)
  rw [penalty_partial, ← mul_assoc] at hd
  apply IsLocalMin.hasDerivAt_eq_zero _ hd
  change ∀ᶠ u in 𝓝 (x i), objective P s (Function.update x i (x i)) ≤
    objective P s (Function.update x i u)
  rw [Function.update_eq_self]
  obtain ⟨hl, hu⟩ := abs_lt.mp (hx i)
  filter_upwards [Icc_mem_nhds hl hu] with u h
  apply isMinOn_iff.mp hm
  have hb (j : σ) : Function.update x i u j ∈ Set.Icc (-R) R := by
    by_cases he : j = i
    · subst j; simpa using h
    rw [Function.update_of_ne he]
    exact ⟨(abs_lt.mp (hx j)).1.le, (abs_lt.mp (hx j)).2.le⟩
  exact ⟨fun j => (hb j).1, fun j => (hb j).2⟩


def radius (P : Poly σ) : ℕ :=
  1 + ∑ i : σ, height (eliminant P (some i)).trailingCoeff

lemma bounded_zero (P : Poly σ) (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P)
    {w : σ → ℝ} (hw : aeval w P = 0) :
    ∃ x : σ → ℝ, aeval x P = 0 ∧ ∀ i, |x i| ≤ radius P := by
  let R := aeval w (penalty P) + 2
  have hbox (x : σ → ℝ) (h : aeval x (penalty P) ≤ aeval w (penalty P)) :
      ∀ i, |x i| < R := fun i => by unfold R; linarith [norm_penalty P x i]
  have hw' : w ∈ boxR σ R := ⟨fun i => (abs_lt.mp (hbox w le_rfl i)).1.le,
    fun i => (abs_lt.mp (hbox w le_rfl i)).2.le⟩
  let s := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have hb (n : ℕ) : ∃ x ∈ boxR σ R, IsMinOn (objective P (s n)) (boxR σ R) x := by
    refine isCompact_Icc.exists_isMinOn ⟨w,hw'⟩ ?_
    exact ((poly_cont P).add (continuous_const.mul (poly_cont (penalty P)))).continuousOn
  choose b hmem hm using hb
  have hc (n : ℕ) : aeval (b n) P + s n * aeval (b n) (penalty P) ≤
      s n * aeval w (penalty P) := by
    simpa only [objective,hw,zero_add] using isMinOn_iff.mp (hm n) _ hw'
  have hi (n : ℕ) : ∀ i, |b n i| < R :=
    hbox _ (le_of_mul_le_mul_left ((le_add_of_nonneg_left (hn _)).trans (hc n)) (hs n))
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq hmem
  have ht : Tendsto (s ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine ⟨x,le_antisymm ?_ (hn x),?_⟩
  · have hb' := ((poly_cont P).tendsto x).comp hx
    have hu : Tendsto (fun n => s (φ n) * aeval w (penalty P)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ht.mul_const (aeval w (penalty P))
    exact le_of_tendsto_of_tendsto hb' hu (Eventually.of_forall fun n =>
      (le_add_of_nonneg_right (mul_nonneg (hs _).le (penalty_nonneg P _))).trans (hc (φ n)))
  intro i
  have ht' : Tendsto (fun n => s (φ n) * (power P + 1 : ℕ)) atTop (𝓝 (0:ℝ)) := by
    simpa [Function.comp_def] using ht.mul_const ((power P + 1 : ℕ) : ℝ)
  have hr : specialize (x i) (eliminant P (some i)).trailingCoeff = 0 := by
    apply limiting_root (eliminant_ne P (some i)) (tendsto_pi_nhds.mp hx i) ht'
    refine Eventually.of_forall fun n => ⟨mul_ne_zero (hs _).ne' (by positivity),?_⟩
    simpa only [observable,MvPolynomial.aeval_X,Function.comp_apply] using
      critical_root P (some i) (b (φ n)) _ (stationaryR P (hi _) (hm _))
  apply (large_root (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr
    (eliminant_ne P (some i))) hr).trans
  rw [radius,add_comm]
  exact_mod_cast Nat.add_le_add_left (single_le_sum
    (f := fun j => height (eliminant P (some j)).trailingCoeff)
    (fun _ _ => Nat.zero_le _) (mem_univ i)) 1

end RealSieve
end

noncomputable section
namespace RealSieve
open MvPolynomial Finset

variable {σ : Type} [Fintype σ] [LinearOrder σ]
abbrev PairVar (σ : Type) := σ ×ₗ Bool

def compactify (P : Poly σ) : Poly (PairVar σ) :=
  bind₁ (fun i => C (radius P : ℤ) * X (toLex (i,false))) P +
    ∑ i : σ, (X (toLex (i,false)) ^ 2 + X (toLex (i,true)) ^ 2 - 1) ^ 2

def pick (P : Poly σ) (x : PairVar σ → ℝ) (i : σ) :=
  (radius P : ℝ) * x (toLex (i,false))

def residual (x : PairVar σ → ℝ) (i : σ) :=
  (x (toLex (i,false)) ^ 2 + x (toLex (i,true)) ^ 2 - 1) ^ 2

lemma evaluate_compact (P : Poly σ) (x : PairVar σ → ℝ) :
    aeval x (compactify P) = aeval (pick P x) P + ∑ i, residual x i := by
  simp [compactify,aeval_bind₁,residual]
  rfl

lemma compact_bounded (P : Poly σ) (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P)
    (x : PairVar σ → ℝ) (i : σ) : residual x i ≤ aeval x (compactify P) := by
  rw [evaluate_compact]
  exact le_add_of_nonneg_of_le (hn _) (single_le_sum (f:=residual x)
    (fun j _ => sq_nonneg _) (mem_univ i))

def test (P : Poly σ) := witnesses (compactify P)

theorem feasible (P : Poly σ) (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P) :
    0 < test P ↔ ∃ x : σ → ℝ, aeval x P = 0 := by
  have hi (x : PairVar σ → ℝ) (h : aeval x (compactify P) < 1) (u : PairVar σ) :
      |x u| < 2 := by
    obtain ⟨i,b⟩ := u
    have hl := lt_of_le_of_lt (compact_bounded P hn x i) h
    unfold residual at hl
    have h2 : x (toLex (i,false)) ^ 2 + x (toLex (i,true)) ^ 2 < 2 := by
      nlinarith
    change |x (toLex (i,b))| < 2
    rw [abs_lt]
    cases b <;> constructor <;> nlinarith [sq_nonneg (x (toLex (i,false))),
      sq_nonneg (x (toLex (i,true)))]
  have hb (x : PairVar σ → ℝ) (h : aeval x (compactify P) = 0) (u : PairVar σ) :
      |x u| ≤ 1 := by
    obtain ⟨i,b⟩ := u
    have hl := le_trans (compact_bounded P hn x i) (le_of_eq h)
    unfold residual at hl
    have h2 : x (toLex (i,false)) ^ 2 + x (toLex (i,true)) ^ 2 = 1 := by nlinarith
    change |x (toLex (i,b))| ≤ 1
    rw [abs_le]
    cases b <;> constructor <;> nlinarith [sq_nonneg (x (toLex (i,false))),
      sq_nonneg (x (toLex (i,true)))]
  have hc (x : PairVar σ → ℝ) : 0 ≤ aeval x (compactify P) := by
    rw [evaluate_compact]
    exact add_nonneg (hn _) (sum_nonneg fun i _ => sq_nonneg _)
  rw [test,grid_test _ hc hi hb]
  constructor
  · rintro ⟨x,hx⟩
    rw [evaluate_compact] at hx
    refine ⟨pick P x,le_antisymm ?_ (hn _)⟩
    exact (le_add_of_nonneg_right (sum_nonneg (s:=univ) (f:=residual x)
      (fun i _ => sq_nonneg _))).trans_eq hx
  · rintro ⟨w,hw⟩
    obtain ⟨x,hx,hb'⟩ := bounded_zero P hn hw
    have hr : 0 < (radius P : ℝ) := by unfold radius; positivity
    let y := fun i => x i / (radius P : ℝ)
    let z : PairVar σ → ℝ := fun u =>
      if (ofLex u).2 then Real.sqrt (1-y (ofLex u).1 ^ 2) else y (ofLex u).1
    have he : pick P z = x := by
      ext i
      change (radius P:ℝ) * (x i / (radius P:ℝ)) = _
      field_simp
    refine ⟨z,?_⟩
    rw [evaluate_compact,he,hx,zero_add]
    refine sum_eq_zero fun i _ => ?_
    have hy : |y i| ≤ 1 := by
      unfold y
      rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
      exact hb' i
    have hs : 0 ≤ 1 - y i ^ 2 := by nlinarith [abs_le.mp hy]
    change (y i ^ 2 + (Real.sqrt (1-y i ^ 2))^2 - 1)^2 = 0
    rw [Real.sq_sqrt hs]
    ring
end RealSieve
end

noncomputable section
namespace Crescent
open EuclideanGeometry

section Arithmetic
variable {R : Type} [CommRing R]
def cross (a b c d : R) := a*d-b*c
end Arithmetic

def area (p q r : ℝ²) :=
  cross (q 0-p 0) (q 1-p 1) (r 0-p 0) (r 1-p 1)
end Crescent
end

noncomputable section
namespace Crescent
open EuclideanGeometry Finset

variable {n : ℕ}

def cloud (p : Fin n → ℝ²) := univ.image p

lemma mem_cloud {p : Fin n → ℝ²} {a : ℝ²} : a ∈ cloud p ↔ ∃ i, p i = a := by
  simp [cloud]
lemma card_cloud {p : Fin n → ℝ²} (hp : Function.Injective p) : (cloud p).card = n := by
  simp [cloud,card_image_of_injective _ hp]

lemma repr_cloud {s : Finset ℝ²} (hs : s.card = n) :
    ∃ p : Fin n → ℝ², Function.Injective p ∧ cloud p = s := by
  let e := (Fintype.equivFinOfCardEq (α:=↥s) (by simp [hs] : Fintype.card ↥s = n)).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  ext x
  rw [mem_cloud]
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩

end Crescent
end

noncomputable section
namespace Crescent
open Finset MvPolynomial RealSieve EuclideanGeometry
open scoped EuclideanGeometry

abbrev Vars (n k : ℕ) := Option (Fin k ×ₗ Fin n)

local instance order217 (n k : ℕ) : LinearOrder (Vars n k) := inferInstanceAs (LinearOrder (WithBot (Fin k ×ₗ Fin n)))

variable {n k : ℕ}

def pts (x : Vars n k → ℝ) (i : Fin k) : ℝ^n :=
  WithLp.toLp 2 fun j => x (some (toLex (i,j)))

def d2 (n : ℕ) (i j : Fin k) : RealSieve.Poly (Vars n k) :=
  ∑ l : Fin n, (X (some (toLex (i,l))) - X (some (toLex (j,l)))) ^ 2

lemma d2_eval (x : Vars n k → ℝ) (i j : Fin k) :
    aeval x (d2 n i j) = dist (pts x i) (pts x j) ^ 2 := by
  simp [d2,EuclideanSpace.dist_sq_eq,Real.dist_eq,pts,sq_abs]

def sep (n k : ℕ) : RealSieve.Poly (Vars n k) :=
  ∏ i : Fin k, ∏ j : Fin k, if i = j then 1 else d2 n i j

def injectivity (p : Fin k → ℝ^n) :=
  ∏ i : Fin k, ∏ j : Fin k, if i = j then (1 : ℝ) else dist (p i) (p j) ^ 2

lemma sep_eval (x : Vars n k → ℝ) : aeval x (sep n k) = injectivity (pts x) := by
  simp [sep,injectivity,apply_ite (aeval x),d2_eval]

lemma sep_ne (p : Fin k → ℝ^n) : injectivity p ≠ 0 ↔ Function.Injective p := by
  simp only [injectivity,prod_ne_zero_iff,mem_univ,forall_const]
  constructor
  · intro h i j hij
    by_contra hne
    have := h i j
    simp [hne,hij] at this
  · intro hp i j
    split
    · exact one_ne_zero
    next h => exact pow_ne_zero _ (dist_ne_zero.mpr (hp.ne h))


def delta (i j : Fin k) (l : Fin 2) : RealSieve.Poly (Vars 2 k) :=
  X (some (toLex (j,l))) - X (some (toLex (i,l)))

def orient (i j l : Fin k) :=
  cross (delta i j 0) (delta i j 1) (delta i l 0) (delta i l 1)

lemma orient_eval (x : Vars 2 k → ℝ) (i j l : Fin k) :
    aeval x (orient i j l) = area (pts x i) (pts x j) (pts x l) := by
  simp [orient,cross,delta,area,pts]

end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry MvPolynomial
variable {n : ℕ}

abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

def tris (n : ℕ) := (univ : Finset (Fin n)).powersetCard 3

def ways (T : Finset (Fin n)) :=
  (univ : Finset (Triple n)).filter fun t => T = {t.1,t.2.1,t.2.2}

def hit (p : Fin n → ℝ²) (a : ℝ) (T : Finset (Fin n)) :=
  ∃ t ∈ ways T, |area (p t.1) (p t.2.1) (p t.2.2)| = 2 * a

lemma hit_iff (p : Fin n → ℝ²) (hp : Function.Injective p) (a : ℝ)
    (T : Finset (Fin n)) : hit p a T ↔
      ∃ u v w, T.image p = {u,v,w} ∧ |triangle_area u v w| = a := by
  have he (i j k : Fin n) :
      |area (p i) (p j) (p k)| = 2 * a ↔ |triangle_area (p i) (p j) (p k)| = a := by
    have hd : triangle_area (p i) (p j) (p k) = area (p i) (p j) (p k) / 2 := by
      rw [triangle_area_eq_det,Matrix.det_fin_three]
      simp [area,cross]
      ring
    rw [hd,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_eq_iff (by norm_num : (2:ℝ) ≠ 0),
      mul_comm a]
  constructor
  · rintro ⟨⟨i,j,k⟩,ht,h⟩
    have ht' : T = {i,j,k} := (mem_filter.mp ht).2
    exact ⟨_,_,_,by simp [ht'],(he i j k).mp h⟩
  · rintro ⟨u,v,w,ht,h⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp (show u ∈ T.image p by rw [ht];simp)
    obtain ⟨j,_,rfl⟩ := mem_image.mp (show v ∈ T.image p by rw [ht];simp)
    obtain ⟨k,_,rfl⟩ := mem_image.mp (show w ∈ T.image p by rw [ht];simp)
    exact ⟨(i,j,k),mem_filter.mpr ⟨mem_univ _,(image_inj hp).mp
      (show T.image p = ({i,j,k} : Finset (Fin n)).image p by simpa using ht)⟩,
      (he i j k).mpr h⟩

open scoped Classical in
def tally (p : Fin n → ℝ²) (a : ℝ) := ((tris n).filter (hit p a)).card

lemma tally_eq (p : Fin n → ℝ²) (hp : Function.Injective p) (a : ℝ) :
    tally p a = Erdos1086.triangleAreaCount (cloud p) a := by
  classical
  have hm : (cloud p).powersetCard 3 = (tris n).image (image p) := by
    ext T
    rw [mem_powersetCard,mem_image]
    constructor
    · rintro ⟨ht,hc⟩
      obtain ⟨t,rfl⟩ := subset_univ_image_iff.mp ht
      rw [card_image_of_injective _ hp] at hc
      exact ⟨_,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨image_mono p (subset_univ _),(card_image_of_injective _ hp).trans
        (mem_powersetCard.mp ht).2⟩
  rw [tally,Erdos1086.triangleAreaCount,hm,filter_image,card_image_of_injective _ (image_injective hp)]
  congr 1
  exact filter_congr fun T _ => hit_iff p hp a T

def scaled (p : Fin n → ℝ²) (a : ℝ) (i : Fin n) : ℝ² := !₂[p i 0 / a,p i 1]

lemma normal (p : Fin n → ℝ²) (hp : Function.Injective p) {a : ℝ} (ha : 0 < a) :
    Function.Injective (scaled p a) ∧ tally (scaled p a) 1 = tally p a := by
  classical
  constructor
  · intro i j h
    apply hp
    ext d
    fin_cases d
    · simpa [scaled,div_left_inj' ha.ne'] using congrArg (fun z : ℝ² => z 0) h
    · simpa [scaled] using congrArg (fun z : ℝ² => z 1) h
  · unfold tally
    congr 1
    apply filter_congr
    intro T _
    refine exists_congr fun t => and_congr_right fun _ => ?_
    have h : area (scaled p a t.1) (scaled p a t.2.1) (scaled p a t.2.2) =
        area (p t.1) (p t.2.1) (p t.2.2) / a := by
      simp [area,scaled,cross]
      ring
    rw [h,abs_div,abs_of_pos ha,mul_one,div_eq_iff ha.ne']

end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry MvPolynomial
variable {n : ℕ}

def miss (T : Finset (Fin n)) : RealSieve.Poly (Vars 2 n) :=
  ∏ t ∈ ways T, (orient t.1 t.2.1 t.2.2 ^ 2 - 4)

lemma miss_zero (x : Vars 2 n → ℝ) (T : Finset (Fin n)) :
    aeval x (miss T) = 0 ↔ hit (pts x) 1 T := by
  rw [miss,map_prod,prod_eq_zero_iff,hit]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  rw [map_sub,map_pow,map_ofNat,orient_eval,sub_eq_zero,mul_one]
  have he (a : ℝ) : a^2 = 4 ↔ |a| = 2 := by
    rw [← sq_eq_sq₀ (abs_nonneg a) (show (0:ℝ) ≤ 2 by norm_num),sq_abs]
    norm_num
  exact he _

def coeffTest (n j : ℕ) : RealSieve.Poly (Vars 2 n) :=
  (X none * sep 2 n - 1)^2 +
    ∑ U ∈ (tris n).powersetCard j, (∏ T ∈ U, miss T)^2

lemma coeff_eval (x : Vars 2 n → ℝ) (j : ℕ) :
    aeval x (coeffTest n j) = (x none * injectivity (pts x) - 1)^2 +
      ∑ U ∈ (tris n).powersetCard j, (∏ T ∈ U, aeval x (miss T))^2 := by
  simp only [coeffTest,map_add,map_pow,map_sub,map_mul,map_one,MvPolynomial.aeval_X,
    sep_eval,map_sum,map_prod]

lemma coeff_nn (n j : ℕ) (x : Vars 2 n → ℝ) : 0 ≤ aeval x (coeffTest n j) := by
  rw [coeff_eval]
  exact add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

lemma zero_layer {ι : Type} (S : Finset ι) (f : ι → ℝ) (j : ℕ) :
    (∑ U ∈ S.powersetCard j, (∏ t ∈ U, f t)^2) = 0 ↔ (S.filter fun t => f t ≠ 0).card < j := by
  classical
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    by_contra! he
    obtain ⟨U,hu,hc⟩ := exists_subset_card_eq he
    have hh := h U (mem_powersetCard.mpr ⟨hu.trans (filter_subset _ _),hc⟩)
    exact (prod_ne_zero_iff.mpr fun t ht => (mem_filter.mp (hu ht)).2) (sq_eq_zero_iff.mp hh)
  · intro h U hu
    rw [sq_eq_zero_iff]
    by_contra he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    apply h.not_ge
    rw [← hc]
    exact card_le_card fun t ht => mem_filter.mpr ⟨hs ht,prod_ne_zero_iff.mp he t ht⟩

lemma criterion (x : Vars 2 n → ℝ) (j : ℕ) :
    aeval x (coeffTest n j) = 0 ↔ x none * injectivity (pts x) = 1 ∧
      n.choose 3 < j + tally (pts x) 1 := by
  classical
  let f := fun T => aeval x (miss T)
  have he : ((tris n).filter fun T => f T = 0).card = tally (pts x) 1 := by
    unfold tally
    exact congrArg card (filter_congr fun T _ => miss_zero x T)
  have hc := card_filter_add_card_filter_not (s:=tris n) (fun T => f T = 0)
  rw [he,show (tris n).card = n.choose 3 by simp [tris]] at hc
  rw [coeff_eval,add_eq_zero_iff_of_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _),
    sq_eq_zero_iff,sub_eq_zero,zero_layer]
  apply and_congr_right
  intro _
  change ((tris n).filter fun T => ¬ f T = 0).card < j ↔ _
  omega

end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry
variable {n : ℕ}

def values (n : ℕ) := {m : ℕ | ∃ (P : Finset ℝ²) (a : ℝ), P.card = n ∧ 0 < a ∧
    Erdos1086.triangleAreaCount P a = m}

lemma upper1086 {m : ℕ} (h : m ∈ values n) : m ≤ n.choose 3 := by
  obtain ⟨P,a,rfl,_,rfl⟩ := h
  exact Erdos1086.triangleAreaCount_le _ _

lemma peak (n : ℕ) : Erdos1086.g n ∈ values n := by
  let p : Fin n → ℝ² := fun i => !₂[(i.val:ℝ),0]
  have h : Function.Injective p := by
    intro i j e
    exact Fin.ext (by simpa [p] using congrArg (fun z : ℝ² => z 0) e)
  exact Nat.sSup_mem (s:=values n) ⟨_,_,1,card_cloud h,one_pos,rfl⟩
    ⟨n.choose 3,fun _ hv => upper1086 hv⟩

lemma bound (p : Fin n → ℝ²) (hp : Function.Injective p) :
    tally p 1 ≤ Erdos1086.g n := by
  rw [tally_eq p hp]
  simpa only [card_cloud hp] using Erdos1086.triangleAreaCount_le_g (cloud p) one_pos

lemma full (n : ℕ) : ∃ q : Fin n → ℝ², Function.Injective q ∧ tally q 1 = Erdos1086.g n := by
  obtain ⟨P,a,hP,ha,he⟩ := peak n
  obtain ⟨p,hp,rfl⟩ := repr_cloud hP
  obtain ⟨hi,h⟩ := normal p hp ha
  exact ⟨_,hi,h.trans ((tally_eq p hp a).trans he)⟩

local instance ord1086 (n k : ℕ) : LinearOrder (Vars n k) :=
  inferInstanceAs (LinearOrder (WithBot (Fin k ×ₗ Fin n)))

lemma criterion2 (n j : ℕ) : 0 < RealSieve.test (coeffTest n j) ↔
    n.choose 3 < j + Erdos1086.g n := by
  rw [RealSieve.feasible _ (coeff_nn n j)]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨h,hc⟩ := (criterion x j).mp hx
    have hp := (sep_ne _).mp (right_ne_zero_of_mul_eq_one h)
    exact hc.trans_le (Nat.add_le_add_left (bound _ hp) _)
  · intro h
    obtain ⟨p,hp,he⟩ := full n
    let x : Vars 2 n → ℝ := fun v => match v with
      | none => (injectivity p)⁻¹
      | some a => p (ofLex a).1 (ofLex a).2
    have hl : pts x = p := by ext i d; rfl
    refine ⟨x,(criterion x j).mpr ?_⟩
    rw [hl,he]
    exact ⟨inv_mul_cancel₀ ((sep_ne p).mpr hp),h⟩

def result (n : ℕ) :=
  ((range (n.choose 3)).filter fun k => 0 < RealSieve.test (coeffTest n (n.choose 3 - k))).card

lemma correct1086 (n : ℕ) : result n = Erdos1086.g n := by
  have h : ((range (n.choose 3)).filter fun k =>
      0 < RealSieve.test (coeffTest n (n.choose 3 - k))) = range (Erdos1086.g n) := by
    ext k
    rw [mem_filter,mem_range,criterion2,mem_range]
    have := upper1086 (peak n)
    omega
  rw [result,h,card_range]

end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry
open scoped Classical

def goodArea (a : ℝ) (T : Finset ℝ²) : Prop :=
  ∃ p q r, T = {p,q,r} ∧ |triangle_area p q r| = a

def members (P : Finset ℝ²) (a : ℝ) := (P.powersetCard 3).filter (goodArea a)

lemma membership (P : Finset ℝ²) (a : ℝ) (T : Finset ℝ²) :
    T ∈ members P a ↔ (T ⊆ P ∧ T.card = 3) ∧ goodArea a T := by
  rw [members,mem_filter,mem_powersetCard]

lemma delete (P : Finset ℝ²) (a : ℝ) (p : ℝ²) :
    members (P.erase p) a = (members P a).filter fun T => p ∉ T := by
  ext T
  rw [mem_filter,membership,membership]
  simp only [subset_erase]
  tauto

lemma sample_eq (P : Finset ℝ²) (a : ℝ) :
    ∑ p ∈ P, Erdos1086.triangleAreaCount (P.erase p) a =
    Erdos1086.triangleAreaCount P a * (P.card - 3) := by
  change ∑ p ∈ P, (members (P.erase p) a).card = (members P a).card * _
  have count (p : ℝ²) : (members (P.erase p) a).card = ∑ T ∈ members P a, if p ∉ T then 1 else 0 := by
    rw [delete,sum_boole,Nat.cast_id]
  simp only [count]
  rw [sum_comm]
  rw [← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro T hT
  obtain ⟨⟨ht,hc⟩,_⟩ := (membership P a T).mp hT
  rw [sum_boole,Nat.cast_id,← hc,← card_sdiff_of_subset ht]
  congr 1
  ext x
  simp

lemma remove_one (n : ℕ) :
    Erdos1086.g (n+1) * (n+1-3) ≤ (n+1) * Erdos1086.g n := by
  obtain ⟨P,a,hP,ha,he⟩ := peak (n+1)
  rw [← he]
  have hs : ∑ p ∈ P, Erdos1086.triangleAreaCount (P.erase p) a ≤
      ∑ _p ∈ P, Erdos1086.g n := by
    apply sum_le_sum
    intro p hp
    simpa [card_erase_of_mem hp,hP] using Erdos1086.triangleAreaCount_le_g (P.erase p) ha
  rw [sample_eq,hP,sum_const,hP,smul_eq_mul] at hs
  exact hs

lemma sample_bound {n m : ℕ} (hm : 3 ≤ m) (h : m ≤ n) :
    Erdos1086.g n * m.choose 3 ≤ n.choose 3 * Erdos1086.g m := by
  induction n, h using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ n h ih =>
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1-3 by omega)
    calc
      _ = Erdos1086.g (n+1) * (n+1-3) * m.choose 3 := by ring
      _ ≤ ((n+1) * Erdos1086.g n) * m.choose 3 := Nat.mul_le_mul_right _ (remove_one n)
      _ = (n+1) * (Erdos1086.g n * m.choose 3) := by ring
      _ ≤ (n+1) * (n.choose 3 * Erdos1086.g m) := Nat.mul_le_mul_left _ ih
      _ = n.choose 3 * (n+1) * Erdos1086.g m := by ring
      _ = _ := by rw [Nat.choose_mul_succ_eq]; ring

end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry
open scoped Classical

lemma translate1086 (x y z : ℝ²) :
    triangle_area x y (z + y - x) = triangle_area x y z ∧
    triangle_area x (z + y - x) z = triangle_area x y z ∧
    triangle_area y (z + y - x) z = triangle_area x y z := by
  simp only [triangle_area_eq_det,Matrix.det_fin_three]
  simp
  constructor
  · ring
  constructor <;> ring

lemma next_point {P : Finset ℝ²} {a : ℝ} (ha : 0 < a) (x y : ℝ²)
    (h : ∃ z ∈ P, |triangle_area x y z| = a) :
    ∃ z ∈ P, |triangle_area x y z| = a ∧ z+y-x ∉ P := by
  let D := P.filter fun z => |triangle_area x y z| = a
  obtain ⟨z,hz,he⟩ := h
  have hn : D.Nonempty := ⟨z,mem_filter.mpr ⟨hz,he⟩⟩
  have hxy : y ≠ x := by
    rintro rfl
    rw [triangle_area_eq_det,Matrix.det_fin_three] at he
    simp at he
    linarith
  obtain ⟨i,hi⟩ := not_forall.mp (mt (fun h => funext h) (show ¬ (fun i => y i) = fun i => x i by
    intro h
    exact hxy (by ext j; exact congrFun h j)))
  let L (p : ℝ²) := p i * (y i - x i)
  obtain ⟨w,hw,hm⟩ := D.exists_max_image L hn
  obtain ⟨hw1,hw2⟩ := mem_filter.mp hw
  refine ⟨w,hw1,hw2,?_⟩
  intro hh
  have he' := hm (w+y-x) (mem_filter.mpr ⟨hh,by rw [(translate1086 x y w).1,hw2]⟩)
  have hp : 0 < (y i - x i)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
  simp [L] at he'
  nlinarith

lemma triple_mem {P : Finset ℝ²} {a : ℝ} (ha : 0 < a) {x y z : ℝ²}
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (he : |triangle_area x y z| = a) :
    {x,y,z} ∈ members P a := by
  have h : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    rw [triangle_area_eq_det,Matrix.det_fin_three] at he
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp at he <;> linarith
  rw [membership]
  exact ⟨⟨insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)),by simp [h.1,h.2.1,h.2.2]⟩,x,y,z,rfl,he⟩

lemma improve {P : Finset ℝ²} {a : ℝ} (ha : 0 < a) (h : (members P a).Nonempty) :
    ∃ v ∉ P, (members P a).card + 3 ≤ (members (insert v P) a).card := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨⟨hs,hc⟩,x,y,w,rfl,he⟩ := (membership P a T).mp ht
  have hx := hs (mem_insert_self x _)
  have hy : y ∈ P := hs (by simp)
  have hxy : x ≠ y := by
    rintro rfl
    rw [insert_idem] at hc
    have := card_insert_le x ({w} : Finset ℝ²)
    simp [hc] at this
  obtain ⟨z,hz,hze,hv⟩ := next_point ha x y ⟨w,hs (by simp),he⟩
  let v := z+y-x
  have xz : z ≠ x := by rintro rfl; simp [hy] at hv
  have yz : z ≠ y := by
    rintro rfl
    rw [triangle_area_eq_det,Matrix.det_fin_three] at hze
    simp at hze
    linarith
  have vx : v ≠ x := fun e => hv (e.symm ▸ hx : v ∈ P)
  have vy : v ≠ y := fun e => hv (e.symm ▸ hy : v ∈ P)
  have vz : v ≠ z := fun e => hv (e.symm ▸ hz : v ∈ P)
  let A : Finset (Finset ℝ²) := {{x,y,v},{x,v,z},{y,v,z}}
  have hab : ({x,y,v} : Finset ℝ²) ≠ {x,v,z} := fun e =>
    (show z ∉ ({x,y,v} : Finset ℝ²) by simp [xz,yz,vz.symm]) (e.symm ▸ by simp)
  have hac : ({x,y,v} : Finset ℝ²) ≠ {y,v,z} := fun e =>
    (show z ∉ ({x,y,v} : Finset ℝ²) by simp [xz,yz,vz.symm]) (e.symm ▸ by simp)
  have hbc : ({x,v,z} : Finset ℝ²) ≠ {y,v,z} := fun e =>
    (show x ∉ ({y,v,z} : Finset ℝ²) by simp [hxy,vx.symm,xz.symm]) (e ▸ by simp)
  have hcard : A.card = 3 := by simp [A,hab,hac,hbc]
  have hd : Disjoint (members P a) A := by
    rw [disjoint_left]
    intro t ht ha
    apply hv
    apply ((membership P a t).mp ht).1.1
    simp only [A,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> simp [v]
  refine ⟨v,hv,?_⟩
  rw [← hcard,← card_union_of_disjoint hd]
  apply card_le_card
  intro t ht
  rcases mem_union.mp ht with h|h
  · rw [membership] at h ⊢
    exact ⟨⟨h.1.1.trans (subset_insert _ _),h.1.2⟩,h.2⟩
  · have hx' := mem_insert_of_mem hx (b:=v)
    have hy' := mem_insert_of_mem hy (b:=v)
    have hz' := mem_insert_of_mem hz (b:=v)
    have hv' := mem_insert_self v P
    obtain ⟨h1,h2,h3⟩ := translate1086 x y z
    simp only [A,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact triple_mem ha hx' hy' hv' (by rw [show v = z+y-x from rfl,h1,hze])
    · exact triple_mem ha hx' hv' hz' (by rw [show v = z+y-x from rfl,h2,hze])
    · exact triple_mem ha hy' hv' hz' (by rw [show v = z+y-x from rfl,h3,hze])

end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry
open scoped Classical

lemma initial : 0 < Erdos1086.g 3 := by
  let x : ℝ² := !₂[0,0]
  let y : ℝ² := !₂[1,0]
  let z : ℝ² := !₂[0,2]
  let P : Finset ℝ² := {x,y,z}
  have h : |triangle_area x y z| = 1 := by
    rw [triangle_area_eq_det,Matrix.det_fin_three]
    simp [x,y,z]
  have he : P ∈ members P 1 :=
    triple_mem one_pos (mem_insert_self _ _) (by simp [P]) (by simp [P]) h
  have hc := ((membership P 1 P).mp he).1.2
  have hl := Erdos1086.triangleAreaCount_le_g P one_pos
  rw [hc] at hl
  exact lt_of_lt_of_le (card_pos.mpr ⟨_,he⟩ : 0 < (members P 1).card) hl

lemma plus_three {n : ℕ} (hg : 0 < Erdos1086.g n) :
    Erdos1086.g n + 3 ≤ Erdos1086.g (n+1) := by
  obtain ⟨P,a,hP,ha,he⟩ := peak n
  change (members P a).card = _ at he
  obtain ⟨v,hv,h⟩ := improve ha (card_pos.mp (he.symm ▸ hg : 0 < (members P a).card))
  have hl := Erdos1086.triangleAreaCount_le_g (insert v P) ha
  rw [card_insert_of_notMem hv,hP] at hl
  rw [← he]
  exact h.trans hl

theorem increments {n : ℕ} (hn : 3 ≤ n) :
    Erdos1086.g n + 3 ≤ Erdos1086.g (n+1) := by
  apply plus_three
  induction n, hn using Nat.le_induction with
  | base => exact initial
  | succ n _ ih => exact (show 0 < Erdos1086.g n + 3 by omega).trans_le (plus_three ih)

theorem interpolate {m n : ℕ} (hm : 3 ≤ m) (h : m ≤ n) :
    result m + 3 * (n-m) ≤ Erdos1086.g n ∧
    Erdos1086.g n * m.choose 3 ≤ n.choose 3 * result m := by
  rw [correct1086]
  refine ⟨?_,sample_bound hm h⟩
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have := increments (hm.trans h)
    omega

end Crescent
end

noncomputable def OMA.answer : ℕ → ℝ := fun n => Crescent.result n

theorem OMA.solution : Erdos1086.erdos_1086.answer = OMA.answer →
    type_of% @Erdos1086.erdos_1086 := by
  intro h
  rw [h]
  have he : OMA.answer = fun n => (Erdos1086.g n : ℝ) := by
    ext n
    simp only [OMA.answer,Crescent.correct1086]
  rw [he]
