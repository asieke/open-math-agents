import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-!
# An arithmetic formula for the distinct-circumradius threshold

For r > 0 set d = floor(r/5), k = r+d. The cutoff is
  2k² + floor(binom(k,3)²/(d+1)) + 1.
We prove this explicit bound by alteration. Sample an ordered k-tuple.
Discard tuples with repeated entries. For the rest, count ordered pairs
of distinct triples of equal radius. Each pair costs at most two choices
in the fiber of a coordinate occurring in only one triple. Averaging
gives a tuple with fewer than 2(d+1) ordered conflicts. Delete the least
index of the union of each conflicting pair. Both orders give the same
index, so at most d indices are lost. Take any r survivors.
This adapts the existing sixth-power argument credited below. The cutoff
is of fifth order and no asymptotic optimality is claimed.

For each smaller n form just one polynomial, with 2n+1 variables.
For each r-subset multiply all the cleared radius differences between
distinct triples, computed using Cramer's rule. Square and add these
products. Add a squared reciprocal constraint for distinct vertices,
nonzero triangle determinants and nonzero circle determinants. A zero
is exactly a counterexample. Return the first n passing the arithmetic
test for absence of zeros, or the cutoff if no smaller n passes.
For r=0 the answer is 0.

This is a finite integer and rational formula. Its very large size
precludes practical numerical claims. The geometric determinants and
general real-zero procedure are shared with this author's earlier
submissions https://github.com/lefttosolve2/open-math-agents/pull/261151
and https://github.com/lefttosolve2/open-math-agents/pull/261032.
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/315a8a722e32a3ce26fddc027bc3aefde5acbaad/proofs/Erdos827.erdos_827.variants.martinez_roldan_pensado.lean (via LTS Wiki)
-- Radius uniqueness, the two-fiber argument and the corresponding
-- tuple estimates are reused below. We use alteration instead of
-- requiring the entire sampled tuple to be free of collisions.
open EuclideanGeometry Finset

namespace OMA.E827

lemma rad_eq {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : Erdos827.OnCircleOfRadius T r) (hs : Erdos827.OnCircleOfRadius T s) : r = s := by
  classical
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨a, b, hab, hE⟩ := card_eq_two.mp (show (T.erase x).card = 2 by
    have := card_erase_add_one hx; omega)
  have hT' : insert x {a, b} = T := by rw [← hE, insert_erase hx]
  obtain ⟨c, hc⟩ := hT' ▸ hr
  obtain ⟨d, hd⟩ := hT' ▸ hs
  by_cases hcd : c = d
  · exact (hc x (by simp)).symm.trans (hcd ▸ hd x (by simp))
  · have := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hcd hab
      (hc a (by simp)) (hc b (by simp)) (hc x (by simp))
      (hd a (by simp)) (hd b (by simp)) (hd x (by simp))
    exact False.elim ((notMem_erase x T) (by rw [hE]; rcases this with h | h <;> simp [h]))

lemma no_three {X E : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²))
    (hEX : E ⊆ X) (hE : E.card = 2) {x y z : ℝ²}
    (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : Erdos827.OnCircleOfRadius (insert x E) r) (h₂ : Erdos827.OnCircleOfRadius (insert y E) r)
    (h₃ : Erdos827.OnCircleOfRadius (insert z E) r) : False := by
  classical
  have ne_c {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X) (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r) (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw; simp only [mem_coe, mem_insert] at hw
      rcases hw with rfl | rfl | hw; exacts [huX, hvX, hEX hw]
    · rw [Set.ncard_coe_finset, card_insert_of_notMem (by simp [huv, hu]),
        card_insert_of_notMem hv, hE]
    · exact ⟨c, r, fun w hw => by
        simp only [mem_coe, mem_insert] at hw
        rcases hw with rfl | hw
        · exact huc _ (mem_insert_self ..)
        · exact hvc w (mem_insert.mpr hw)⟩
  obtain ⟨c, hc⟩ := h₁; obtain ⟨d, hd⟩ := h₂; obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun h => ne_c hxX hyX hx hy hxy hc (h ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hE
  obtain h | h := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd
    ((dist_comm _ _).trans (hc a (by simp))) ((dist_comm _ _).trans (hd a (by simp)))
    ((dist_comm _ _).trans (he a (by simp))) ((dist_comm _ _).trans (hc b (by simp)))
    ((dist_comm _ _).trans (hd b (by simp))) ((dist_comm _ _).trans (he b (by simp)))
  · exact ne_c hxX hzX hx hz hxz hc (h ▸ he)
  · exact ne_c hyX hzX hy hz hyz hd (h ▸ he)

lemma two_fiber {X : Type*} [Fintype X] {k : ℕ} (B : Finset (Fin k → X)) (i : Fin k)
    (h : ∀ f ∈ B, ∀ g ∈ B, ∀ t ∈ B,
      (∀ j, j ≠ i → f j = g j) → (∀ j, j ≠ i → f j = t j) →
      f ≠ g → f ≠ t → g ≠ t → False) :
    B.card ≤ 2 * Fintype.card X ^ (k - 1) := by
  classical
  let res (g : Fin k → X) : {j : Fin k // j ≠ i} → X := fun j => g j
  let fib f := B.filter (res · = f)
  calc B.card ≤ (univ.biUnion fib).card :=
        card_le_card fun g hg => mem_biUnion.mpr ⟨res g, mem_univ _, by simp [fib, hg]⟩
    _ ≤ ∑ f, (fib f).card := card_biUnion_le
    _ ≤ ∑ _ : {j : Fin k // j ≠ i} → X, 2 := sum_le_sum fun f _ => by
        by_contra! hc
        obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp hc
        obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
        obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
        obtain ⟨hc1, hc2⟩ := mem_filter.mp hc
        exact h a ha1 b hb1 c hc1
          (fun j hj => congrFun (ha2.trans hb2.symm) ⟨j, hj⟩)
          (fun j hj => congrFun (ha2.trans hc2.symm) ⟨j, hj⟩) hab hac hbc
    _ = 2 * Fintype.card X ^ (k - 1) := by
        simp [Fintype.card_subtype_compl, Nat.mul_comm]


def cutoff (r : ℕ) : ℕ := if r = 0 then 0 else
  let k := r + r/5
  2*k^2 + (k.choose 3)^2 / (r/5+1) + 1

lemma count_pairs {α β : Type} [DecidableEq α] (s : Finset α) (t : Finset β) (B : β → Finset α)
    (b : ℕ) (h : ∀ j ∈ t, (B j).card ≤ b) :
    ∑ i ∈ s, (t.filter fun j => i ∈ B j).card ≤ t.card * b := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ t, b := by
      apply sum_le_sum
      intro j hj
      rw [← card_filter]
      exact (card_le_card (show (s.filter fun i => i ∈ B j) ⊆ B j from
        fun _ h => (mem_filter.mp h).2)).trans (h j hj)
    _ = _ := by simp

lemma deletion {k : ℕ} (hk : 0 < k) (B : Finset (Finset (Fin k) × Finset (Fin k)))
    (hB : ∀ e ∈ B, e.1 ≠ e.2 ∧ e.swap ∈ B ∧ e.1.card = 3) :
    ∃ d : Finset (Fin k), 2*d.card ≤ B.card ∧ ∀ e ∈ B, ∃ i ∈ d, i ∈ e.1 ∪ e.2 := by
  let f := fun e : Finset (Fin k) × Finset (Fin k) => (e.1 ∪ e.2).min.getD ⟨0,hk⟩
  have hm (e) (he : e ∈ B) : f e ∈ e.1 ∪ e.2 := by
    have h0 : (e.1 ∪ e.2).Nonempty := (card_pos.mp (by rw [(hB e he).2.2];decide :
      0 < e.1.card)).mono subset_union_left
    have h1 : (e.1 ∪ e.2).min = ↑((e.1 ∪ e.2).min' h0) := (coe_min' h0).symm
    simp only [f,h1]
    exact min'_mem _ _
  refine ⟨B.image f,?_, fun e he => ⟨f e,mem_image_of_mem _ he,hm e he⟩⟩
  have hc : ∑ i ∈ B.image f, (B.filter fun e => f e = i).card = B.card := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
    exact fun e he => mem_image_of_mem _ he
  calc
    _ = ∑ _i ∈ B.image f, 2 := by simp [mul_comm]
    _ ≤ _ := by
      rw [← hc]
      apply sum_le_sum
      intro i hi
      obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp hi
      have hn : (a,b) ≠ (b,a) := fun h => (hB _ he).1 (Prod.mk.inj h).1
      apply le_trans (show 2 ≤ (insert (a,b) {(b,a)} : Finset _).card by simp [hn])
      apply card_le_card
      intro e h
      rcases mem_insert.mp h with rfl|h
      · exact mem_filter.mpr ⟨he,rfl⟩
      · obtain rfl := mem_singleton.mp h
        exact mem_filter.mpr ⟨(hB _ he).2.1,by simp [f,union_comm]⟩

lemma enough (r : ℕ) (hr : 0 < r) (X : Finset ℝ²) (hcard : X.card = cutoff r)
    (hgen : InGeneralPosition (X : Set ℝ²)) :
    ∃ Y ⊆ X, Y.card = r ∧ Erdos827.HasDistinctCircumradii Y := by
  classical
  let k := r + r/5
  have hk : 0 < k := by unfold k;omega
  have hX : X.card = 2*k^2 + (k.choose 3)^2 / (r/5+1) + 1 := by
    simpa [cutoff,hr.ne',k] using hcard
  let img (f : Fin k → ↥X) (S : Finset (Fin k)) := S.image fun v => (f v : ℝ²)
  let dup (i j : Fin k) := (univ : Finset (Fin k → ↥X)).filter fun f => i ≠ j ∧ f i = f j
  let rep (T U : Finset (Fin k)) := (univ : Finset (Fin k → ↥X)).filter fun f =>
    Function.Injective f ∧ T ≠ U ∧ ∃ r, Erdos827.OnCircleOfRadius (img f T) r ∧ Erdos827.OnCircleOfRadius (img f U) r
  let ρ := X.card ^ (k - 1)
  have hdup (i j : Fin k) : (dup i j).card ≤ 2 * ρ := by
    dsimp [ρ]; rw [← Fintype.card_coe X]
    refine two_fiber (dup i j) i fun f hf g hg _ _ hfg _ hne _ _ => hne (funext fun x => ?_)
    by_cases hx : x = i
    · subst x
      exact (mem_filter.mp hf).2.2.trans ((hfg j (mem_filter.mp hf).2.1.symm).trans (mem_filter.mp hg).2.2.symm)
    · exact hfg x hx
  have hrep (T U : Finset (Fin k)) (hT : T.card = 3) (hU : U.card = 3) : (rep T U).card ≤ 2 * ρ := by
    by_cases hTU : T = U
    · subst hTU; simp [rep]
    obtain ⟨i, hiT, hiU⟩ := Finset.not_subset.mp fun h => hTU (eq_of_subset_of_card_le h (by omega))
    dsimp [ρ]; rw [← Fintype.card_coe X]
    refine two_fiber (rep T U) i fun f hf g hg t ht hfg hft hnefg hneft hnegt => ?_
    obtain ⟨hfi, _, r, hfr, hfur⟩ := (mem_filter.mp hf).2
    obtain ⟨hgi, _, s, hgs, hgus⟩ := (mem_filter.mp hg).2
    obtain ⟨hti, _, q, htq, htuq⟩ := (mem_filter.mp ht).2
    have inj {a : Fin k → ↥X} (ha : Function.Injective a) : Function.Injective (fun v => (a v : ℝ²)) :=
      fun _ _ h => ha (Subtype.ext h)
    have eqU {a : Fin k → ↥X} (ha : ∀ j, j ≠ i → f j = a j) : img f U = img a U :=
      image_congr fun j hj => congrArg Subtype.val (ha j (ne_of_mem_of_not_mem hj hiU))
    have hUc : (img f U).card = 3 := (card_image_of_injective U (inj hfi)).trans hU
    have hrs := rad_eq hUc hfur ((eqU hfg).symm ▸ hgus)
    have hrq := rad_eq hUc hfur ((eqU hft).symm ▸ htuq)
    subst hrs; subst hrq
    let E := img f (T.erase i)
    have eqE {a : Fin k → ↥X} (ha : ∀ j, j ≠ i → f j = a j) : E = img a (T.erase i) :=
      image_congr fun j hj => congrArg Subtype.val (ha j (mem_erase.mp hj).1)
    have hE : E.card = 2 := by
      have := card_erase_add_one hiT
      rw [show E = img f (T.erase i) from rfl, card_image_of_injective _ (inj hfi)]; omega
    have hEX : E ⊆ X := fun v hv => by obtain ⟨j, _, rfl⟩ := mem_image.mp hv; exact (f j).2
    have hnot {a : Fin k → ↥X} (ha : Function.Injective a) : (a i : ℝ²) ∉ img a (T.erase i) := fun h => by
      obtain ⟨j, hj, hji⟩ := mem_image.mp h; exact (mem_erase.mp hj).1 (inj ha hji)
    have hne {a b : Fin k → ↥X} (he : ∀ j, j ≠ i → a j = b j) (hn : a ≠ b) : (a i : ℝ²) ≠ (b i : ℝ²) :=
      fun hi => hn (funext fun j => if hj : j = i then hj ▸ Subtype.ext hi else he j hj)
    have hins (a : Fin k → ↥X) : insert (a i : ℝ²) (img a (T.erase i)) = img a T := by
      rw [show img a T = (insert i (T.erase i)).image (fun v => (a v : ℝ²)) by rw [insert_erase hiT], image_insert]
    exact no_three hgen.2 hEX hE (f i).2 (g i).2 (t i).2
      (hnot hfi) ((eqE hfg).symm ▸ hnot hgi) ((eqE hft).symm ▸ hnot hti)
      (hne hfg hnefg) (hne hft hneft) (hne (fun j hj => (hfg j hj).symm.trans (hft j hj)) hnegt)
      ((hins f).symm ▸ hfr) ((eqE hfg).symm ▸ (hins g).symm ▸ hgs) ((eqE hft).symm ▸ (hins t).symm ▸ htq)
  let Ts := (univ : Finset (Fin k)).powersetCard 3
  let Bdup := (univ : Finset (Fin k × Fin k)).biUnion fun w => dup w.1 w.2
  let B := fun f => (Ts ×ˢ Ts).filter fun w => f ∈ rep w.1 w.2
  let F := (univ : Finset (Fin k → ↥X))
  let D := F \ Bdup
  have hd : Bdup.card ≤ k^2 * (2*ρ) := by
    simpa [sq,Fintype.card_prod] using card_biUnion_le_card_mul (univ : Finset (Fin k × Fin k))
      (fun w => dup w.1 w.2) (2*ρ) (fun w _ => hdup w.1 w.2)
  have ht : Ts.card = k.choose 3 := by simp [Ts]
  have hb : ∑ f ∈ D, (B f).card ≤ (k.choose 3)^2 * (2*ρ) := by
    have h := count_pairs D (Ts ×ˢ Ts) (fun w => rep w.1 w.2) (2*ρ) (by
      intro w hw
      obtain ⟨h1,h2⟩ := mem_product.mp hw
      exact hrep w.1 w.2 (mem_powersetCard.mp h1).2 (mem_powersetCard.mp h2).2)
    rw [card_product,ht,← sq] at h
    exact h
  have hF : F.card = X.card * ρ := by
    simp only [F,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,ρ,← pow_succ']
    congr 1; omega
  have hd' : X.card * ρ ≤ D.card + k^2 * (2*ρ) := by
    rw [← hF]
    have := card_le_card (show F ⊆ D ∪ Bdup by
      intro f hf
      by_cases hb : f ∈ Bdup
      · exact mem_union_right _ hb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hf,hb⟩))
    exact this.trans ((card_union_le _ _).trans (Nat.add_le_add_left hd _))
  have hpos : 0 < ρ := by unfold ρ;rw [hX];positivity
  have hlo : ((k.choose 3)^2 / (r/5+1) + 1) * ρ ≤ D.card := by
    rw [hX] at hd'
    have he : (2*k^2 + (k.choose 3)^2 / (r/5+1) + 1) * ρ =
        ((k.choose 3)^2 / (r/5+1) + 1) * ρ + k^2 * (2*ρ) := by ring
    rw [he] at hd'
    omega
  have hlt : ∑ f ∈ D, (B f).card < ∑ _f ∈ D, 2 * (r/5+1) := by
    rw [sum_const,smul_eq_mul]
    apply lt_of_le_of_lt hb
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ hlo)
    calc
      _ < (((k.choose 3)^2 / (r/5+1) + 1) * (r/5+1)) * (2*ρ) := by
        have h := Nat.mod_lt ((k.choose 3)^2) (show 0 < r/5+1 by omega)
        have h' := Nat.mod_add_div ((k.choose 3)^2) (r/5+1)
        rw [add_mul,one_mul,mul_comm _ (r/5+1)]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = _ := by ring
  obtain ⟨f,hf,hf'⟩ := exists_lt_of_sum_lt hlt
  have hfi : Function.Injective f := fun i j hij => by
    by_contra hne
    exact (mem_sdiff.mp hf).2 (mem_biUnion.mpr
      ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hne,hij⟩⟩)
  have hinj : Function.Injective fun v => (f v : ℝ²) := fun _ _ h => hfi (Subtype.ext h)
  have hB : ∀ e ∈ B f, e.1 ≠ e.2 ∧ e.swap ∈ B f ∧ e.1.card = 3 := by
    rintro ⟨T,U⟩ he
    obtain ⟨hm,hr⟩ := mem_filter.mp he
    obtain ⟨a,b⟩ := mem_product.mp hm
    obtain ⟨hfi',hne,z,hz,hz'⟩ := (mem_filter.mp hr).2
    exact ⟨hne,mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,
      mem_filter.mpr ⟨mem_univ _,hfi',hne.symm,z,hz',hz⟩⟩,(mem_powersetCard.mp a).2⟩
  obtain ⟨d,hd1,hd2⟩ := deletion hk (B f) hB
  have hsize : r ≤ ((univ : Finset (Fin k)) \ d).card := by
    rw [card_sdiff_of_subset (subset_univ d),card_univ,Fintype.card_fin]
    unfold k
    omega
  obtain ⟨W,hW,hw⟩ := exists_subset_card_eq hsize
  refine ⟨img f W,fun p hp => by obtain ⟨i,_,rfl⟩ := mem_image.mp hp;exact (f i).2,
    (card_image_of_injective W hinj).trans hw,?_⟩
  intro Y hY Z hZ hy hz hyz u hu hv
  let pre := fun K : Finset ℝ² => W.filter fun i => (f i : ℝ²) ∈ K
  have im (K) (h : K ⊆ img f W) : img f (pre K) = K := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (h hx)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
  have ht' (K) (h : K ⊆ img f W) (hk : K.card = 3) : pre K ∈ Ts := by
    apply mem_powersetCard.mpr
    exact ⟨subset_univ _,(card_image_of_injective _ hinj).symm.trans
      ((congrArg card (im K h)).trans hk)⟩
  have hm : (pre Y,pre Z) ∈ B f := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨ht' Y hY hy,ht' Z hZ hz⟩,mem_filter.mpr
      ⟨mem_univ _,hfi,?_,u,?_,?_⟩⟩
    · exact fun he => hyz ((im Y hY).symm.trans ((congrArg (img f) he).trans (im Z hZ)))
    · exact (im Y hY).symm ▸ hu
    · exact (im Z hZ).symm ▸ hv
  obtain ⟨i,hi,hi'⟩ := hd2 _ hm
  have hiW : i ∈ W := (mem_union.mp hi').elim (fun h => (mem_filter.mp h).1)
    (fun h => (mem_filter.mp h).1)
  exact (mem_sdiff.mp (hW hiW)).2 hi

end OMA.E827

noncomputable section
namespace Crescent
open EuclideanGeometry

section Arithmetic
variable {R : Type} [CommRing R]
def norm2 (a b : R) := a^2+b^2
def cross (a b c d : R) := a*d-b*c
def circ (a b c d e f : R) :=
  cross a b c d * norm2 e f - (norm2 a b*d - b*norm2 c d)*e -
    (a*norm2 c d - norm2 a b*c)*f
end Arithmetic

lemma circle_aux (a b c d e f : ℝ) (h : cross a b c d ≠ 0) :
    circ a b c d e f = 0 ↔ ∃ u v : ℝ,
      a*u+b*v = norm2 a b ∧ c*u+d*v = norm2 c d ∧ e*u+f*v = norm2 e f := by
  unfold circ
  constructor
  · intro g
    refine ⟨(norm2 a b*d - b*norm2 c d)/cross a b c d,
      (a*norm2 c d - norm2 a b*c)/cross a b c d,?_,?_,?_⟩
    · field_simp; unfold cross; ring
    · field_simp; unfold cross; ring
    · field_simp; linarith
  · rintro ⟨u,v,hu,hv,hw⟩
    rw [← hu,← hv,← hw]
    unfold cross
    ring

def area (p q r : ℝ²) :=
  cross (q 0-p 0) (q 1-p 1) (r 0-p 0) (r 1-p 1)
def cycle (p q r s : ℝ²) :=
  circ (q 0-p 0) (q 1-p 1) (r 0-p 0) (r 1-p 1) (s 0-p 0) (s 1-p 1)

lemma area_zero (p q r : ℝ²) :
    area p q r = 0 ↔ Collinear ℝ ({p,q,r} : Set ℝ²) := by
  unfold area cross
  rw [collinear_iff_of_mem (Set.mem_insert p _)]
  constructor
  · intro h
    by_cases he : q = p
    · subst q
      refine ⟨r-p,?_⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro x (rfl|rfl|rfl)
      · exact ⟨0,by simp⟩
      · exact ⟨0,by simp⟩
      · exact ⟨1,by simp⟩
    refine ⟨q-p,?_⟩
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
    by_cases h0 : q 0-p 0 = 0
    · have h1 : q 1 - p 1 ≠ 0 := by
        intro h1
        apply he
        ext i
        fin_cases i
        · exact sub_eq_zero.mp h0
        · exact sub_eq_zero.mp h1
      refine ⟨(x 1 - p 1)/(q 1 - p 1),?_⟩
      ext i
      fin_cases i
      · simp [h0]
        have hx := sub_eq_zero.mp h
        rw [h0,zero_mul] at hx
        exact sub_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_left h1)
      · simp; field_simp; ring
    · refine ⟨(x 0-p 0)/(q 0-p 0),?_⟩
      ext i
      fin_cases i <;> simp <;> field_simp <;> linarith
  · rintro ⟨v,hv⟩
    obtain ⟨s,hs⟩ := hv q (by simp)
    obtain ⟨t,ht⟩ := hv r (by simp)
    rw [hs,ht]
    simp
    ring

lemma equal_radius (p q x : ℝ²) :
    dist q x = dist p x ↔
    (q 0-p 0)*(2*(x 0-p 0)) + (q 1-p 1)*(2*(x 1-p 1)) = norm2 (q 0-p 0) (q 1-p 1) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
  simp only [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs,norm2]
  constructor <;> intro h <;> linarith

lemma cycle_zero (p q r s : ℝ²) (h : area p q r ≠ 0) :
    cycle p q r s = 0 ↔ Cospherical ({p,q,r,s} : Set ℝ²) := by
  unfold cycle
  rw [circle_aux _ _ _ _ _ _ h,cospherical_def]
  constructor
  · rintro ⟨u,v,h1,h2,h3⟩
    let x : ℝ² := !₂[p 0 + u/2,p 1 + v/2]
    have hu : 2 * (x 0-p 0) = u := by simp [x]; ring
    have hv : 2 * (x 1-p 1) = v := by simp [x]; ring
    refine ⟨x,dist p x,?_⟩
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · rfl
    all_goals rw [equal_radius,hu,hv]; assumption
  · rintro ⟨x,t,hx⟩
    refine ⟨2*(x 0-p 0),2*(x 1-p 1),?_⟩
    rw [← equal_radius,← equal_radius,← equal_radius]
    exact ⟨(hx _ (by simp)).trans (hx _ (by simp)).symm,
      (hx _ (by simp)).trans (hx _ (by simp)).symm,
      (hx _ (by simp)).trans (hx _ (by simp)).symm⟩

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
open EuclideanGeometry Finset
variable {n : ℕ}

def tripleProd (p : Fin n → ℝ²) :=
  ∏ i, ∏ j, ∏ k, if i ≠ j ∧ j ≠ k ∧ i ≠ k then area (p i) (p j) (p k) else 1

def quadProd (p : Fin n → ℝ²) :=
  ∏ i, ∏ j, ∏ k, ∏ l, if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
    then cycle (p i) (p j) (p k) (p l) else 1

lemma ite_ne {P : Prop} [Decidable P] (a : ℝ) : (if P then a else 1) ≠ 0 ↔ (P → a ≠ 0) := by
  by_cases h : P <;> simp [h]

lemma position_iff {p : Fin n → ℝ²} (hp : Function.Injective p) :
    tripleProd p ≠ 0 ∧ quadProd p ≠ 0 ↔ InGeneralPosition (cloud p : Set ℝ²) := by
  simp only [tripleProd,quadProd,prod_ne_zero_iff,mem_univ,forall_const,ite_ne]
  have pmem (i) : p i ∈ (cloud p : Set ℝ²) := mem_cloud.mpr ⟨i,rfl⟩
  constructor
  · rintro ⟨ht,hq⟩
    constructor
    · intro x hx y hy z hz hxy hyz hxz
      obtain ⟨i,rfl⟩ := mem_cloud.mp hx
      obtain ⟨j,rfl⟩ := mem_cloud.mp hy
      obtain ⟨k,rfl⟩ := mem_cloud.mp hz
      rw [← area_zero]
      exact ht i j k ⟨ne_of_apply_ne p hxy, ne_of_apply_ne p hyz, ne_of_apply_ne p hxz⟩
    · intro s hs hc
      obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,rfl⟩ := Set.ncard_eq_four.mp hc
      obtain ⟨i,rfl⟩ := mem_cloud.mp (hs (by simp : x ∈ ({x,y,z,w} : Set ℝ²)))
      obtain ⟨j,rfl⟩ := mem_cloud.mp (hs (by simp : y ∈ ({p i,y,z,w} : Set ℝ²)))
      obtain ⟨k,rfl⟩ := mem_cloud.mp (hs (by simp : z ∈ ({p i,p j,z,w} : Set ℝ²)))
      obtain ⟨l,rfl⟩ := mem_cloud.mp (hs (by simp : w ∈ ({p i,p j,p k,w} : Set ℝ²)))
      have ha := ht i j k ⟨ne_of_apply_ne p hxy, ne_of_apply_ne p hyz, ne_of_apply_ne p hxz⟩
      rw [← cycle_zero _ _ _ _ ha]
      exact hq i j k l ⟨ne_of_apply_ne p hxy, ne_of_apply_ne p hxz, ne_of_apply_ne p hxw,
        ne_of_apply_ne p hyz, ne_of_apply_ne p hyw, ne_of_apply_ne p hzw⟩
  · rintro ⟨ht,hq⟩
    have ha : ∀ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k → area (p i) (p j) (p k) ≠ 0 := by
      rintro i j k ⟨hij,hjk,hik⟩
      rw [Ne,area_zero]
      exact ht (pmem _) (pmem _) (pmem _) (hp.ne hij) (hp.ne hjk) (hp.ne hik)
    refine ⟨ha,?_⟩
    rintro i j k l ⟨hij,hik,hil,hjk,hjl,hkl⟩
    rw [Ne,cycle_zero _ _ _ _ (ha i j k ⟨hij,hjk,hik⟩)]
    apply hq
    · simp [Set.insert_subset_iff,pmem]
    · exact Set.ncard_eq_four.mpr ⟨_,_,_,_,hp.ne hij,hp.ne hik,hp.ne hil,hp.ne hjk,
        hp.ne hjl,hp.ne hkl,rfl⟩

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

def cyclic (i j l m : Fin k) :=
  circ (delta i j 0) (delta i j 1) (delta i l 0) (delta i l 1) (delta i m 0) (delta i m 1)

lemma orient_eval (x : Vars 2 k → ℝ) (i j l : Fin k) :
    aeval x (orient i j l) = area (pts x i) (pts x j) (pts x l) := by
  simp [orient,cross,delta,area,pts]

lemma cyclic_eval (x : Vars 2 k → ℝ) (i j l m : Fin k) :
    aeval x (cyclic i j l m) = cycle (pts x i) (pts x j) (pts x l) (pts x m) := by
  simp [cyclic,circ,norm2,cross,delta,cycle,pts]

def triangles (k : ℕ) : RealSieve.Poly (Vars 2 k) :=
  ∏ i, ∏ j, ∏ l, if i ≠ j ∧ j ≠ l ∧ i ≠ l then orient i j l else 1

def quads (k : ℕ) : RealSieve.Poly (Vars 2 k) :=
  ∏ i, ∏ j, ∏ l, ∏ m, if i ≠ j ∧ i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m
    then cyclic i j l m else 1

lemma triangles_eval (x : Vars 2 k → ℝ) :
    aeval x (triangles k) = tripleProd (pts x) := by
  simp only [triangles,tripleProd,map_prod,apply_ite (aeval x),map_one,orient_eval]

lemma quads_eval (x : Vars 2 k → ℝ) :
    aeval x (quads k) = quadProd (pts x) := by
  simp only [quads,quadProd,map_prod,apply_ite (aeval x),map_one,cyclic_eval]

end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry MvPolynomial
variable {n : ℕ}

abbrev Tri (n : ℕ) := Fin n × Fin n × Fin n

def support3 (t : Tri n) : Finset (Fin n) := {t.1,t.2.1,t.2.2}

def configs (s : Finset (Fin n)) :=
  (univ : Finset (Tri n × Tri n)).filter fun e =>
    support3 e.1 ∈ s.powersetCard 3 ∧ support3 e.2 ∈ s.powersetCard 3 ∧
      support3 e.1 ≠ support3 e.2

def ux {R : Type} [CommRing R] (a b c d : R) := norm2 a b*d - b*norm2 c d
def uy {R : Type} [CommRing R] (a b c d : R) := a*norm2 c d - norm2 a b*c

def num (t : Tri n) : RealSieve.Poly (Vars 2 n) :=
  let a := delta t.1 t.2.1 0
  let b := delta t.1 t.2.1 1
  let c := delta t.1 t.2.2 0
  let d := delta t.1 t.2.2 1
  norm2 (ux a b c d) (uy a b c d)

def den (t : Tri n) : RealSieve.Poly (Vars 2 n) :=
  (2 * orient t.1 t.2.1 t.2.2)^2

lemma radius_calc (p q r : ℝ²) (ha : area p q r ≠ 0) :
    let a := q 0 - p 0
    let b := q 1 - p 1
    let c := r 0 - p 0
    let d := r 1 - p 1
    ∃ u : ℝ, 0 ≤ u ∧ Erdos827.OnCircleOfRadius {p,q,r} u ∧
      norm2 (ux a b c d) (uy a b c d) = (2 * area p q r)^2 * u^2 := by
  intro a b c d
  let x : ℝ² := !₂[p 0 + ux a b c d / (2 * area p q r),
    p 1 + uy a b c d / (2 * area p q r)]
  have hx : x 0 - p 0 = ux a b c d / (2 * area p q r) := by simp [x]
  have hy : x 1 - p 1 = uy a b c d / (2 * area p q r) := by simp [x]
  refine ⟨dist p x,dist_nonneg,⟨x,?_⟩,?_⟩
  · intro y h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · rfl
    all_goals
      rw [equal_radius,hx,hy]
      field_simp
      unfold ux uy a b c d area cross
      ring
  · rw [dist_comm,EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,Real.dist_eq,
      sq_abs,sq_abs,hx,hy]
    unfold norm2
    field_simp

lemma rad_spec (x : Vars 2 n → ℝ) (hg : tripleProd (pts x) ≠ 0)
    (t : Tri n) (ht : (support3 t).card = 3) :
    aeval x (den t) ≠ 0 ∧ ∃ u : ℝ, 0 ≤ u ∧
      Erdos827.OnCircleOfRadius ((support3 t).image (pts x)) u ∧
      aeval x (num t) = aeval x (den t) * u^2 := by
  obtain ⟨i,j,k⟩ := t
  change ({i,j,k} : Finset (Fin n)).card = 3 at ht
  have hle (i j : Fin n) : ({i,j} : Finset (Fin n)).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have hij : i ≠ j := by
    rintro rfl
    rw [insert_idem] at ht
    exact (by omega : (3:ℕ) > 2).not_ge (ht ▸ hle i k)
  have hjk : j ≠ k := by
    rintro rfl
    rw [insert_eq_of_mem (mem_singleton_self j)] at ht
    have := hle i j;omega
  have hik : i ≠ k := by
    rintro rfl
    rw [insert_comm,insert_eq_of_mem (mem_singleton_self i)] at ht
    have := hle j i;omega
  simp only [tripleProd,prod_ne_zero_iff,mem_univ,forall_const,ite_ne] at hg
  have ha := hg i j k ⟨hij,hjk,hik⟩
  obtain ⟨u,hu,hc,he⟩ := radius_calc _ _ _ ha
  simp only [den,map_pow,map_mul,map_ofNat,orient_eval,support3,image_insert,image_singleton]
  refine ⟨pow_ne_zero _ (mul_ne_zero (by norm_num) ha),u,hu,hc,?_⟩
  simpa [num,ux,uy,norm2,delta,pts] using he

def compareR (e : Tri n × Tri n) := num e.1 * den e.2 - num e.2 * den e.1

lemma match_rad (x : Vars 2 n → ℝ) (hp : Function.Injective (pts x))
    (hg : tripleProd (pts x) ≠ 0) (e : Tri n × Tri n)
    (ha : (support3 e.1).card = 3) (hb : (support3 e.2).card = 3) :
    aeval x (compareR e) = 0 ↔ ∃ u : ℝ,
      Erdos827.OnCircleOfRadius ((support3 e.1).image (pts x)) u ∧
      Erdos827.OnCircleOfRadius ((support3 e.2).image (pts x)) u := by
  obtain ⟨hd,u,hu,hs,he⟩ := rad_spec x hg _ ha
  obtain ⟨hd',v,hv,hs',he'⟩ := rad_spec x hg _ hb
  rw [compareR,map_sub,map_mul,map_mul,he,he',sub_eq_zero]
  constructor
  · intro h
    have huv : u = v := by
      rw [← sq_eq_sq₀ hu hv]
      apply mul_left_cancel₀ (mul_ne_zero hd hd')
      linear_combination h
    exact ⟨v,huv ▸ hs,hs'⟩
  · rintro ⟨r,h1,h2⟩
    have h3 := OMA.E827.rad_eq ((card_image_of_injective _ hp).trans ha) hs h1
    have h4 := OMA.E827.rad_eq ((card_image_of_injective _ hp).trans hb) hs' h2
    rw [h3,h4];ring

end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry MvPolynomial

variable {n : ℕ}

lemma label3 {p : Fin n → ℝ²} (hp : Function.Injective p) {s : Finset (Fin n)}
    {Y : Finset ℝ²} (hY : Y ⊆ s.image p) (hy : Y.card = 3) :
    ∃ t : Tri n, support3 t ∈ s.powersetCard 3 ∧ (support3 t).image p = Y := by
  obtain ⟨v,hv,he⟩ := subset_image_iff.mp hY
  have hc : v.card = 3 := (card_image_of_injective _ hp).symm.trans ((congrArg card he).trans hy)
  obtain ⟨i,j,k,_,_,_,rfl⟩ := card_eq_three.mp hc
  exact ⟨(i,j,k),mem_powersetCard.mpr ⟨hv,hc⟩,he⟩

def rainbow (s : Finset (Fin n)) := ∏ e ∈ configs s, compareR e

lemma rainbow_iff (x : Vars 2 n → ℝ) (hp : Function.Injective (pts x))
    (hg : tripleProd (pts x) ≠ 0) (s : Finset (Fin n)) :
    aeval x (rainbow s) ≠ 0 ↔ Erdos827.HasDistinctCircumradii (s.image (pts x)) := by
  rw [rainbow,map_prod,prod_ne_zero_iff]
  constructor
  · intro h Y hY Z hZ hy hz hne u hu hv
    obtain ⟨t,ht,rfl⟩ := label3 hp hY hy
    obtain ⟨v,hv',rfl⟩ := label3 hp hZ hz
    have hh : (t,v) ∈ configs s := mem_filter.mpr
      ⟨mem_univ _,ht,hv',fun he => hne (congrArg (fun a => image (pts x) a) he)⟩
    exact h _ hh ((match_rad x hp hg (t,v) (mem_powersetCard.mp ht).2
      (mem_powersetCard.mp hv').2).mpr ⟨u,hu,hv⟩)
  · intro h e he he'
    obtain ⟨ha,hb,hn⟩ := (mem_filter.mp he).2
    obtain ⟨a,ha'⟩ := mem_powersetCard.mp ha
    obtain ⟨b,hb'⟩ := mem_powersetCard.mp hb
    obtain ⟨r,h1,h2⟩ := (match_rad x hp hg e ha' hb').mp he'
    exact h _ (image_subset_image a) _ (image_subset_image b)
      ((card_image_of_injective _ hp).trans ha') ((card_image_of_injective _ hp).trans hb')
      (fun h => hn (image_injective hp h)) r h1 h2

def penalty (n k : ℕ) : RealSieve.Poly (Vars 2 n) :=
  (X none * (sep 2 n * (triangles n * quads n)) - 1)^2 +
    ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, rainbow s ^ 2

def nondeg (p : Fin n → ℝ²) := injectivity p * (tripleProd p * quadProd p)

lemma test_eval (x : Vars 2 n → ℝ) (k : ℕ) :
    aeval x (penalty n k) = (x none * nondeg (pts x) - 1)^2 +
      ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, aeval x (rainbow s)^2 := by
  simp only [penalty,nondeg,map_add,map_pow,map_sub,map_mul,map_one,MvPolynomial.aeval_X,
    sep_eval,triangles_eval,quads_eval,map_sum]

lemma penalty_nn (n k : ℕ) (x : Vars 2 n → ℝ) : 0 ≤ aeval x (penalty n k) := by
  rw [test_eval]
  exact add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

lemma admissible (p : Fin n → ℝ²) :
    nondeg p ≠ 0 ↔ Function.Injective p ∧ InGeneralPosition (cloud p : Set ℝ²) := by
  rw [nondeg,mul_ne_zero_iff,sep_ne,mul_ne_zero_iff]
  exact and_congr_right fun hp => position_iff hp

def all_good (n k : ℕ) : Prop := ∀ X : Finset ℝ², X.card = n →
    InGeneralPosition (X : Set ℝ²) → ∃ Y ⊆ X, Y.card = k ∧ Erdos827.HasDistinctCircumradii Y

local instance ord827 (n k : ℕ) : LinearOrder (Vars n k) :=
  inferInstanceAs (LinearOrder (WithBot (Fin k ×ₗ Fin n)))

lemma obstruction (n k : ℕ) : 0 < RealSieve.test (penalty n k) ↔ ¬ all_good n k := by
  rw [RealSieve.feasible _ (penalty_nn n k)]
  constructor
  · rintro ⟨x,hx⟩ h
    rw [test_eval] at hx
    have hs : (∑ s ∈ (univ : Finset (Fin n)).powersetCard k, aeval x (rainbow s)^2) = 0 :=
      le_antisymm (by linarith [sq_nonneg (x none * nondeg (pts x) - 1)])
        (sum_nonneg fun _ _ => sq_nonneg _)
    have hn : nondeg (pts x) ≠ 0 := by
      intro h
      rw [hs,h] at hx
      norm_num at hx
    obtain ⟨hp,hg⟩ := (admissible _).mp hn
    obtain ⟨Y,hY,hy,hc⟩ := h _ (card_cloud hp) hg
    obtain ⟨s,rfl⟩ := subset_univ_image_iff.mp hY
    rw [card_image_of_injective _ hp] at hy
    exact (rainbow_iff x hp ((position_iff hp).mpr hg).1 s).mpr hc (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg _)).mp hs s
        (mem_powersetCard.mpr ⟨subset_univ _,hy⟩)))
  · intro h
    unfold all_good at h
    push Not at h
    obtain ⟨X,hX,hg,he⟩ := h
    obtain ⟨p,hp,rfl⟩ := repr_cloud hX
    let x : Vars 2 n → ℝ := fun v => match v with
      | none => (nondeg p)⁻¹
      | some a => p (ofLex a).1 (ofLex a).2
    have hl : pts x = p := by ext i d; rfl
    have hn := (admissible p).mpr ⟨hp,hg⟩
    refine ⟨x,?_⟩
    rw [test_eval,hl,show x none = (nondeg p)⁻¹ from rfl,
      inv_mul_cancel₀ hn,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]
    apply sum_eq_zero
    intro s hs
    rw [sq_eq_zero_iff]
    by_contra hb
    have h1 : Function.Injective (pts x) := hl ▸ hp
    have h2 : tripleProd (pts x) ≠ 0 := by rw [hl];exact ((position_iff hp).mpr hg).1
    have hr := (rainbow_iff x h1 h2 s).mp hb
    rw [hl] at hr
    exact he (s.image p) (image_subset_image (subset_univ _))
      ((card_image_of_injective _ hp).trans (mem_powersetCard.mp hs).2) hr

end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry OMA.E827

lemma bound827 (r : ℕ) : all_good (cutoff r) r := by
  by_cases h : r = 0
  · subst r
    intro X _ _
    refine ⟨∅,empty_subset _,card_empty,?_⟩
    intro Y hY Z hZ hy
    rw [subset_empty.mp hY] at hy
    simp at hy
  exact enough r (Nat.pos_of_ne_zero h)

local instance orderEnd827 (n k : ℕ) : LinearOrder (Vars n k) :=
  inferInstanceAs (LinearOrder (WithBot (Fin k ×ₗ Fin n)))

def passed (r : ℕ) := (range (cutoff r)).filter fun n => RealSieve.test (penalty n r) = 0

def value (r : ℕ) := (insert (cutoff r) (passed r)).min' (insert_nonempty _ _)

lemma pass_iff (n r : ℕ) : n ∈ passed r ↔ n < cutoff r ∧ all_good n r := by
  have he : 0 < RealSieve.test (penalty n r) ↔ ¬ all_good n r := obstruction n r
  rw [passed,mem_filter,mem_range,show (RealSieve.test (penalty n r) = 0) ↔ ¬ 0 < RealSieve.test (penalty n r) by omega,he,not_not]

lemma correct (r : ℕ) : Erdos827.n r = value r := by
  have hm : {n : ℕ | all_good n r}.Nonempty := ⟨cutoff r,bound827 r⟩
  have h1 : Erdos827.n r ≤ cutoff r := Nat.sInf_le (s:={n | all_good n r}) (bound827 r)
  have h2 : all_good (Erdos827.n r) r := Nat.sInf_mem hm
  apply le_antisymm
  · apply le_min'
    intro n hn
    rcases mem_insert.mp hn with rfl|hn
    · exact h1
    · exact Nat.sInf_le (s:={m | all_good m r}) ((pass_iff n r).mp hn).2
  · apply min'_le
    rw [mem_insert,pass_iff]
    exact h1.eq_or_lt.imp_right fun h => ⟨h,h2⟩

end Crescent

def OMA.answer : ℕ → ℕ := Crescent.value

theorem OMA.solution : Erdos827.erdos_827.answer = OMA.answer → type_of% @Erdos827.erdos_827 := by
  intro ha
  rw [ha]
  exact funext Crescent.correct
end
