import FormalConjectures.ErdosProblems.«1070»
import Mathlib

/-!
# Planar independence via finite direction tables

We give a series of rational terms for the limit and a uniform
approximation theorem at each fixed directional complexity.

Let s,w be positive integers and let
  L = 9(s+w+1) s w,  N = (L+1)^s.
For n = 1,...,N, enumerate directed masks on n labels with s colors
for the arrows. Form the explicit integer polynomial below. It enforces
distinct vertices, unit distance exactly on the mask, and equality
of the displacement vectors of arrows of the same color. For each mask
passing the arithmetic test with at least one coloring, form its largest
independent cardinality divided by n. Write b(s,w) for the least of
these rational numbers and 1.

Among ALL nonempty finite point sets using at most s distinct directed
unit displacement vectors, the infimal ratio lies between
  w b(s,w)/(w+1) and b(s,w).
The upper witness is finite. For the lower bound, take patches formed
by combinations of the s vectors with coefficients 0,...,i around a
vertex. The next patch contains all neighbors. Some consecutive pair
before L has growth at most 1+1/w, since the patch sizes grow at most
polynomially. Remove the larger patch, keep an independent set in the
smaller patch and continue by induction.

Set a(j) = b((j+1)²,j+1). Our answer is
  a(0) − ∑_{j≥0} (a(j)−a(j+1)).
The rational decrements are nonnegative. The direction restriction
disappears in the limit, since every (j+1)-point set uses at most
(j+1)² displacements. The uniform error bound concerns each fixed
direction budget. It is not a tail bound for the unrestricted series.
The tables are expensive and no improved numerical value is asserted.

Parts of the graph and subadditivity arguments are adapted from this
author's proof on penny graphs
(https://github.com/lefttosolve2/open-math-agents/pull/261221).
The real polynomial test is from the same author's isosceles set proof
(https://github.com/lefttosolve2/open-math-agents/pull/261032).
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
namespace Penny
open EuclideanGeometry SimpleGraph Finset

def Free (s : Finset ℝ²) := (s : Set ℝ²).Pairwise (fun x y => dist x y ≠ 1)
def alpha (s : Finset ℝ²) := (UnitDistancePlaneGraph (s : Set ℝ²)).indepNum

lemma attain (s : Finset ℝ²) : ∃ t ⊆ s, Free t ∧ t.card = alpha s := by
  obtain ⟨t,ht⟩ := exists_isNIndepSet_indepNum (G:=UnitDistancePlaneGraph (s : Set ℝ²))
  refine ⟨t.image Subtype.val,?_,?_,(card_image_of_injective _ Subtype.val_injective).trans ht.card_eq⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact b.property
  · intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact ht.isIndepSet ha hb (ne_of_apply_ne Subtype.val hne)

lemma free_le {s t : Finset ℝ²} (ht : t ⊆ s) (hf : Free t) : t.card ≤ alpha s := by
  let f : ↥t → ↥s := fun x => ⟨x.val,ht x.property⟩
  have hi : Function.Injective f := fun a b he => Subtype.ext (congrArg (fun x : ↥s => x.val) he)
  have hind : (UnitDistancePlaneGraph (s : Set ℝ²)).IsIndepSet ↑(t.attach.image f) := by
    intro x hx y hy hne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact hf a.property b.property (fun h => hne (congrArg f (Subtype.ext h)))
  have hc := hind.card_le_indepNum
  rw [card_image_of_injective _ hi,card_attach] at hc
  exact hc

lemma alpha_le (s : Finset ℝ²) : alpha s ≤ s.card := by
  obtain ⟨t,ht,_,he⟩ := attain s
  exact he ▸ card_le_card ht


lemma examples (n : ℕ) : ∃ s : Finset ℝ², s.card = n := by
  obtain ⟨s,h⟩ := Infinite.exists_subset_card_eq ℝ² n
  exact ⟨s,h⟩

lemma upper (s : Finset ℝ²) : Erdos1070.f s.card ≤ alpha s := by
  unfold Erdos1070.f
  exact csSup_le ⟨0,fun _ _ => Nat.zero_le _⟩ fun m hm => hm s rfl

lemma extremizer (n : ℕ) : ∃ s : Finset ℝ², s.card = n ∧ alpha s = Erdos1070.f n := by
  let a := {m | ∃ s : Finset ℝ², s.card = n ∧ alpha s = m}
  obtain ⟨x,hx⟩ := examples n
  have ha : a.Nonempty := ⟨alpha x,x,hx,rfl⟩
  obtain ⟨s,hs,he⟩ := Nat.sInf_mem ha
  refine ⟨s,hs,le_antisymm ?_ (hs ▸ upper s)⟩
  rw [he,Erdos1070.f]
  apply le_csSup
  · exact ⟨alpha x,fun m hm => hm x hx⟩
  · exact fun t h => Nat.sInf_le (s:=a) ⟨t,h,rfl⟩

lemma f_le (n : ℕ) : Erdos1070.f n ≤ n := by
  obtain ⟨s,rfl,he⟩ := extremizer n
  rw [← he]
  exact alpha_le s

end Penny
end

noncomputable section
namespace Penny
open EuclideanGeometry Finset Filter
open scoped Topology

lemma alpha_union (s t : Finset ℝ²) : alpha (s ∪ t) ≤ alpha s + alpha t := by
  obtain ⟨u,hu,hf,he⟩ := attain (s ∪ t)
  have eq : (u ∩ s) ∪ (u ∩ t) = u := by
    ext x
    simp only [mem_union,mem_inter]
    exact ⟨fun h => h.elim And.left And.left,
      fun h => (mem_union.mp (hu h)).imp (And.intro h) (And.intro h)⟩
  rw [← he,← eq]
  exact (card_union_le _ _).trans (add_le_add
    (free_le (inter_subset_right) (Set.Pairwise.mono (show ↑(u ∩ s) ⊆ (u : Set ℝ²) from
      fun _ h => (mem_inter.mp h).1) hf))
    (free_le (inter_subset_right) (Set.Pairwise.mono (show ↑(u ∩ t) ⊆ (u : Set ℝ²) from
      fun _ h => (mem_inter.mp h).1) hf)))

lemma alpha_shift (t : Finset ℝ²) (a : ℝ²) : alpha (t.image (a + ·)) ≤ alpha t := by
  obtain ⟨u,hu,hf,he⟩ := attain (t.image (a + ·))
  have inj : Function.Injective (fun x : ℝ² => x - a) := fun _ _ h => sub_left_inj.mp h
  rw [← he,← card_image_of_injective u inj]
  apply free_le
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hu hy)
    simpa using hz
  · intro x hx y hy hne
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    rw [dist_sub_right]
    exact hf hv hw (ne_of_apply_ne (fun x => x - a) hne)


lemma apart (s t : Finset ℝ²) : ∃ a : ℝ², Disjoint s (t.image (a + ·)) := by
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset ((s ×ˢ t).image (fun v => v.1 - v.2))
  refine ⟨a,disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨y,hyt,rfl⟩ := mem_image.mp hy
  exact ha (mem_image.mpr ⟨(a+y,y),mem_product.mpr ⟨hx,hyt⟩,add_sub_cancel_right _ _⟩)

lemma subadd : Subadditive (fun n => (Erdos1070.f n : ℝ)) := by
  intro m n
  obtain ⟨s,rfl,h1⟩ := extremizer m
  obtain ⟨t,rfl,h2⟩ := extremizer n
  obtain ⟨a,hd⟩ := apart s t
  let u := t.image (a + ·)
  have he : (s ∪ u).card = s.card + t.card := by
    rw [card_union_of_disjoint hd,show u.card = t.card from
      card_image_of_injective _ (add_right_injective a)]
  have h := (upper (s ∪ u)).trans ((alpha_union s u).trans (Nat.add_le_add_left (alpha_shift t a) _))
  rw [he,h1,h2] at h
  simpa only [Nat.cast_add] using (Nat.cast_le (α:=ℝ)).mpr h

lemma bounded : BddBelow (Set.range fun n => (Erdos1070.f n : ℝ) / n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  positivity

def rho : ℝ := subadd.lim

lemma converges : Tendsto (fun n => (Erdos1070.f n : ℝ) / n) atTop (𝓝 rho) :=
  subadd.tendsto_lim bounded

lemma rho_le (n : ℕ) (hn : 0 < n) : rho ≤ (Erdos1070.f n : ℝ) / n :=
  subadd.lim_le_div bounded hn.ne'

end Penny
end

noncomputable section
namespace Penny
open EuclideanGeometry Finset

variable {s w : ℕ}

def length (s w : ℕ) := (9 * (s+w+1) * s) * w
def cap (s w : ℕ) := (length s w + 1)^s

lemma growth_lt (hs : 0 < s) : cap s w < 2 ^ (9*(s+w+1)*s) := by
  let t := s+w+1
  have h : 3*t+1 ≤ 2^(3*t) := Nat.lt_two_pow_self
  have h1 : length s w + 1 < (3*t+1)^3 := by
    have hw : w ≤ t := by unfold t;omega
    have hs' : s ≤ t := by unfold t;omega
    have ht : 0 < t := by omega
    calc
      _ ≤ 9*t*t*t + 1 := by change 9*t*s*w + 1 ≤ _;gcongr
      _ < _ := by nlinarith [show 0 < t^3 by positivity]
  have h2 : length s w + 1 < 2^(9*t) := by
    apply lt_of_lt_of_le h1
    calc
      _ ≤ (2^(3*t))^3 := by gcongr
      _ = 2^(9*t) := by rw [← pow_mul]; congr 1;omega
  rw [pow_mul]
  exact Nat.pow_lt_pow_left h2 hs.ne'

lemma slow_growth (hs : 0 < s) (hw : 0 < w) (a : ℕ → ℕ)
    (h0 : 1 ≤ a 0) (h1 : a (length s w) ≤ cap s w) :
    ∃ i < length s w, w * a (i+1) ≤ (w+1) * a i := by
  by_contra! h
  let L := length s w
  have h2 (j b : ℕ) (hj : j+b ≤ L) :
      (w+b) * a j ≤ w * a (j+b) := by
    induction b with
    | zero => simp
    | succ b ih =>
      have hu := ih (by omega)
      have hv := h (j+b) (by change j+b < L;omega)
      rw [add_mul,one_mul] at hv
      have hx : a j ≤ a (j+b) := by
        apply le_of_mul_le_mul_left _ hw
        exact (Nat.mul_le_mul_right _ (by omega : w ≤ w+b)).trans hu
      rw [show w + b.succ = w+b+1 by omega,add_mul (w+b),one_mul,← Nat.add_assoc j b 1]
      omega
  have h3 (m : ℕ) (hm : m*w ≤ L) : 2^m ≤ a (m*w) := by
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [Nat.succ_mul] at hm ⊢
      rw [pow_succ',mul_comm 2]
      apply le_of_mul_le_mul_left _ hw
      apply le_trans _ (h2 (m*w) w hm)
      have := ih (by omega)
      calc
        _ = (w+w)*2^m := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ this
  exact (growth_lt (w:=w) hs).not_ge ((h3 (9*(s+w+1)*s) le_rfl).trans h1)

def Uses (D : Fin s → ℝ²) (X : Finset ℝ²) :=
  ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → ∃ i, x-y = D i

def node (D : Fin s → ℝ²) (b : ℝ²) {r : ℕ} (v : Fin s → Fin (r+1)) :=
  b + ∑ i, (v i).val • D i

def patch (D : Fin s → ℝ²) (X : Finset ℝ²) (b : ℝ²) (r : ℕ) :=
  X ∩ (univ.image (node D b (r:=r)))

lemma patch_card (D : Fin s → ℝ²) (X : Finset ℝ²) (b : ℝ²) (r : ℕ) :
    (patch D X b r).card ≤ (r+1)^s :=
  (card_le_card inter_subset_right).trans (card_image_le.trans (by simp))

lemma patch_base (D : Fin s → ℝ²) {X : Finset ℝ²} {b : ℝ²} (hb : b ∈ X) (r : ℕ) :
    b ∈ patch D X b r :=
  mem_inter.mpr ⟨hb,mem_image.mpr ⟨fun _ => 0,mem_univ _,by simp [node]⟩⟩

lemma next_patch {D : Fin s → ℝ²} {X : Finset ℝ²} (h : Uses D X) (b : ℝ²)
    (r : ℕ) {x y : ℝ²} (hx : x ∈ X) (hy : y ∈ patch D X b r)
    (he : x = y ∨ dist x y = 1) : x ∈ patch D X b (r+1) := by
  obtain ⟨hy,hy'⟩ := mem_inter.mp hy
  obtain ⟨v,_,hv⟩ := mem_image.mp hy'
  apply mem_inter.mpr
  refine ⟨hx,mem_image.mpr ?_⟩
  rcases he with rfl|he
  · exact ⟨fun i => (v i).castSucc,mem_univ _,by simpa [node] using hv⟩
  obtain ⟨i,hi⟩ := h _ hx _ hy he
  let z : Fin s → Fin (r+1+1) :=
    fun j => ⟨(v j).val + if i = j then 1 else 0,by split <;> omega⟩
  refine ⟨z,mem_univ _,?_⟩
  unfold node at hv ⊢
  simp only [z,add_smul,ite_smul,one_smul,zero_smul,sum_add_distrib,sum_ite_eq,mem_univ,
    if_true,← add_assoc,hv,← hi]
  abel

end Penny
end

noncomputable section
namespace Penny
open Finset EuclideanGeometry
variable {s w : ℕ}

lemma separate {X Y Z : Finset ℝ²} (hy : Y ⊆ X) (hz : Z ⊆ X) (hd : Disjoint Y Z)
    (h : ∀ y ∈ Y, ∀ z ∈ Z, dist y z ≠ 1) : alpha Y + alpha Z ≤ alpha X := by
  obtain ⟨u,hu,hf,he⟩ := attain Y
  obtain ⟨v,hv,hg,he'⟩ := attain Z
  rw [← he,← he',← card_union_of_disjoint (Disjoint.mono hu hv hd)]
  apply free_le (union_subset (hu.trans hy) (hv.trans hz))
  intro x hx y hy hne
  rcases mem_union.mp hx with h1|h1 <;> rcases mem_union.mp hy with h2|h2
  · exact hf h1 h2 hne
  · exact h x (hu h1) y (hv h2)
  · rw [dist_comm];exact h y (hu h2) x (hv h1)
  · exact hg h1 h2 hne

lemma transfer (hs : 0 < s) (hw : 0 < w) (D : Fin s → ℝ²) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ Y : Finset ℝ², Uses D Y → Y.card ≤ cap s w → a * Y.card ≤ alpha Y)
    (X : Finset ℝ²) (hx : Uses D X) :
    (w:ℝ) * a * X.card ≤ (w+1:ℝ) * alpha X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl|hb
    · simp;positivity
    obtain ⟨b,hb⟩ := hb
    let f := patch D X b
    obtain ⟨i,hi,hsmall⟩ := slow_growth hs hw (fun j => (f j).card)
      (card_pos.mpr ⟨b,patch_base D hb 0⟩) (patch_card _ _ _ _)
    let Z := X \ f (i+1)
    have hZ : Z ⊆ X := sdiff_subset
    have use (Y) (ht : Y ⊆ X) : Uses D Y :=
      fun x hx' y hy => hx _ (ht hx') _ (ht hy)
    have hlt : Z ⊂ X := ⟨hZ,fun hn => (mem_sdiff.mp (hn hb)).2 (patch_base D hb _)⟩
    have hz := ih Z hlt (use Z hZ)
    have hY : f i ⊆ X := inter_subset_left
    have hy := h (f i) (use _ hY) ((patch_card _ _ _ _).trans (Nat.pow_le_pow_left
      (by omega : i+1 ≤ length s w+1) s))
    have hd : Disjoint (f i) Z := by
      apply disjoint_left.mpr
      exact fun _ hp hq => (mem_sdiff.mp hq).2
        (next_patch hx b i (hY hp) hp (Or.inl rfl))
    have he := separate hY hZ hd (by
      intro p hp q hq h1
      exact (mem_sdiff.mp hq).2 (next_patch hx b i (hZ hq) hp
        (Or.inr ((dist_comm q p).trans h1))))
    have hc : X.card = Z.card + (f (i+1)).card := by
      rw [show Z = X \ f (i+1) from rfl,card_sdiff_of_subset
        (show f (i+1) ⊆ X from inter_subset_left)]
      exact (Nat.sub_add_cancel (card_le_card (show f (i+1) ⊆ X from inter_subset_left))).symm
    have hv : (w:ℝ) * (f (i+1)).card ≤ (w+1:ℝ) * (f i).card := by exact_mod_cast hsmall
    have ht : (alpha (f i):ℝ) + alpha Z ≤ alpha X := by exact_mod_cast he
    rw [hc,Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_left hv ha,
      mul_le_mul_of_nonneg_left hy (show 0 ≤ (w:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ (w:ℝ)+1 by positivity)]

end Penny
end

noncomputable section
namespace Penny
open Finset EuclideanGeometry RealSieve MvPolynomial

abbrev Variables (n s : ℕ) := ((Fin n ⊕ₗ Fin s) ×ₗ Fin 2) ⊕ₗ (Fin n ×ₗ Fin n ×ₗ Fin 2)
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Mask (n : ℕ) := Finset (Edge n)
abbrev Label (n s : ℕ) := Edge n → Fin s
variable {n s : ℕ}

def pairs (n : ℕ) : Mask n := univ.offDiag
def loc (s : ℕ) (i : Fin n) (d : Fin 2) : Variables n s :=
  toLex (Sum.inl (toLex (toLex (Sum.inl i),d)))
def vec (n : ℕ) (i : Fin s) (d : Fin 2) : Variables n s :=
  toLex (Sum.inl (toLex (toLex (Sum.inr i),d)))
def invAt (s : ℕ) (e : Edge n) (d : Fin 2) : Variables n s :=
  toLex (Sum.inr (toLex (e.1,toLex (e.2,d))))

def point (x : Variables n s → ℝ) (i : Fin n) : ℝ² :=
  WithLp.toLp 2 fun d => x (loc s i d)
def dir (x : Variables n s → ℝ) (i : Fin s) : ℝ² :=
  WithLp.toLp 2 fun d => x (vec n i d)

def d2 (s : ℕ) (e : Edge n) : RealSieve.Poly (Variables n s) :=
  ∑ d : Fin 2, (X (loc s e.1 d) - X (loc s e.2 d)) ^ 2

def term (c : Label n s) (e : Edge n) (d : Fin 2) : RealSieve.Poly (Variables n s) :=
  X (loc s e.1 d) - X (loc s e.2 d) - X (vec n (c e) d)

def cost (A : Mask n) (c : Label n s) : RealSieve.Poly (Variables n s) :=
  ∑ e ∈ pairs n,
    ((d2 s e * X (invAt s e 0)-1)^2 +
      if e ∈ A then (d2 s e-1)^2 + ∑ d, (term c e d)^2
      else ((d2 s e-1) * X (invAt s e 1)-1)^2)

def ds (p : Fin n → ℝ²) (e : Edge n) := dist (p e.1) (p e.2) ^ 2

def penalty (A : Mask n) (c : Label n s) (p : Fin n → ℝ²) (D : Fin s → ℝ²)
    (v : Edge n → Fin 2 → ℝ) (e : Edge n) :=
  (ds p e * v e 0 - 1)^2 +
    if e ∈ A then (ds p e - 1)^2 +
      ∑ d, (p e.1 d - p e.2 d - D (c e) d)^2
    else ((ds p e - 1) * v e 1 - 1)^2

lemma ev (x : Variables n s → ℝ) (A : Mask n) (c : Label n s) :
    aeval x (cost A c) =
    ∑ e ∈ pairs n, penalty A c (point x) (dir x) (fun t d => x (invAt s t d)) e := by
  simp [cost,penalty,d2,term,point,dir,ds,EuclideanSpace.dist_sq_eq,
    Real.dist_eq,sq_abs,apply_ite (aeval x)]

lemma pnn (A : Mask n) (c : Label n s) (p : Fin n → ℝ²) (D : Fin s → ℝ²)
    (v : Edge n → Fin 2 → ℝ) (e : Edge n) :
    0 ≤ penalty A c p D v e := by
  unfold penalty
  split <;> positivity

lemma cnn (A : Mask n) (c : Label n s) (x : Variables n s → ℝ) :
    0 ≤ aeval x (cost A c) := by
  rw [ev]
  exact sum_nonneg fun _ _ => pnn _ _ _ _ _ _

def Exact (A : Mask n) (c : Label n s) (p : Fin n → ℝ²) (D : Fin s → ℝ²) :=
  Function.Injective p ∧ ∀ i j, i ≠ j →
    ((i,j) ∈ A ↔ dist (p i) (p j) = 1) ∧ ((i,j) ∈ A → p i-p j = D (c (i,j)))

lemma realize (A : Mask n) (c : Label n s) :
    0 < test (cost A c) ↔ ∃ p D, Exact A c p D := by
  rw [feasible _ (cnn A c)]
  constructor
  · rintro ⟨x,hx⟩
    rw [ev,sum_eq_zero_iff_of_nonneg (fun _ _ => pnn _ _ _ _ _ _)] at hx
    have h (i j : Fin n) (hij : i ≠ j) := add_eq_zero_iff_of_nonneg
      (sq_nonneg _) (by split <;> positivity) |>.mp
        (hx (i,j) (mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hij⟩))
    refine ⟨point x,dir x,?_,?_⟩
    · intro i j he
      by_contra hn
      have hh := (h i j hn).1
      simp [ds,he] at hh
    · intro i j hij
      have hh := (h i j hij).2
      by_cases hm : (i,j) ∈ A
      · rw [if_pos hm] at hh
        obtain ⟨h1,h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
          (sum_nonneg fun _ _ => sq_nonneg _)).mp hh
        have hd : dist (point x i) (point x j) = 1 := by
          have he := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
          change dist (point x i) (point x j)^2 = 1 at he
          nlinarith [dist_nonneg (x:=point x i) (y:=point x j)]
        refine ⟨iff_of_true hm hd,fun _ => ?_⟩
        ext d
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp
          ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2 d (mem_univ d)))
      · refine ⟨iff_of_false hm ?_,fun h => (hm h).elim⟩
        intro he
        simp [hm,ds,he] at hh
  · rintro ⟨p,D,hp,ha⟩
    let x : Variables n s → ℝ := fun v => match ofLex v with
      | Sum.inl t => match ofLex (ofLex t).1 with
        | Sum.inl i => p i (ofLex t).2
        | Sum.inr i => D i (ofLex t).2
      | Sum.inr t =>
        let e := ((ofLex t).1,(ofLex (ofLex t).2).1)
        if (ofLex (ofLex t).2).2 = 0 then (ds p e)⁻¹ else (ds p e - 1)⁻¹
    have he : point x = p := by ext i d; rfl
    have hd : dir x = D := by ext i d; rfl
    refine ⟨x,?_⟩
    rw [ev,he,hd]
    apply sum_eq_zero
    rintro ⟨i,j⟩ ht
    have hij : i ≠ j := (mem_offDiag.mp ht).2.2
    have hn : ds p (i,j) ≠ 0 := pow_ne_zero _ (dist_ne_zero.mpr (hp.ne hij))
    rw [penalty,show x (invAt s (i,j) 0) = (ds p (i,j))⁻¹ from rfl,
      mul_inv_cancel₀ hn,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]
    split
    next hm =>
      have h1 := (ha _ _ hij).1.mp hm
      have h2 := (ha _ _ hij).2 hm
      simp [ds,h1,← h2]
    next hm =>
      have h1 : ds p (i,j) - 1 ≠ 0 := by
        intro he
        apply hm
        apply (ha _ _ hij).1.mpr
        change dist (p i) (p j)^2 - 1 = 0 at he
        nlinarith [dist_nonneg (x:=p i) (y:=p j)]
      rw [show x (invAt s (i,j) 1) = (ds p (i,j)-1)⁻¹ from rfl,
        mul_inv_cancel₀ h1,sub_self,zero_pow (by decide : 2 ≠ 0)]

end Penny
end

noncomputable section
namespace Penny
open Finset EuclideanGeometry RealSieve
variable {n s : ℕ}

def number (A : Mask n) : ℕ :=
  (univ.powerset.filter fun t : Finset (Fin n) => Disjoint t.offDiag A).sup card

def draw (p : Fin n → ℝ²) := univ.image p

lemma alpha_eq {p : Fin n → ℝ²} {A : Mask n} {D : Fin s → ℝ²} {c : Label n s}
    (hp : Exact A c p D) :
    number A = alpha (draw p) := by
  have hi := hp.1
  unfold number
  apply le_antisymm
  · apply Finset.sup_le
    intro t ht
    have hd := disjoint_left.mp (mem_filter.mp ht).2
    rw [← card_image_of_injective t hi]
    apply free_le (image_subset_image (subset_univ t))
    intro x hx y hy hne he
    obtain ⟨i,h1,rfl⟩ := mem_image.mp hx
    obtain ⟨j,h2,rfl⟩ := mem_image.mp hy
    have hij := ne_of_apply_ne p hne
    exact hd (show (i,j) ∈ t.offDiag from mem_offDiag.mpr ⟨h1,h2,hij⟩)
      ((hp.2 i j hij).1.mpr he)
  · obtain ⟨u,hu,hf,he⟩ := attain (draw p)
    let t := univ.filter fun i => p i ∈ u
    have ht : Disjoint t.offDiag A := by
      apply disjoint_left.mpr
      rintro ⟨i,j⟩ h1 h2
      obtain ⟨a,b,hij⟩ := mem_offDiag.mp h1
      exact hf (mem_filter.mp a).2 (mem_filter.mp b).2 (hi.ne hij) ((hp.2 i j hij).1.mp h2)
    have hs : u ⊆ t.image p := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hu hx)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
    rw [← he]
    exact ((card_le_card hs).trans card_image_le).trans (le_sup
      (f:=card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ t),ht⟩))

def feasibleMask (s : ℕ) (A : Mask n) :=
  0 < ∑ c : Label n s, test (cost A c)

instance maskDecide (s : ℕ) (A : Mask n) : Decidable (feasibleMask s A) := by
  unfold feasibleMask
  infer_instance

lemma mask_iff (s : ℕ) (A : Mask n) : feasibleMask s A ↔ ∃ c : Label n s, ∃ p D, Exact A c p D := by
  rw [feasibleMask,sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [mem_univ,true_and,realize]

def values (s n : ℕ) :=
  (((pairs n).powerset.filter (feasibleMask s)).image fun A => (number A : ℚ) / n)

lemma values_spec (hs : 0 < s) (n : ℕ) (r : ℚ) : r ∈ values s n ↔
    ∃ (D : Fin s → ℝ²) (X : Finset ℝ²), Uses D X ∧ X.card = n ∧ (alpha X : ℚ) / n = r := by
  classical
  constructor
  · intro h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    obtain ⟨c,p,D,hp⟩ := (mask_iff _ _).mp (mem_filter.mp ha).2
    refine ⟨D,draw p,?_,by simp [draw,card_image_of_injective _ hp.1],by rw [alpha_eq hp]⟩
    intro x hx y hy hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have hij : i ≠ j := by rintro rfl; simp at hd
    exact ⟨c (i,j),(hp.2 i j hij).2 ((hp.2 i j hij).1.mpr hd)⟩
  · rintro ⟨D,X,hu,hx,rfl⟩
    let e := (Fintype.equivFinOfCardEq (α:=↥X) (by simp [hx] : Fintype.card ↥X = n)).symm
    let p : Fin n → ℝ² := fun i => (e i).val
    have hi : Function.Injective p := Subtype.val_injective.comp e.injective
    let A := (pairs n).filter fun a => dist (p a.1) (p a.2) = 1
    have h1 : ∀ t : Edge n, ∃ i, t ∉ A ∨ p t.1 - p t.2 = D i := by
      intro t
      by_cases ht : t ∈ A
      · obtain ⟨i,he⟩ := hu _ (e t.1).property _ (e t.2).property (mem_filter.mp ht).2
        exact ⟨i,Or.inr he⟩
      · exact ⟨⟨0,hs⟩,Or.inl ht⟩
    choose c hc using h1
    have hr : Exact A c p D := by
      refine ⟨hi,fun i j h => ?_⟩
      exact ⟨⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,h⟩,hx⟩⟩,fun hm => (hc (i,j)).resolve_left (not_not.mpr hm)⟩
    have hd : draw p = X := by
      ext x
      rw [draw,mem_image]
      constructor
      · rintro ⟨i,_,rfl⟩
        exact (e i).property
      · intro hx
        obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
        exact ⟨i,mem_univ _,congrArg Subtype.val hi⟩
    exact mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      (mask_iff _ _).mpr ⟨c,p,D,hr⟩⟩,by rw [alpha_eq hr,hd]⟩

def table (s w : ℕ) := insert (1 : ℚ) ((Icc 1 (cap s w)).biUnion (values s))

def bound (s w : ℕ) := (table s w).min' (insert_nonempty _ _)

lemma row (hs : 0 < s) (w : ℕ) :
    bound s w = 1 ∨ ∃ (D : Fin s → ℝ²) (X : Finset ℝ²),
      Uses D X ∧ 0 < X.card ∧ X.card ≤ cap s w ∧ (alpha X : ℚ) / X.card = bound s w := by
  have hb : bound s w ∈ table s w := min'_mem _ _
  rcases mem_insert.mp hb with he|h
  · exact Or.inl he
  obtain ⟨n,hn,hv⟩ := mem_biUnion.mp h
  obtain ⟨D,X,hu,rfl,ha⟩ := (values_spec hs _ _).mp hv
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  exact Or.inr ⟨D,X,hu,h1,h2,ha⟩

lemma below (hs : 0 < s) (w : ℕ) {D : Fin s → ℝ²} {X : Finset ℝ²}
    (hu : Uses D X) (hx : 0 < X.card) (hc : X.card ≤ cap s w) :
    (bound s w : ℝ) ≤ (alpha X : ℝ)/X.card := by
  have h : bound s w ≤ (alpha X : ℚ) / X.card :=
    min'_le _ _ (mem_insert_of_mem (mem_biUnion.mpr ⟨X.card,mem_Icc.mpr ⟨hx,hc⟩,
      (values_spec hs _ _).mpr ⟨D,X,hu,rfl,rfl⟩⟩))
  have hh := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hh
  exact hh
end Penny
end

noncomputable section
namespace Penny
open Finset Filter EuclideanGeometry
open scoped Topology
variable {s w : ℕ}

lemma bound_nn (hs : 0 < s) (w : ℕ) : (0:ℝ) ≤ bound s w := by
  rcases row hs w with h|⟨D,X,hu,hx,hc,h⟩
  · rw [h];norm_num
  · rw [← h];positivity

lemma bound_le_one (s w : ℕ) : bound s w ≤ 1 := min'_le _ _ (mem_insert_self _ _)

lemma upper_witness (hs : 0 < s) (w : ℕ) :
    ∃ (D : Fin s → ℝ²) (X : Finset ℝ²), Uses D X ∧ 0 < X.card ∧
      (alpha X : ℝ) / X.card ≤ bound s w := by
  rcases row hs w with h|⟨D,X,hu,hx,_,h⟩
  · refine ⟨fun _ => 0,{0},?_,by simp,?_⟩
    · intro x hx y hy hd
      simp [mem_singleton.mp hx,mem_singleton.mp hy] at hd
    · rw [h,Rat.cast_one]
      apply (div_le_iff₀ (by simp : (0:ℝ) < ({0} : Finset ℝ²).card)).mpr
      rw [one_mul]
      exact Nat.cast_le.mpr (alpha_le _)
  · refine ⟨D,X,hu,hx,?_⟩
    rw [← h]
    push_cast
    exact le_rfl

lemma all_sets (hs : 0 < s) (hw : 0 < w) {D : Fin s → ℝ²} {X : Finset ℝ²}
    (hu : Uses D X) (hx : 0 < X.card) :
    (w:ℝ) / (w+1) * bound s w ≤ (alpha X : ℝ)/X.card := by
  have h (Y) (hy : Uses D Y) (h : Y.card ≤ cap s w) : (bound s w:ℝ) * Y.card ≤ alpha Y := by
    by_cases hn : 0 < Y.card
    · exact (le_div_iff₀ (by positivity : (0:ℝ)<Y.card)).mp (below hs w hy hn h)
    · rw [Nat.eq_zero_of_not_pos hn];simp
  have h1 := transfer hs hw D _ (bound_nn hs w) h _ hu
  rw [le_div_iff₀ (by positivity : (0:ℝ) < X.card),div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  exact h1.trans_eq (mul_comm _ _)

lemma global_le (hs : 0 < s) (w : ℕ) : rho ≤ bound s w := by
  obtain ⟨D,X,_,hp,h⟩ := upper_witness hs w
  exact (rho_le X.card hp).trans ((div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (upper X)) (by positivity : (0:ℝ) ≤ X.card)).trans h)

lemma cap_mono {s' w' : ℕ} (hs : s ≤ s') (hw : w ≤ w') : cap s w ≤ cap s' w' := by
  unfold cap length
  gcongr
  omega

lemma decreasing {s' w' : ℕ} (h : 0 < s) (hs : s ≤ s') (hw : w ≤ w') :
    bound s' w' ≤ bound s w := by
  rcases row h w with he|⟨D,X,hu,hx,hc,he⟩
  · rw [he];exact bound_le_one _ _
  let i := Fin.castLE hs
  have hi : Function.Injective i := fun a b e => Fin.ext (congrArg (fun t : Fin s' => t.val) e)
  let D' : Fin s' → ℝ² := Function.extend i D (fun _ => 0)
  have hu' : Uses D' X := by
    intro x h1 y h2 hd
    obtain ⟨j,hj⟩ := hu x h1 y h2 hd
    exact ⟨i j,hj.trans (hi.extend_apply D (fun _ => 0) j).symm⟩
  rw [← he]
  exact min'_le _ _ (mem_insert_of_mem (mem_biUnion.mpr
    ⟨X.card,mem_Icc.mpr ⟨hx,hc.trans (cap_mono hs hw)⟩,
      (values_spec (h.trans_le hs) _ _).mpr ⟨D',X,hu',rfl,rfl⟩⟩))

lemma cover (X : Finset ℝ²) : ∃ D : Fin (X.card^2) → ℝ², Uses D X := by
  let e := Fintype.equivFinOfCardEq (α:=↥X × ↥X) (show Fintype.card (↥X × ↥X) = X.card^2 by
    simp [sq])
  refine ⟨fun i => (e.symm i).1.val - (e.symm i).2.val,?_⟩
  intro x hx y hy _
  exact ⟨e (⟨x,hx⟩,⟨y,hy⟩),by simp⟩

lemma cap_diag (n : ℕ) (h : 0 < n) : n ≤ cap (n^2) n := by
  have hs : 0 < n^2 := by positivity
  have h0 : 0 < 9*(n^2+n+1)*n^2 := by positivity
  apply le_trans _ (Nat.le_self_pow hs.ne' (length (n^2) n + 1))
  unfold length
  exact le_trans (Nat.le_mul_of_pos_left _ h0) (Nat.le_succ _)

def stage (j : ℕ) : ℝ := bound ((j+1)^2) (j+1)

lemma bracket (j : ℕ) : rho ≤ stage j ∧ stage j ≤ (Erdos1070.f (j+1) : ℝ) / ↑(j+1:ℕ) := by
  refine ⟨global_le (by positivity) _,?_⟩
  obtain ⟨X,hx,he⟩ := extremizer (j+1)
  obtain ⟨D,hu⟩ := cover X
  have hpos : 0 < X.card := by omega
  have h := below (by positivity) X.card hu hpos (cap_diag _ hpos)
  rw [he,hx] at h
  exact h

lemma stages : Tendsto stage atTop (𝓝 rho) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (converges.comp (tendsto_add_atTop_nat 1)) (fun j => (bracket j).1) (fun j => (bracket j).2)

def decrement (j : ℕ) := stage j - stage (j+1)

lemma series : HasSum decrement (stage 0 - rho) := by
  have hn (i) : 0 ≤ decrement i := by
    apply sub_nonneg.mpr
    unfold stage
    exact Rat.cast_le.mpr (decreasing (by positivity) (by gcongr;omega) (by omega))
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  simp only [decrement,Finset.sum_range_sub']
  exact tendsto_const_nhds.sub stages

end Penny

def OMA.answer : ℝ := Penny.stage 0 - ∑' i, Penny.decrement i

theorem OMA.solution : Erdos1070.erdos_1070.parts.i.answer = OMA.answer →
    type_of% @Erdos1070.erdos_1070.parts.i := by
  intro he
  rw [he,OMA.answer,Penny.series.tsum_eq,sub_sub_cancel]
  exact Penny.converges
end
