import FormalConjectures.ErdosProblems.«838»
import Mathlib

/-!
# The largest layer in a finite arrangement of sign chambers

Here is an arithmetic asymptotic equivalent for part (i). It does not give
the leading constant in part (ii). The algorithm uses a very large grid.

For a word of n points on the grid discard it if any three labels have
zero determinant. On a subset of labels test the following forbidden
pattern on ordered quadruples (i,a,b,c). The four signs on abc, ibc, aic,
abi are identical. For each k count the k-subsets avoiding the pattern.
Keep just the largest layer size. Let W be the smallest of the resulting
numbers over all words. The answer is log W.

Two facts justify this calculation.

* The raster contains *every* realizable order type in general position.
  The proof gives a general strict sign sampling theorem for integer
  polynomials on the open cube. There are only 2n variables here,
  without extra variables for the signs or for convex combinations.
  Barycentric coordinates and Carathéodory's theorem identify pattern
  avoidance with convex independence. We obtain the entire spectrum
  of convex subset counts as a byproduct.
* A family avoiding the pattern is hereditary. With F members it is
  supported on at most 1 + floor(log₂ F) layers. Thus n ≤ W ≤ f(n),
  and for some F ≥ f(n) we have F ≤ W (1 + floor(log₂ F)). This
  suffices for asymptotic equivalence even without using the known
  growth bounds on f.

For the grid take P equal to the product of all squared determinants
times the boundary factors 1−Xᵢ². On the weak sign chamber of an
interior realization, the maximum M of P is positive and attained
strictly inside. Perturb P by subtracting s times a sum of even powers.
A Macaulay determinant for the gradient system shows that M is a root
of a particular nonzero integer polynomial, the trailing coefficient
in the perturbation parameter. Thus H M ≥ 1 for H two more than its
coefficient norm. If V is the degree-weighted coefficient norm of P,
round the maximizer to the grid of denominator (1+V)H. The whole
coordinate box between the two points has P positive, hence rounding
preserves every sign.

The determinant construction and polynomial variation lemmas reuse
my earlier work on mutually unbiased bases and on distance multiplicities
https://github.com/lefttosolve2/open-math-agents/pull/260963
https://github.com/lefttosolve2/open-math-agents/pull/261782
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

def factor (P : Poly σ) : ℕ := height (eliminant P none).trailingCoeff + 2

lemma factor_ge (P : Poly σ) : 2 ≤ (factor P : ℝ) := by unfold factor; norm_cast; omega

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

end RealSieve
end

noncomputable section
namespace RealSieve
open MvPolynomial Finset Filter Topology

variable {σ : Type} [Fintype σ] [LinearOrder σ]

lemma stationary_max (P : Poly σ) {s : ℝ} {x : σ → ℝ}
    (hm : IsLocalMax (objective P s) x) (i : σ) :
    aeval x (pderiv i P) + s * (power P + 1 : ℕ) * x i ^ power P = 0 := by
  have hd := (poly_diff P x i).fun_add ((poly_diff (penalty P) x i).const_mul s)
  rw [penalty_partial, ← mul_assoc] at hd
  apply IsLocalMax.hasDerivAt_eq_zero _ hd
  have hc : Continuous fun u : ℝ => Function.update x i u :=
    (continuous_update (A := fun _ => ℝ) i).comp ((continuous_const (y := x)).prodMk continuous_id)
  have hj : IsLocalMax (objective P s) (Function.update x i (x i)) := by
    rwa [Function.update_eq_self]
  exact hj.comp_continuous (g := fun u => Function.update x i u) hc.continuousAt

lemma peak_bound (P : Poly σ) {S : Set (σ → ℝ)} (hS : IsCompact S)
    (hi : ∀ x ∈ S, 0 < aeval x P → S ∈ 𝓝 x)
    {z : σ → ℝ} (hz : z ∈ S) (hs : 0 < aeval z P) :
    ∃ x ∈ S, 1 ≤ (factor P : ℝ) * aeval x P := by
  have hex (s : ℝ) : ∃ x ∈ S, IsMaxOn (objective P (-s)) S x :=
    hS.exists_isMaxOn ⟨z,hz⟩
      ((poly_cont P).add (continuous_const.mul (poly_cont (penalty P)))).continuousOn
  choose b hb hmax using hex
  let m := aeval (b 0) P
  have hle (x) (hx : x ∈ S) : aeval x P ≤ m := by
    simpa [objective, m] using isMaxOn_iff.mp (hmax 0) x hx
  have h0 : 0 < m := hs.trans_le (hle z hz)
  refine ⟨b 0, hb 0, ?_⟩
  change 1 ≤ (factor P : ℝ) * m
  by_cases hl : 1 ≤ m
  · nlinarith [factor_ge P]
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun s : ℝ => m + -s * aeval (b 0) (penalty P)) (𝓝[>] 0) (𝓝 m) := by
    simpa using (tendsto_const_nhds (x := m)).add (hid.neg.mul_const (aeval (b 0) (penalty P)))
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hy : Tendsto (fun s : ℝ => aeval (b s) P) (𝓝[>] 0) (𝓝 m) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds
    · filter_upwards [hp] with s hs'
      exact (isMaxOn_iff.mp (hmax s) _ (hb 0)).trans
        (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (penalty_nonneg P (b s))))
    exact Eventually.of_forall fun s => hle _ (hb s)
  have ht : Tendsto (fun s : ℝ => -s * (power P + 1 : ℕ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.neg.mul_const ((power P + 1 : ℕ) : ℝ)
  have hr : specialize m (eliminant P none).trailingCoeff = 0 := by
    apply limiting_root (eliminant_ne P none) hy ht
    filter_upwards [hp, hy.eventually_const_lt h0] with s hs' hpos
    have hlm := (hmax s).isLocalMax (hi _ (hb s) hpos)
    exact ⟨mul_ne_zero (neg_ne_zero.mpr hs'.ne') (by positivity),
      critical_root P none (b s) _ (stationary_max P hlm)⟩
  have hh := height_bound (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (eliminant_ne P none))
    h0 (not_le.mp hl).le hr
  unfold factor
  push_cast
  nlinarith

end RealSieve
end

noncomputable section
namespace RealSieve
open MvPolynomial Finset Filter Topology

variable {σ τ : Type} [Fintype σ] [LinearOrder σ]

def walls (F : τ → Poly σ) (T : Finset τ) : Poly σ :=
  (∏ i : σ, (1-X i ^ 2)) * ∏ j ∈ T, F j ^ 2

omit [LinearOrder σ] in
lemma evaluate_walls (F : τ → Poly σ) (T : Finset τ) (x : σ → ℝ) :
    aeval x (walls F T) = (∏ i : σ, (1-x i ^ 2)) * ∏ j ∈ T, aeval x (F j) ^ 2 := by
  simp [walls]

lemma peak_signs (F : τ → Poly σ) (T : Finset τ) (z : σ → ℝ)
    (hz : ∀ i, |z i| < 1) (hf : ∀ j ∈ T, aeval z (F j) ≠ 0) :
    ∃ x : σ → ℝ, (∀ i, |x i| ≤ 1) ∧ (∀ j ∈ T, 0 < aeval z (F j) * aeval x (F j)) ∧
      1 ≤ (factor (walls F T) : ℝ) * aeval x (walls F T) := by
  let B := Set.Icc (fun _ : σ => (-1 : ℝ)) (fun _ => 1)
  let A (j : τ) := {x : σ → ℝ | 0 ≤ aeval z (F j) * aeval x (F j)}
  let S := B ∩ ⋂ j ∈ T, A j
  have hc : IsCompact S := isCompact_Icc.inter_right
    (isClosed_biInter fun j _ => isClosed_le continuous_const
      (continuous_const.mul (poly_cont (F j))))
  have hmem (x : σ → ℝ) (hx : x ∈ S) (j) (hj : j ∈ T) :
      0 ≤ aeval z (F j) * aeval x (F j) := Set.mem_iInter₂.mp hx.2 j hj
  have hsg (x : σ → ℝ) (hx : x ∈ S) (hp : 0 < aeval x (walls F T))
      (j) (hj : j ∈ T) : 0 < aeval z (F j) * aeval x (F j) := by
    rw [evaluate_walls] at hp
    have h := (prod_ne_zero_iff.mp (right_ne_zero_of_mul hp.ne') j hj)
    exact lt_of_le_of_ne (hmem x hx j hj) (mul_ne_zero (hf j hj)
      (fun he => h (by simp [he]))).symm
  have hin (x : σ → ℝ) (hx : x ∈ S) (hp : 0 < aeval x (walls F T)) : S ∈ 𝓝 x := by
    have hu (i : σ) : |x i| < 1 := by
      refine lt_of_le_of_ne (abs_le.mpr ⟨hx.1.1 i,hx.1.2 i⟩) ?_
      intro he
      rw [evaluate_walls] at hp
      apply prod_ne_zero_iff.mp (left_ne_zero_of_mul hp.ne') i (mem_univ _)
      rw [← sq_abs,he]
      norm_num
    have ht : ∀ᶠ y in 𝓝 x, ∀ j ∈ T, 0 ≤ aeval z (F j) * aeval y (F j) := by
      apply (eventually_all_finset T).mpr
      intro j hj
      exact ((continuous_const.mul (poly_cont (F j))).continuousAt.eventually_const_lt
        (hsg x hx hp j hj)).mono fun _ h => h.le
    exact inter_mem (pi_Icc_mem_nhds (fun i => (abs_lt.mp (hu i)).1)
      (fun i => (abs_lt.mp (hu i)).2)) (ht.mono fun _ h => Set.mem_iInter₂.mpr h)
  have hzs : z ∈ S := ⟨⟨fun i => (abs_lt.mp (hz i)).1.le, fun i => (abs_lt.mp (hz i)).2.le⟩,
    Set.mem_iInter₂.mpr fun j _ => mul_self_nonneg (aeval z (F j))⟩
  have hw : 0 < aeval z (walls F T) := by
    rw [evaluate_walls]
    apply mul_pos (prod_pos fun i _ => ?_) (prod_pos fun j hj => sq_pos_of_ne_zero (hf j hj))
    nlinarith [abs_lt.mp (hz i)]
  obtain ⟨x,hx,hp⟩ := peak_bound (walls F T) hc hin hzs hw
  have hh : 0 < aeval x (walls F T) := pos_of_mul_pos_right (by linarith : 0 <
    (factor (walls F T) : ℝ) * aeval x (walls F T)) (by positivity)
  exact ⟨x,fun i => abs_le.mpr ⟨hx.1.1 i,hx.1.2 i⟩,hsg x hx hh,hp⟩

end RealSieve
end

noncomputable section
namespace RealSieve
open MvPolynomial Finset

variable {σ τ : Type} [Fintype σ] [LinearOrder σ]

lemma sample_signs (F : τ → Poly σ) (T : Finset τ) (z : σ → ℝ)
    (hz : ∀ i, |z i| < 1) (hf : ∀ j ∈ T, aeval z (F j) ≠ 0) :
    ∃ q ∈ grid σ (mesh (walls F T)),
      ∀ j ∈ T, 0 < aeval z (F j) * ((aeval q (F j) : ℚ) : ℝ) := by
  let P := walls F T
  obtain ⟨x,hx,hs,hp⟩ := peak_signs F T z hz hf
  obtain ⟨q,hq,hd⟩ := RealSieve.round (mesh_pos P) hx
  let y := fun i => (q i : ℝ)
  have hy := grid_bound (mesh_pos P) hq
  let U := Set.Icc (x ⊓ y) (x ⊔ y)
  have hxU : x ∈ U := ⟨inf_le_left,le_sup_left⟩
  have hyU : y ∈ U := ⟨inf_le_right,le_sup_right⟩
  have hU : IsPreconnected U := (convex_Icc (𝕜 := ℝ) _ _).isPreconnected
  have hn (w : σ → ℝ) (hw : w ∈ U) : 0 < aeval w P := by
    have hb (i : σ) : |w i| ≤ 1 ∧ |x i - w i| ≤ 1 / (mesh P : ℝ) := by
      have hlo : min (x i) (y i) ≤ w i := hw.1 i
      have hhi : w i ≤ max (x i) (y i) := hw.2 i
      have h1 : |y i| ≤ 1 := hy i
      have h2 : |y i - x i| ≤ 1 / (mesh P : ℝ) := hd i
      have h3 := hx i
      rw [abs_le] at h1 h2 h3
      rw [abs_le,abs_le]
      rcases min_le_iff.mp hlo with h|h <;> rcases le_max_iff.mp hhi with e|e <;> constructor <;>
        constructor <;> linarith
    have he := (le_abs_self _).trans (poly_err P hx (fun i => (hb i).1) (fun i => (hb i).2))
    have hN : 0 < (mesh P : ℝ) := by exact_mod_cast mesh_pos P
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hN, mesh] at he
    push_cast at he
    change 1 ≤ (factor P : ℝ) * aeval x P at hp
    by_contra! he'
    have hN' := mul_nonpos_of_nonpos_of_nonneg he' hN.le
    unfold mesh at hN'
    push_cast at hN'
    nlinarith only [hN',he,hp,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (variation P) : (0:ℝ) ≤ _)]
  refine ⟨q,hq,fun j hj => ?_⟩
  rw [rational_eval]
  by_contra! he
  obtain ⟨w,hw,heq⟩ := hU.intermediate_value hyU hxU
    (continuous_const.mul (poly_cont (F j))).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (aeval z (F j) * aeval y (F j)) (aeval z (F j) * aeval x (F j))
      from ⟨he,(hs j hj).le⟩)
  have hzero := (mul_eq_zero.mp heq).resolve_left (hf j hj)
  have hne := (hn w hw).ne'
  rw [show P = walls F T from rfl,evaluate_walls] at hne
  exact prod_ne_zero_iff.mp (right_ne_zero_of_mul hne) j hj (by simp [hzero])

end RealSieve
end

noncomputable section
namespace Chambers
open Finset EuclideanGeometry

def area (a b c : ℝ²) := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

lemma area_zero (a b c : ℝ²) : area a b c = 0 ↔ Collinear ℝ {a,b,c} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · intro he
    by_cases h : b = c
    · subst c
      refine ⟨a,b-a,?_⟩
      rintro _ (rfl|rfl|h)
      · exact ⟨0,by simp⟩
      · exact ⟨1,by simp [vadd_eq_add]⟩
      · rw [Set.mem_singleton_iff] at h
        exact ⟨1,by simp [vadd_eq_add,h]⟩
    refine ⟨b,c-b,?_⟩
    rintro p (rfl|rfl|hpc)
    · unfold area at he
      by_cases hx : c 0 - b 0 = 0
      · have hy : c 1 - b 1 ≠ 0 := by
          intro hh
          apply h
          ext i
          fin_cases i
          · exact (sub_eq_zero.mp hx).symm
          · exact (sub_eq_zero.mp hh).symm
        refine ⟨(p 1 - b 1)/(c 1 - b 1),?_⟩
        ext i
        fin_cases i <;> simp [vadd_eq_add] <;> field_simp <;> linarith
      · refine ⟨(p 0 - b 0)/(c 0 - b 0),?_⟩
        ext i
        fin_cases i <;> simp [vadd_eq_add] <;> field_simp <;> linarith
    · exact ⟨0,by simp⟩
    · rw [Set.mem_singleton_iff] at hpc
      exact ⟨1,by simp [vadd_eq_add,hpc]⟩
  · rintro ⟨p,v,h⟩
    obtain ⟨s,hs⟩ := h a (by simp)
    obtain ⟨t,ht⟩ := h b (by simp)
    obtain ⟨u,hu⟩ := h c (by simp)
    simp [area,hs,ht,hu,vadd_eq_add]
    ring

def Inside (x a b c : ℝ²) : Prop :=
  0 ≤ area a b c * area x b c ∧
  0 ≤ area a b c * area a x c ∧
  0 ≤ area a b c * area a b x

lemma inside_of_mem {x a b c : ℝ²} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x ∈ convexHull ℝ ({a,b,c} : Set ℝ²)) : Inside x a b c := by
  classical
  let s : Finset ℝ² := {a,b,c}
  have he : x ∈ convexHull ℝ (s : Set ℝ²) := by simpa [s]
  rw [s.convexHull_eq] at he
  obtain ⟨w,hw,hs,hm⟩ := he
  rw [s.centerMass_eq_of_sum_1 _ hs] at hm
  simp [s,hab,hac,hbc] at hs hm
  have ha := hw a (by simp [s])
  have hb := hw b (by simp [s])
  have hc := hw c (by simp [s])
  rw [← hm]
  have hwa : w a = 1 - (w b + w c) := by linarith
  unfold Inside
  refine ⟨?_,?_,?_⟩
  · refine le_trans (mul_nonneg ha (sq_nonneg (area a b c))) (le_of_eq ?_)
    simp [area,hwa]
    ring
  · refine le_trans (mul_nonneg hb (sq_nonneg (area a b c))) (le_of_eq ?_)
    simp [area,hwa]
    ring
  · refine le_trans (mul_nonneg hc (sq_nonneg (area a b c))) (le_of_eq ?_)
    simp [area,hwa]
    ring

lemma mem_of_inside {x a b c : ℝ²} (hn : area a b c ≠ 0) (hx : Inside x a b c) :
    x ∈ convexHull ℝ ({a,b,c} : Set ℝ²) := by
  let w : Fin 3 → ℝ := ![area x b c / area a b c, area a x c / area a b c,
    area a b x / area a b c]
  let p : Fin 3 → ℝ² := ![a,b,c]
  have pos (y : ℝ) (h : 0 ≤ area a b c * y) : 0 ≤ y / area a b c := by
    rw [show y / area a b c = area a b c * y / (area a b c)^2 by field_simp]
    exact div_nonneg h (sq_nonneg _)
  have hw (i : Fin 3) (_ : i ∈ univ) : 0 ≤ w i := by
    fin_cases i
    · exact pos _ hx.1
    · exact pos _ hx.2.1
    · exact pos _ hx.2.2
  have hs : ∑ i : Fin 3, w i = 1 := by
    simp [w,Fin.sum_univ_succ]
    field_simp
    unfold area
    ring
  have he : ∑ i : Fin 3, w i • p i = x := by
    simp [w,p,Fin.sum_univ_succ]
    ext i
    fin_cases i <;> simp <;> field_simp <;> unfold area <;> ring
  rw [← he]
  apply (convex_convexHull ℝ _).sum_mem hw hs
  intro i _
  apply subset_convexHull
  fin_cases i <;> simp [p]

end Chambers
end

noncomputable section
namespace Chambers
open Finset EuclideanGeometry

def Four {α : Type} (x a b c : α) : Prop :=
  x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

lemma bad_iff {S : Set ℝ²} (hn : NonTrilinear S) :
    ¬ConvexIndep S ↔ ∃ x ∈ S, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Four x a b c ∧ Inside x a b c := by
  classical
  constructor
  · intro h
    unfold ConvexIndep at h
    push Not at h
    obtain ⟨x,hx,hxc⟩ := h
    rw [convexHull_eq_union] at hxc
    simp only [Set.mem_iUnion,exists_prop] at hxc
    obtain ⟨t,ht,hi,hh⟩ := hxc
    have hb : t.card ≤ 3 := by
      have he := hi.card_le_finrank_succ.trans
        (Nat.succ_le_succ (Submodule.finrank_le _))
      simpa [finrank_euclideanSpace_fin] using he
    have hxa (a) (ha : a ∈ t) : a ∈ S ∧ x ≠ a :=
      ⟨(ht ha).1,fun h => (ht ha).2 h.symm⟩
    interval_cases hct : t.card
    · have he := card_eq_zero.mp hct
      simp [he] at hh
    · obtain ⟨a,rfl⟩ := card_eq_one.mp hct
      have hf := hxa a (by simp)
      simp [hf.2] at hh
    · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hct
      have ha := hxa a (by simp)
      have hb' := hxa b (by simp)
      rw [coe_pair] at hh
      exact False.elim (hn hx ha.1 hb'.1 ha.2 hab hb'.2
        (collinear_insert_of_mem_affineSpan_pair (convexHull_subset_affineSpan _ hh)))
    · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hct
      have ha := hxa a (by simp)
      have hb' := hxa b (by simp)
      have hc := hxa c (by simp)
      refine ⟨x,hx,a,ha.1,b,hb'.1,c,hc.1,⟨ha.2,hb'.2,hc.2,hab,hac,hbc⟩,
        inside_of_mem hab hac hbc ?_⟩
      simpa using hh
  · rintro ⟨x,hx,a,ha,b,hb,c,hc,⟨hxa,hxb,hxc,hab,hac,hbc⟩,hi⟩ hind
    have hne : area a b c ≠ 0 := fun h =>
      hn ha hb hc hab hbc hac ((area_zero _ _ _).mp h)
    apply hind x hx
    refine convexHull_mono ?_ (mem_of_inside hne hi)
    simp [Set.insert_subset_iff,ha,hb,hc,hxa.symm,hxb.symm,hxc.symm]

end Chambers
end

noncomputable section
namespace Chambers
open Finset EuclideanGeometry

variable {n : ℕ}

abbrev Signs (n : ℕ) := Fin n → Fin n → Fin n → Bool

abbrev Cross (ω : Signs n) (B : Finset (Fin n)) : Prop :=
  ∃ i ∈ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B,
    (i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
    ω a b c = ω i b c ∧ ω a b c = ω a i c ∧ ω a b c = ω a b i

def free (ω : Signs n) :=
  (univ.powerset.filter fun B : Finset (Fin n) => ¬Cross ω B).card

def points (p : Fin n → ℝ²) := univ.image p

def orderType (p : Fin n → ℝ²) : Signs n :=
  fun i j k => decide (0 < area (p i) (p j) (p k))

def GP (p : Fin n → ℝ²) : Prop :=
  Function.Injective p ∧ NonTrilinear (points p : Set ℝ²)

lemma GP.ne {p : Fin n → ℝ²} (h : GP p) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    area (p a) (p b) (p c) ≠ 0 := by
  have hm (i : Fin n) : p i ∈ (points p : Set ℝ²) :=
    mem_image.mpr ⟨i,mem_univ _,rfl⟩
  exact fun he => h.2 (hm a) (hm b) (hm c) (h.1.ne hab) (h.1.ne hbc) (h.1.ne hac)
    ((area_zero _ _ _).mp he)

lemma same_sign {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    0 ≤ u*v ↔ decide (0 < u) = decide (0 < v) := by
  simp only [decide_eq_decide]
  rcases lt_or_gt_of_ne hu with h|h <;> rcases lt_or_gt_of_ne hv with k|k
  · exact iff_of_true (mul_nonneg_of_nonpos_of_nonpos h.le k.le) (iff_of_false
      (not_lt_of_ge h.le) (not_lt_of_ge k.le))
  · simp [not_le.mpr (mul_neg_of_neg_of_pos h k),not_lt.mpr h.le,k]
  · simp [not_le.mpr (mul_neg_of_pos_of_neg h k),not_lt.mpr k.le,h]
  · exact iff_of_true (mul_nonneg h.le k.le) (iff_of_true h k)

lemma gp_inside {p : Fin n → ℝ²} (hp : GP p) {i a b c : Fin n} (h : Four i a b c) :
    Inside (p i) (p a) (p b) (p c) ↔
    orderType p a b c = orderType p i b c ∧
    orderType p a b c = orderType p a i c ∧
    orderType p a b c = orderType p a b i := by
  obtain ⟨hia,hib,hic,hab,hac,hbc⟩ := h
  have hn := hp.ne hab hac hbc
  rw [Inside,same_sign hn (hp.ne hib hic hbc),same_sign hn (hp.ne hia.symm hac hic),
    same_sign hn (hp.ne hab hia.symm hib.symm)]
  rfl

lemma free_iff {p : Fin n → ℝ²} (hp : GP p) (B : Finset (Fin n)) :
    ¬Cross (orderType p) B ↔ ConvexIndep (B.image p : Set ℝ²) := by
  classical
  have hs : (B.image p : Set ℝ²) ⊆ (points p : Set ℝ²) :=
    coe_subset.mpr (image_mono p (subset_univ B))
  have hn : NonTrilinear (B.image p : Set ℝ²) := Set.Triplewise.mono hs hp.2
  rw [← not_iff_not,not_not,bad_iff hn]
  constructor
  · rintro ⟨i,hi,a,ha,b,hb,c,hc,h,hx⟩
    have h' := h
    obtain ⟨hia,hib,hic,hab,hac,hbc⟩ := h
    exact ⟨p i,mem_image_of_mem p hi,p a,mem_image_of_mem p ha,p b,mem_image_of_mem p hb,
      p c,mem_image_of_mem p hc,⟨hp.1.ne hia,hp.1.ne hib,hp.1.ne hic,hp.1.ne hab,
        hp.1.ne hac,hp.1.ne hbc⟩,(gp_inside hp h').mpr hx⟩
  · rintro ⟨x,hx,y,hy,z,hz,w,hw,hfour,hi⟩
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
    have h : Four i a b c := by simpa only [Four, ne_eq, hp.1.eq_iff] using hfour
    exact ⟨i,hi',a,ha,b,hb,c,hc,h,(gp_inside hp h).mp hi⟩

lemma count_points {p : Fin n → ℝ²} (hp : GP p) :
    Erdos838.numConvexSubsets (points p) = free (orderType p) := by
  classical
  let U := (univ : Finset (Fin n)).powerset.filter fun B => ¬Cross (orderType p) B
  have he : {S : Finset ℝ² | S ⊆ points p ∧ ConvexIndep (S : Set ℝ²)} =
      (↑(U.image (image p)) : Set (Finset ℝ²)) := by
    ext S
    rw [Set.mem_ofPred_eq,mem_coe,mem_image]
    constructor
    · rintro ⟨hS,hc⟩
      rw [← mem_powerset,points,powerset_image] at hS
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hS
      exact ⟨B,mem_filter.mpr ⟨hB,(free_iff hp B).mpr hc⟩,rfl⟩
    · rintro ⟨B,hB,rfl⟩
      exact ⟨image_mono p (subset_univ B),(free_iff hp B).mp (mem_filter.mp hB).2⟩
  rw [Erdos838.numConvexSubsets,he,Set.ncard_coe_finset,
    card_image_of_injective _ (image_injective hp.1)]
  rfl

end Chambers
end

noncomputable section
namespace Chambers
open Finset EuclideanGeometry MvPolynomial RealSieve

variable {n : ℕ}

lemma gp_of_ne (p : Fin n → ℝ²) (hn : 3 ≤ n)
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → area (p i) (p j) (p k) ≠ 0) : GP p := by
  classical
  constructor
  · intro i j he
    by_contra hne
    have hl : ({i,j} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
      simp [hne]
      omega
    obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card hl
    simp at hk
    exact h i j k hne (Ne.symm hk.1) (Ne.symm hk.2) (by simp [he,area])
  · intro x hx y hy z hz hxy hyz hxz he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    exact h i j k (fun hij => hxy (congrArg p hij)) (fun hik => hxz (congrArg p hik))
      (fun hjk => hyz (congrArg p hjk)) ((area_zero _ _ _).mpr he)

abbrev Var (n : ℕ) := Fin n ×ₗ Fin 2
abbrev Tri (n : ℕ) := Fin n × Fin n × Fin n

def tri (n : ℕ) : Finset (Tri n) :=
  univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

def detP (t : Tri n) : RealSieve.Poly (Var n) :=
  let u (i : Fin n) (j : Fin 2) : RealSieve.Poly (Var n) := X (toLex (i,j))
  (u t.2.1 0 - u t.1 0) * (u t.2.2 1 - u t.1 1) -
  (u t.2.1 1 - u t.1 1) * (u t.2.2 0 - u t.1 0)

def scale (p : Fin n → ℝ²) (r : ℝ) (v : Var n) :=
  p (ofLex v).1 (ofLex v).2 / r

lemma det_scale (p : Fin n → ℝ²) (r : ℝ) (i j k : Fin n) :
    aeval (scale p r) (detP (i,j,k)) = area (p i) (p j) (p k) / r^2 := by
  simp [detP,scale,area,div_eq_mul_inv]
  ring

def liftQ (q : Var n → ℚ) (i : Fin n) : ℝ² :=
  WithLp.toLp 2 fun j => (q (toLex (i,j)) : ℝ)

lemma det_lift (q : Var n → ℚ) (i j k : Fin n) :
    ((aeval q (detP (i,j,k)) : ℚ) : ℝ) = area (liftQ q i) (liftQ q j) (liftQ q k) := by
  rw [rational_eval]
  simp [detP,liftQ,area]

def raster (n : ℕ) :=
  (grid (Var n) (mesh (walls detP (tri n)))).filter fun q =>
    ∀ t ∈ tri n, (aeval q (detP t) : ℚ) ≠ 0

def bits (q : Var n → ℚ) : Signs n := fun i j k =>
  decide (0 < (aeval q (detP (i,j,k)) : ℚ))

lemma bits_lift (q : Var n → ℚ) : bits q = orderType (liftQ q) := by
  funext i j k
  simp [bits,orderType,← det_lift]

lemma GP_lift (hn : 3 ≤ n) {q : Var n → ℚ} (hq : q ∈ raster n) : GP (liftQ q) := by
  apply gp_of_ne _ hn
  intro i j k hij hik hjk
  rw [← det_lift]
  exact Rat.cast_ne_zero.mpr ((mem_filter.mp hq).2 (i,j,k) (by simp [tri,hij,hik,hjk]))

end Chambers
end

noncomputable section
namespace Chambers
open Finset EuclideanGeometry MvPolynomial RealSieve

variable {n : ℕ}

lemma sample_gp {p : Fin n → ℝ²} (hp : GP p) :
    ∃ q ∈ raster n, bits q = orderType p := by
  let f (v : Var n) := |p (ofLex v).1 (ofLex v).2|
  let r := (∑ v, f v) + 1
  have hr : 0 < r := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => abs_nonneg _) one_pos
  have hb (v : Var n) : |scale p r v| < 1 := by
    rw [scale,abs_div,abs_of_pos hr,div_lt_one hr]
    exact lt_add_of_le_of_pos (single_le_sum (f:=f) (fun _ _ => abs_nonneg _) (mem_univ v))
      one_pos
  have hv (t : Tri n) (ht : t ∈ tri n) : aeval (scale p r) (detP t) ≠ 0 := by
    rcases t with ⟨a,b,c⟩
    obtain ⟨hab,hac,hbc⟩ := (mem_filter.mp ht).2
    rw [det_scale]
    exact div_ne_zero (hp.ne hab hac hbc) (pow_ne_zero _ hr.ne')
  obtain ⟨q,hq,hsg⟩ := sample_signs detP (tri n) _ hb hv
  have hne (t : Tri n) (ht : t ∈ tri n) : (aeval q (detP t) : ℚ) ≠ 0 := by
    intro he
    have hh := hsg t ht
    simp [he] at hh
  refine ⟨q,mem_filter.mpr ⟨hq,hne⟩,?_⟩
  rw [bits_lift]
  funext i j k
  by_cases hd : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · have h := hsg (i,j,k) (by simpa [tri])
    rw [det_scale,det_lift,div_mul_eq_mul_div,lt_div_iff₀ (sq_pos_of_pos hr),zero_mul] at h
    exact ((same_sign (left_ne_zero_of_mul h.ne') (right_ne_zero_of_mul h.ne')).mp h.le).symm
  · simp only [ne_eq,not_and_or,not_not] at hd
    rcases hd with rfl|rfl|rfl <;> simp [orderType,area,mul_comm]

lemma spectrum (hn : 3 ≤ n) :
    {m | ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
      Erdos838.numConvexSubsets P = m} =
    (↑((raster n).image (fun q => free (bits q))) : Set ℕ) := by
  classical
  ext m
  rw [Set.mem_ofPred_eq, mem_coe,mem_image]
  constructor
  · rintro ⟨P,hP,hg,rfl⟩
    let e := (equivFinOfCardEq hP).symm
    let p : Fin n → ℝ² := fun i => e i
    have he : points p = P := by
      ext x
      rw [points,mem_image]
      constructor
      · rintro ⟨i,_,rfl⟩
        exact (e i).property
      · intro hx
        obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
        exact ⟨i,mem_univ _,congrArg Subtype.val hi⟩
    have hp : GP p := ⟨Subtype.val_injective.comp e.injective,by rwa [he]⟩
    obtain ⟨q,hq,hb⟩ := sample_gp hp
    exact ⟨q,hq,by rw [hb,← count_points hp,he]⟩
  · rintro ⟨q,hq,rfl⟩
    have hp := GP_lift hn hq
    exact ⟨points (liftQ q),by rw [points,card_image_of_injective _ hp.1, card_univ,
      Fintype.card_fin],hp.2,by rw [count_points hp,bits_lift]⟩

end Chambers
end

noncomputable section
namespace Chambers
open Finset EuclideanGeometry MvPolynomial RealSieve

variable {n : ℕ}

def family (ω : Signs n) :=
  (univ : Finset (Fin n)).powerset.filter fun B => ¬ Cross ω B

def peak (ω : Signs n) :=
  (range (n+1)).sup fun k => ((family ω).filter fun B => B.card = k).card

lemma down {ω : Signs n} {B : Finset (Fin n)} (hb : B ∈ family ω) :
    B.powerset ⊆ family ω := by
  intro A ha
  have h := mem_powerset.mp ha
  refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ A),?_⟩
  rintro ⟨i,hi,a,ha,b,hb',c,hc,hx⟩
  exact (mem_filter.mp hb).2 ⟨i,h hi,a,h ha,b,h hb',c,h hc,hx⟩

lemma degree {ω : Signs n} {B : Finset (Fin n)} (hb : B ∈ family ω) :
    B.card ≤ Nat.log 2 (free ω) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [← card_powerset]
  exact card_le_card (down hb)

lemma peak_le (ω : Signs n) : peak ω ≤ free ω :=
  Finset.sup_le fun _ _ => card_filter_le _ _

lemma peak_ge (ω : Signs n) (hn : 1 ≤ n) : n ≤ peak ω := by
  have hh := le_sup (s:=range (n+1))
    (f:=fun k => ((family ω).filter fun B => B.card = k).card)
    (b:=1) (mem_range.mpr (by omega))
  apply le_trans _ hh
  conv_lhs => rw [← Fintype.card_fin n,← card_univ]
  apply card_le_card_of_injOn (fun i => {i})
  · intro i _
    simp [family,Cross]
  · intro i _ j _ he
    simpa using he

lemma peak_mul (ω : Signs n) : free ω ≤ (Nat.log 2 (free ω) + 1) * peak ω := by
  let R := range (Nat.log 2 (free ω) + 1)
  have h : Set.MapsTo card (family ω : Set (Finset (Fin n))) (R : Set ℕ) :=
    fun _ hb => mem_range.mpr (Nat.lt_succ_of_le (degree hb))
  change (family ω).card ≤ _
  rw [card_eq_sum_card_fiberwise h]
  have he (k : ℕ) (_ : k ∈ R) : ((family ω).filter fun B => B.card = k).card ≤ peak ω := by
    by_cases hk : k < n+1
    · exact le_sup (f:=fun j => ((family ω).filter fun B => B.card = j).card)
        (mem_range.mpr hk)
    have hz : ((family ω).filter fun B => B.card = k) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hb
      have hl := card_le_univ B
      rw [Fintype.card_fin] at hl
      have := (mem_filter.mp hb).2
      omega
    rw [hz,card_empty]
    exact Nat.zero_le _
  simpa [R] using sum_le_card_nsmul R _ (peak ω) he

def par (i : Fin n) : ℝ² := !₂[(i.val : ℝ),(i.val : ℝ)^2]

lemma grid_ne (hn : 3 ≤ n) : (raster n).Nonempty := by
  have hp : GP (par (n:=n)) := by
    apply gp_of_ne _ hn
    intro a b c hab hac hbc
    have hu : (a.val : ℝ) ≠ (b.val : ℝ) := by exact_mod_cast Fin.val_ne_of_ne hab
    have hv : (a.val : ℝ) ≠ (c.val : ℝ) := by exact_mod_cast Fin.val_ne_of_ne hac
    have hw : (b.val : ℝ) ≠ (c.val : ℝ) := by exact_mod_cast Fin.val_ne_of_ne hbc
    rw [show area (par a) (par b) (par c) = ((b.val:ℝ)-a.val) * (c.val-a.val) *
      (c.val-b.val) by simp [area,par]; ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hu.symm) (sub_ne_zero.mpr hv.symm))
      (sub_ne_zero.mpr hw.symm)
  obtain ⟨q,hq,_⟩ := sample_gp hp
  exact ⟨q,hq⟩

def width (n : ℕ) :=
  if h : (raster n).Nonempty then
    ((raster n).image fun q => peak (bits q)).min' (h.image _)
  else 0

lemma width_spec (hn : 3 ≤ n) :
    n ≤ width n ∧ width n ≤ Erdos838.f n ∧
    ∃ F : ℕ, Erdos838.f n ≤ F ∧ F ≤ (Nat.log 2 F + 1) * width n := by
  have h := grid_ne hn
  rw [width,dif_pos h,Erdos838.f,spectrum hn]
  let W := (raster n).image fun q => peak (bits q)
  obtain ⟨q,hq,he⟩ := mem_image.mp (W.min'_mem (h.image _))
  rw [← he]
  refine ⟨peak_ge _ (by omega),?_,free (bits q),Nat.sInf_le
    (mem_image_of_mem _ hq),peak_mul _⟩
  obtain ⟨u,hu,hu'⟩ := mem_image.mp (Nat.sInf_mem
    (show (↑((raster n).image fun q => free (bits q)) : Set ℕ).Nonempty from
      ⟨_,mem_image_of_mem _ hq⟩))
  rw [← hu',he]
  exact (min'_le _ _ (mem_image_of_mem _ hu)).trans (peak_le _)
end Chambers
end

noncomputable section
namespace Chambers
open Filter Asymptotics

lemma entropy {ε : ℝ} (he : 0 < ε) : ∀ᶠ m : ℕ in atTop,
    Real.log ((Nat.log 2 m : ℝ) + 1) ≤ ε * Real.log m := by
  have hl : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 1, hl.eventually (eventually_ge_atTop (1/Real.log 2 + 1)),
    hl.eventually (Real.isLittleO_log_id_atTop.def (half_pos he))] with m hm hb hh
  change 1 / Real.log 2 + 1 ≤ Real.log m at hb
  have h1 : (1:ℝ) ≤ Real.log m := by linarith [one_div_pos.mpr h2]
  have hp : (2:ℝ) ^ Nat.log 2 m ≤ m := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have ha := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at ha
  have hla := (le_div_iff₀ h2).mpr ha
  have hd : (Nat.log 2 m : ℝ) + 1 ≤ Real.log m ^ 2 := by
    have hu := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ Real.log m)
    rw [mul_add, mul_one, ← mul_div_assoc, mul_one] at hu
    linarith
  have hk := Real.log_le_log (by positivity) hd
  rw [Real.log_pow] at hk
  norm_num at hk
  change ‖Real.log (Real.log m)‖ ≤ ε / 2 * ‖Real.log m‖ at hh
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg h1),
    abs_of_nonneg (Real.log_natCast_nonneg m)] at hh
  linarith

theorem layer_estimate :
    (fun n : ℕ => Real.log (Erdos838.f n)) ~[atTop] (fun n => Real.log (width n)) := by
  apply isLittleO_iff.mpr
  intro c hc
  obtain ⟨N,hN⟩ := eventually_atTop.1 (entropy (ε:=c / (1+c)) (by positivity))
  filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop N] with n hn hn'
  obtain ⟨hw,hwf,F,hF,hb⟩ := width_spec hn
  have hp : 0 < (width n : ℝ) := by exact_mod_cast (show 0 < width n by omega)
  have hlf := Real.log_le_log hp (Nat.cast_le.mpr hwf)
  have hfr : 0 < (Erdos838.f n : ℝ) := hp.trans_le (Nat.cast_le.mpr hwf)
  have hfl := Real.log_le_log hfr (Nat.cast_le.mpr hF)
  have ht : 0 < (F : ℝ) := hfr.trans_le (Nat.cast_le.mpr hF)
  have hl := Real.log_le_log ht (Nat.cast_le (α:=ℝ) |>.mpr hb)
  push_cast at hl
  rw [Real.log_mul (by positivity) hp.ne'] at hl
  have hk := hN F (by omega)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 1+c)] at hk
  change ‖Real.log (Erdos838.f n) - Real.log (width n)‖ ≤ c * ‖Real.log (width n)‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hlf),
    abs_of_nonneg (Real.log_natCast_nonneg _)]
  nlinarith only [hfl,hk,hl,mul_le_mul_of_nonneg_left hl hc.le]

end Chambers
end

noncomputable def OMA.answer : ℕ → ℝ := fun n => Real.log (Chambers.width n)

theorem OMA.solution : Erdos838.erdos_838.parts.i.answer = OMA.answer →
    type_of% @Erdos838.erdos_838.parts.i := by
  intro h
  rw [h]
  exact Chambers.layer_estimate
