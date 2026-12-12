import FormalConjectures.OpenQuantumProblems.«13»

/-!
# A finite arithmetic formula for the number of mutually unbiased bases

For k = 1,...,d+1 form an integer polynomial P in r = 2 k d² variables.
It is the sum of the squared residuals of Gram matrix equations. Between
different bases the residual is d times the squared modulus minus 1.

Choose D odd and larger than the degrees of P and all its partials, as in
`power`. Index a square matrix by monomials u of degree at most (r+1)D.
Take as its rows the coefficient vectors of the following polynomials.

* If no variable in u has exponent at least D, use u(Y-P).
* Otherwise take the first variable i with exponent at least D and use
  Tu + (u/Xᵢ^D) ∂ᵢP.

In its determinant in ℤ[Y][T], take the lowest nonzero coefficient in T.
Let H be 2 plus the sum of the absolute values of its integer coefficients.
Let L be the sum over monomials of P of absolute coefficient times degree.
Put N = H(L+1). Count k as successful if at least one of the (2N+1)^r
points of the rational grid {-N,...,N}^r / N satisfies HP < 1.
The answer is the number of successful k. In particular this is finite
integer and rational arithmetic. Lean's polynomial library is noncomputable.
The formula is far too large for direct numerical use in most dimensions.
It does not give a simple classification or claim any new numerical
values in individual dimensions.

The determinant is nonzero by setting T = Y and using a characteristic
polynomial. At a critical point of P + s ∑ Xᵢ^(D+1) it vanishes for
T = (D+1)s, Y = P. Compact minimization and passage to s → 0⁺ show that
the selected coefficient annihilates a small minimum. The integer root
bound then makes that minimum zero. Conversely the explicit mesh
approximates every unit-cube zero closely enough to pass the test.
Linear independence of the identity and k(d-1) column projectors gives
the cap d+1.
-/

noncomputable section
namespace MUBFormula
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

end MUBFormula
end

/- A square Macaulay matrix for the perturbed gradient equations. -/

noncomputable section
namespace MUBFormula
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

def row (P : Poly σ) (u : σ →₀ ℕ) : Poly σ :=
  match pivot P u with
  | none => monomial u 1 * P
  | some i => -(monomial (u - Finsupp.single i (power P)) 1 * pderiv i P)

lemma row_bound (P : Poly σ) (u : σ →₀ ℕ) (hu : u ∈ basis P) :
    (row P u).totalDegree ≤ bound P := by
  unfold row
  split
  · rename_i hi
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_monomial _ one_ne_zero, bound, add_mul, one_mul]
    exact Nat.add_le_add (pivot_none hi) (by unfold power; omega)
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

def array (P : Poly σ) : Matrix (Index P) (Index P) ℤ :=
  Matrix.of fun u v => (row P u).coeff v.val

def diagVar (P : Poly σ) (u : σ →₀ ℕ) : Polynomial (Polynomial ℤ) :=
  match pivot P u with
  | none => Polynomial.C Polynomial.X
  | some _ => Polynomial.X

def pencil (P : Poly σ) : Matrix (Index P) (Index P) (Polynomial (Polynomial ℤ)) :=
  Matrix.of fun u v =>
    (if u = v then diagVar P u else 0) - Polynomial.C (Polynomial.C (array P u v))

def eliminant (P : Poly σ) := (pencil P).det

lemma eliminant_ne (P : Poly σ) : eliminant P ≠ 0 := by
  intro h
  let sub := Polynomial.evalRingHom (Polynomial.X : Polynomial ℤ)
  have he : sub.mapMatrix (pencil P) = (array P).charmatrix := by
    ext u v : 2
    by_cases huv : u = v
    · subst v
      simp [sub, pencil, diagVar, Matrix.charmatrix, Matrix.scalar_apply]
      split <;> simp
    · simp [sub, pencil, huv, Matrix.charmatrix, Matrix.scalar_apply]
  apply (array P).charpoly_monic.ne_zero
  change (array P).charmatrix.det = 0
  rw [← he, ← sub.map_det, show (pencil P).det = 0 from h, map_zero]

def mon (x : σ → ℝ) (u : σ →₀ ℕ) : ℝ := aeval x (monomial u (1 : ℤ))

lemma array_eval (P : Poly σ) (x : σ → ℝ) (u : Index P) :
    ∑ v : Index P, (array P u v : ℝ) * mon x v = aeval x (row P u) := by
  unfold array
  simp only [Matrix.of_apply]
  refine (sum_finset_coe (fun v => (((row P u).coeff v : ℤ) : ℝ) * mon x v) (basis P)).trans ?_
  have hs : (row P u).support ⊆ basis P := fun v hv =>
    (in_basis P v).mpr ((le_totalDegree hv).trans (row_bound P u u.property))
  rw [← sum_subset hs, aeval_def, eval₂_eq']
  · simp [mon, aeval_monomial, Finsupp.prod_pow]
  · intro v _ hv
    rw [notMem_support_iff.mp hv]
    simp

lemma critical_row (P : Poly σ) (x : σ → ℝ) (t : ℝ)
    (h : ∀ i, aeval x (pderiv i P) + t * x i ^ power P = 0) (u : σ →₀ ℕ) :
    evaluate t (aeval x P) (diagVar P u) * mon x u = aeval x (row P u) := by
  unfold row diagVar
  cases he : pivot P u with
  | none => simp [evaluate, specialize, mon, mul_comm]
  | some i =>
    have hm : mon x u = mon x (u - Finsupp.single i (power P)) * (x i ^ power P) := by
      unfold mon
      conv_lhs => rw [← tsub_add_cancel_of_le (pivot_some he), monomial_add_single]
      rw [map_mul, map_pow, aeval_X]
    have ht : evaluate t (aeval x P) Polynomial.X = t := Polynomial.eval₂_X _ _
    rw [ht, hm, map_neg, map_mul, eq_neg_of_add_eq_zero_left (h i)]
    unfold mon
    ring

lemma critical_root (P : Poly σ) (x : σ → ℝ) (t : ℝ)
    (h : ∀ i, aeval x (pderiv i P) + t * x i ^ power P = 0) :
    evaluate t (aeval x P) (eliminant P) = 0 := by
  let f := evaluate t (aeval x P)
  change f (pencil P).det = 0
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
    exact sub_eq_zero.mpr (critical_row P x t h u)

end MUBFormula
end

/- Perturb the objective on a compact cube, then pass to the lowest coefficient. -/

noncomputable section
namespace MUBFormula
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

def factor (P : Poly σ) : ℕ := height (eliminant P).trailingCoeff + 2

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
  have hr : specialize m (eliminant P).trailingCoeff = 0 := by
    apply limiting_root (eliminant_ne P) hy ht
    filter_upwards [hp, hy.eventually_lt_const hl] with s hs' hsmall
    exact ⟨by positivity, critical_root P (b s) _ (stationary P (hi _ hsmall) (hmin s))⟩
  refine ⟨b 0, ?_⟩
  change m = 0
  by_contra hne
  have hh := height_bound (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (eliminant_ne P))
    (lt_of_le_of_ne h0 (Ne.symm hne)) hl.le hr
  have hmg := mul_le_mul_of_nonneg_left (hle z hz) (by positivity : 0 ≤ (factor P : ℝ))
  unfold factor at hs hmg
  push_cast at hs hmg
  nlinarith

end MUBFormula
end

/- The integer coefficient norm supplies an explicit mesh for the unit cube. -/

noncomputable section
namespace MUBFormula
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

end MUBFormula
end

/- Encoding the unitarity and cross-basis constraints over the integers. -/

noncomputable section
namespace MUBFormula
open MvPolynomial Finset Matrix

abbrev Vars (d k : ℕ) := Fin k ×ₗ Fin d ×ₗ Fin d ×ₗ Bool
abbrev Terms (d k : ℕ) := Fin k × Fin k × Fin d × Fin d
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

variable {d k : ℕ}

def coord (a : Fin k) (r i : Fin d) (b : Bool) : Vars d k :=
  toLex (a, toLex (r, toLex (i, b)))

def realSum (a b : Fin k) (i j : Fin d) : Poly (Vars d k) :=
  ∑ r, (X (coord a r i false) * X (coord b r j false) +
    X (coord a r i true) * X (coord b r j true))

def imagSum (a b : Fin k) (i j : Fin d) : Poly (Vars d k) :=
  ∑ r, (X (coord a r i false) * X (coord b r j true) -
    X (coord a r i true) * X (coord b r j false))

def constraint (p : Terms d k) : Poly (Vars d k) :=
  let (a,b,i,j) := p
  let U := realSum a b i j
  let V := imagSum a b i j
  if a = b then (U - (if i = j then 1 else 0))^2 + V^2
  else ((d : Poly (Vars d k)) * (U^2 + V^2) - 1)^2

def energy (d k : ℕ) : Poly (Vars d k) := ∑ p : Terms d k, constraint p

def raw (x : Vars d k → ℝ) (a : Fin k) : Mat d :=
  Matrix.of fun r i => ⟨x (coord a r i false), x (coord a r i true)⟩

def gram (x : Vars d k → ℝ) (a b : Fin k) := star (raw x a) * raw x b

lemma real_eval (x : Vars d k → ℝ) (a b : Fin k) (i j : Fin d) :
    aeval x (realSum a b i j) = (gram x a b i j).re := by
  simp [realSum, gram, raw, Matrix.mul_apply, Complex.re_sum]

lemma imag_eval (x : Vars d k → ℝ) (a b : Fin k) (i j : Fin d) :
    aeval x (imagSum a b i j) = (gram x a b i j).im := by
  simp [imagSum, gram, raw, Matrix.mul_apply, Complex.im_sum, sub_eq_add_neg]

lemma own_eval (x : Vars d k → ℝ) (a : Fin k) (i j : Fin d) :
    aeval x (constraint (a,a,i,j)) =
      ((gram x a a i j).re - (if i = j then 1 else 0))^2 + (gram x a a i j).im^2 := by
  simp [constraint, real_eval, imag_eval, apply_ite]

lemma cross_eval (x : Vars d k → ℝ) {a b : Fin k} (hne : a ≠ b) (i j : Fin d) :
    aeval x (constraint (a,b,i,j)) = ((d : ℝ) * ‖gram x a b i j‖^2 - 1)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [constraint, hne, real_eval, imag_eval, sq]

lemma constraint_nonneg (x : Vars d k → ℝ) (p : Terms d k) : 0 ≤ aeval x (constraint p) := by
  obtain ⟨a,b,i,j⟩ := p
  by_cases hab : a = b
  · subst b; rw [own_eval]; positivity
  · rw [cross_eval x hab]; positivity

lemma energy_nonneg (x : Vars d k → ℝ) : 0 ≤ aeval x (energy d k) := by
  rw [energy, map_sum]
  exact sum_nonneg fun p _ => constraint_nonneg x p

lemma entry_le (x : Vars d k → ℝ) (a : Fin k) (r i : Fin d) (b : Bool) :
    x (coord a r i b) ^ 2 ≤ (gram x a a i i).re := by
  rw [← real_eval]
  simp only [realSum, map_sum, map_add, map_mul, aeval_X]
  apply le_trans _ (single_le_sum (a := r) _ (mem_univ r))
  · cases b <;> nlinarith [sq_nonneg (x (coord a r i false)), sq_nonneg (x (coord a r i true))]
  · intro j _
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma diagonal_le (x : Vars d k → ℝ) (a : Fin k) (i : Fin d) :
    ((gram x a a i i).re - 1)^2 ≤ aeval x (energy d k) := by
  rw [energy, map_sum]
  apply le_trans _ (single_le_sum (f := fun p => aeval x (constraint p))
    (fun p _ => constraint_nonneg x p) (mem_univ (a,a,i,i)))
  simp [own_eval]; positivity

lemma interior (x : Vars d k → ℝ) (hx : aeval x (energy d k) < 1) :
    ∀ v, |x v| < 2 := by
  rintro ⟨a,r,i,b⟩
  change |x (coord a r i b)| < 2
  have h := (diagonal_le x a i).trans_lt hx
  have h' : (gram x a a i i).re < 2 := by nlinarith
  exact abs_lt.mpr ⟨by nlinarith [entry_le x a r i b], by nlinarith [entry_le x a r i b]⟩

lemma unit_cube (x : Vars d k → ℝ) (hx : aeval x (energy d k) = 0) :
    ∀ v, |x v| ≤ 1 := by
  rintro ⟨a,r,i,b⟩
  change |x (coord a r i b)| ≤ 1
  have h := (diagonal_le x a i).trans_eq hx
  have h' : (gram x a a i i).re = 1 := by nlinarith
  exact abs_le.mpr ⟨by nlinarith [entry_le x a r i b], by nlinarith [entry_le x a r i b]⟩

lemma vanishing (x : Vars d k → ℝ) :
    aeval x (energy d k) = 0 ↔ ∀ p : Terms d k, aeval x (constraint p) = 0 := by
  rw [energy, map_sum, sum_eq_zero_iff_of_nonneg (fun p _ => constraint_nonneg x p)]
  simp

lemma own_zero (x : Vars d k → ℝ) (a : Fin k) :
    (∀ i j, aeval x (constraint (a,a,i,j)) = 0) ↔ gram x a a = 1 := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    apply Complex.ext
    all_goals
      have he := h i j
      rw [own_eval] at he
      rw [Matrix.one_apply]
      split_ifs at he ⊢ <;> norm_num
      all_goals nlinarith [sq_nonneg (gram x a a i j).im, sq_nonneg (gram x a a i j).re,
        sq_nonneg ((gram x a a i j).re - 1)]
  · intro h i j
    rw [own_eval, h, Matrix.one_apply]
    split <;> norm_num

lemma cross_zero (hd : 2 ≤ d) (x : Vars d k → ℝ) {a b : Fin k} (hne : a ≠ b) (i j : Fin d) :
    aeval x (constraint (a,b,i,j)) = 0 ↔ ‖gram x a b i j‖^2 = (d : ℝ)⁻¹ := by
  have h : (d : ℝ) ≠ 0 := by positivity
  rw [cross_eval x hne, sq_eq_zero_iff, sub_eq_zero, ← inv_mul_cancel₀ h, mul_comm (d : ℝ)⁻¹,
    mul_right_inj' h]

lemma raw_surj (B : Fin k → Mat d) : ∃ x : Vars d k → ℝ, raw x = B := by
  refine ⟨fun v => if (ofLex (ofLex (ofLex v).2).2).2 then
      (B (ofLex v).1 (ofLex (ofLex v).2).1 (ofLex (ofLex (ofLex v).2).2).1).im
    else (B (ofLex v).1 (ofLex (ofLex v).2).1 (ofLex (ofLex (ofLex v).2).2).1).re, ?_⟩
  ext a i j; rfl

theorem family_test (hd : 2 ≤ d) (k : ℕ) :
    0 < witnesses (energy d k) ↔ OpenQuantumProblem13.HasMUBs d k := by
  rw [grid_test (energy d k) energy_nonneg interior unit_cube]
  constructor
  · rintro ⟨x,hx⟩
    have h := (vanishing x).mp hx
    have hu (a : Fin k) : raw x a ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      Matrix.mem_unitaryGroup_iff'.mpr ((own_zero x a).mp fun i j => h (a,a,i,j))
    refine ⟨fun a => ⟨raw x a, hu a⟩, ?_⟩
    exact fun a b hab i j => (cross_zero hd x hab i j).mp (h (a,b,i,j))
  · rintro ⟨B,hB⟩
    obtain ⟨x,hx⟩ := raw_surj (fun a => (B a).val)
    refine ⟨x, (vanishing x).mpr ?_⟩
    rintro ⟨a,b,i,j⟩
    by_cases he : a = b
    · subst b
      apply (own_zero x a).mpr _ i j
      rw [gram, hx]
      exact Matrix.mem_unitaryGroup_iff'.mp (B a).property
    · apply (cross_zero hd x he i j).mpr
      rw [gram, hx]
      exact hB he i j

end MUBFormula
end

/- A uniform cap from the column projections and the identity. -/

noncomputable section
namespace MUBFormula
open Finset

variable {d k : ℕ}

def projector (U : Mat d) (i : Fin d) : Mat d :=
  U * Matrix.single i i 1 * star U

def diagonalEntry (V : Mat d) (j : Fin d) (P : Mat d) : ℂ :=
  (star V * P * V) j j

lemma read_projector (V U : Mat d) (j i : Fin d) :
    diagonalEntry V j (projector U i) = ((‖(star V * U) j i‖^2 : ℝ) : ℂ) := by
  let A := star V * U
  have he : star V * projector U i * V = A * Matrix.single i i 1 * star A := by
    simp [A, projector, Matrix.mul_assoc]
  have hc (r) : (A * Matrix.single i i (1 : ℂ)) j r = if i = r then A j i else 0 := by
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite]
  rw [diagonalEntry, he, Matrix.mul_apply]
  simp only [hc, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

def projections (B : Fin k → OpenQuantumProblem13.UMat (d+1)) :
    Option (Fin k × Fin d) → Mat (d+1)
  | none => 1
  | some (a,i) => projector (B a).val i.castSucc

def probe (V : Mat (d+1)) (j : Fin d) (P : Mat (d+1)) : ℂ :=
  diagonalEntry V j.castSucc P - diagonalEntry V (Fin.last d) P

lemma probe_eval {B : Fin k → OpenQuantumProblem13.UMat (d+1)}
    (hB : OpenQuantumProblem13.IsMUBFamily B) (a : Fin k) (j : Fin d)
    (p : Option (Fin k × Fin d)) :
    probe (B a).val j (projections B p) = if p = some (a,j) then 1 else 0 := by
  have hu := Matrix.mem_unitaryGroup_iff'.mp (B a).property
  cases p with
  | none => simp [probe, diagonalEntry, projections, hu]
  | some p =>
    obtain ⟨b,i⟩ := p
    rw [probe, projections, read_projector, read_projector]
    by_cases he : a = b
    · subst b
      have hn := (Fin.castSucc_ne_last i).symm
      by_cases hji : j = i
      · subst i; simp [hu, hn]
      · have hne : j.castSucc ≠ i.castSucc := (Fin.castSucc_injective _).ne hji
        simp [hu, hne, hn, Ne.symm hji]
    · have h (r : Fin (d+1)) : ‖(star (B a).val * (B b).val) r i.castSucc‖^2 =
          ((d+1 : ℕ) : ℝ)⁻¹ := hB he r i.castSucc
      simp [h, Ne.symm he]

lemma projections_independent {B : Fin k → OpenQuantumProblem13.UMat (d+1)}
    (hB : OpenQuantumProblem13.IsMUBFamily B) : LinearIndependent ℂ (projections B) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hs (a : Fin k) (j : Fin d) : g (some (a,j)) = 0 := by
    have h : probe (B a).val j (∑ p, g p • projections B p) =
        ∑ p, g p * probe (B a).val j (projections B p) := by
      simp only [probe, diagonalEntry, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
    simp only [probe_eval hB, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at h
    rw [← h, hg]
    simp [probe, diagonalEntry]
  rintro (_ | ⟨a,j⟩)
  · rw [Fintype.sum_option] at hg
    have hz : ∑ p : Fin k × Fin d, g (some p) • projections B (some p) = 0 := by
      apply sum_eq_zero
      rintro ⟨a,j⟩ _
      rw [hs, zero_smul]
    rw [hz, add_zero, projections] at hg
    have := congrArg (fun A : Mat (d+1) => A (Fin.last d) (Fin.last d)) hg
    simpa using this
  · exact hs a j

theorem family_bound (hd : 2 ≤ d) (h : OpenQuantumProblem13.HasMUBs d k) : k ≤ d + 1 := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨B,hB⟩ := h
    have hc := (projections_independent hB).fintype_card_le_finrank
    simp [Module.finrank_matrix] at hc
    apply Nat.le_of_mul_le_mul_right (c := d) _ (by omega)
    nlinarith

end MUBFormula
end

/- Count the successful tests for k = 1,...,d+1. -/

noncomputable section
namespace MUBFormula
open Finset

def passed (d : ℕ) : Finset ℕ :=
  (range (d+1)).filter fun j => 0 < witnesses (energy d (j+1))

lemma restrict_family {d k m : ℕ} (h : OpenQuantumProblem13.HasMUBs d k) (hm : m ≤ k) :
    OpenQuantumProblem13.HasMUBs d m := by
  obtain ⟨B,hB⟩ := h
  refine ⟨fun i => B (Fin.castLE hm i), ?_⟩
  exact fun _ _ hne => hB fun he => hne (Fin.ext (congrArg (@Fin.val k) he))

theorem exact_count {d : ℕ} (hd : 2 ≤ d) :
    OpenQuantumProblem13.IsMaxMUBCount d (passed d).card := by
  constructor
  · by_cases hz : (passed d).card = 0
    · rw [hz]
      exact ⟨Fin.elim0, fun a => Fin.elim0 a⟩
    by_contra h
    have hs : passed d ⊆ range ((passed d).card - 1) := by
      intro j hj
      apply mem_range.mpr
      have hf := (family_test hd (j+1)).mp (mem_filter.mp hj).2
      by_contra! hle
      exact h (restrict_family hf (by omega))
    have := card_le_card hs
    rw [card_range] at this
    omega
  · intro k hk
    have hu := family_bound hd hk
    have hs : range k ⊆ passed d := by
      intro j hj
      have hj' := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        (family_test hd _).mpr (restrict_family hk hj')⟩
    simpa using card_le_card hs

end MUBFormula
end

noncomputable def OMA.answer : ℕ → ℕ := fun d => (MUBFormula.passed d).card

theorem OMA.solution : OpenQuantumProblem13.mutuallyUnbiasedBases.answer = OMA.answer →
    type_of% @OpenQuantumProblem13.mutuallyUnbiasedBases := by
  intro h
  rw [h]
  intro d hd
  exact MUBFormula.exact_count hd
