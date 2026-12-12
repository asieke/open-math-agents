import FormalConjectures.ErdosProblems.«976»

/-!
# A factorial comparison for the greatest prime in polynomial values

Let M be the product of the absolute values at 1 through n, H their
maximum, d the degree and P the largest prime factor of M. Write S(M)
for the least m such that M divides m!. We prove, for all sufficiently
large n, with an explicit C = scale d depending only on d,

    n ≤ 24 (d+1) P,     P ≤ S(M) ≤ C P,     M ∣ (P!)^(4C).

The last two inequalities allow an arithmetic estimate requiring neither
factorization nor primality tests. We give an explicit equivalent G with

    P − 1/P ≤ G ≤ P.

In particular rounding up gives P exactly, eventually. This is an order
estimate in terms of polynomial values, ring operations and gcds.
It leaves the two power-law questions on the problem page open.

The local input is a bound v_p(M) ≤ d (v_p(n!) + floor(log_p H)).
It is valid even at bad primes. Among the indices choose one with the
largest divisibility demand, divide off the corresponding linear factor
after subtracting the value there, and use the product of distances to
pay for the linear factor. A primorial comparison gives the needed
linear lower bound. There are much stronger classical lower bounds,
including those by Nagell, Ricci, Erdős and Tenenbaum.

Here is the formula. Put K = floor(H^(1/4))+1. Divide each absolute
value u by its gcd with ((K²)!)³. If any residual exceeds one, return
the largest residual. Otherwise let

    h(t) = 1 − (gcd(M,(t!)^(4C)) / M)²,
    U = ∑_{0 ≤ i < K} h(iK),     T = K (ceil(U) − 1),
    G = T + ∑_{0 ≤ j < K} h(T+j).

The sum U locates the correct block because h(t) vanishes after the
transition and differs from one by at most 1/P² before it. Both sums
are rational. Use a single polynomial of degree K modulo M, evaluated
by a monic remainder tree at fewer than or equal to 2K points, to obtain
all the block products. The formula uses at most n+2K gcds. Prefix
products in each pass can be shared. The Lean results verify the
arithmetic identities, cutoff and grid sizes. The gcd count excludes
the cost of polynomial arithmetic and the bit sizes of the arguments.

For the background of this question see the references in the statement.
The least factorial multiple is also called the Kempner or Smarandache
function. The block evaluation uses the Pollard–Strassen idea. See also
Bostan, Gaudry and Schost, Linear recurrences with polynomial coefficients
and application to integer factorization and Cartier-Manin operator (2007).
The division and missing-prime arguments and the two normalized sums
are supplied here.
-/

/-
## A factorial allowance for a linear factor
-/

namespace FactorialProfile

open Finset

lemma factorial_eq (n : ℕ) : n.factorial = ∏ i ∈ Icc 1 n, i := by
  rw [Nat.factorial_eq_prod_range_add_one]
  refine prod_bij (fun i _ => i+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro _ _ _ _ e
    omega
  intro j hj
  rw [mem_Icc] at hj
  exact ⟨j-1,mem_range.mpr (by omega),by omega⟩

def gap (i j : ℕ) := ((i : ℤ) - j).natAbs

lemma gap_ne {i j : ℕ} (h : i ≠ j) : gap i j ≠ 0 := by
  unfold gap
  rw [Int.natAbs_ne_zero, sub_ne_zero]
  exact_mod_cast h

lemma gap_left {i j : ℕ} (h : i ≤ j) : gap i j = j-i := by
  apply Int.ofNat_inj.mp
  rw [gap,Int.natCast_natAbs,abs_of_nonpos (by omega),Int.natCast_sub h]
  omega

lemma gap_right {i j : ℕ} (h : j ≤ i) : gap i j = i-j := by
  apply Int.ofNat_inj.mp
  rw [gap,Int.natCast_natAbs,abs_of_nonneg (by omega),Int.natCast_sub h]

lemma side {s : Finset ℕ} {v : ℕ → ℕ} {b : ℕ} (hv : Set.InjOn v ↑s)
    (h : ∀ i ∈ s, v i ∈ Icc 1 b) : (∏ i ∈ s, v i) ∣ b.factorial := by
  have he := prod_dvd_prod_of_subset (s.image v) (Icc 1 b) id (image_subset_iff.mpr h)
  rw [prod_image hv] at he
  rw [factorial_eq]
  exact he

lemma gap_dvd {s : Finset ℕ} {n j : ℕ} (hs : s ⊆ Icc 1 n) (hj : j ∈ s) :
    (∏ i ∈ s.erase j, gap i j) ∣ n.factorial := by
  have hnj := mem_Icc.mp (hs hj)
  have h (i : ℕ) (hi : i ∈ s.erase j) : 1 ≤ i ∧ i ≤ n ∧ i ≠ j := by
    exact ⟨(mem_Icc.mp (hs (mem_erase.mp hi).2)).1,(mem_Icc.mp (hs (mem_erase.mp hi).2)).2,
      (mem_erase.mp hi).1⟩
  rw [← prod_filter_mul_prod_filter_not (s.erase j) (· < j)]
  apply dvd_trans _ (Nat.factorial_mul_factorial_dvd_factorial hnj.2)
  apply mul_dvd_mul
  · apply side
    · intro i hi l hl e
      have ei := (mem_filter.mp hi).2
      have el := (mem_filter.mp hl).2
      change gap i j = gap l j at e
      rw [gap_left ei.le,gap_left el.le] at e
      omega
    intro i hi
    rw [gap_left (mem_filter.mp hi).2.le,mem_Icc]
    have := (mem_filter.mp hi).2
    omega
  apply side
  · intro i hi l hl e
    change gap i j = gap l j at e
    rw [gap_right (le_of_not_gt (mem_filter.mp hi).2),
      gap_right (le_of_not_gt (mem_filter.mp hl).2)] at e
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hl).2
    omega
  intro i hi
  have := h i (mem_filter.mp hi).1
  have := (mem_filter.mp hi).2
  rw [gap_right (by omega),mem_Icc]
  omega

lemma gap_cost {s : Finset ℕ} {n j : ℕ} (p : ℕ) (hs : s ⊆ Icc 1 n) (hj : j ∈ s) :
    (∑ i ∈ s.erase j, (gap i j).factorization p) ≤ n.factorial.factorization p := by
  have h (i : ℕ) (hi : i ∈ s.erase j) : gap i j ≠ 0 := gap_ne (mem_erase.mp hi).1
  rw [← Nat.factorization_prod_apply h]
  exact (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr h)
    (Nat.factorial_ne_zero n)).mpr (gap_dvd hs hj) p

end FactorialProfile

/-
## Removing a largest local demand

A demand e(i) merely asks for divisibility by p^e(i). We allow the
polynomial after division to have roots among the remaining indices.
This is why one should keep finite demands instead of taking valuations
of the new values.
-/

namespace FactorialProfile

open Polynomial Finset

lemma subtract_exponent {p a : ℕ} (hp : p.Prime) {u v : ℤ} (hu : u ≠ 0)
    (h : (p : ℤ)^a ∣ u*v) :
    (p : ℤ)^(a-u.natAbs.factorization p) ∣ v := by
  by_cases hv : v = 0
  · simp [hv]
  have he : p^a ∣ u.natAbs*v.natAbs := by
    simpa only [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul] using
      Int.natAbs_dvd_natAbs.mpr h
  have h₁ := Int.natAbs_ne_zero.mpr hu
  have h₂ := Int.natAbs_ne_zero.mpr hv
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero h₁ h₂),Nat.factorization_mul h₁ h₂,
    Finsupp.add_apply] at he
  rw [← Nat.cast_pow,Int.natCast_dvd,hp.pow_dvd_iff_le_factorization h₂]
  omega

lemma demand_zero {p : ℕ} {s : Finset ℕ} {e : ℕ → ℕ} {f : ℤ[X]}
    (hf : ¬ C (p : ℤ) ∣ f) (hdeg : f.natDegree = 0)
    (hv : ∀ i ∈ s, (p : ℤ)^(e i) ∣ f.eval i) : ∑ i ∈ s, e i = 0 := by
  apply sum_eq_zero
  intro i hi
  by_contra he
  have h := (dvd_pow_self (p : ℤ) he).trans (hv i hi)
  apply hf
  rw [eq_C_of_natDegree_eq_zero hdeg] at h ⊢
  rw [eval_C] at h
  exact map_dvd C h

lemma valuation_budget {n p b : ℕ} (hp : p.Prime) (d : ℕ) (f : ℤ[X])
    (hf : ¬ C (p : ℤ) ∣ f) (hdeg : f.natDegree ≤ d)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 n) (e : ℕ → ℕ)
    (hb : ∀ i ∈ s, e i ≤ b) (hv : ∀ i ∈ s, (p : ℤ)^(e i) ∣ f.eval i) :
    (∑ i ∈ s, e i) ≤ d * (n.factorial.factorization p + b) := by
  induction d generalizing f s e with
  | zero =>
    rw [demand_zero hf (Nat.eq_zero_of_le_zero hdeg) hv]
    exact Nat.zero_le _
  | succ d ih =>
    by_cases hx : ∃ i ∈ s, e i ≠ 0
    · obtain ⟨i,hi,hei⟩ := hx
      obtain ⟨j,hj,hmax⟩ := exists_max_image s e ⟨i,hi⟩
      have hpj := (dvd_pow_self (p : ℤ) (show e j ≠ 0 by have := hmax i hi; omega)).trans (hv j hj)
      let g := f /ₘ (X - C (j : ℤ))
      have hdiv : C (f.eval (j : ℤ)) + (X - C (j : ℤ)) * g = f := by
        rw [← modByMonic_X_sub_C_eq_C_eval]
        exact modByMonic_add_div _ _
      have hg : ¬ C (p : ℤ) ∣ g := by
        intro h
        exact hf (hdiv ▸ dvd_add (map_dvd C hpj) (dvd_mul_of_dvd_right h _))
      have hgdeg : g.natDegree ≤ d := by
        rw [show g = f /ₘ (X - C (j : ℤ)) from rfl,natDegree_divByMonic _ (monic_X_sub_C _),
          natDegree_X_sub_C]
        omega
      let a (k : ℕ) := (gap k j).factorization p
      let e' (k : ℕ) := e k - a k
      have hv' (k : ℕ) (hk : k ∈ s.erase j) : (p : ℤ)^(e' k) ∣ g.eval k := by
        obtain ⟨hkne,hks⟩ := mem_erase.mp hk
        have hsub := dvd_sub (hv k hks)
          ((pow_dvd_pow (p : ℤ) (hmax k hks)).trans (hv j hj))
        have he := congrArg (eval (k : ℤ)) hdiv
        rw [eval_add,eval_mul,eval_sub,eval_C,eval_C,eval_X] at he
        rw [← he,add_sub_cancel_left] at hsub
        exact subtract_exponent hp (sub_ne_zero.mpr (by exact_mod_cast hkne)) hsub
      have h' := ih g hg hgdeg (s.erase j) ((erase_subset _ _).trans hs) e'
        (fun k hk => (Nat.sub_le _ _).trans (hb k (mem_erase.mp hk).2)) hv'
      have hsum : (∑ k ∈ s.erase j, e k) ≤
          (∑ k ∈ s.erase j, e' k) + ∑ k ∈ s.erase j, a k := by
        rw [← sum_add_distrib]
        exact sum_le_sum (fun k _ => by unfold e'; omega)
      have ha : (∑ k ∈ s.erase j, a k) ≤ n.factorial.factorization p := gap_cost p hs hj
      rw [← sum_erase_add _ e hj,Nat.succ_mul]
      have := hb j hj
      omega
    push Not at hx
    rw [sum_eq_zero hx]
    exact Nat.zero_le _

end FactorialProfile

/-
## Size and valuation bounds for the product

For the no-root observation compare LaneC976.eval_ne_zero by @koolkao.
We use the Mathlib irreducibility lemma directly.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos976.erdos_976.variants.nagell_ricci.lean#L563-L575 (via LTS Wiki)
-/

namespace FactorialProfile

open Polynomial Finset

noncomputable def value (f : ℤ[X]) (i : ℕ) := (f.eval (i : ℤ)).natAbs

noncomputable def total (f : ℤ[X]) (n : ℕ) := ∏ i ∈ Icc 1 n, value f i

noncomputable def height (f : ℤ[X]) (n : ℕ) :=
  (Icc 1 n).sup (value f)

noncomputable def cost (f : ℤ[X]) := ∑ i ∈ range f.natDegree, (f.coeff i).natAbs

noncomputable def size (f : ℤ[X]) := cost f + f.leadingCoeff.natAbs

variable {f : ℤ[X]} {n i p : ℕ}

lemma link (f : ℤ[X]) (n : ℕ) : Erdos976.F f n = (total f n).maxPrimeFac := by
  have h : (∏ i ∈ Icc 1 n, f.eval (i : ℤ)).natAbs = total f n :=
    map_prod Int.natAbsHom (fun i : ℕ => f.eval (i : ℤ)) _
  rw [Erdos976.F,h]

lemma value_pos (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (i : ℕ) : 0 < value f i :=
  Int.natAbs_pos.mpr (hf.not_isRoot_of_natDegree_ne_one (by omega))

lemma total_pos (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (n : ℕ) : 0 < total f n :=
  prod_pos fun i _ => value_pos hf hd i

lemma value_le_height (f : ℤ[X]) (hi : i ∈ Icc 1 n) : value f i ≤ height f n :=
  le_sup (f := value f) hi

lemma height_pos (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (hn : 1 ≤ n) :
    0 < height f n :=
  (value_pos hf hd 1).trans_le (value_le_height f (mem_Icc.mpr ⟨le_rfl,hn⟩))

lemma height_le (f : ℤ[X]) (n : ℕ) : height f n ≤ size f * n^f.natDegree := by
  apply Finset.sup_le
  intro i hi
  have h := mem_Icc.mp hi
  unfold value size cost
  rw [eval_eq_sum_range,← coeff_natDegree,← sum_range_succ,mul_comm,
    mul_sum]
  apply (Int.natAbs_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  have hle : j ≤ f.natDegree := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,mul_comm]
  exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left h.2 _).trans
    (Nat.pow_le_pow_right (by omega) hle))

lemma height_power (f : ℤ[X]) (hn : size f ≤ n) : height f n ≤ n^(f.natDegree+1) := by
  apply (height_le f n).trans
  rw [pow_succ',mul_comm (size f),mul_comm n]
  exact Nat.mul_le_mul_left _ hn

lemma lower_value (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (hi : 1 ≤ i) :
    (i-cost f)^f.natDegree ≤ value f i := by
  let r := ∑ j ∈ range f.natDegree, f.coeff j * (i : ℤ)^j
  have hr : r.natAbs ≤ cost f * i^(f.natDegree-1) := by
    unfold r cost
    rw [sum_mul]
    apply (Int.natAbs_sum_le _ _).trans
    apply sum_le_sum
    intro j hj
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right hi (by have := mem_range.mp hj; omega)
  have hmain : i^f.natDegree ≤ value f i + r.natAbs := by
    have e : f.leadingCoeff * (i : ℤ)^f.natDegree = f.eval (i : ℤ) + -r := by
      rw [eval_eq_sum_range,sum_range_succ,coeff_natDegree]
      unfold r
      ring
    have h := Int.natAbs_add_le (f.eval (i : ℤ)) (-r)
    rw [← e,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_neg] at h
    have hl := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hf.ne_zero)
    exact (Nat.le_mul_of_pos_left _ hl).trans h
  have hpos : 0 < f.natDegree := by omega
  calc
    _ = (i-cost f) * (i-cost f)^(f.natDegree-1) := by rw [mul_comm,Nat.pow_pred_mul hpos]
    _ ≤ (i-cost f) * i^(f.natDegree-1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    _ ≤ _ := by
      rw [Nat.sub_mul,mul_comm i,Nat.pow_pred_mul hpos]
      omega

lemma factorial_lower (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (n : ℕ) :
    (n-cost f).factorial ^ f.natDegree ≤ total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,prod_Icc_succ_top (by omega)]
    by_cases h : cost f ≤ n
    · rw [Nat.succ_sub h,Nat.factorial_succ,mul_comm,mul_pow]
      have hl := lower_value hf hd (show 1 ≤ n+1 by omega)
      rw [Nat.succ_sub h] at hl
      exact Nat.mul_le_mul ih hl
    rw [show n+1-cost f = 0 by omega]
    simp only [Nat.factorial_zero,one_pow]
    exact Nat.mul_pos (total_pos hf hd n) (value_pos hf hd _)

lemma total_valuation (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (hp : p.Prime)
    (n : ℕ) :
    (total f n).factorization p ≤
      f.natDegree * (n.factorial.factorization p + Nat.log p (height f n)) := by
  have hv (i : ℕ) := (value_pos hf hd i).ne'
  have hC : ¬ C (p : ℤ) ∣ f := by
    intro h
    have hu := isPrimitive_iff_isUnit_of_C_dvd.mp (hf.isPrimitive (by omega)) _ h
    rw [Int.isUnit_iff_natAbs_eq,Int.natAbs_natCast] at hu
    exact hp.ne_one hu
  rw [total,Nat.factorization_prod_apply (fun i _ => hv i)]
  apply valuation_budget hp _ f hC le_rfl _ (Subset.refl _)
  · exact fun j hj => Nat.le_log_of_pow_le hp.one_lt
      ((Nat.le_of_dvd (value_pos hf hd _) (Nat.ordProj_dvd _ _)).trans (value_le_height f hj))
  intro i _
  rw [← Nat.cast_pow,Int.natCast_dvd]
  exact Nat.ordProj_dvd _ _

end FactorialProfile

/-
## Comparing the missing prime product

The largest prime must be at least a constant times n. Our valuation
bound includes d copies of n!, but on primes outside the product's
support those copies are still available. Recover one primorial on
each copy and cancel the factorials before estimating the loss.
-/

namespace FactorialProfile

open Polynomial Finset

variable {f : ℤ[X]} {p n a b : ℕ}

lemma mul_val (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a*b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]

lemma pow_val (a k p : ℕ) :
    (a^k).factorization p = k * a.factorization p := by
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

lemma primorial_val (n p : ℕ) :
    (primorial n).factorization p ≤ n.factorial.factorization p := by
  have h : primorial n ∣ n.factorial := by
    rw [factorial_eq,primorial_eq_prod_primesLE]
    apply prod_dvd_prod_of_subset
    intro i hi
    have hh := Nat.mem_primesLE.mp hi
    exact mem_Icc.mpr ⟨hh.2.pos,hh.1⟩
  exact (Nat.factorization_le_iff_dvd (primorial_ne_zero n) (Nat.factorial_ne_zero n)).mpr h p

lemma factorial_log (hp : p.Prime) (a : ℕ) : a < p^(a.factorial.factorization p + 1) := by
  by_contra! e
  exact Nat.pow_succ_factorization_not_dvd (Nat.factorial_ne_zero a) hp
    (Nat.dvd_factorial (pow_pos hp.pos _) e)

lemma reserve (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (hn : 1 ≤ n) (hs : size f ≤ n)
    (hp : p.Prime) (hv : p ∣ total f n) :
    Nat.log p (height f n) + 1 ≤
      2*(f.natDegree+1) * (n.sqrt.factorial * primorial (Erdos976.F f n)).factorization p := by
  have hle : p ≤ Erdos976.F f n := by
    rw [link]
    exact Nat.le_maxPrimeFac (total_pos hf hd n).ne' hp hv
  have hu := hp.factorization_pos_of_dvd (primorial_ne_zero _)
    (hp.dvd_primorial_iff.mpr hle)
  have he : n.sqrt < p^((n.sqrt.factorial * primorial (Erdos976.F f n)).factorization p) := by
    rw [mul_val (Nat.factorial_ne_zero _) (primorial_ne_zero _)]
    exact (factorial_log hp _).trans_le (Nat.pow_le_pow_right hp.pos (by omega))
  have h' := (Nat.sqrt_lt.mp he)
  apply Nat.log_lt_of_lt_pow (height_pos hf hd hn).ne'
  rw [mul_comm (2 * _),pow_mul]
  have h'' := Nat.pow_lt_pow_left h' (show f.natDegree+1 ≠ 0 by omega)
  rw [← sq,← pow_mul] at h''
  exact (height_power f hs).trans_lt h''

theorem cover_dvd (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (hn : 1 ≤ n) (hs : size f ≤ n) :
    total f n * (primorial n)^f.natDegree ∣
      (n.factorial * (n.sqrt.factorial * primorial (Erdos976.F f n))^(2*(f.natDegree+1)))^f.natDegree := by
  have ht := (total_pos hf hd n).ne'
  have hc := mul_ne_zero (Nat.factorial_ne_zero n.sqrt) (primorial_ne_zero (Erdos976.F f n))
  apply (Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero ht (pow_ne_zero _ (primorial_ne_zero _)))
    (pow_ne_zero _ (mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ hc)))).mp
  intro p hp
  rw [mul_val ht (pow_ne_zero _ (primorial_ne_zero _)),pow_val,pow_val,
    mul_val (Nat.factorial_ne_zero _) (pow_ne_zero _ hc),pow_val]
  by_cases hv : p ∣ total f n
  · have h₁ := reserve hf hd hn hs hp hv
    have h₂ := (squarefree_primorial n).natFactorization_le_one p
    apply (Nat.add_le_add (total_valuation hf hd hp n) le_rfl).trans
    rw [← Nat.left_distrib]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.factorization_eq_zero_of_not_dvd hv,zero_add]
  exact Nat.mul_le_mul_left _ ((primorial_val n p).trans (Nat.le_add_right _ _))

theorem primorial_estimate (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (hn : 1 ≤ n) (hs : size f ≤ n) :
    primorial n ≤ n^cost f * (n^n.sqrt * primorial (Erdos976.F f n))^(2*(f.natDegree+1)) := by
  have hc : cost f ≤ n := (Nat.le_add_right _ _).trans hs
  have he := Nat.le_of_dvd
    (pow_pos (Nat.mul_pos (Nat.factorial_pos _) (pow_pos
      (Nat.mul_pos (Nat.factorial_pos _) (primorial_pos _)) _)) _) (cover_dvd hf hd hn hs)
  have hle := (Nat.mul_le_mul_right _ (factorial_lower hf hd n)).trans he
  rw [← mul_pow,Nat.pow_le_pow_iff_left (show f.natDegree ≠ 0 by omega),
    ← Nat.factorial_mul_descFactorial hc,mul_assoc] at hle
  have hfac := (Nat.factorial_le_pow n.sqrt).trans (Nat.pow_le_pow_left (Nat.sqrt_le_self n) _)
  exact (Nat.le_of_mul_le_mul_left hle (Nat.factorial_pos _)).trans
    (Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ hfac) _))

end FactorialProfile

/-
## An elementary linear lower bound

We use Chebyshev's functions only at n and at the greatest prime.
No information on the distribution of primes in splitting classes
is required for this comparison.
-/

namespace FactorialProfile

open Polynomial Filter Real

variable {f : ℤ[X]} {n : ℕ}

lemma absorb (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A * √(n : ℝ) * log n ≤ (n : ℝ) / 4 := by
  have ht : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := (isLittleO_log_id_atTop.comp_tendsto ht).def
    (show 0 < 1 / (8*A) by positivity)
  filter_upwards [h] with n hn
  simp only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    log_sqrt (Nat.cast_nonneg n)] at hn
  have he : log n / 2 ≤ 1 / (8*A) * √(n : ℝ) := (le_abs_self _).trans hn
  have hu := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*A*√(n : ℝ) by positivity)
  calc
    _ = 2*A*√(n : ℝ) * (log n / 2) := by ring
    _ ≤ _ := hu
    _ = (√(n : ℝ))^2 / 4 := by field_simp; ring
    _ = _ := by rw [sq_sqrt (Nat.cast_nonneg _)]

lemma theta_nat (n : ℕ) : Chebyshev.theta n = log (primorial n) := by
  rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast]

lemma small_log (hn : 2 ≤ n) :
    log ((n : ℝ) + 1) ≤ 2 * (√(n : ℝ) * log n) := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (1 : ℝ) ≤ √(n : ℝ) := one_le_sqrt.mpr (by linarith)
  calc
    _ ≤ log ((n : ℝ)^2) := log_le_log (by positivity) (by nlinarith)
    _ = 2 * log n := by rw [Real.log_pow]; norm_num
    _ ≤ _ := by gcongr; exact le_mul_of_one_le_left (log_natCast_nonneg n) hs

lemma log_upper (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (hn : 2 ≤ n)
    (hs : size f ≤ n) :
    Chebyshev.theta n ≤
      (cost f + 2*((f.natDegree : ℝ)+1)) * (√(n : ℝ) * log n) +
      6 * ((f.natDegree : ℝ)+1) * Erdos976.F f n := by
  have hn' : 1 ≤ n := by omega
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hp : 0 < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
  have hq : 0 < (primorial (Erdos976.F f n) : ℝ) := by exact_mod_cast primorial_pos _
  have h := log_le_log hp (Nat.cast_le.mpr (primorial_estimate hf hd hn' hs))
  push_cast at h
  rw [log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    log_mul (by positivity) hq.ne',Real.log_pow,← theta_nat,← theta_nat] at h
  push_cast at h
  have hs₁ : (n.sqrt : ℝ) ≤ √(n : ℝ) := by
    apply le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have hs₂ : 1 ≤ √(n : ℝ) := one_le_sqrt.mpr (by exact_mod_cast hn')
  have hu : Chebyshev.theta (Erdos976.F f n) ≤ 3 * (Erdos976.F f n : ℝ) := by
    apply (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)).trans
    have hl : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
    exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)
  apply h.trans
  calc
    _ ≤ cost f * (√(n : ℝ) * log n) +
        2*((f.natDegree : ℝ)+1) * (√(n : ℝ) * log n + 3 * Erdos976.F f n) := by
      have := log_natCast_nonneg n
      gcongr
      exact le_mul_of_one_le_left this hs₂
    _ = _ := by ring

theorem linear (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∀ᶠ n : ℕ in atTop, n ≤ 24 * (f.natDegree + 1) * Erdos976.F f n := by
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (size f),
    absorb (cost f + 2*((f.natDegree : ℝ)+1) + 4) (by positivity)] with n hn hs h
  have h₁ : (n : ℝ) * (1/2) ≤ (n : ℝ) * log 2 := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith [Real.log_two_gt_d9]
  have h₂ : (n : ℝ) ≤ 24 * ((f.natDegree : ℝ) + 1) * Erdos976.F f n := by
    linarith only [h, h₁,small_log hn,Chebyshev.theta_ge n,log_upper hf hd hn hs]
  exact_mod_cast h₂

end FactorialProfile

/-
## An inverse factorial comparison and a fixed saturation exponent
-/

namespace FactorialProfile

open Polynomial Filter

variable {f : ℤ[X]} {p n a b : ℕ}

def scale (d : ℕ) := d * (24 * (d+1) + 2*(d+1)*(24*(d+1)+1))

lemma factpow_dvd (m r : ℕ) : m.factorial^r ∣ (r*m).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

lemma primorial_dvd (m : ℕ) : primorial m ∣ m.factorial :=
  (Nat.factorization_le_iff_dvd (primorial_ne_zero _) (Nat.factorial_ne_zero _)).mp
    (primorial_val m)

lemma fits (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (hn : 1 ≤ n) (hs : size f ≤ n) :
    total f n ∣ (f.natDegree * (n + 2*(f.natDegree+1)*(n+Erdos976.F f n))).factorial := by
  have h := dvd_trans (dvd_mul_right (total f n) _) (cover_dvd hf hd hn hs)
  have h₁ := (mul_dvd_mul (Nat.factorial_dvd_factorial (Nat.sqrt_le_self n))
    (primorial_dvd (Erdos976.F f n))).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  have h₂ := (pow_dvd_pow_of_dvd h₁ (2*(f.natDegree+1))).trans (factpow_dvd _ _)
  have h₃ := (mul_dvd_mul_left n.factorial h₂).trans
    (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  exact h.trans ((pow_dvd_pow_of_dvd h₃ _).trans (factpow_dvd _ _))

lemma fits_eventually (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∀ᶠ n : ℕ in atTop, total f n ∣ (scale f.natDegree * Erdos976.F f n).factorial := by
  filter_upwards [linear hf hd, eventually_ge_atTop 1,eventually_ge_atTop (size f)]
    with n hl hn hs
  apply (fits hf hd hn hs).trans
  apply Nat.factorial_dvd_factorial
  calc
    _ ≤ f.natDegree * (24 * (f.natDegree+1) * Erdos976.F f n +
        2*(f.natDegree+1)*(24 * (f.natDegree+1) * Erdos976.F f n + Erdos976.F f n)) := by
      gcongr
    _ = _ := by unfold scale; ring

lemma eventually_large (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    Tendsto (fun n : ℕ => Erdos976.F f n) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [linear hf hd,eventually_ge_atTop (24 * (f.natDegree+1) * b)] with n h h'
  exact Nat.le_of_mul_le_mul_left (h'.trans h) (by positivity)

theorem inverse_factorial (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∀ᶠ n : ℕ in atTop, (total f n ∣ (scale f.natDegree * Erdos976.F f n).factorial) ∧
      ∀ m : ℕ, total f n ∣ m.factorial → Erdos976.F f n ≤ m := by
  filter_upwards [fits_eventually hf hd,(eventually_large hf hd).eventually
    (eventually_gt_atTop 1)] with n hn h
  rw [link] at h ⊢
  exact ⟨by rwa [link] at hn,fun m hm => (Nat.prime_maxPrimeFac_of_one_lt _
    ((Nat.one_lt_maxPrimeFac_iff _).mp h)).dvd_factorial.mp (Nat.maxPrimeFac_dvd.trans hm)⟩

lemma factorial_ratio (hp : p.Prime) (hle : p ≤ n) (u : ℕ) :
    (u*n).factorial.factorization p ≤ 4*u*n.factorial.factorization p := by
  have hv : n / p ≤ n.factorial.factorization p := by
    have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
      (Nat.factorial_ne_zero _)).mpr (Nat.factorial_dvd_factorial (Nat.mul_div_le n p)) p
    rw [Nat.factorization_factorial_mul hp] at h
    omega
  have hq : 1 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hle)
  have h₁ : n ≤ 2*p*(n/p) := by
    have h₂ := Nat.div_add_mod n p
    have h₃ := Nat.mod_lt n hp.pos
    have h₄ := Nat.le_mul_of_pos_right p hq
    nlinarith
  have h₂ : 2*p ≤ 4*(p-1) := by have := hp.two_le; omega
  have h₃ := h₁.trans (Nat.mul_le_mul_right _ h₂)
  apply (Nat.factorization_factorial_le_div_pred hp _).trans
  have hp' : 0 < p-1 := by have := hp.two_le; omega
  apply (Nat.div_le_iff_le_mul_add_pred hp').mpr
  calc
    _ ≤ u * (4 * (p-1) * (n/p)) := Nat.mul_le_mul_left _ h₃
    _ ≤ u * (4 * (p-1) * n.factorial.factorization p) := by gcongr
    _ = (p-1) * (4*u*n.factorial.factorization p) := by ring
    _ ≤ _ := Nat.le_add_right _ _

theorem fixed_exponent (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∀ᶠ n : ℕ in atTop, total f n ∣ (Erdos976.F f n).factorial ^ (4 * scale f.natDegree) := by
  filter_upwards [fits_eventually hf hd] with n h
  have ht := (total_pos hf hd n).ne'
  apply (Nat.factorization_prime_le_iff_dvd ht (pow_ne_zero _ (Nat.factorial_ne_zero _))).mp
  intro p hp
  by_cases hv : p ∣ total f n
  · have hle : p ≤ Erdos976.F f n := by rw [link]; exact Nat.le_maxPrimeFac ht hp hv
    rw [pow_val]
    exact ((Nat.factorization_le_iff_dvd ht
      (Nat.factorial_ne_zero _)).mpr h p).trans (factorial_ratio hp hle _)
  rw [Nat.factorization_eq_zero_of_not_dvd hv]
  exact Nat.zero_le _

end FactorialProfile

/-
## Shared removal of small prime powers

For u ≤ X² dividing u by its gcd with (X!)³ leaves either one or a
single prime above X. This sweep is shared by all n entries.
-/

namespace FactorialProfile

open Polynomial Finset

variable {p u X : ℕ}

def rough (X u : ℕ) := u / Nat.gcd u (X.factorial ^ 3)

lemma rough_dvd (X u : ℕ) : rough X u ∣ u := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

lemma rough_pos (X : ℕ) (hu : 0 < u) : 0 < rough X u :=
  Nat.div_pos (Nat.gcd_le_left _ hu) (Nat.gcd_pos_of_pos_left _ hu)

lemma rough_large (hu : 0 < u) (h : u ≤ X^2) (hp : p.Prime) (hd : p ∣ rough X u) :
    X < p := by
  by_contra! e
  have he := hp.factorization_pos_of_dvd (Nat.factorial_ne_zero _) (hp.dvd_factorial.mpr e)
  have he' : u.factorization p < (X.factorial.factorization p + 1) * 2 := by
    have hlt := h.trans_lt (Nat.pow_lt_pow_left (factorial_log hp X) (by decide : 2 ≠ 0))
    rw [← pow_mul] at hlt
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp
      ((Nat.le_of_dvd hu (Nat.ordProj_dvd u p)).trans_lt hlt)
  have hdiv := hp.factorization_pos_of_dvd (rough_pos X hu).ne' hd
  rw [rough, Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd hu.ne' (pow_ne_zero _ (Nat.factorial_ne_zero _)),Finsupp.inf_apply,
    pow_val] at hdiv
  omega

lemma rough_shape (hu : 0 < u) (h : u ≤ X^2) :
    rough X u = 1 ∨ ((rough X u).Prime ∧ X < rough X u) := by
  by_cases e : rough X u = 1
  · exact Or.inl e
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd e
  have hxp := rough_large hu h hp hp'
  obtain ⟨a,ha⟩ := hp'
  have ea : a = 1 := by
    by_contra he
    obtain ⟨q,hq,hqa⟩ := Nat.exists_prime_and_dvd he
    have hq' : q ∣ rough X u := ha.symm ▸ dvd_mul_of_dvd_right hqa p
    have hxq := rough_large hu h hq hq'
    have hdiv : p*q ∣ u :=
      dvd_trans (show p*q ∣ rough X u by rw [ha]; exact mul_dvd_mul_left p hqa) (rough_dvd X u)
    rw [sq] at h
    exact (Nat.mul_lt_mul_of_lt_of_lt hxp hxq).not_ge ((Nat.le_of_dvd hu hdiv).trans h)
  rw [ea,mul_one] at ha
  exact Or.inr (ha.symm ▸ And.intro hp hxp)

lemma survives (hp : p.Prime) (h : X < p) (hd : p ∣ u) : p ∣ rough X u := by
  have hn : ¬ p ∣ Nat.gcd u (X.factorial^3) := by
    intro hv
    exact h.not_ge (hp.dvd_factorial.mp (hp.dvd_of_dvd_pow (hv.trans (Nat.gcd_dvd_right _ _))))
  apply (hp.coprime_iff_not_dvd.mpr hn).dvd_of_dvd_mul_left
  rwa [rough,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

noncomputable def largestRough (f : ℤ[X]) (n X : ℕ) :=
  (Icc 1 n).sup fun i => rough X (value f i)

lemma rough_split {f : ℤ[X]} {n : ℕ} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (hX : height f n ≤ X^2) (hP : 1 < Erdos976.F f n) :
    (Erdos976.F f n ≤ X ∧ largestRough f n X ≤ 1) ∨
      (X < Erdos976.F f n ∧ largestRough f n X = Erdos976.F f n) := by
  rw [link] at hP ⊢
  have hpos := total_pos hf hd n
  have hp := Nat.prime_maxPrimeFac_of_one_lt _ ((Nat.one_lt_maxPrimeFac_iff _).mp hP)
  have aux (i : ℕ) (hi : i ∈ Icc 1 n) :
      rough X (value f i) = 1 ∨ (X < rough X (value f i) ∧
        rough X (value f i) ≤ (total f n).maxPrimeFac) := by
    rcases rough_shape (value_pos hf hd i) ((value_le_height f hi).trans hX) with e|⟨h₁,h₂⟩
    · exact Or.inl e
    exact Or.inr ⟨h₂,Nat.le_maxPrimeFac hpos.ne' h₁
      ((rough_dvd _ _).trans (dvd_prod_of_mem (value f) hi))⟩
  by_cases e : (total f n).maxPrimeFac ≤ X
  · refine Or.inl ⟨e, Finset.sup_le ?_⟩
    exact fun i hi => by have := aux i hi; omega
  refine Or.inr ⟨lt_of_not_ge e,le_antisymm (Finset.sup_le ?_) ?_⟩
  · exact fun i hi => by have := aux i hi; omega
  have hv : (total f n).maxPrimeFac ∣ ∏ i ∈ Icc 1 n, value f i := Nat.maxPrimeFac_dvd
  obtain ⟨i,hi,hdiv⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hv
  exact (Nat.le_of_dvd (rough_pos _ (value_pos hf hd i))
    (survives hp (lt_of_not_ge e) hdiv)).trans
    (le_sup (f := fun j => rough X (value f j)) hi)

end FactorialProfile

/-
## Recovering the transition from normalized gcd means

For M positive and P a prime factor, suppose that M divides (P!)^A.
Put h(j) = 1 − (gcd(M,(j!)^A)/M)². Before P, even a single missing
factor P makes the quotient at most 1/P. From P on, h vanishes.
An initial sum at equally spaced points narrows down the integration range.
The second sum has absolute error at most 1/P.
-/

namespace FactorialProfile

open Finset

variable {M P A K u : ℕ}

noncomputable def defect (M A t : ℕ) : ℝ :=
  1 - ((Nat.gcd M (t.factorial ^ A) : ℝ) / M)^2

noncomputable def coarse (M A K : ℕ) : ℝ :=
  ∑ j ∈ range K, defect M A (j*K)

noncomputable def blockIndex (M A K : ℕ) := ⌈coarse M A K⌉₊ - 1

noncomputable def start (M A K : ℕ) := blockIndex M A K * K

noncomputable def refineArea (M A K : ℕ) : ℝ :=
  let T := start M A K
  T + ∑ j ∈ range K, defect M A (T+j)

lemma defect_zero (hM : 0 < M) (h : M ∣ P.factorial^A) (hu : P ≤ u) :
    defect M A u = 0 := by
  have hd := h.trans (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial hu) A)
  have h' : (M : ℝ) ≠ 0 := by positivity
  simp [defect,Nat.gcd_eq_left hd,h']

lemma defect_bounds (hM : 0 < M) (hp : P.Prime) (hd : P ∣ M) (hu : u < P) (A : ℕ) :
    1 - (1/(P : ℝ))^2 ≤ defect M A u ∧ defect M A u ≤ 1 := by
  have hno : ¬ P ∣ Nat.gcd M (u.factorial^A) := by
    intro h
    exact hu.not_ge (hp.dvd_factorial.mp (hp.dvd_of_dvd_pow
      (h.trans (Nat.gcd_dvd_right _ _))))
  have h := Nat.le_of_dvd hM ((hp.coprime_iff_not_dvd.mpr hno).mul_dvd_of_dvd_of_dvd
    hd (Nat.gcd_dvd_left _ _))
  have hm : (0 : ℝ) < M := by positivity
  have hp' : (0 : ℝ) < P := by exact_mod_cast hp.pos
  have hr : (Nat.gcd M (u.factorial^A) : ℝ) / M ≤ 1 / (P : ℝ) := by
    rw [div_le_div_iff₀ hm hp',mul_comm,one_mul]
    exact_mod_cast h
  unfold defect
  exact ⟨sub_le_sub_left (pow_le_pow_left₀ (by positivity) hr 2) _,
    sub_le_self _ (sq_nonneg _)⟩

lemma partial_area (hM : 0 < M) (hp : P.Prime) (hd : P ∣ M)
    (h : M ∣ P.factorial^A) (w : ℕ → ℝ) (t : ℕ → ℕ)
    (hw : ∀ j, 0 ≤ w j) {r l : ℕ} (hr : r ≤ l)
    (ht : ∀ j, t j < P ↔ j < r) :
    ((∑ j ∈ range r, w j) * (1 - (1/(P : ℝ))^2) ≤
      ∑ j ∈ range l, w j * defect M A (t j)) ∧
    ((∑ j ∈ range l, w j * defect M A (t j)) ≤ ∑ j ∈ range r, w j) := by
  have e : ∑ j ∈ range r, w j * defect M A (t j) =
      ∑ j ∈ range l, w j * defect M A (t j) := by
    apply sum_subset (range_mono hr)
    intro j _ hj
    have hle : P ≤ t j := le_of_not_gt (fun e => hj (mem_range.mpr ((ht j).mp e)))
    rw [defect_zero hM h hle,mul_zero]
  rw [← e,sum_mul]
  constructor
  · exact sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (defect_bounds hM hp hd ((ht j).mpr (mem_range.mp hj)) A).1 (hw j)
  exact sum_le_sum fun j hj =>
    mul_le_of_le_one_right (hw j) (defect_bounds hM hp hd ((ht j).mpr (mem_range.mp hj)) A).2


lemma block_index (hM : 0 < M) (hp : P.Prime) (hd : P ∣ M)
    (h : M ∣ P.factorial^A) (hK : P ≤ K^2) :
    blockIndex M A K = (P-1)/K := by
  have hp' := hp.pos
  have hk : 0 < K := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e] at hK
    simp at hK
    omega
  let r := (P-1)/K + 1
  have hr : r ≤ K := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [← sq]; omega)
  have he (j : ℕ) : j*K < P ↔ j < r := by
    have e : j*K < P ↔ j*K ≤ P-1 := by omega
    rw [e,← Nat.le_div_iff_mul_le hk]
    unfold r
    omega
  have hg := partial_area hM hp hd h (fun _ => 1) (fun j => j*K)
    (fun _ => zero_le_one) hr he
  simp only [sum_const, card_range,nsmul_eq_mul,mul_one,one_mul] at hg
  change (r : ℝ) * (1 - (1/(P : ℝ))^2) ≤ coarse M A K ∧ coarse M A K ≤ r at hg
  have hm : r ≤ P := by
    have := Nat.div_le_self (P-1) K
    unfold r
    omega
  have hpR : (1 : ℝ) < P := by exact_mod_cast hp.one_lt
  have hpos : (0 : ℝ) < P := by linarith
  have hr' : (r : ℝ) * (1/(P : ℝ))^2 < 1 := by
    have hmp : (r : ℝ) ≤ P := by exact_mod_cast hm
    field_simp
    nlinarith
  have e : ⌈coarse M A K⌉₊ = r := by
    apply (Nat.ceil_eq_iff (show r ≠ 0 from Nat.succ_ne_zero _)).mpr
    refine ⟨?_,hg.2⟩
    rw [Nat.cast_sub (show 1 ≤ r from Nat.succ_pos _),Nat.cast_one]
    linarith
  rw [blockIndex,e]
  exact Nat.add_sub_cancel _ _

lemma start_range (hM : 0 < M) (hp : P.Prime) (hd : P ∣ M)
    (h : M ∣ P.factorial^A) (hK : P ≤ K^2) :
    start M A K ≤ P ∧ P ≤ start M A K + K := by
  rw [start,block_index hM hp hd h hK]
  have hp' := hp.pos
  have hk : 0 < K := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e] at hK
    simp at hK
    omega
  have hl := Nat.div_mul_le_self (P-1) K
  have hu := Nat.lt_mul_div_succ (P-1) hk
  rw [mul_add,mul_one,mul_comm K] at hu
  omega

end FactorialProfile

/-
## Error and arithmetic work in the two passes

Choose K = floor(H^(1/4)) + 1. Both passes have K terms.
Together with the n rough cofactors this gives n+2K gcd inputs.
This counts gcd evaluations only, without charging for arithmetic on
their arguments. All factorial arguments are at most K².
-/

namespace FactorialProfile

open Polynomial Finset Filter Asymptotics

variable {M P A K : ℕ} {f : ℤ[X]}

lemma area_bounds (hM : 0 < M) (hp : P.Prime) (hd : P ∣ M)
    (h : M ∣ P.factorial^A) (hK : P ≤ K^2) :
    (P : ℝ) - 1/P ≤ refineArea M A K ∧ refineArea M A K ≤ P := by
  let T := start M A K
  obtain ⟨hl,hu⟩ : T ≤ P ∧ P ≤ T + K := start_range hM hp hd h hK
  have hg := partial_area hM hp hd h (fun _ => 1) (fun j => T+j)
    (fun j => zero_le_one) (show P-T ≤ K by omega) (fun j => by omega)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,one_mul,Nat.cast_sub hl] at hg
  have hp' : 0 < (P : ℝ) := by exact_mod_cast hp.pos
  have he : (P : ℝ) * (1/(P : ℝ))^2 = 1/P := by field_simp
  have ht : 0 ≤ (T : ℝ) * (1/(P : ℝ))^2 := by positivity
  change (P : ℝ) - 1/P ≤ T + (∑ j ∈ range K, defect M A (T+j)) ∧
    (T : ℝ) + (∑ j ∈ range K, defect M A (T+j)) ≤ P
  constructor <;> linarith

def width (H : ℕ) : ℕ := H.sqrt.sqrt + 1

lemma width_bounds (H : ℕ) :
    (width H - 1)^4 ≤ H ∧ H < ((width H)^2)^2 := by
  have he (k : ℕ) : k^4 = (k^2)^2 := by ring
  unfold width
  rw [Nat.add_sub_cancel,he]
  constructor
  · have h₁ : H.sqrt.sqrt ^ 2 ≤ H.sqrt := by rw [sq]; exact Nat.sqrt_le _
    exact (Nat.pow_le_pow_left h₁ _).trans (by rw [sq]; exact Nat.sqrt_le _)
  have h₁ : H.sqrt < (H.sqrt.sqrt+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  rw [sq ((H.sqrt.sqrt + 1)^2)]
  exact Nat.sqrt_lt.mp h₁

lemma last_sample (hM : 0 < M) (hp : P.Prime) (hd : P ∣ M)
    (h : M ∣ P.factorial^A) (hK : P ≤ K^2) {j : ℕ} (hj : j ∈ range K) :
    start M A K + j < K^2 := by
  rw [start,block_index hM hp hd h hK]
  have hj' := mem_range.mp hj
  have hp' := hp.pos
  have hl : (P-1)/K < K := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← sq]; omega)
  calc
    _ < ((P-1)/K + 1)*K := by rw [add_mul,one_mul]; omega
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ hl

noncomputable def estimate (f : ℤ[X]) (n : ℕ) : ℝ :=
  let K := width (height f n)
  let R := largestRough f n (K^2)
  if 1 < R then (R : ℝ) else refineArea (total f n) (4 * scale f.natDegree) K

theorem accuracy (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∀ᶠ n : ℕ in atTop, (Erdos976.F f n : ℝ) - 1/Erdos976.F f n ≤ estimate f n ∧
      estimate f n ≤ Erdos976.F f n := by
  filter_upwards [fixed_exponent hf hd,(eventually_large hf hd).eventually (eventually_gt_atTop 1)]
    with n hs h
  have hp : (Erdos976.F f n).Prime := by
    rw [link] at h ⊢
    exact Nat.prime_maxPrimeFac_of_one_lt _ ((Nat.one_lt_maxPrimeFac_iff _).mp h)
  have hv : Erdos976.F f n ∣ total f n := by rw [link]; exact Nat.maxPrimeFac_dvd
  have hw := (width_bounds (height f n)).2
  rcases rough_split hf hd hw.le h with ⟨hle,hr⟩|⟨_,hr⟩
  · simp only [estimate,if_neg (not_lt.mpr hr)]
    exact area_bounds (total_pos hf hd n) hp hv hs hle
  simp only [estimate,hr,if_pos h]
  exact ⟨sub_le_self _ (by positivity),le_rfl⟩

theorem recover (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∀ᶠ n : ℕ in atTop, ⌈estimate f n⌉₊ = Erdos976.F f n := by
  filter_upwards [accuracy hf hd,(eventually_large hf hd).eventually (eventually_gt_atTop 1)]
    with n hn h
  change 1 < Erdos976.F f n at h
  have h' : (1 : ℝ) < Erdos976.F f n := by exact_mod_cast h
  apply (Nat.ceil_eq_iff (by omega)).mpr
  refine ⟨?_,hn.2⟩
  rw [Nat.cast_sub (by omega),Nat.cast_one]
  apply lt_of_lt_of_le _ hn.1
  exact sub_lt_sub_left ((div_lt_one (by linarith : 0 < (Erdos976.F f n : ℝ))).mpr h') _

end FactorialProfile

/-
## A single sequence of factorial residues

Use the same modulus M even for all individual rough cofactors.
The recurrence for factMod can be tabulated in increasing order.
The two sums and the ceiling in the formula only involve rationals.
-/

namespace FactorialProfile

open Polynomial Finset Filter Asymptotics Topology

def factMod (M : ℕ) : ℕ → ℕ
  | 0 => 1 % M
  | t+1 => (t+1) * factMod M t % M

lemma factMod_eq (M t : ℕ) : factMod M t = t.factorial % M := by
  induction t with
  | zero => rfl
  | succ t ih => rw [factMod,ih,Nat.mul_mod_mod,Nat.factorial_succ]

lemma same_gcd {M u : ℕ} (h : u ∣ M) (A t : ℕ) :
    Nat.gcd u ((factMod M t)^A % M) = Nat.gcd u (t.factorial^A) := by
  rw [factMod_eq,← Nat.pow_mod,Nat.gcd_comm,Nat.gcd_comm u]
  exact ((Nat.mod_modEq _ _).of_dvd h).gcd_eq

noncomputable def evaluation (f : ℤ[X]) (n : ℕ) : ℝ :=
  let M := total f n
  let K := width (height f n)
  let A := 4 * scale f.natDegree
  let C := (factMod M (K^2))^3 % M
  let R := (Icc 1 n).sup fun i => value f i / Nat.gcd (value f i) C
  let h (t : ℕ) := 1 - ((Nat.gcd M ((factMod M t)^A % M) : ℝ) / M)^2
  let U := ∑ j ∈ range K, h (j*K)
  let T := (⌈U⌉₊ - 1) * K
  if 1 < R then (R : ℝ) else T + ∑ j ∈ range K, h (T+j)

lemma evaluation_eq (f : ℤ[X]) (n : ℕ) : evaluation f n = estimate f n := by
  let K := width (height f n)
  let M := total f n
  have e : ((Icc 1 n).sup fun i =>
      value f i / Nat.gcd (value f i) ((factMod M (K^2))^3 % M)) = largestRough f n (K^2) := by
    apply Finset.sup_congr rfl
    intro i hi
    have hd : value f i ∣ M := dvd_prod_of_mem (value f) hi
    rw [same_gcd hd]
    rfl
  unfold evaluation
  dsimp only
  rw [e]
  simp only [same_gcd (dvd_refl (total f n)),estimate,refineArea,start,blockIndex,coarse,defect,K]

theorem exact_eventually {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∀ᶠ n : ℕ in atTop, ⌈evaluation f n⌉₊ = Erdos976.F f n := by
  simpa only [evaluation_eq] using
    (show ∀ᶠ n : ℕ in atTop, ⌈estimate f n⌉₊ = Erdos976.F f n from recover hf hd)

theorem equivalent {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    (fun n => (Erdos976.F f n : ℝ)) ~[atTop] evaluation f := by
  have ht : Tendsto (fun n => (Erdos976.F f n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (eventually_large hf hd)
  have hl : Tendsto (fun n => 1 - (1/(Erdos976.F f n : ℝ))^2) atTop (𝓝 1) := by
    simpa using ((ht.const_div_atTop 1).pow 2).const_sub 1
  apply IsEquivalent.symm
  apply isEquivalent_of_tendsto_one
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [accuracy hf hd,ht.eventually (eventually_gt_atTop 0)] with n hn hp
    change 0 < (Erdos976.F f n : ℝ) at hp
    change 1 - (1/(Erdos976.F f n : ℝ))^2 ≤ evaluation f n / Erdos976.F f n
    rw [evaluation_eq,le_div_iff₀ hp]
    exact le_trans (le_of_eq (by field_simp)) hn.1
  filter_upwards [accuracy hf hd,ht.eventually (eventually_gt_atTop 0)] with n hn hp
  change evaluation f n / (Erdos976.F f n : ℝ) ≤ 1
  rw [evaluation_eq]
  exact (div_le_one hp).mpr hn.2

end FactorialProfile

/-
## Multipoint evaluation over a ring

A Pollard–Strassen block product supplies all the factorials at multiples
of K in a single batch. The remainders here use monic divisors, so no
inverses of point differences are needed, even when the modulus is composite.
-/

namespace FactorialProfile

open Polynomial Finset

variable {R : Type} [CommRing R]

noncomputable def node (x : ℕ → R) (s r : ℕ) : R[X] :=
  ∏ i ∈ range (2^r), (X - C (x (s+i)))

lemma node_monic (x : ℕ → R) (s r : ℕ) : (node x s r).Monic :=
  monic_prod_X_sub_C (fun i => x (s+i)) _

lemma node_degree [Nontrivial R] (x : ℕ → R) (s r : ℕ) :
    (node x s r).natDegree = 2^r := by
  unfold node
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

lemma node_split (x : ℕ → R) (s r : ℕ) :
    node x s (r+1) = node x s r * node x (s+2^r) r := by
  simp only [node,pow_succ,mul_two,prod_range_add,add_assoc]

lemma stays (x : ℕ → R) (s r : ℕ) (f : R[X]) {j : ℕ} (hj : j < 2^r) :
    (f %ₘ node x s r).eval (x (s+j)) = f.eval (x (s+j)) := by
  have he : (node x s r).eval (x (s+j)) = 0 := by
    rw [node,eval_prod]
    exact prod_eq_zero (mem_range.mpr hj) (by simp)
  have h := congrArg (eval (x (s+j))) (modByMonic_add_div f (node x s r))
  rwa [eval_add,eval_mul,he,zero_mul,add_zero] at h

noncomputable def tree (x : ℕ → R) : ℕ → ℕ → R[X] → List R
  | 0,s,f => [f.eval (x s)]
  | r+1,s,f =>
    tree x r s (f %ₘ node x s r) ++ tree x r (s+2^r) (f %ₘ node x (s+2^r) r)

lemma tree_eq (x : ℕ → R) (r s : ℕ) (f : R[X]) :
    tree x r s f = (List.range (2^r)).map fun j => f.eval (x (s+j)) := by
  induction r generalizing s f with
  | zero => simp [tree]
  | succ r ih =>
    rw [tree,ih,ih,pow_succ,mul_two,List.range_add,List.map_append,List.map_map]
    congr 1
    · exact List.map_congr_left (fun j hj => stays x s r f (List.mem_range.mp hj))
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply,← add_assoc]
    exact stays _ _ _ _ (List.mem_range.mp hj)

noncomputable def rising (R : Type) [CommRing R] (K : ℕ) : R[X] :=
  ∏ j ∈ range K, (X + C ((j+1 : ℕ) : R))

lemma rising_degree [Nontrivial R] (K : ℕ) :
    (rising R K).natDegree = K := by
  unfold rising
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C,sum_const,card_range,smul_eq_mul,mul_one]

lemma rising_eval (n K : ℕ) :
    (n.factorial : R) * (rising R K).eval (n : R) = ((n+K).factorial : R) := by
  rw [rising,eval_prod,Nat.factorial_eq_prod_range_add_one,
    Nat.factorial_eq_prod_range_add_one,prod_range_add,Nat.cast_mul]
  congr 1
  rw [Nat.cast_prod]
  apply prod_congr rfl
  intro j _
  simp [add_assoc]

def depth (K : ℕ) := Nat.log 2 K + 1

lemma padding {K : ℕ} (h : 0 < K) : K < 2^depth K ∧ 2^depth K ≤ 2*K := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide) _,?_⟩
  rw [depth,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 h.ne')

noncomputable def blocks (M K : ℕ) : List (ZMod M) :=
  tree (fun j => ((j*K : ℕ) : ZMod M)) (depth K) 0 (rising (ZMod M) K)

lemma block_prefix {K : ℕ} (M : ℕ) (hK : 0 < K) (i : ℕ) (hi : i ≤ K) :
    ((blocks M K).take i).prod = ((i*K).factorial : ZMod M) := by
  rw [blocks,tree_eq,← List.map_take,List.take_range,min_eq_left (hi.trans (padding hK).1.le)]
  clear hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.prod_append,ih,List.map_singleton,
      List.prod_singleton,zero_add,Nat.succ_mul]
    exact rising_eval (i*K) K

theorem grid_residue {K i : ℕ} (M : ℕ) (hK : 0 < K) (hi : i ≤ K) :
    (((blocks M K).take i).prod).val = factMod M (i*K) := by
  rw [block_prefix M hK i hi,ZMod.val_natCast,factMod_eq]

theorem cell_residue {K i : ℕ} (M : ℕ) (hK : 0 < K) (hi : i ≤ K) (j : ℕ) :
    (((blocks M K).take i).prod *
      ∏ l ∈ range j, ((i*K+l+1 : ℕ) : ZMod M)).val = factMod M (i*K+j) := by
  rw [block_prefix M hK i hi,factMod_eq,← ZMod.val_natCast,
    Nat.factorial_eq_prod_range_add_one,Nat.factorial_eq_prod_range_add_one,
    prod_range_add,Nat.cast_mul,Nat.cast_prod,Nat.cast_prod]

end FactorialProfile

/-
## The complete block formula

Prefix products from one list supply the K grid values. For the second
sum the starting prefix is fixed, and the new product is extended one
factor at a time. For both passes the displayed gcd arguments can be
formed by modular powering.
-/

namespace FactorialProfile

open Polynomial Finset Asymptotics Filter

noncomputable def meanLoss (M A v : ℕ) : ℝ :=
  1 - ((Nat.gcd M (v^A % M) : ℝ) / M)^2

noncomputable def gridTotal (M A K : ℕ) :=
  ∑ j ∈ range K, meanLoss M A (((blocks M K).take j).prod).val

noncomputable def blockFormula (f : ℤ[X]) (n : ℕ) : ℝ :=
  let M := total f n
  let K := width (height f n)
  let A := 4 * scale f.natDegree
  let B := blocks M K
  let C := (((B.take K).prod).val)^3 % M
  let R := (Icc 1 n).sup fun i => value f i / Nat.gcd (value f i) C
  let I := ⌈gridTotal M A K⌉₊ - 1
  if 1 < R then (R : ℝ) else
    ((I*K : ℕ) : ℝ) + ∑ j ∈ range K,
      meanLoss M A ((B.take I).prod * ∏ l ∈ range j, ((I*K+l+1 : ℕ) : ZMod M)).val

lemma gridTotal_le (M A K : ℕ) : ⌈gridTotal M A K⌉₊ ≤ K := by
  apply Nat.ceil_le.mpr
  calc
    _ ≤ ∑ _j ∈ range K, (1 : ℝ) := by
      apply sum_le_sum
      intro j hj
      exact sub_le_self _ (sq_nonneg _)
    _ = _ := by simp

lemma gridTotal_eq (M A : ℕ) {K : ℕ} (hK : 0 < K) :
    gridTotal M A K = ∑ j ∈ range K, meanLoss M A (factMod M (j*K)) := by
  apply sum_congr rfl
  intro j hj
  rw [grid_residue M hK (mem_range.mp hj).le]

lemma blockFormula_eq (f : ℤ[X]) (n : ℕ) : blockFormula f n = evaluation f n := by
  let M := total f n
  let K := width (height f n)
  let A := 4 * scale f.natDegree
  let I := ⌈gridTotal M A K⌉₊ - 1
  have hk : 0 < K := Nat.succ_pos _
  have hi : I ≤ K := (Nat.sub_le _ _).trans (gridTotal_le _ _ _)
  have he : (((blocks M K).take K).prod).val = factMod M (K^2) := by
    rw [sq,grid_residue M hk le_rfl]
  have hh : (∑ j ∈ range K, meanLoss M A
      (((blocks M K).take I).prod * ∏ l ∈ range j, ((I*K+l+1 : ℕ) : ZMod M)).val) =
      ∑ j ∈ range K, meanLoss M A (factMod M (I*K+j)) := by
    apply sum_congr rfl
    intro j _
    rw [cell_residue M hk hi]
  unfold blockFormula
  dsimp only
  rw [he,hh]
  unfold I
  rw [gridTotal_eq M A hk]
  rfl

theorem growth {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    (fun n => (Erdos976.F f n : ℝ)) ~[atTop] blockFormula f := by
  have he : blockFormula f = evaluation f := funext (blockFormula_eq f)
  rw [he]
  exact equivalent hf hd

theorem rounded {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∀ᶠ n : ℕ in atTop, ⌈blockFormula f n⌉₊ = Erdos976.F f n := by
  filter_upwards [exact_eventually hf hd] with n hn
  rwa [blockFormula_eq]

end FactorialProfile


open Polynomial in
noncomputable def OMA.answer : ℤ[X] → ℕ → ℝ := FactorialProfile.blockFormula

theorem OMA.solution : Erdos976.erdos_976.answer = OMA.answer →
    type_of% @Erdos976.erdos_976 := by
  intro h
  rw [h]
  intro f hf hd
  exact (FactorialProfile.growth hf hd).isTheta
