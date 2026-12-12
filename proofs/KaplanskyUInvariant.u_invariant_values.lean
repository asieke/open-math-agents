import FormalConjectures.Paper.KaplanskyUInvariant

/-!
# An arithmetic spectrum for the u-invariant

For each n form the following explicit sequence of sparse integer matrices A(n,k).
Take the first k rows of the sequence defined by number, rule, word and Rule.entry.
Columns are finite multisets of natural numbers, with the empty one always present.
Each row has at most three nonzero positions and every entry belongs to
{−2,−1,0,1,2}. The matrix has at most 3k+1 columns.
Let e be the coordinate row of the empty multiset.

The answer consists of n for which appending e strictly increases the rational
rank of A(n,k) for every k. The Boolean function check performs the finite test by
rational orthogonal elimination. It uses natural-number labels and arithmetic,
with no fields to construct or enumerate. The universal quantifier over k is
essential to the form of this answer. It gives a finite certificate for each
excluded n, with no asserted stopping bound. This does not decide the individual
open cases 13 and 15 or give a terminating membership algorithm.

For a small example, at n = 0 the first eight rows combine with coefficients
1,−1,−1,−1,−1,1,−1,1 to give e. The computation amounts to eliminating the
intermediate labels in the equations x² = 0 and xy = 1. In the other
direction every positive instance passes all tests, including at all
stages after the specially ordered first eight rows.

The proof has three parts.

1. Every attainable value has a characteristic-zero realization. In odd
characteristic pass to the perfect closure, then take Witt vectors and
repeatedly adjoin a square root of the uniformizer. At every stage a chosen
anisotropic residue form remains anisotropic. Every form in the next dimension
becomes isotropic after one step. The fraction fields give a directed union.
The proof uses only explicit factorization and square roots of principal units.

2. Label ring operations, coefficients and isotropic vectors by natural numbers.
A companion functional normalizes each isotropic vector. Convert all identities
to sparse equations of degree at most two over the rationals. A proper ideal
of relations produces a countable characteristic-zero field with the required
u-invariant by taking the labelled values inside a maximal quotient.

3. The matrix rows are coefficient vectors of monomial multiples. Their rational
span is exactly the ideal of relations. Theorem finite_obstruction gives integral
coefficients expressing a positive multiple of e whenever n is excluded. Theorem
countable_realization gives the converse field construction.

The diagonalization and direct-limit arguments adapt the accepted proof for
even dimensions, with source links at the relevant lemmas. For background on
quadratic forms over valuation rings see Elman, Karpenko and Merkurjev,
The Algebraic and Geometric Theory of Quadratic Forms, section 38.
-/

/-
## Diagonals

Diagonalization and extension by zero below adapt the direct-limit argument in
https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/KaplanskyUInvariant.u_invariant_values.variants.even.lean
(via LTS Wiki), which credits Open Math Agents PR 9836.
-/

noncomputable section
namespace RamifiedSpectrum

open QuadraticMap QuadraticForm

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

def evalD (a x : Fin n → R) : R := ∑ i, a i * x i ^ 2

def SplitD (a : Fin n → R) : Prop := ∃ x : Fin n → R, x ≠ 0 ∧ evalD a x = 0

def Rigid (a : Fin n → R) : Prop := ∀ x, evalD a x = 0 → x = 0

def AtLevel (F : Type) [Field F] (n : ℕ) : Prop :=
  (∃ a : Fin n → F, Rigid a) ∧ ∀ a : Fin (n+1) → F, SplitD a

lemma not_rigid_iff {a : Fin n → R} : ¬ Rigid a ↔ SplitD a := by
  constructor
  · intro hn
    by_contra h
    exact hn fun x hx => Classical.byContradiction fun nz => h ⟨x, nz, hx⟩
  · rintro ⟨x, nz, hx⟩ ha
    exact nz (ha x hx)

lemma Rigid.ne_zero [Nontrivial R] {a : Fin n → R} (ha : Rigid a) (j : Fin n) :
    a j ≠ 0 := by
  intro h
  let x : Fin n → R := fun i => if i = j then 1 else 0
  have he : evalD a x = 0 := Finset.sum_eq_zero fun i _ => by
    by_cases hi : i = j
    · simp [hi, h, x]
    · simp [hi, x]
  simpa [x] using congrFun (ha x he) j

lemma eval_map (f : R →+* S) (a x : Fin n → R) :
    f (evalD a x) = evalD (fun i => f (a i)) (fun i => f (x i)) := by
  simp only [evalD, map_sum, map_mul, map_pow]

lemma SplitD.map (f : R →+* S) (hf : Function.Injective f)
    {a : Fin n → R} (h : SplitD a) : SplitD (fun i => f (a i)) := by
  obtain ⟨x, hx, he⟩ := h
  refine ⟨fun i => f (x i), fun e => hx ?_, by rw [← eval_map, he, map_zero]⟩
  funext i
  apply hf
  simpa using congrFun e i

lemma SplitD.mul_square [IsDomain R] {a : Fin n → R} {b : Fin n → R}
    (hb : ∀ i, b i ≠ 0) (h : SplitD (fun i => a i * b i ^ 2)) :
    SplitD a := by
  obtain ⟨x, hx, h⟩ := h
  refine ⟨fun i => b i * x i, fun e => hx ?_, ?_⟩
  · funext i
    exact (mul_eq_zero.mp (congrFun e i)).resolve_left (hb i)
  · simpa only [evalD, mul_pow, mul_assoc] using h

variable {F : Type} [Field F]

lemma SplitD.change {a : Fin n → F} (b : Fin n → F)
    (hb : ∀ i, b i ≠ 0) (h : SplitD a) : SplitD (fun i => a i * b i ^ 2) := by
  refine SplitD.mul_square (b := fun i => (b i)⁻¹) (fun i => inv_ne_zero (hb i)) ?_
  simpa only [mul_assoc, ← mul_pow, mul_inv_cancel₀ (hb _), one_pow, mul_one] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/KaplanskyUInvariant.u_invariant_values.variants.even.lean#L1986-L2012 (via LTS Wiki)
lemma mem_iff [NeZero (2 : F)] :
    n ∈ anisotropicDims F ↔ ∃ a : Fin n → F, Rigid a := by
  rw [mem_anisotropicDims_iff]
  constructor
  · rintro ⟨Q, hQ⟩
    let := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
    obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
    have hW : (weightedSumSquares F w).Anisotropic := by
      intro v hv
      have he : Q (e.symm v) = 0 := by
        rw [← e.map_app (e.symm v)]
        simpa using hv
      simpa using hQ _ he
    have hm : Module.finrank F (Fin n → F) = n := by simp
    generalize Module.finrank F (Fin n → F) = N at w hW hm
    subst N
    refine ⟨w, fun x hx => hW _ ?_⟩
    simpa only [weightedSumSquares_apply, smul_eq_mul, evalD, pow_two] using hx
  · rintro ⟨a, ha⟩
    refine ⟨weightedSumSquares F a, fun x hx => ha _ ?_⟩
    simpa only [weightedSumSquares_apply, smul_eq_mul, evalD, pow_two] using hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/KaplanskyUInvariant.u_invariant_values.variants.even.lean#L1986-L2012 (via LTS Wiki)
lemma level_iff [NeZero (2 : F)] :
    IsGreatest (anisotropicDims F) n ↔ AtLevel F n := by
  constructor
  · rintro ⟨h, max⟩
    refine ⟨mem_iff.mp h, fun a => not_rigid_iff.mp fun ha => ?_⟩
    exact Nat.not_succ_le_self n (max (mem_iff.mpr ⟨a, ha⟩))
  · rintro ⟨h, all⟩
    refine ⟨mem_iff.mpr h, ?_⟩
    intro k hk
    by_contra! hkn
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ k from hkn)
    obtain ⟨a, ha⟩ := mem_iff.mp hk
    obtain ⟨v, hv, hz⟩ := all (fun i => a (i.castAdd s))
    let u := Fin.append v (fun _ : Fin s => (0 : F))
    have hu : evalD a u = 0 := by
      simpa only [evalD, Fin.sum_univ_add, u, Fin.append_left, Fin.append_right,
        zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero, add_zero] using hz
    apply hv
    funext i
    simpa [u] using congrFun (ha u hu) (i.castAdd s)

end RamifiedSpectrum
end

/-
## Preservation under purely inseparable perfect closure

Any finite tuple is carried into the original field by an odd power of Frobenius.
Multiplying the coefficients by the corresponding even powers has no effect on splitting.
-/

noncomputable section
namespace RamifiedSpectrum
variable {n : ℕ} {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

lemma common_power (x : Fin n → PerfectClosure F p) :
    ∃ r : ℕ, ∃ y : Fin n → F, ∀ i, x i ^ (p ^ r) = PerfectClosure.of F p (y i) := by
  have one (i : Fin n) : ∃ j : ℕ, ∃ u : F, x i ^ (p ^ j) = PerfectClosure.of F p u := by
    obtain ⟨⟨j, u⟩, h⟩ := PerfectClosure.mk_surjective F p (x i)
    exact ⟨j, u, by rw [← h, ← iterate_frobenius, PerfectClosure.iterate_frobenius_mk]⟩
  choose j u hj using one
  let r := Finset.univ.sup j
  refine ⟨r, fun i => u i ^ (p ^ (r - j i)), fun i => ?_⟩
  have le : j i ≤ r := Finset.le_sup (Finset.mem_univ i)
  calc
    _ = (x i ^ (p ^ j i)) ^ (p ^ (r - j i)) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_of_le le]
    _ = _ := by rw [hj, map_pow]

lemma odd_square {R : Type} [CommRing R] (x : R) (m : ℕ) :
    x ^ (2*m+1) = x * (x ^ m) ^ 2 := by
  rw [pow_succ, mul_comm 2 m, pow_mul, mul_comm]

theorem perfect_level [NeZero (2 : F)] (h : AtLevel F n) : AtLevel (PerfectClosure F p) n := by
  let f := PerfectClosure.of F p
  have hodd : Odd p := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by
    intro he
    have hp := CharP.cast_eq_zero F p
    rw [he, Nat.cast_ofNat] at hp
    exact two_ne_zero hp)
  obtain ⟨⟨a, ha⟩, hall⟩ := h
  constructor
  · refine ⟨fun i => f (a i), ?_⟩
    by_contra hb
    obtain ⟨x, hx, he⟩ := not_rigid_iff.mp hb
    obtain ⟨r, y, hy⟩ := common_power p x
    have hy0 : y ≠ 0 := by
      intro hz
      apply hx
      funext i
      apply eq_zero_of_pow_eq_zero (n := p ^ r)
      rw [hy, hz, Pi.zero_apply, map_zero]
    have he' : evalD (fun i => a i ^ (p ^ r)) y = 0 := by
      apply f.injective
      have hm := congrArg (iterateFrobenius (PerfectClosure F p) p r) he
      rw [eval_map, map_zero] at hm ⊢
      simpa only [iterateFrobenius_def, hy, map_pow, f] using hm
    obtain ⟨m, hm⟩ := hodd.pow (n := r)
    apply not_rigid_iff.mpr _ ha
    apply SplitD.mul_square (b := fun i => a i ^ m) (fun i => pow_ne_zero m (ha.ne_zero i))
    refine ⟨y, hy0, ?_⟩
    simpa only [hm, odd_square] using he'
  · intro b
    by_contra h
    have hb := (not_iff_comm.mp not_rigid_iff).mp h
    obtain ⟨r, c, hc⟩ := common_power p b
    have hs := (hall c).map f f.injective
    obtain ⟨m, hm⟩ := hodd.pow (n := r)
    apply h
    apply SplitD.mul_square (b := fun i => b i ^ m) (fun i => pow_ne_zero m (hb.ne_zero i))
    simpa only [f, ← hc, hm, odd_square] using hs

end RamifiedSpectrum
end

/-
## A discrete valuation ring with square principal units

The zeroth stage is the ring of Witt vectors. Subsequent stages will be explicit
quadratic algebras. Only the properties in this structure need to be propagated.
-/

noncomputable section
namespace RamifiedSpectrum

structure Stage (F : Type) [Field F] where
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [zero : CharZero R]
  t : R
  res : R →+* F
  onto : Function.Surjective res
  tz : t ≠ 0
  rt : res t = 0
  good : ∀ x, res x ≠ 0 → IsUnit x
  factor : ∀ x, x ≠ 0 → ∃ m : ℕ, ∃ u, res u ≠ 0 ∧ x = t ^ m * u
  root : ∀ x, res x = 1 → ∃ y, res y = 1 ∧ y ^ 2 = x

namespace Stage
variable {F : Type} [Field F] (A : Stage F)

instance : CommRing A.R := A.ring
instance : IsDomain A.R := A.dom
instance : CharZero A.R := A.zero

lemma divides (x : A.R) (h : A.res x = 0) : A.t ∣ x := by
  by_cases hz : x = 0
  · rw [hz]
    exact dvd_zero _
  obtain ⟨m, u, hu, hm⟩ := A.factor x hz
  cases m with
  | zero => exact (hu (by simpa [hm] using h)).elim
  | succ k => exact ⟨A.t ^ k * u, by rw [hm, pow_succ', mul_assoc]⟩

open Polynomial
variable [NeZero (2 : F)]

lemma root_of_complete {R : Type} [CommRing R] (r : R →+* F)
    [IsAdicComplete (RingHom.ker r) R] (good : ∀ x, r x ≠ 0 → IsUnit x)
    (x : R) (hx : r x = 1) : ∃ y, r y = 1 ∧ y ^ 2 = x := by
  let f : R[X] := X^2 - C x
  have hm : f.Monic := monic_X_pow_sub_C x (by decide : 2 ≠ 0)
  have hv : f.eval 1 ∈ RingHom.ker r := by simp [RingHom.mem_ker, f, hx]
  have hd : IsUnit (f.derivative.eval 1) := by
    apply good
    simpa [f, one_add_one_eq_two, map_ofNat] using (two_ne_zero : (2 : F) ≠ 0)
  obtain ⟨y, hy, hsub⟩ := HenselianRing.is_henselian f hm 1 hv
    (hd.map (Ideal.Quotient.mk (RingHom.ker r)))
  refine ⟨y, ?_, ?_⟩
  · simpa [RingHom.mem_ker, sub_eq_zero] using hsub
  · simpa [f, IsRoot, sub_eq_zero] using hy

variable (F) (p : ℕ) [Fact p.Prime] [CharP F p] [PerfectRing F p]

omit [NeZero (2 : F)] [PerfectRing F p] in
lemma witt_zero : CharZero (WittVector p F) := by
  refine (CharZero.charZero_iff_forall_prime_ne_zero (WittVector p F)).mpr fun q hq => ?_
  by_cases he : p = q
  · rw [← he]
    exact WittVector.p_nonzero p F
  · intro hz
    exact CharP.cast_ne_zero_of_ne_of_prime F hq he (by
      simpa using congrArg (WittVector.constantCoeff (p := p) (R := F)) hz)

def first : Stage F :=
  let r : WittVector p F →+* F := WittVector.constantCoeff
  have good : ∀ x, r x ≠ 0 → IsUnit x := WittVector.isUnit_of_coeff_zero_ne_zero
  have : IsAdicComplete (RingHom.ker r) (WittVector p F) := by
    dsimp only [r]
    rw [WittVector.ker_constantCoeff]
    infer_instance
  {
    R := WittVector p F
    zero := witt_zero F p
    t := p
    res := r
    onto := WittVector.constantCoeff_surjective p
    tz := WittVector.p_nonzero p F
    rt := by rw [map_natCast]; exact CharP.cast_eq_zero F p
    good := good
    factor := WittVector.exists_eq_pow_p_mul
    root := root_of_complete r good
  }

end Stage
end RamifiedSpectrum
end

/-
## A totally ramified quadratic step

For a new uniformizer w with square t, compare the exponents of the two terms
of a + bw. Their parities differ, so there is no cancellation at the first term.
-/

noncomputable section
namespace RamifiedSpectrum.Stage
variable {F : Type} [Field F] (A : Stage F)

abbrev Q := QuadraticAlgebra A.R A.t 0
def w : A.Q := ⟨0, 1⟩

def residue : A.Q →+* F where
  toFun x := A.res x.re
  map_zero' := map_zero A.res
  map_one' := map_one A.res
  map_add' x y := map_add A.res x.re y.re
  map_mul' x y := by simp [A.rt]

lemma residue_eq (x : A.Q) : A.residue x = A.res x.re := rfl

lemma sq_w : A.w ^ 2 = algebraMap A.R A.Q A.t := by
  ext <;> simp [w, pow_two]

lemma wpow (m : ℕ) : A.w ^ m ≠ 0 := by
  intro h
  have hs : algebraMap A.R A.Q (A.t ^ m) = 0 := by
    rw [map_pow, ← A.sq_w, ← pow_mul, mul_comm, pow_mul, h]
    simp
  exact pow_ne_zero m A.tz (QuadraticAlgebra.algebraMap_injective (hs.trans (map_zero _).symm))

lemma even_mul (j : ℕ) (u v : A.R) :
    A.w ^ (2*j) * ⟨u, v⟩ = ⟨A.t ^ j * u, A.t ^ j * v⟩ := by
  rw [pow_mul, A.sq_w, ← map_pow, QuadraticAlgebra.algebraMap_eq]
  ext <;> simp

lemma odd_mul (j : ℕ) (u v : A.R) :
    A.w ^ (2*j+1) * ⟨u, v⟩ = ⟨A.t ^ (j+1) * v, A.t ^ j * u⟩ := by
  rw [pow_succ', mul_assoc, A.even_mul]
  ext <;> simp [w, pow_succ']
  ring

lemma q_factor (x : A.Q) (hx : x ≠ 0) :
    ∃ m : ℕ, ∃ u, A.residue u ≠ 0 ∧ x = A.w ^ m * u := by
  obtain ⟨a,b⟩ := x
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hz
      apply hx
      ext <;> simp [ha, hz]
    obtain ⟨j,v,hv,he⟩ := A.factor b hb
    exact ⟨2*j+1, ⟨v,0⟩, hv, by rw [A.odd_mul, mul_zero, ha, he]⟩
  obtain ⟨i,u,hu,he⟩ := A.factor a ha
  by_cases hb : b = 0
  · exact ⟨2*i, ⟨u,0⟩, hu, by rw [A.even_mul, mul_zero, hb, he]⟩
  obtain ⟨j,v,hv,hf⟩ := A.factor b hb
  rcases le_or_gt i j with hl | hl
  · refine ⟨2*i, ⟨u,A.t ^ (j-i) * v⟩, hu, ?_⟩
    rw [A.even_mul, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hl, he, hf]
  · refine ⟨2*j+1, ⟨v,A.t ^ (i-(j+1)) * u⟩, hv, ?_⟩
    rw [A.odd_mul, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hl, he, hf]

lemma q_unit (x : A.Q) (hx : A.residue x ≠ 0) : IsUnit x := by
  apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
  apply A.good
  simpa [QuadraticAlgebra.norm_def, A.rt, ← A.residue_eq] using mul_ne_zero hx hx

lemma q_domain : IsDomain A.Q := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩, inferInstance⟩
  intro x y h
  by_cases hx : x = 0
  · exact Or.inl hx
  refine Or.inr (Classical.byContradiction fun hy => ?_)
  obtain ⟨i,u,hu,rfl⟩ := A.q_factor x hx
  obtain ⟨j,v,hv,rfl⟩ := A.q_factor y hy
  apply A.wpow (i+j)
  apply ((A.q_unit u hu).mul (A.q_unit v hv)).mul_right_cancel
  rw [pow_add, zero_mul]
  exact (mul_mul_mul_comm _ _ _ _).trans h

end RamifiedSpectrum.Stage
end

/-
## Lifting square roots through quadratic ramification

If a + bw reduces to 1, let e be the root of its norm reducing to 1.
Choose c reducing to 1 with 2c² = a + e and solve 2cv = b.
The desired square root is c + vw.
-/

noncomputable section
namespace RamifiedSpectrum.Stage
variable {F : Type} [Field F] [NeZero (2 : F)] (A : Stage F)

lemma q_root (x : A.Q) (hx : A.residue x = 1) :
    ∃ y, A.residue y = 1 ∧ y ^ 2 = x := by
  obtain ⟨a,b⟩ := x
  change A.res a = 1 at hx
  obtain ⟨e,he,he2⟩ := A.root (a ^ 2 - A.t * b ^ 2) (by simp [A.rt, hx])
  have htwo : IsUnit (2 : A.R) := A.good 2 (by rw [map_ofNat]; exact two_ne_zero)
  obtain ⟨d,hd⟩ := (htwo.dvd : (2 : A.R) ∣ a + e)
  have hd1 : A.res d = 1 := by
    have hm := congrArg A.res hd
    rw [map_add, hx, he, map_mul, map_ofNat, one_add_one_eq_two] at hm
    exact mul_left_cancel₀ two_ne_zero (hm.symm.trans (mul_one _).symm)
  obtain ⟨c,hc,hc2⟩ := A.root d hd1
  have hc3 := htwo.mul (A.good c (by rw [hc]; exact one_ne_zero))
  obtain ⟨v,hv⟩ := (hc3.dvd : 2 * c ∣ b)
  have hsum : a + e = 2 * c^2 := by rw [hc2, hd]
  have re : c^2 + A.t * v^2 = a := by
    apply (hc3.pow 2).mul_left_cancel
    calc
      _ = (2 * c^2)^2 + A.t * (2 * c * v)^2 := by ring
      _ = (a + e)^2 + A.t * b^2 := by rw [← hsum, ← hv]
      _ = 2 * (a + e) * a := by linear_combination he2
      _ = (2 * c)^2 * a := by rw [hsum]; ring
  refine ⟨⟨c,v⟩, hc, ?_⟩
  rw [pow_two, QuadraticAlgebra.mk_mul_mk]
  congr 1
  · simpa only [pow_two, mul_assoc] using re
  · rw [hv]
    ring

def ramify : Stage F where
  R := A.Q
  dom := A.q_domain
  t := A.w
  res := A.residue
  onto := fun y => by
    obtain ⟨x,hx⟩ := A.onto y
    exact ⟨⟨x,0⟩,hx⟩
  tz := by simpa only [pow_one] using A.wpow 1
  rt := map_zero A.res
  good := A.q_unit
  factor := A.q_factor
  root := A.q_root

def stepR : A.R →+* A.ramify.R := algebraMap A.R A.Q

lemma stepR_injective : Function.Injective A.stepR := QuadraticAlgebra.algebraMap_injective

lemma stepR_res (x : A.R) : A.ramify.res (A.stepR x) = A.res x := rfl

lemma stepR_t : A.stepR A.t = A.ramify.t ^ 2 := A.sq_w.symm

end RamifiedSpectrum.Stage
end

/-
## Descent from a fraction field

Clear denominators simultaneously. An integral zero of a form whose reduction
is anisotropic has every coordinate divisible by the uniformizer. Repeating
this is impossible for a nonzero coordinate with a given exponent.
-/

noncomputable section
namespace RamifiedSpectrum
variable {R : Type} [CommRing R] {n : ℕ}

lemma eval_scale (a x : Fin n → R) (d : R) :
    evalD a (fun i => d * x i) = d ^ 2 * evalD a x := by
  rw [evalD, evalD, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma eval_scale_coeff (a x : Fin n → R) (d : R) :
    evalD (fun i => d * a i) x = d * evalD a x := by
  simp only [evalD, Finset.mul_sum, mul_assoc]

namespace Stage
variable {F : Type} [Field F] (A : Stage F)

abbrev K := FractionRing A.R
def emb : A.R →+* A.K := algebraMap A.R A.K
lemma emb_inj : Function.Injective A.emb := IsFractionRing.injective A.R A.K

lemma clear (x : Fin n → A.K) :
    ∃ d : A.K, d ≠ 0 ∧ ∃ y : Fin n → A.R, ∀ i, A.emb (y i) = d * x i := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors A.R) x
  have he (i : Fin n) : ∃ y, A.emb y = A.emb d.val * x i := by
    have hh := hd i
    rw [Algebra.smul_def] at hh
    exact hh
  choose y hy using he
  refine ⟨A.emb d.val, ?_, y, hy⟩
  intro hz
  exact (nonZeroDivisors.coe_ne_zero d) (A.emb_inj (hz.trans (map_zero _).symm))

lemma integral_rigid (a : Fin n → A.R) (ha : Rigid (fun i => A.res (a i))) :
    Rigid a := by
  have reduces (x : Fin n → A.R) (hx : evalD a x = 0) (i : Fin n) : A.res (x i) = 0 :=
    congrFun (ha (fun j => A.res (x j)) (by rw [← eval_map, hx, map_zero])) i
  have impossible (i : Fin n) (u : A.R) (hu : A.res u ≠ 0) (m : ℕ) :
      ∀ x, evalD a x = 0 → x i = A.t ^ m * u → False := by
    induction m with
    | zero =>
      intro x hx he
      exact hu (by simpa [he] using reduces x hx i)
    | succ m ih =>
      intro x hx he
      choose y hy using fun j => A.divides (x j) (reduces x hx j)
      apply ih y
      · apply mul_left_cancel₀ (pow_ne_zero 2 A.tz)
        rw [← eval_scale, ← funext hy, hx, mul_zero]
      · apply mul_left_cancel₀ A.tz
        rw [← hy, he, pow_succ', mul_assoc]
  intro x hx
  funext i
  by_contra h
  obtain ⟨m, u, hu, he⟩ := A.factor (x i) h
  exact impossible i u hu m x hx he

lemma fraction_rigid (a : Fin n → A.R) (ha : Rigid (fun i => A.res (a i))) :
    Rigid (fun i => A.emb (a i)) := by
  intro x hx
  obtain ⟨d, hd, y, hy⟩ := A.clear x
  have he : evalD a y = 0 := by
    apply A.emb_inj
    rw [eval_map, funext hy, eval_scale, hx, mul_zero, map_zero]
  have zero := A.integral_rigid a ha _ he
  funext i
  apply mul_left_cancel₀ hd
  rw [← hy, zero, Pi.zero_apply, map_zero, Pi.zero_apply, mul_zero]

end Stage
end RamifiedSpectrum
end

/-
## Splitting over the next fraction field

A lifted residue zero can be corrected by changing one coordinate by a principal
unit. Coefficients with arbitrary exponents are handled after just one quadratic step.
-/

noncomputable section
namespace RamifiedSpectrum
variable {R : Type} [CommRing R] {n : ℕ}

lemma eval_adjust (a x : Fin n → R) (j : Fin n) (c : R) :
    evalD a (Function.update x j (x j * c)) =
      evalD a x + a j * x j ^ 2 * (c ^ 2 - 1) := by
  let t := a j * x j ^ 2 * (c ^ 2 - 1)
  calc
    _ = ∑ i, (a i * x i ^ 2 + if i = j then t else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = j
      · subst i
        simp only [Function.update_self, ↓reduceIte, t]
        ring
      · simp [hi]
    _ = _ := by simp [evalD, Finset.sum_add_distrib, t]

namespace Stage
variable {F : Type} [Field F] (A : Stage F)

lemma integral_split (a : Fin n → A.R) (ha : ∀ i, A.res (a i) ≠ 0)
    (hs : SplitD (fun i => A.res (a i))) : SplitD a := by
  obtain ⟨x, hx, he⟩ := hs
  choose w hw using fun i => A.onto (x i)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have hj0 : A.res (w j) ≠ 0 := by rw [hw]; exact hj
  let t := a j * w j ^ 2
  have ht : A.res t ≠ 0 := by
    dsimp only [t]
    rw [map_mul, map_pow]
    exact mul_ne_zero (ha j) (pow_ne_zero _ hj0)
  obtain ⟨d, hd⟩ := ((A.good _ ht).dvd : t ∣ evalD a w)
  have hd0 : A.res d = 0 := by
    have hh := congrArg A.res hd
    rw [eval_map, funext hw, he, map_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left ht
  obtain ⟨c,hc,hc2⟩ := A.root (1-d) (by rw [map_sub, map_one, hd0, sub_zero])
  refine ⟨Function.update w j (w j * c), ?_, ?_⟩
  · intro hz
    have hz' := congrArg A.res (congrFun hz j)
    rw [Function.update_self, map_mul, hc, mul_one, Pi.zero_apply, map_zero] at hz'
    exact hj0 hz'
  · rw [eval_adjust, hd, hc2]
    dsimp only [t]
    ring

variable [NeZero (2 : F)]

def step : A.K →+* A.ramify.K :=
  IsFractionRing.lift (g := A.ramify.emb.comp A.stepR)
    (A.ramify.emb_inj.comp A.stepR_injective)

lemma step_emb (x : A.R) : A.step (A.emb x) = A.ramify.emb (A.stepR x) :=
  IsFractionRing.lift_algebraMap (g := A.ramify.emb.comp A.stepR)
    (A.ramify.emb_inj.comp A.stepR_injective) x

lemma step_split_integral (all : ∀ a : Fin n → F, SplitD a) (a : Fin n → A.R) :
    SplitD (fun i => A.step (A.emb (a i))) := by
  by_cases nz : ∀ i, a i ≠ 0
  · choose m u hu he using fun i => A.factor _ (nz i)
    let b := fun i => A.stepR (u i)
    have hb := A.ramify.integral_split b hu (all (fun i => A.res (u i)))
    have hs := hb.map A.ramify.emb A.ramify.emb_inj
    let c := fun i => A.ramify.emb (A.ramify.t ^ m i)
    have hc (i) : c i ≠ 0 := by
      intro h
      exact pow_ne_zero (m i) A.ramify.tz
        (A.ramify.emb_inj (h.trans (map_zero _).symm))
    have heq (i) : A.step (A.emb (a i)) = A.ramify.emb (b i) * c i ^ 2 := by
      rw [A.step_emb, he, map_mul, map_pow, A.stepR_t, ← pow_mul, mul_comm 2, pow_mul,
        mul_comm, map_mul, map_pow]
    rw [funext heq]
    exact hs.change c hc
  · push Not at nz
    obtain ⟨i, hi⟩ := nz
    apply not_rigid_iff.mp
    intro h
    exact h.ne_zero i (by rw [hi, map_zero, map_zero])

lemma step_split (all : ∀ a : Fin n → F, SplitD a) (x : Fin n → A.K) :
    SplitD (fun i => A.step (x i)) := by
  obtain ⟨d, hd, a, ha⟩ := A.clear x
  obtain ⟨v, hv, he⟩ := A.step_split_integral all a
  refine ⟨v, hv, ?_⟩
  have hs : (fun i => A.step (A.emb (a i))) = (fun i => A.step d * A.step (x i)) := by
    funext i
    rw [ha, map_mul]
  rw [hs, eval_scale_coeff] at he
  exact (mul_eq_zero.mp he).resolve_left ((map_ne_zero _).mpr hd)

end Stage
end RamifiedSpectrum
end

/-
## Direct limits

Use the transition maps from the even-dimensional construction. A finite tuple
can be pulled back to a common stage. The splitting hypothesis now needs only
one step, and we retain characteristic zero in the conclusion.
-/

noncomputable section
namespace RamifiedSpectrum

def InZero (n : ℕ) : Prop := ∃ (F : Type) (_ : Field F) (_ : CharZero F), AtLevel F n

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/KaplanskyUInvariant.u_invariant_values.variants.even.lean#L2231-L2254 (via LTS Wiki)
variable (F : ℕ → Type) [∀ i, Field (F i)] (g : ∀ i, F i →+* F (i+1))

def transition (i j : ℕ) (h : i ≤ j) : F i →+* F j :=
  Nat.leRecOn (C := fun k => F i →+* F k) h (fun {k} f => (g k).comp f) (RingHom.id (F i))

theorem transition_self (i : ℕ) : transition F g i i le_rfl = RingHom.id (F i) :=
  Nat.leRecOn_self _

theorem transition_succ {i j : ℕ} (h : i ≤ j) :
    transition F g i (j+1) (Nat.le_succ_of_le h) = (g j).comp (transition F g i j h) :=
  Nat.leRecOn_succ h _

theorem transition_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (transition F g j k hjk).comp (transition F g i j hij) =
      transition F g i k (hij.trans hjk) := by
  induction k, hjk using Nat.le_induction with
  | base => rw [transition_self, RingHom.id_comp]
  | succ m hm ih =>
    rw [transition_succ F g hm, transition_succ F g (hij.trans hm), RingHom.comp_assoc, ih]

theorem transition_directed :
    DirectedSystem F (fun i j h => transition F g i j h) where
  map_self := fun i x => DFunLike.congr_fun (transition_self F g i) x
  map_map := fun _ _ _ hij hjk x => DFunLike.congr_fun (transition_comp F g hij hjk) x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/KaplanskyUInvariant.u_invariant_values.variants.even.lean#L2016-L2063 (via LTS Wiki)
theorem in_zero_of_tower [CharZero (F 0)] {n : ℕ} (a : ∀ i, Fin n → F i)
    (compatible : ∀ i j, g i (a i j) = a (i+1) j)
    (anis : ∀ i, Rigid (a i))
    (split : ∀ i (w : Fin (n+1) → F i), SplitD (fun j => g i (w j))) :
    InZero n := by
  let f := transition F g
  have : DirectedSystem F (fun i j h => f i j h) := transition_directed F g
  let K := DirectLimit F f
  let of : ∀ i, F i →+* K := fun i => DirectLimit.Ring.of F f i
  have h0 : CharZero K := charZero_of_injective_ringHom (of 0).injective
  have compat {i j : ℕ} (h : i ≤ j) (u : F i) : of j (f i j h u) = of i u :=
    DirectLimit.Ring.of_f (G := F) (f := f) h u
  have next (i : ℕ) (u : F i) : of (i+1) (g i u) = of i u := by
    have h := compat (Nat.le_succ i) u
    dsimp only [f] at h
    rw [transition_succ F g (le_refl i), transition_self, RingHom.comp_id] at h
    exact h
  have stable (i : ℕ) (j : Fin n) : of i (a i j) = of 0 (a 0 j) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [← compatible, next, ih]
  have lift {ι : Type} [Fintype ι] (u : ι → K) : ∃ (i : ℕ) (v : ι → F i), ∀ r, of i (v r) = u r := by
    choose j v h using fun r => DirectLimit.exists_eq_mk f (u r)
    let i := Finset.univ.sup j
    exact ⟨i, fun r => f (j r) i (Finset.le_sup (Finset.mem_univ r)) (v r),
      fun r => (compat _ _).trans (h r).symm⟩
  refine ⟨K, inferInstance, h0, ⟨fun r => of 0 (a 0 r), ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i,y,hy⟩ := lift x
    have he : evalD (a i) y = 0 := by
      apply (of i).injective
      rw [eval_map, funext (stable i), funext hy, hx, map_zero]
    funext r
    rw [← hy, anis i y he, Pi.zero_apply, map_zero, Pi.zero_apply]
  · intro w
    obtain ⟨i,y,hy⟩ := lift w
    have hs := (split i y).map (of (i+1)) (of (i+1)).injective
    simpa only [next, hy] using hs

end
end RamifiedSpectrum
end


/-
## Characteristic-zero realization

Repeated quadratic ramification preserves a single lifted anisotropic form
throughout. Every diagonal of the next dimension splits in the direct limit.
-/

noncomputable section
namespace RamifiedSpectrum
variable {F : Type} [Field F] [NeZero (2 : F)] {n : ℕ}

namespace Stage
variable (A : Stage F)

def climb : ℕ → Stage F
  | 0 => A
  | i+1 => (climb i).ramify

def coeff (a : Fin n → A.R) : ∀ i, Fin n → (A.climb i).R
  | 0 => a
  | i+1 => fun j => (A.climb i).stepR (coeff a i j)

lemma coeff_res (a : Fin n → A.R) (i : ℕ) (j : Fin n) :
    (A.climb i).res (A.coeff a i j) = A.res (a j) := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

include A in
theorem climb_level (h : AtLevel F n) : InZero n := by
  obtain ⟨⟨b, hb⟩, split⟩ := h
  choose a ha using fun j => A.onto (b j)
  let G := fun i => (A.climb i).K
  let g : ∀ i, G i →+* G (i+1) := fun i => (A.climb i).step
  let c : ∀ i, Fin n → G i := fun i j => (A.climb i).emb (A.coeff a i j)
  have : CharZero (G 0) := charZero_of_injective_ringHom (A.climb 0).emb_inj
  refine in_zero_of_tower G g c ?_ ?_ (fun i => (A.climb i).step_split split)
  · intro i j
    exact (A.climb i).step_emb (A.coeff a i j)
  · intro i
    apply (A.climb i).fraction_rigid
    simpa only [A.coeff_res, ha] using hb

end Stage

theorem zero_characteristic_iff : KaplanskyUInvariant.IsUInvariant n ↔ InZero n := by
  constructor
  · rintro ⟨K, f, two, h⟩
    have hh := level_iff.mp h
    let p := ringChar K
    rcases CharP.char_is_prime_or_zero K p with hp | hp
    · have : Fact p.Prime := ⟨hp⟩
      have : NeZero (2 : PerfectClosure K p) :=
        NeZero.nat_of_injective (n := 2) (PerfectClosure.of K p).injective
      exact (Stage.first (PerfectClosure K p) p).climb_level (perfect_level p hh)
    · have : CharP K 0 := hp ▸ (inferInstance : CharP K p)
      exact ⟨K, f, CharP.charP_to_charZero K, hh⟩
  · rintro ⟨K, f, z, h⟩
    exact ⟨K, f, inferInstance, level_iff.mpr h⟩

end RamifiedSpectrum
end

/-
## A numbered collection of operations

Each wire is labelled by a natural number. Number zero is reserved for the
zero element. Every argument of an operation has a smaller label than its output.
Use the same pairing function to store arbitrary finite tuples of labels.
-/

namespace RamifiedSpectrum.Wire
open Nat
variable {n m : ℕ}

def pack : {m : ℕ} → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | _+1, x => pair (x 0) (pack (fun i => x i.succ))

def get : ℕ → ℕ → ℕ
  | 0, p => p.unpair.1
  | j+1, p => get j p.unpair.2

lemma get_le (j p : ℕ) : get j p ≤ p := by
  induction j generalizing p with
  | zero => exact unpair_left_le p
  | succ j ih => exact (ih _).trans (unpair_right_le p)

def unpack (m p : ℕ) : Fin m → ℕ := fun i => get i.val p

lemma unpack_pack (x : Fin m → ℕ) : unpack m (pack x) = x := by
  induction m with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ m ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [unpack, pack, get]
    · simpa only [unpack, pack, Fin.val_succ, get, unpair_pair] using
        congrFun (ih (fun j => x j.succ)) j

def code (tag p : ℕ) : ℕ := 8*p + tag + 1

lemma tag_div (p t : ℕ) (h : t < 8) : (8*p+t)/8 = p := by omega
lemma tag_mod (p t : ℕ) (h : t < 8) : (8*p+t)%8 = t := by omega
def unit := code 0 0
def base (i : Fin n) := code 1 i.val
def neg (x : ℕ) := code 2 x
def add (x y : ℕ) := code 3 (pair x y)
def mul (x y : ℕ) := code 4 (pair x y)
def inv (x : ℕ) := code 5 x
def sol (x : Fin (n+1) → ℕ) (i : Fin (n+1)) := code 6 (pair (pack x) i.val)
def dual (x : Fin (n+1) → ℕ) (i : Fin (n+1)) := code 7 (pair (pack x) i.val)

/-- Split the sum into balanced halves to limit growth in the numerical labels. -/
def totalList : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | x::y::xs => add (totalList (x :: xs.take (xs.length/2)))
      (totalList (y :: xs.drop (xs.length/2)))
termination_by xs => xs.length
decreasing_by all_goals simp

def total (x : Fin m → ℕ) := totalList (List.ofFn x)

def quad (a x : Fin m → ℕ) := total (fun i => mul (a i) (mul (x i) (x i)))
def dot (x y : Fin m → ℕ) := total (fun i => mul (x i) (y i))
def project (d x : ℕ) := mul (mul d (inv d)) x

/-- These are just the local identities needed to realize a field of values. -/
structure Laws (n : ℕ) {F : Type} [Field F] (v : ℕ → F) : Prop where
  val0 : v 0 = 0
  val1 : v unit = 1
  negative : ∀ x, v (neg x) = -v x
  addition : ∀ x y, v (add x y) = v x + v y
  product : ∀ x y, v (mul x y) = v x * v y
  reciprocal : ∀ x, v (project x x) = v x
  lower : ∀ (x : Fin n → ℕ) i, v (project (quad base x) (x i)) = v (x i)
  upper : ∀ (a : Fin (n+1) → ℕ), v (quad a (sol a)) = 0
  normal : ∀ (a : Fin (n+1) → ℕ), v (dot (sol a) (dual a)) = 1

variable {F : Type} [Field F] {v : ℕ → F}

lemma val_totalList (z : v 0 = 0) (plus : ∀ x y, v (add x y) = v x + v y) :
    ∀ xs : List ℕ, v (totalList xs) = (xs.map v).sum
  | [] => by simp [totalList, z]
  | [_] => by simp [totalList]
  | x::y::xs => by
    rw [totalList, plus, val_totalList z plus (x :: xs.take (xs.length/2)),
      val_totalList z plus (y :: xs.drop (xs.length/2))]
    simp only [List.map_cons, List.sum_cons]
    rw [add_add_add_comm, ← List.sum_append, ← List.map_append, List.take_append_drop, add_assoc]
termination_by xs => xs.length
decreasing_by all_goals simp

lemma val_total (z : v 0 = 0) (plus : ∀ x y, v (add x y) = v x + v y)
    (x : Fin m → ℕ) : v (total x) = ∑ i, v (x i) := by
  rw [total, val_totalList z plus, List.map_ofFn, List.sum_ofFn]
  rfl

lemma val_quad (z : v 0 = 0) (plus : ∀ x y, v (add x y) = v x + v y)
    (times : ∀ x y, v (mul x y) = v x * v y)
    (a x : Fin m → ℕ) :
    v (quad a x) = evalD (fun i => v (a i)) (fun i => v (x i)) := by
  rw [quad, val_total z plus]
  simp only [evalD, times, pow_two]

lemma val_dot (z : v 0 = 0) (plus : ∀ x y, v (add x y) = v x + v y)
    (times : ∀ x y, v (mul x y) = v x * v y)
    (x y : Fin m → ℕ) : v (dot x y) = ∑ i, v (x i) * v (y i) := by
  rw [dot, val_total z plus]
  simp only [times]

end RamifiedSpectrum.Wire

/-
## Realizing all the numbered identities

We choose, for each diagonal of the larger dimension, a nonzero isotropic vector with a
linear functional evaluating to one. This last identity avoids any inequations.
-/

noncomputable section
namespace RamifiedSpectrum.Wire
open Nat
variable {n : ℕ} {F : Type} [Field F]

structure Witnesses (n : ℕ) (F : Type) [Field F] where
  a : Fin n → F
  root : (Fin (n+1) → F) → Fin (n+1) → F
  norm : (Fin (n+1) → F) → Fin (n+1) → F
  rigid : Rigid a
  split : ∀ x, evalD x (root x) = 0
  normalized : ∀ x, ∑ i, root x i * norm x i = 1

lemma has_witnesses (h : AtLevel F n) : Nonempty (Witnesses n F) := by
  obtain ⟨⟨a, ha⟩, hall⟩ := h
  have ex (x : Fin (n+1) → F) :
      ∃ y z : Fin (n+1) → F, evalD x y = 0 ∧ ∑ i, y i * z i = 1 := by
    obtain ⟨y, hy, he⟩ := hall x
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    have hj0 : y j ≠ 0 := hj
    exact ⟨y, fun i => if i = j then (y i)⁻¹ else 0, he, by simp [hj0]⟩
  choose y z he hz using ex
  exact ⟨⟨a, y, z, ha, he, hz⟩⟩

namespace Witnesses
variable (D : Witnesses n F)

def read : ℕ → F
  | 0 => 0
  | k+1 =>
    let p := k / 8
    let u := fun i => if _ : i ≤ k then read i else 0
    let args := fun j : Fin (n+1) => u (get j.val p.unpair.1)
    match k % 8 with
    | 0 => 1
    | 1 => if h : p < n then D.a ⟨p,h⟩ else 0
    | 2 => -u p
    | 3 => u p.unpair.1 + u p.unpair.2
    | 4 => u p.unpair.1 * u p.unpair.2
    | 5 => (u p)⁻¹
    | 6 => if h : p.unpair.2 < n+1 then D.root args ⟨p.unpair.2,h⟩ else 0
    | _ => if h : p.unpair.2 < n+1 then D.norm args ⟨p.unpair.2,h⟩ else 0
termination_by k => k
decreasing_by omega

lemma read_sol (x : Fin (n+1) → ℕ) (i : Fin (n+1)) :
    D.read (sol x i) = D.root (fun j => D.read (x j)) i := by
  have h (j : Fin (n+1)) : get j.val (pack x) ≤ 8*pair (pack x) i.val + 6 :=
    (get_le _ _).trans ((left_le_pair (pack x) i.val).trans (by omega))
  unfold sol code
  rw [read, tag_div _ 6 (by decide), tag_mod _ 6 (by decide)]
  simp only [unpair_pair, i.isLt, dite_true, h]
  have e (j : Fin (n+1)) : get j.val (pack x) = x j := congrFun (unpack_pack x) j
  simp only [e]

lemma read_dual (x : Fin (n+1) → ℕ) (i : Fin (n+1)) :
    D.read (dual x i) = D.norm (fun j => D.read (x j)) i := by
  have h (j : Fin (n+1)) : get j.val (pack x) ≤ 8*pair (pack x) i.val + 7 :=
    (get_le _ _).trans ((left_le_pair (pack x) i.val).trans (by omega))
  unfold dual code
  rw [read, tag_div _ 7 (by decide), tag_mod _ 7 (by decide)]
  simp only [unpair_pair, i.isLt, dite_true, h]
  have e (j : Fin (n+1)) : get j.val (pack x) = x j := congrFun (unpack_pack x) j
  simp only [e]

theorem laws : Laws n D.read := by
  have z : D.read 0 = 0 := by rw [read]
  have b (i : Fin n) : D.read (base i) = D.a i := by
    unfold base code
    rw [read, tag_div _ 1 (by decide), tag_mod _ 1 (by decide)]
    simp only [i.isLt, dite_true]
  have plus (x y) : D.read (add x y) = D.read x + D.read y := by
    unfold add code
    rw [read, tag_div _ 3 (by decide), tag_mod _ 3 (by decide)]
    simp only [unpair_pair, (left_le_pair x y).trans (show pair x y ≤ 8*pair x y+3 by omega),
      (right_le_pair x y).trans (show pair x y ≤ 8*pair x y+3 by omega), dite_true]
  have times (x y) : D.read (mul x y) = D.read x * D.read y := by
    unfold mul code
    rw [read, tag_div _ 4 (by decide), tag_mod _ 4 (by decide)]
    simp only [unpair_pair, (left_le_pair x y).trans (show pair x y ≤ 8*pair x y+4 by omega),
      (right_le_pair x y).trans (show pair x y ≤ 8*pair x y+4 by omega), dite_true]
  have recip (x) : D.read (inv x) = (D.read x)⁻¹ := by
    unfold inv code
    rw [read, tag_div _ 5 (by decide), tag_mod _ 5 (by decide)]
    simp only [show x ≤ 8*x+5 by omega, dite_true]
  refine ⟨z, ?_, ?_, plus, times, ?_, ?_, ?_, ?_⟩
  · unfold unit code
    rw [read]
    simp
  · intro x
    unfold neg code
    rw [read, tag_div _ 2 (by decide), tag_mod _ 2 (by decide)]
    simp only [show x ≤ 8*x+2 by omega, dite_true]
  · intro x
    rw [project, times, times, recip, mul_inv_mul_cancel]
  · intro x i
    rw [project, times, times, recip, val_quad z plus times, funext b]
    by_cases h : evalD D.a (fun j => D.read (x j)) = 0
    · have hi : D.read (x i) = 0 := congrFun (D.rigid _ h) i
      rw [hi, mul_zero]
    · rw [mul_inv_cancel₀ h, one_mul]
  · intro x
    simp only [val_quad z plus times, D.read_sol, D.split]
  · intro x
    simp only [val_dot z plus times, D.read_sol, D.read_dual, D.normalized]

end Witnesses
end RamifiedSpectrum.Wire
end

/-
## Recovering a countable field

The range of any solution of the sparse identities is already closed under
field operations. Every tuple from that subfield has numerical labels.
This is why imposing the identities for labelled tuples suffices.
-/

noncomputable section
namespace RamifiedSpectrum.Wire.Laws
variable {n : ℕ} {F : Type} [Field F] {v : ℕ → F} (h : Laws n v)

def field : Subfield F where
  carrier := Set.range v
  zero_mem' := ⟨0, h.val0⟩
  one_mem' := ⟨unit, h.val1⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨add x y, h.addition x y⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨mul x y, h.product x y⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨neg x, h.negative x⟩
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    by_cases hz : v x = 0
    · exact ⟨0, by rw [hz, inv_zero, h.val0]⟩
    · refine ⟨inv x, mul_left_cancel₀ hz ?_⟩
      rw [mul_inv_cancel₀ hz]
      apply mul_right_cancel₀ hz
      simpa only [project, h.product, one_mul] using h.reciprocal x

def elem (i : ℕ) : h.field := ⟨v i, i, rfl⟩

lemma label (x : h.field) : ∃ i : ℕ, v i = h.field.subtype x := x.property

theorem countable : Countable h.field := (Set.countable_range v).to_subtype

theorem level : AtLevel h.field n := by
  have eq (i) : h.field.subtype (h.elem i) = v i := rfl
  constructor
  · refine ⟨fun i => h.elem (base i), ?_⟩
    intro x hx
    choose y hy using fun i => h.label (x i)
    have hz : v (quad base y) = 0 := by
      rw [val_quad h.val0 h.addition h.product, funext hy]
      have hm := congrArg h.field.subtype hx
      simpa only [eval_map, eq, map_zero] using hm
    funext i
    apply Subtype.ext
    change h.field.subtype (x i) = 0
    have hi := h.lower y i
    rw [project, h.product, h.product, hz, zero_mul, zero_mul, hy] at hi
    exact hi.symm
  · intro a
    choose b hb using fun i => h.label (a i)
    refine ⟨fun i => h.elem (sol b i), ?_, ?_⟩
    · intro zero
      have hh (i) : v (sol b i) = 0 := congrArg h.field.subtype (congrFun zero i)
      have he := h.normal b
      rw [val_dot h.val0 h.addition h.product] at he
      simp only [hh, zero_mul, Finset.sum_const_zero, zero_ne_one] at he
    · apply Subtype.ext
      change h.field.subtype (evalD _ _) = h.field.subtype 0
      rw [eval_map, map_zero]
      have hu := h.upper b
      rw [val_quad h.val0 h.addition h.product, funext hb] at hu
      exact hu

end RamifiedSpectrum.Wire.Laws
end

/-
## Sparse quadratic identities

Each identity involves at most three monomials and has degree at most two.
The output labels for a compound expression are computed by the numbered
operations above. Their defining identities occur separately in the sequence.
-/

namespace RamifiedSpectrum
open Wire Nat

inductive Rule where
  | vanish (x : ℕ)
  | normalize (x : ℕ)
  | same (x y : ℕ)
  | opposite (x y : ℕ)
  | add (x y z : ℕ)
  | mul (x y z : ℕ)

def Rule.holds {F : Type} [Field F] (v : ℕ → F) : Rule → Prop
  | .vanish x => v x = 0
  | .normalize x => v x = 1
  | .same x y => v x = v y
  | .opposite x y => v x = -v y
  | .add x y z => v x = v y + v z
  | .mul x y z => v x = v y * v z

def instruction (n tag p : ℕ) : Rule :=
  let x := p.unpair.1
  let y := p.unpair.2
  match tag with
  | 0 => .vanish 0
  | 1 => .normalize unit
  | 2 => .opposite (neg p) p
  | 3 => .add (add x y) x y
  | 4 => .mul (mul x y) x y
  | 5 => .same (project p p) p
  | 6 =>
    let t := unpack n x
    if hi : y < n then
      .same (project (quad base t) (t ⟨y,hi⟩)) (t ⟨y,hi⟩)
    else .vanish 0
  | 7 =>
    let a := unpack (n+1) p
    .vanish (quad a (sol a))
  | _ =>
    let a := unpack (n+1) p
    .normalize (dot (sol a) (dual a))

def rule (n r : ℕ) := instruction n r.unpair.1 r.unpair.2

theorem rule_iff {n : ℕ} {F : Type} [Field F] {v : ℕ → F} :
    (∀ r, (rule n r).holds v) ↔ Laws n v := by
  constructor
  · intro h
    have use (i p : ℕ) : (instruction n i p).holds v := by
      simpa only [rule, unpair_pair] using h (pair i p)
    refine ⟨use 0 0, use 1 0, use 2, ?_, ?_, use 5, ?_, ?_, ?_⟩
    · intro x y
      simpa only [instruction, unpair_pair, Rule.holds] using use 3 (pair x y)
    · intro x y
      simpa only [instruction, unpair_pair, Rule.holds] using use 4 (pair x y)
    · intro x i
      simpa only [instruction, unpair_pair, unpack_pack, i.isLt, dite_true, Rule.holds]
        using use 6 (pair (pack x) i.val)
    · intro x
      simpa only [instruction, unpack_pack, Rule.holds] using use 7 (pack x)
    · intro x
      simpa only [instruction, unpack_pack, Rule.holds] using use 8 (pack x)
  · intro h r
    unfold rule instruction
    split
    · exact h.val0
    · exact h.val1
    · exact h.negative _
    · exact h.addition _ _
    · exact h.product _ _
    · exact h.reciprocal _
    · dsimp only
      split
      · exact h.lower _ _
      · exact h.val0
    · exact h.upper _
    · exact h.normal _

end RamifiedSpectrum

/-
## The arithmetic arrays

A column is a finite multiset of natural numbers. Row number r pairs the
identity number with a multiset to be added to all of its labels. A row is
a sum of at most three signed indicators. All entries are integers.
-/

namespace RamifiedSpectrum

open Nat

abbrev Label := Multiset ℕ

def word : ℕ → Label
  | 0 => 0
  | k+1 => word k.unpair.1 + {k.unpair.2}
termination_by k => k
decreasing_by exact lt_succ_of_le (unpair_left_le _)

lemma word_pair (i j : ℕ) : word (pair i j + 1) = word i + {j} := by
  rw [word, unpair_pair]

def ind (a b : Label) : ℚ := if a = b then 1 else 0

def Rule.entry (d i : Label) : Rule → ℚ
  | .vanish x => ind (d+{x}) i
  | .normalize x => ind (d+{x}) i - ind d i
  | .same x y => ind (d+{x}) i - ind (d+{y}) i
  | .opposite x y => ind (d+{x}) i + ind (d+{y}) i
  | .add x y z => ind (d+{x}) i - (ind (d+{y}) i + ind (d+{z}) i)
  | .mul x y z => ind (d+{x}) i - ind (d+({y}+{z})) i

def Rule.names (d : Label) : Rule → Finset Label
  | .vanish x => {d+{x}}
  | .normalize x => {d+{x},d}
  | .same x y | .opposite x y => {d+{x}, d+{y}}
  | .add x y z => {d+{x}, d+{y}, d+{z}}
  | .mul x y z => {d+{x},d+({y}+{z})}

lemma Rule.zeros (d i : Label) (r : Rule) (h : i ∉ r.names d) : r.entry d i = 0 := by
  cases r <;>
    simp only [Rule.names, Finset.mem_insert, Finset.mem_singleton, not_or] at h <;>
    simp [Rule.entry, ind] <;> aesop

lemma Rule.size (d : Label) (r : Rule) : (r.names d).card ≤ 3 := by
  have two (x y : Label) : ({x, y} : Finset Label).card ≤ 2 := by
    simpa using Finset.card_insert_le x ({y} : Finset Label)
  have three (x y z : Label) : ({x, y, z} : Finset Label).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (two _ _))
  cases r <;> simp only [Rule.names]
  · simp
  · exact (two _ _).trans (by decide)
  · exact (two _ _).trans (by decide)
  · exact (two _ _).trans (by decide)
  · exact three _ _ _
  · exact (two _ _).trans (by decide)

/-- Put an eight-row obstruction for dimension zero at the beginning. It uses
the diagonal with first coefficient one and all others zero. Write x,y for
the first coordinate and its dual. In dimension zero these rows express
x² = 0 and xy = 1, with the multiples needed for (xy)² = 0.
The enumeration then continues through every pair of indices. -/
def number (r : ℕ) : ℕ :=
  let p := pair Wire.unit 0
  let x := Wire.code 6 (pair p 0)
  let y := Wire.code 7 (pair p 0)
  let xx := Wire.mul x x
  let append := fun i j => pair i j + 1
  let yy := append (append 0 y) y
  let xy := append (append 0 x) y
  let atRow := fun tag q d => pair (pair tag q) d
  match r with
  | 0 => atRow 7 p yy
  | 1 => atRow 4 (pair Wire.unit xx) yy
  | 2 => atRow 1 0 (append yy xx)
  | 3 => atRow 4 (pair x x) yy
  | 4 => atRow 8 p xy
  | 5 => atRow 4 (pair x y) xy
  | 6 => atRow 8 p 0
  | 7 => atRow 4 (pair x y) 0
  | j+8 => j

lemma number_all (j : ℕ) : number (j+8) = j := rfl

def row (n r : ℕ) (i : Label) := (rule n (number r).unpair.1).entry (word (number r).unpair.2) i
def labels (n r : ℕ) := (rule n (number r).unpair.1).names (word (number r).unpair.2)
def columns (n k : ℕ) := insert (0 : Label) ((Finset.range k).biUnion (labels n))

def array (n k : ℕ) : Matrix (Fin k) (columns n k) ℚ :=
  Matrix.of fun r i => row n r.val i.val

def augmented (n k : ℕ) : Matrix (Option (Fin k)) (columns n k) ℚ :=
  Matrix.of fun r i => match r with
  | none => ind 0 i.val
  | some j => row n j.val i.val

theorem column_bound (n k : ℕ) : (columns n k).card ≤ 3*k+1 := by
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  calc
    _ ≤ ∑ r ∈ Finset.range k, (labels n r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ Finset.range k, 3 := Finset.sum_le_sum fun _ _ => Rule.size _ _
    _ = _ := by simp [mul_comm]

end RamifiedSpectrum

/- Bounds on every entry and sparsity. -/

namespace RamifiedSpectrum

theorem integral_entries (n k : ℕ) (r : Fin k) (i : columns n k) :
    (array n k) r i ∈ ({-2, -1, 0, 1, 2} : Finset ℚ) := by
  change (rule n (number r.val).unpair.1).entry (word (number r.val).unpair.2) i.val ∈ _
  generalize word (number r.val).unpair.2 = d
  cases rule n (number r.val).unpair.1 <;>
    simp only [Rule.entry, ind] <;> split_ifs <;> norm_num

theorem row_bound (n k : ℕ) (r : Fin k) :
    (Finset.univ.filter fun i => (array n k) r i ≠ 0).card ≤ 3 := by
  let v : Finset (columns n k) := Finset.univ.filter fun i => (array n k) r i ≠ 0
  have hs : v.image Subtype.val ⊆ labels n r.val := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Classical.byContradiction fun h => (Finset.mem_filter.mp hi).2 (Rule.zeros _ _ _ h)
  have hb := (Finset.card_le_card hs).trans (Rule.size _ _)
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hb
  exact hb

end RamifiedSpectrum


/-
## Why the sparse identities suffice

Use polynomials over the rationals, with a variable for each numerical label.
Pass to a maximal ideal and then take the countable subfield consisting exactly
of the labelled values. In the opposite direction evaluate in the field supplied
by the characteristic-zero transfer.
-/

noncomputable section
namespace RamifiedSpectrum

open Wire MvPolynomial

abbrev P := MvPolynomial ℕ ℚ

def Rule.poly : Rule → P
  | .vanish x => X x
  | .normalize x => X x - 1
  | .same x y => X x - X y
  | .opposite x y => X x + X y
  | .add x y z => X x - (X y + X z)
  | .mul x y z => X x - X y * X z

lemma Rule.vanishes {F : Type} [Field F] (f : P →+* F) (r : Rule) :
    f r.poly = 0 ↔ r.holds (fun i => f (X i)) := by
  cases r <;> simp [Rule.holds, Rule.poly, sub_eq_zero, eq_neg_iff_add_eq_zero]

def gen (n r : ℕ) := (rule n r).poly
def relations (n : ℕ) := Ideal.span (Set.range (gen n))

lemma proper_of_level {n : ℕ} (h : InZero n) : relations n ≠ ⊤ := by
  obtain ⟨F, f, z, hz⟩ := h
  obtain ⟨D⟩ := has_witnesses hz
  let φ : P →+* F := eval₂Hom (algebraMap ℚ F) D.read
  have inc : relations n ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change φ (gen n i) = 0
    rw [gen, Rule.vanishes]
    simpa only [φ, eval₂Hom_X'] using rule_iff.mpr D.laws i
  intro bad
  have h1 := inc (show (1 : P) ∈ relations n by rw [bad]; trivial)
  exact one_ne_zero ((map_one φ).symm.trans (RingHom.mem_ker.mp h1))

lemma countable_of_proper {n : ℕ} (h : relations n ≠ ⊤) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : Countable F), AtLevel F n := by
  obtain ⟨I, hm, inc⟩ := Ideal.exists_le_maximal _ h
  let K := P ⧸ I
  let : Field K := Ideal.Quotient.field I
  let φ : P →+* K := Ideal.Quotient.mk I
  have : CharZero K := charZero_of_injective_ringHom (φ.comp C).injective
  have hs : Laws n (fun i => φ (X i)) := by
    apply rule_iff.mp
    intro r
    rw [← Rule.vanishes]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (inc (Ideal.subset_span ⟨r, rfl⟩))
  exact ⟨hs.field, inferInstance, inferInstance, hs.countable, hs.level⟩

theorem proper_iff {n : ℕ} : relations n ≠ ⊤ ↔ InZero n := by
  refine ⟨fun h => ?_, proper_of_level⟩
  obtain ⟨F, f, z, _, hf⟩ := countable_of_proper h
  exact ⟨F, f, z, hf⟩

end RamifiedSpectrum
end

/-
## The row span

The rational span of all the enumerated monomial multiples is itself an ideal.
This lets us recognize properness by linear algebra. Each coefficient of a row
is computed directly by the signed indicators, without polynomial arithmetic.
-/

noncomputable section
namespace RamifiedSpectrum

open Nat MvPolynomial Submodule

def mono (d : Label) : P := monomial d.toFinsupp 1

lemma mono_empty : mono 0 = 1 := by
  rw [mono, Multiset.toFinsupp_zero, monomial_zero', map_one]

lemma variable_mono (x : ℕ) : (X x : P) = mono {x} := by
  rw [mono, Multiset.toFinsupp_singleton]
  rfl

lemma mono_mul (d e : Label) : mono d * mono e = mono (d+e) := by
  simp only [mono, monomial_mul, one_mul, Multiset.toFinsupp_add]

lemma coeff_mono (d e : Label) : coeff e.toFinsupp (mono d) = ind d e := by
  simp only [mono, coeff_monomial, EmbeddingLike.apply_eq_iff_eq, ind]

def multiple (n r : ℕ) : P := mono (word r.unpair.2) * gen n r.unpair.1

lemma basic_multiple (n i j : ℕ) : multiple n (pair i j) = mono (word j) * gen n i := by
  simp only [multiple, unpair_pair]

lemma extend_multiple (n r x : ℕ) :
    X x * multiple n r = multiple n (pair r.unpair.1 (pair r.unpair.2 x + 1)) := by
  rw [basic_multiple, word_pair, multiple, ← mul_assoc, variable_mono, mono_mul, add_comm]

lemma row_mul_var (n x : ℕ) (p : P) (h : p ∈ span ℚ (Set.range (multiple n))) :
    X x * p ∈ span ℚ (Set.range (multiple n)) := by
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨r,rfl⟩ := hp
    exact subset_span ⟨_, (extend_multiple n r x).symm⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [mul_add]; exact add_mem hp hq
  | smul a p _ hp => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hp

lemma row_mul (n : ℕ) (p : P) (h : p ∈ span ℚ (Set.range (multiple n))) (q : P) :
    q * p ∈ span ℚ (Set.range (multiple n)) := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ a h
  | add x y hx hy => rw [add_mul]; exact add_mem hx hy
  | mul_X q x hq =>
    rw [mul_comm q, mul_assoc]
    exact row_mul_var n x _ hq

def spanIdeal (n : ℕ) : Ideal P where
  carrier := ↑(span ℚ (Set.range (multiple n)))
  zero_mem' := zero_mem _
  add_mem' := fun hx hy => add_mem hx hy
  smul_mem' := fun q p hp => row_mul n p hp q

theorem span_ideal (n : ℕ) : relations n = spanIdeal n := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨r, rfl⟩
    change gen n r ∈ span ℚ (Set.range (multiple n))
    exact subset_span ⟨pair r 0, by rw [basic_multiple, word, mono_empty, one_mul]⟩
  · intro p hp
    change p ∈ span ℚ (Set.range (multiple n)) at hp
    induction hp using Submodule.span_induction with
    | mem p h =>
      obtain ⟨r,rfl⟩ := h
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r.unpair.1, rfl⟩)
    | zero => exact zero_mem _
    | add _ _ _ _ hp hq => exact add_mem hp hq
    | smul a p _ hp => rw [smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ hp

def entries : P →ₗ[ℚ] Label → ℚ where
  toFun p i := coeff i.toFinsupp p
  map_add' _ _ := funext fun _ => coeff_add _ _ _
  map_smul' _ _ := funext fun _ => coeff_smul _ _ _

lemma entries_inj : Function.Injective entries := by
  intro p q h
  ext d
  have he : coeff (Finsupp.toMultiset d).toFinsupp p =
      coeff (Finsupp.toMultiset d).toFinsupp q := congrFun h (Finsupp.toMultiset d)
  simpa only [Finsupp.toMultiset_toFinsupp] using he

lemma entries_one : entries 1 = ind 0 := by
  rw [← mono_empty]
  exact funext (coeff_mono 0)

lemma entries_multiple (n r : ℕ) : entries (multiple n (number r)) = row n r := by
  funext i
  change coeff i.toFinsupp (mono (word (number r).unpair.2) * (rule n (number r).unpair.1).poly) =
    (rule n (number r).unpair.1).entry (word (number r).unpair.2) i
  cases rule n (number r).unpair.1 <;>
    simp only [Rule.poly, Rule.entry, variable_mono, mul_sub, mul_add, mul_one, mono_mul,
      coeff_sub, coeff_add, coeff_mono]

theorem improper_iff (n : ℕ) : relations n = ⊤ ↔ ind 0 ∈ span ℚ (Set.range (row n)) := by
  rw [Ideal.eq_top_iff_one, span_ideal]
  change (1 : P) ∈ span ℚ (Set.range (multiple n)) ↔ _
  have eq : Set.range (row n) = entries '' Set.range (multiple n) := by
    rw [← Set.range_comp]
    ext x
    constructor
    · rintro ⟨r,rfl⟩
      exact ⟨number r, entries_multiple n r⟩
    · rintro ⟨r,rfl⟩
      exact ⟨r+8, (entries_multiple n (r+8)).symm⟩
  rw [eq, ← Submodule.apply_mem_span_image_iff_mem_span entries_inj, entries_one]

end RamifiedSpectrum
end

/-
## Finite rank obstructions

A dependence has finite support. On any finite prefix the labels outside our
column set are identically zero. Thus adjoining the unit row increases the
rank exactly when that prefix does not certify an obstruction.
-/

noncomputable section
namespace RamifiedSpectrum
open Submodule

def prefixSpace (n k : ℕ) := span ℚ (Set.range fun i : Fin k => row n i.val)

lemma prefix_mono (n : ℕ) {j k : ℕ} (h : j ≤ k) : prefixSpace n j ≤ prefixSpace n k := by
  apply span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.castLE h, rfl⟩

lemma mem_prefix (n : ℕ) (x : Label → ℚ) :
    x ∈ span ℚ (Set.range (row n)) ↔ ∃ k, x ∈ prefixSpace n k := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, rfl⟩ := hy
      exact ⟨r+1, subset_span ⟨⟨r, Nat.lt_succ_self _⟩, rfl⟩⟩
    | zero => exact ⟨0, zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨i, hi⟩ := hy
      obtain ⟨j, hj⟩ := hz
      exact ⟨max i j, add_mem (prefix_mono n (le_max_left _ _) hi)
        (prefix_mono n (le_max_right _ _) hj)⟩
    | smul a y _ hy =>
      obtain ⟨j,hj⟩ := hy
      exact ⟨j, Submodule.smul_mem _ a hj⟩
  · rintro ⟨k, h⟩
    exact span_mono (s := Set.range fun i : Fin k => row n i.val)
      (by rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩) h

lemma zero_off_prefix {n k : ℕ} {x : Label → ℚ} (hx : x ∈ prefixSpace n k)
    (i : Label) (hi : i ∉ columns n k) : x i = 0 := by
  unfold prefixSpace at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r, rfl⟩ := hy
    apply Rule.zeros
    exact fun h => hi (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨r.val, Finset.mem_range.mpr r.isLt, h⟩))
  | zero => rfl
  | add y z _ _ hy hz => simp only [Pi.add_apply, hy, hz, add_zero]
  | smul a y _ hy => simp only [Pi.smul_apply, hy, smul_zero]

def crop (n k : ℕ) : (Label → ℚ) →ₗ[ℚ] (columns n k → ℚ) where
  toFun x i := x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma crop_space (n k : ℕ) :
    span ℚ (Set.range (array n k).row) = (prefixSpace n k).map (crop n k) := by
  rw [prefixSpace, Submodule.map_span, ← Set.range_comp]
  rfl

lemma cropped_iff (n k : ℕ) : crop n k (ind 0) ∈ span ℚ (Set.range (array n k).row) ↔
    ind 0 ∈ prefixSpace n k := by
  rw [crop_space]
  constructor
  · rintro ⟨x,hx,he⟩
    have eq : x = ind 0 := by
      funext i
      by_cases hi : i ∈ columns n k
      · exact congrFun he ⟨i, hi⟩
      · have h0 : (0 : Label) ≠ i := fun h => hi (h ▸ Finset.mem_insert_self _ _)
        rw [zero_off_prefix hx i hi, ind, if_neg h0]
    exact eq ▸ hx
  · exact fun h => ⟨_, h, rfl⟩

lemma rank_iff (n k : ℕ) :
    (array n k).rank < (augmented n k).rank ↔ ind 0 ∉ prefixSpace n k := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, ← cropped_iff]
  constructor
  · intro h hin
    apply h.not_ge
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    cases r with
    | none => exact hin
    | some j => exact subset_span ⟨j, rfl⟩
  · intro h
    apply Submodule.finrank_lt_finrank_of_lt
    constructor
    · apply span_mono
      rintro _ ⟨r,rfl⟩
      exact ⟨some r,rfl⟩
    · exact fun rev => h (rev (subset_span ⟨none, rfl⟩))

theorem rank_test (n : ℕ) : (∀ k, (array n k).rank < (augmented n k).rank) ↔ InZero n := by
  simp only [rank_iff, ← proper_iff, Ne, improper_iff, mem_prefix, not_exists]

end RamifiedSpectrum
end

/-
## An executable test for a fixed pair of integers

Use rational orthogonal elimination. Subtracting the projection onto the first
row kills it and quotients by exactly its span. A zero row acts as the identity.
The residual vector has positive squared length precisely for the rank increase.
-/

namespace RamifiedSpectrum
open Submodule

section
variable {ι : Type} [Fintype ι]

def projectOff (u : ι → ℚ) : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun x := x - ((u ⬝ᵥ x) / (u ⬝ᵥ u)) • u
  map_add' x y := by
    rw [dotProduct_add, add_div, add_smul]
    abel
  map_smul' a x := by
    rw [dotProduct_smul, smul_eq_mul, mul_div_assoc]
    simp only [RingHom.id_apply, smul_sub, smul_smul]

lemma projectOff_self (u : ι → ℚ) : projectOff u u = 0 := by
  by_cases h : u = 0
  · rw [h, map_zero]
  · change u - ((u ⬝ᵥ u) / (u ⬝ᵥ u)) • u = 0
    rw [div_self (mt dotProduct_self_eq_zero.mp h), one_smul, sub_self]

lemma projectOff_span (u x : ι → ℚ) (s : Set (ι → ℚ)) :
    projectOff u x ∈ span ℚ (projectOff u '' s) ↔ x ∈ span ℚ (insert u s) := by
  rw [Submodule.span_image, mem_span_insert]
  constructor
  · rintro ⟨z, hz, he⟩
    have h0 : projectOff u (x-z) = 0 := by rw [map_sub, he, sub_self]
    have eq := sub_eq_zero.mp h0
    exact ⟨(u ⬝ᵥ (x-z)) / (u ⬝ᵥ u), z, hz, sub_eq_iff_eq_add.mp eq⟩
  · rintro ⟨a,z,hz,rfl⟩
    exact ⟨z, hz, by rw [map_add, map_smul, projectOff_self, smul_zero, zero_add]⟩

def survives : List (ι → ℚ) → (ι → ℚ) → Bool
  | [], x => decide (0 < x ⬝ᵥ x)
  | u::us, x => survives (us.map (projectOff u)) (projectOff u x)
termination_by us _ => us.length
decreasing_by simp

lemma survives_iff : ∀ (us : List (ι → ℚ)) (x : ι → ℚ),
    survives us x = true ↔ x ∉ span ℚ {y | y ∈ us}
  | [], x => by
    have h : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    simpa only [survives, decide_eq_true_eq, List.not_mem_nil, Set.ofPred_false,
      span_empty, Submodule.mem_bot, ← dotProduct_self_eq_zero] using
        (lt_iff_le_and_ne.trans (and_iff_right h)).trans ne_comm
  | u::us, x => by
    have h₁ : {y | y ∈ us.map (projectOff u)} = projectOff u '' {y | y ∈ us} := by
      ext y
      simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
    have h₂ : {y | y ∈ u::us} = insert u {y | y ∈ us} := by ext y; simp
    rw [survives, survives_iff (us.map (projectOff u)), h₁, h₂, projectOff_span]
termination_by us _ => us.length
decreasing_by simp

end

def test (n k : ℕ) : Bool :=
  survives (List.ofFn (array n k).row) (fun i => ind 0 i.val)

theorem test_rank (n k : ℕ) :
    test n k = true ↔ (array n k).rank < (augmented n k).rank := by
  have hs : {y | y ∈ List.ofFn (array n k).row} = Set.range (array n k).row := by
    ext x
    exact List.mem_ofFn' _ _
  rw [test, survives_iff, hs, rank_iff, ← cropped_iff]
  rfl

end RamifiedSpectrum

/-
## Materialized rows for evaluation

Save all coordinates between elimination steps to avoid reevaluating nested
projections. This implementation returns the same Boolean as the abstract test.
-/

namespace RamifiedSpectrum
section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Table (ι : Type) := Finset (ι × ℚ)

def save (x : ι → ℚ) : Table ι := Finset.univ.image fun i => (i,x i)

def load (s : Table ι) (i : ι) := ∑ p ∈ s, if p.1 = i then p.2 else 0

lemma load_save (x : ι → ℚ) : load (save x) = x := by
  funext i
  unfold load save
  rw [Finset.sum_image]
  · simp
  · exact fun a _ b _ h => congrArg Prod.fst h

def remove (u x : Table ι) : Table ι :=
  let a := load u
  let b := load x
  let c := (a ⬝ᵥ b) / (a ⬝ᵥ a)
  save (b - c • a)

lemma remove_save (u x : ι → ℚ) :
    remove (save u) (save x) = save (projectOff u x) := by
  unfold remove
  rw [load_save, load_save]
  rfl

def cached : List (Table ι) → Table ι → Bool
  | [], x => decide (0 < load x ⬝ᵥ load x)
  | u::us, x => cached (us.map (remove u)) (remove u x)
termination_by us _ => us.length
decreasing_by simp

lemma cached_eq : ∀ (us : List (ι → ℚ)) (x : ι → ℚ),
    cached (us.map save) (save x) = survives us x
  | [], x => by simp only [List.map_nil, cached, load_save, survives]
  | u::us, x => by
    rw [List.map_cons, cached, List.map_map, remove_save, survives,
      ← cached_eq (us.map (projectOff u)), List.map_map]
    simp only [Function.comp_def, remove_save]
termination_by us _ => us.length
decreasing_by simp

end

def check (n k : ℕ) : Bool :=
  cached ((List.ofFn (array n k).row).map save) (save fun i => ind 0 i.val)

lemma check_eq (n k : ℕ) : check n k = test n k := cached_eq _ _

end RamifiedSpectrum


/-
## The spectrum and finite certificates for its complement
-/

namespace RamifiedSpectrum

theorem spectrum (n : ℕ) : (∀ k, check n k = true) ↔ KaplanskyUInvariant.IsUInvariant n := by
  simp only [check_eq, test_rank, rank_test, zero_characteristic_iff]

theorem obstruction_persists (n : ℕ) {j k : ℕ} (h : j ≤ k)
    (bad : check n j = false) : check n k = false := by
  simp only [← Bool.not_eq_true, check_eq, test_rank, rank_iff, not_not] at bad ⊢
  exact prefix_mono n h bad

theorem countable_realization (n : ℕ) : KaplanskyUInvariant.IsUInvariant n ↔
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : Countable F),
      IsGreatest (QuadraticForm.anisotropicDims F) n := by
  constructor
  · intro h
    obtain ⟨F, f, z, c, hv⟩ := countable_of_proper
      (proper_of_level (zero_characteristic_iff.mp h))
    exact ⟨F, f, z, c, level_iff.mpr hv⟩
  · rintro ⟨F, f, z, c, hv⟩
    exact ⟨F, f, inferInstance, hv⟩

theorem finite_obstruction (n : ℕ) : ¬ KaplanskyUInvariant.IsUInvariant n ↔
    ∃ (k : ℕ) (q : Fin k → ℤ) (d : ℤ), 0 < d ∧
      (∑ i, (q i : ℚ) • (array n k).row i) =
        (d : ℚ) • (fun j : columns n k => ind 0 j.val) := by
  rw [← spectrum, not_forall]
  simp only [check_eq, test_rank, rank_iff, not_not, ← cropped_iff,
    Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro k
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) a
    have hh (i : Fin k) : ∃ q : ℤ, (q : ℚ) = (d.val : ℚ) * a i := by
      have hi := hd i
      rw [Algebra.smul_def] at hi
      exact hi
    choose q hq using hh
    refine ⟨q, d.val, d.property, ?_⟩
    change _ = (d.val : ℚ) • crop n k (ind 0)
    rw [← ha, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hq, smul_smul]
  · rintro ⟨q, d, hd, he⟩
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    refine ⟨fun i => (d : ℚ)⁻¹ * (q i : ℚ), ?_⟩
    have hh := congrArg (fun x => (d : ℚ)⁻¹ • x) he
    rw [smul_smul, inv_mul_cancel₀ hd0, one_smul, Finset.smul_sum] at hh
    simp only [smul_smul] at hh
    exact hh

end RamifiedSpectrum

def OMA.answer : Set ℕ := {n | ∀ k, RamifiedSpectrum.check n k = true}

theorem OMA.solution : KaplanskyUInvariant.u_invariant_values.answer = OMA.answer →
    type_of% @KaplanskyUInvariant.u_invariant_values := by
  intro h
  rw [h]
  exact RamifiedSpectrum.spectrum
