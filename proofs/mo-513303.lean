import OMAStatements.S_mo_513303
import Mathlib

/-!
# Splitting conditions from Dedekind zetas alone

Henri Cohen, https://mathoverflow.net/questions/513303
Proof and implementation by @asieke with GPT-6.3 Astra.

Write h(g) for b(⟨g⟩). At each positive n, expand h(g^n) as a
rational combination of the coset marks D_H(g). To see this, extend
K ↦ b(⟨x^n | x ∈ K⟩) to the whole subgroup poset as written. Upper
Möbius inversion gives coefficients c_H for the tests g ∈ H. Average
over conjugation. The weight of D_H is now c_H |H| / |G|.

Use these weights on the Euler logs at ns and multiply by μ(n)/n.
In total local degree d the coefficient is h(g^d)/d times the sum of
μ(n) over divisors n of d retained. Thus only the desired linear
coefficient survives for d ≤ N. Higher coefficients have modulus at
most one. The geometric bound follows after summing over primes.
The proof also justifies the rearrangements by absolute convergence.
For example at s=2, N=20, the analytic truncation error is below
2 × 10^(-12). When evaluating the finite formula, additionally budget
the input log errors multiplied by the absolute values of their
coefficients. Use the branch fixed by the Euler expansion.

Only finitely many power maps occur, indexed by n modulo the group
exponent. One may use any other rational weights realizing the same
pointwise expansion, since the argument after 'combine' uses only
that expansion. As background, compare Artin induction and B. Alberts,
https://arxiv.org/abs/2406.18190, on factoring Frobenian Euler products.
The use of subgroup inversion here avoids computing any irreducibles.
The arithmetic interpretation uses the standard Frobenius orbit rule
as described in the statement. The Lean development starts from these
unramified Euler data.

## The S₅ quintic asked for in the question

Here is a smaller list of fields. In order take the fixed fields of
S₅, A₅, a point stabilizer S₄, the affine group on five points, a
two-set stabilizer, A₄ fixing a point, and the pointwise stabilizer S₃
of two points. Write L for the column of their incomplete log zetas.
Rows below give the expansion for each type in the first power.
The line label gives all cycle lengths, including ones.

```
subgroups: S5 A5 S4 AGL1(5) S2xS3 A4 S3
fixed field degrees: 1 2 5 6 10 10 20
11111 1/120 -1/40 -11/120 1/24 -1/120 1/30 1/20
2111 -1/12 1/12 1/4 -1/12 1/12 -1/6 0
221 -3/8 1/8 1/8 1/8 3/8 0 -1/4
311 1/6 0 1/6 -1/6 -1/6 1/6 0
32 5/6 -1/3 -1/2 -1/6 1/6 1/6 0
41 1/4 -1/4 1/4 1/4 -1/4 0 0
5 1/5 2/5 -1/5 0 -1/5 -1/5 1/5
```

Call the rows R_u. For target type t, take at n the sum of R_u over u
for which an n-th power of type u has type t (a part f splits into
gcd(n,f) equal parts). Dot this sum with L(ns) and multiply by μ(n)/n.
For instance for t=5 only R_5 is used, and only for 5 ∤ n. Thus just
degrees 1,2,5,10,10,20 suffice for that particular type.

The Python companion below checks the rows at all 120 elements and all
60 power residues for every type, using exact fractions. Its optional
last test explains the largest degree 20. For each subgroup H of
index below 20 the class function w with values 6 at identity, −2 on
double transpositions, 1 on 5-cycles and zero elsewhere has sum zero
on H. Hence ∑_g w(g) D_H(g) = [G:H] ∑_{h∈H} w(h) = 0. Such marks cannot
span e.g. the 5-cycle indicator. This is an optimality observation only
for linear expansion by coset marks in this closure. To check all
subgroups start at the trivial one and adjoin one element at a time,
using one representative of each remaining left coset gH. The enumeration obtains 156 subgroups. Both finite S₅
checks are companion calculations, separate from the general theorem.

```python
"""Small-degree marks and a splitting-prime zeta calculator for the full S5."""
from itertools import permutations
from fractions import Fraction as Q
from math import gcd

def mul(a,b):
    return tuple(a[i] for i in b)

def inv(a):
    return tuple(a.index(i) for i in range(len(a)))

def shape(a):
    seen = set()
    lengths = []
    for i in range(len(a)):
        if i not in seen:
            length = 0
            while i not in seen:
                seen.add(i)
                length += 1
                i = a[i]
            lengths.append(length)
    return ''.join(map(str,sorted(lengths,reverse=True)))

def cyclic(a):
    powers = [tuple(range(len(a)))]
    while True:
        y = mul(a,powers[-1])
        if y == powers[0]:
            return powers
        powers.append(y)

G = list(permutations(range(5)))
T = ['11111','2111','221','311','32','41','5']
C = {g: cyclic(g) for g in G}
reps = {shape(g):g for g in G}
def even(g):
    return (5-len(shape(g)))%2==0

D = [G,
     [g for g in G if even(g)],
     [g for g in G if g[0]==0],
     [g for g in G if all((g[i]-g[0])%5 == i*(g[1]-g[0])%5 for i in range(5))],
     [g for g in G if set(g[:2])=={0,1}],
     [g for g in G if g[0]==0 and even(g)],
     [g for g in G if g[:2]==(0,1)]]
U = ['S5','A5','S4','AGL1(5)','S2xS3','A4','S3']
def marks(g):
    conj = [mul(mul(y,g),inv(y)) for y in G]
    return [Q(sum(x in H for x in conj),len(H)) for H in D]

A = {g:marks(g) for g in G}
def solve(values):
    M = [A[reps[t]] + [Q(values[t])] for t in T]
    for i in range(len(T)):
        k = next(k for k in range(i,len(T)) if M[k][i])
        M[i],M[k] = M[k],M[i]
        M[i] = [x/M[i][i] for x in M[i]]
        for k in range(len(T)):
            if i != k:
                M[k] = [x - M[k][i]*y for x,y in zip(M[k],M[i])]
    return [row[-1] for row in M]

def power_type(g,n):
    return shape(C[g][n%len(C[g])])

def coeff(t,n):
    return solve({u:power_type(reps[u],n)==t for u in T})

def mu(n):
    m,j = 1,2
    while j*j <= n:
        if n%j == 0:
            n //= j
            if n%j == 0:
                return 0
            m = -m
        j += 1
    return -m if n>1 else m

def splitting(t,s,N,logz):
    # logz(u,w) is the canonical incomplete Dedekind log at w
    # of the field fixed by subgroup u.
    assert t in T and s.real>1 and N>=1
    return sum(Q(mu(n),n)*a*logz(u,n*s)
               for n in range(1,N+1) if mu(n)
               for a,u in zip(coeff(t,n),U) if a)

if __name__ == '__main__':
    print('subgroups:',*U)
    for H in D:
        assert all(mul(a,b) in H for a in H for b in H)
    print('fixed field degrees:',*(len(G)//len(H) for H in D))
    for t in T:
        print(t,*(str(a) for a in coeff(t,1)))
    checks = 0
    assert all(60%len(C[g])==0 for g in G)
    for t in T:
        for n in range(1,61):
            a = coeff(t,n)
            assert a==coeff(t,gcd(n,60))
            for g in G:
                assert sum(x*y for x,y in zip(a,A[g])) == (power_type(g,n)==t)
                checks += 1
    print('exact power checks:',checks)

    # Optional check of minimal largest index for linear recovery at s.
    def grow(H,g):
        K = set(H)
        queue = list(H)
        while queue:
            u = queue.pop()
            for h in H:
                v = mul(mul(u,g),h)
                if v not in K:
                    K.add(v)
                    queue.append(v)
        return frozenset(K)

    def subgroups():
        trivial = frozenset(G[:1])
        known = {trivial}
        queue = [trivial]
        while queue:
            H = queue.pop()
            yield H
            if len(H)==120:
                continue
            left = set(G)-H
            while left:
                g = min(left)
                left.difference_update(mul(g,h) for h in H)
                K = grow(H,g)
                if K not in known:
                    known.add(K)
                    queue.append(K)
    groups = list(subgroups())
    w = {'11111':6, '221':-2, '5':1}
    for H in groups:
        if len(H)>6:
            assert sum(w.get(shape(g),0) for g in H)==0
    print('verified index obstruction on',len(groups),'subgroups')
```
-/

namespace SplitPrime
open OMA.S_mo_513303 Finset Classical
noncomputable section
variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
lemma power_cyclic (x : G) (n : ℕ) :
    powered (Subgroup.zpowers x) n = Subgroup.zpowers (x^n) := by
  refine le_antisymm (iSup_le fun y => Subgroup.zpowers_le.mpr ?_)
    (le_iSup (fun t : Subgroup.zpowers x => Subgroup.zpowers ((t : G)^n))
      ⟨x,Subgroup.mem_zpowers x⟩)
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp y.property
  rw [← hj]
  exact Subgroup.mem_zpowers_iff.mpr ⟨j, by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]⟩

local instance : LocallyFiniteOrder (Subgroup G) :=
  LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _

lemma inverse (x : G) (K : Subgroup G) :
    ∑ H : Subgroup G, ((IncidenceAlgebra.mu ℤ H K : ℂ) *
      (if x ∈ H then (1:ℂ) else 0)) =
      if Subgroup.zpowers x = K then (1:ℂ) else 0 := by
  let L := Subgroup.zpowers x
  have e : ∑ H ∈ Icc L K, (IncidenceAlgebra.mu ℤ H K : ℂ) =
      if L = K then (1:ℂ) else 0 := by
    have h := congrArg (Int.cast (R:=ℂ)) (IncidenceAlgebra.sum_Icc_mu_left (𝕜:=ℤ) L K)
    simpa using h
  refine Eq.trans ?_ e
  symm
  refine sum_congr rfl (g:=fun H => (IncidenceAlgebra.mu ℤ H K : ℂ) *
      if x ∈ H then (1:ℂ) else 0) ?_ |>.trans ?_
  · intro H h
    simp [Subgroup.zpowers_le.mp (mem_Icc.mp h).1]
  · apply sum_subset (subset_univ _)
    intro H _ h
    by_cases hx : x ∈ H
    · have hk : ¬ H ≤ K := fun hk => h (mem_Icc.mpr ⟨Subgroup.zpowers_le.mpr hx,hk⟩)
      simp [IncidenceAlgebra.apply_eq_zero_of_not_le hk]
    · simp [hx]

def raw (b : Subgroup G → ℤ) (n : ℕ) (H : Subgroup G) : ℂ :=
  ∑ K : Subgroup G, (IncidenceAlgebra.mu ℤ H K : ℂ) * b (powered K n)

lemma decode (x : G) (n : ℕ) (b : Subgroup G → ℤ) :
    ∑ H : Subgroup G, raw b n H * (if x ∈ H then (1:ℂ) else 0) =
      (b (Subgroup.zpowers (x^n)) : ℂ) := by
  simp only [raw,sum_mul]
  rw [sum_comm]
  simp_rw [mul_right_comm _ (Int.cast (R:=ℂ) (b _)),← sum_mul, inverse]
  simp [power_cyclic]

lemma combine (x : G) (n : ℕ) (b : Subgroup G → ℤ)
    (hb : ∀ u y : G, b (Subgroup.zpowers (y * u * y⁻¹)) = b (Subgroup.zpowers u)) :
    ∑ H : Subgroup G, weight b n H * mark H x = (b (Subgroup.zpowers (x^n)) : ℂ) := by
  let f := fun (H : Subgroup G) (y : G) =>
    raw b n H * (if y * x * y⁻¹ ∈ H then (1:ℂ) else 0)
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (∑ H : Subgroup G, ∑ y : G, f H y) / Fintype.card G := by
      rw [sum_div]
      refine sum_congr rfl fun H _ => ?_
      have hH : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
      simp only [weight, mark, f, raw, ← mul_sum]
      field_simp
    _ = _ := by
      rw [sum_comm]
      simp only [f,decode,conj_pow,hb,sum_const,card_univ,nsmul_eq_mul]
      field_simp

end
end SplitPrime

namespace SplitPrime
open OMA.S_mo_513303 Finset Classical
noncomputable section
variable {G : Type} [Group G] [Fintype G]

def slice (b : Subgroup G → ℤ) (x : G) (z : ℂ) (N d : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℂ) / n *
    ∑ H : Subgroup G, weight b n H * localLog H x z n d

def partialMu (N d : ℕ) : ℂ :=
  ∑ n ∈ (Icc 1 N).filter (· ∣ d), (ArithmeticFunction.moebius n : ℂ)

lemma extract (b : Subgroup G → ℤ) (x : G) (z : ℂ) (N d : ℕ)
    (hb : ∀ u y : G, b (Subgroup.zpowers (y * u * y⁻¹)) = b (Subgroup.zpowers u)) :
    slice b x z N d =
    partialMu N d * (b (Subgroup.zpowers (x^d)) : ℂ) * z^d / d := by
  unfold partialMu slice
  rw [sum_filter,sum_mul,sum_mul,sum_div]
  refine sum_congr rfl fun n hn => ?_
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (show 0 < n from (mem_Icc.mp hn).1)
  by_cases he : n ∣ d
  · simp only [localLog,if_pos he, ← mul_div_assoc, ← mul_assoc, ← sum_div, ← sum_mul]
    rw [combine _ _ b hb,← pow_mul,Nat.div_mul_cancel he]
    field_simp
  · simp [localLog,he]

lemma mu_exact (N d : ℕ) (hd : 0 < d) (hle : d ≤ N) :
    partialMu N d = if d = 1 then 1 else 0 := by
  have hs : (Icc 1 N).filter (· ∣ d) = d.divisors := by
    ext n
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hd.ne'⟩,
      fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hd,(Nat.le_of_dvd hd h.1).trans hle⟩,h.1⟩⟩
  rw [partialMu,hs, ← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  simp

lemma mu_bound (N d : ℕ) (hd : 0 < d) : ‖partialMu N d‖ ≤ d := by
  let t := (Icc 1 N).filter (· ∣ d)
  have sub : t ⊆ Icc 1 d := fun _ h => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1,
    Nat.le_of_dvd hd (mem_filter.mp h).2⟩
  calc
    _ ≤ ∑ n ∈ t, ‖(ArithmeticFunction.moebius n : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ t, (1:ℝ) := by
      apply sum_le_sum
      intro n _
      rcases ArithmeticFunction.moebius_eq_or n with h|h|h <;> simp [h]
    _ ≤ d := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (show t.card ≤ d by simpa using card_le_card sub)

omit [Fintype G] in
lemma test_le (b : Subgroup G → ℤ) (ht : ∀ H, b H = 0 ∨ b H = 1)
    (H : Subgroup G) : ‖(b H : ℂ)‖ ≤ 1 := by
  rcases ht H with h|h <;> simp [h]

lemma slice_bound (b : Subgroup G → ℤ) (x : G) (z : ℂ) (N d : ℕ) (hd : 0 < d)
    (ht : ∀ H, b H = 0 ∨ b H = 1)
    (hb : ∀ u y : G, b (Subgroup.zpowers (y * u * y⁻¹)) = b (Subgroup.zpowers u)) :
    ‖slice b x z N d‖ ≤ ‖z‖^d := by
  rw [extract _ _ _ _ _ hb, norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,
    div_le_iff₀ (by positivity : 0 < (d:ℝ))]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mu_bound N d hd) (test_le b ht _) (norm_nonneg _) (by positivity))
    (by positivity : 0 ≤ ‖z‖^d))
  rw [mul_one,mul_comm]

end
end SplitPrime

namespace SplitPrime
open OMA.S_mo_513303 Finset Classical
noncomputable section
variable {G : Type} [Group G] [Fintype G]

lemma finite_tsum {ι : Type} (t : Finset ι) (c : ι → ℂ) (f : ι → ℕ × ℕ → ℂ)
    (hf : ∀ i ∈ t, Summable (f i)) :
    Summable (fun v => ∑ i ∈ t, c i * f i v) ∧
    (∑ i ∈ t, c i * ∑' v, f i v) = ∑' v, ∑ i ∈ t, c i * f i v := by
  have h : ∀ i ∈ t, Summable (fun v => c i * f i v) := fun i hi => (hf i hi).mul_left _
  exact ⟨summable_sum h, by rw [Summable.tsum_finsetSum h]; simp_rw [tsum_mul_left]⟩

def major (s : ℂ) (p : ℕ) : ℝ := 1 / (p:ℝ)^s.re

def rho (s : ℂ) : ℝ := (2:ℝ)^(-s.re)

lemma major_sum (s : ℂ) (hs : 1 < s.re) : Summable (major s) :=
  Real.summable_one_div_nat_rpow.mpr hs

lemma major_nn (s : ℂ) (p : ℕ) : 0 ≤ major s p := by unfold major; positivity

lemma rho_nn (s : ℂ) : 0 ≤ rho s := by unfold rho; positivity

lemma rho_lt (s : ℂ) (hs : 1 < s.re) : rho s < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

variable {P : Set ℕ} {s : ℂ}

lemma decay (hp : ∀ p ∈ P, Nat.Prime p) (hs : 1 < s.re) (p k : ℕ) :
    ‖variableAt P s p‖^(k+1) ≤ major s p * rho s ^ k := by
  rw [pow_succ']
  apply mul_le_mul _ _ (by positivity) (major_nn _ _)
  · unfold variableAt
    split_ifs with h
    · have pos : (0:ℝ) < p := by exact_mod_cast (hp p h).pos
      rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos pos, Complex.neg_re,
        Real.rpow_neg pos.le,major,one_div]
    · rw [norm_zero]
      exact major_nn _ _
  · apply pow_le_pow_left₀ (norm_nonneg _)
    unfold variableAt
    split_ifs with h
    · have pos : (0:ℝ) < p := by exact_mod_cast (hp p h).pos
      rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos pos,Complex.neg_re]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num)
        (by exact_mod_cast (hp p h).two_le) (by linarith)
    · rw [norm_zero]
      exact rho_nn _

def term (P : Set ℕ) (F : ℕ → G) (s : ℂ) (n : ℕ) (H : Subgroup G)
    (v : ℕ × ℕ) : ℂ :=
  localLog H (F v.1) (variableAt P s v.1) n (v.2+1)

lemma term_sum (hp : ∀ p ∈ P, Nat.Prime p) (F : ℕ → G) (hs : 1 < s.re)
    (n : ℕ) (H : Subgroup G) : Summable (term P F s n H) := by
  obtain ⟨M,hM⟩ := Finite.exists_le (fun x => ‖mark H x‖)
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  have h := (major_sum s hs).mul_of_nonneg
    (summable_geometric_of_lt_one (rho_nn s) (rho_lt s hs))
    (major_nn s) (fun k => pow_nonneg (rho_nn s) k)
  apply Summable.of_norm_bounded (h.mul_left (M * n))
  rintro ⟨p,k⟩
  change ‖localLog H (F p) (variableAt P s p) n (k+1)‖ ≤ M * n * (major s p * rho s ^ k)
  have hmaj := major_nn s p
  have hr := rho_nn s
  unfold localLog
  split
  · rw [norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
    apply le_trans (div_le_self (by positivity) (by simp))
    rw [mul_right_comm M]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hM _) (decay hp hs p k) (by positivity) hM') (by positivity)
  · rw [norm_zero]
    positivity

def blockTerm (P : Set ℕ) (F : ℕ → G) (s : ℂ) (b : Subgroup G → ℤ)
    (N : ℕ) (v : ℕ × ℕ) : ℂ :=
  slice b (F v.1) (variableAt P s v.1) N (v.2+1)

lemma swap (hp : ∀ p ∈ P, Nat.Prime p) (F : ℕ → G) (hs : 1 < s.re)
    (b : Subgroup G → ℤ) (N : ℕ) :
    Summable (blockTerm P F s b N) ∧
    approxSum P F s b N = ∑' v, blockTerm P F s b N v := by
  have e (n : ℕ) := finite_tsum univ (weight b n) (term P F s n)
    (fun H _ => term_sum hp F hs n H)
  have t := finite_tsum (Icc 1 N) (fun n => (ArithmeticFunction.moebius n : ℂ) / n)
    (fun n v => ∑ H : Subgroup G, weight b n H * term P F s n H v) (fun n _ => (e n).1)
  refine ⟨t.1,Eq.trans ?_ t.2⟩
  refine sum_congr rfl fun n _ => congrArg ((ArithmeticFunction.moebius n : ℂ) / n * ·) ?_
  rw [← (e n).2]
  refine sum_congr rfl fun H _ => congrArg (weight b n H * ·) ?_
  exact (term_sum hp F hs n H).tsum_prod.symm

end
end SplitPrime

namespace SplitPrime
open OMA.S_mo_513303 Finset Classical
noncomputable section
variable {G : Type} [Group G] [Fintype G]
variable {P : Set ℕ} {s : ℂ}

lemma initial (b : Subgroup G → ℤ) (x : G) (z : ℂ) (N : ℕ) (hN : 0 < N)
    (hb : ∀ u y : G, b (Subgroup.zpowers (y * u * y⁻¹)) = b (Subgroup.zpowers u)) :
    ∑ k ∈ range N, slice b x z N (k+1) = (b (Subgroup.zpowers x) : ℂ) * z := by
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hN)]
  · rw [extract _ _ _ _ _ hb,mu_exact N 1 (by decide) hN]
    simp
  · intro k hk h
    rw [extract _ _ _ _ _ hb,mu_exact N (k+1) (Nat.succ_pos k) (mem_range.mp hk)]
    simp [h]

lemma bound (hp : ∀ p ∈ P, Nat.Prime p) (F : ℕ → G) (hs : 1 < s.re)
    (b : Subgroup G → ℤ) (ht : ∀ H, b H = 0 ∨ b H = 1)
    (hb : ∀ u y : G, b (Subgroup.zpowers (y * u * y⁻¹)) = b (Subgroup.zpowers u))
    (N : ℕ) (hN : 0 < N) :
    ‖approxSum P F s b N - primeSum P F s b‖ ≤
      (∑' p, major s p) * rho s ^ N / (1 - rho s) := by
  have e := swap hp F hs b N
  let f := blockTerm P F s b N
  let g := fun p => (b (Subgroup.zpowers (F p)) : ℂ) * variableAt P s p
  have hg : Summable g := by
    refine Summable.of_norm_bounded (major_sum s hs) fun p => ?_
    unfold g
    rw [norm_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (test_le _ ht _) (norm_nonneg _))
    simpa using decay hp hs p 0
  let tail := fun v : ℕ × ℕ => f (v.1,v.2+N)
  let mj := fun v : ℕ × ℕ => major s v.1 * rho s ^ v.2 * rho s ^ N
  have htail (v : ℕ × ℕ) : ‖tail v‖ ≤ mj v := by
    refine (slice_bound _ _ _ _ _ (Nat.succ_pos _) ht hb).trans ?_
    unfold mj
    rw [mul_assoc,← pow_add]
    exact decay hp hs _ _
  have hm : Summable mj := ((major_sum s hs).mul_of_nonneg
    (summable_geometric_of_lt_one (rho_nn s) (rho_lt s hs))
    (major_nn s) (fun k => pow_nonneg (rho_nn s) k)).mul_right _
  have ha : Summable tail := Summable.of_norm_bounded hm htail
  have iden : approxSum P F s b N - primeSum P F s b = ∑' v, tail v := by
    rw [e.2,e.1.tsum_prod,ha.tsum_prod]
    change (∑' p, ∑' k, f (p,k)) - ∑' p, g p = _
    rw [← e.1.prod.tsum_sub hg]
    apply tsum_congr
    intro p
    have hi : ∑ k ∈ range N, f (p,k) = g p := initial b (F p) (variableAt P s p) N hN hb
    rw [← (e.1.prod_factor p).sum_add_tsum_nat_add N,hi,add_sub_cancel_left]
  rw [iden]
  refine (norm_tsum_le_tsum_norm ha.norm).trans ((ha.norm.tsum_le_tsum htail hm).trans ?_)
  rw [hm.tsum_prod]
  simp only [mj,tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one (rho_nn s) (rho_lt s hs)]
  exact le_of_eq (by ring)

end
end SplitPrime

open SplitPrime OMA.S_mo_513303 Filter

theorem OMA.solution : type_of% @OMA.S_mo_513303.main := by
  intro G _ _ P hp F b ht hb s hs
  have h := bound hp F hs b ht hb
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_,h⟩
  have l := ((tendsto_pow_atTop_nhds_zero_of_lt_one (rho_nn s) (rho_lt s hs)).const_mul
    (∑' p, major s p)).div_const (1 - rho s)
  rw [mul_zero,zero_div] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall fun _ => norm_nonneg _) ((eventually_gt_atTop 0).mono h)
