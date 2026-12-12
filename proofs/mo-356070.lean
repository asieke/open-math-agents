import OMAStatements.S_mo_356070
import Mathlib

/-!
# An integer search with one pivot per cusp

Henri Cohen, https://mathoverflow.net/questions/356070
Proof and implementation by @asieke with GPT-6.3 Astra.

Use the exponent criteria in the statement, weighting the cusp row t by
∏ p over the endpoint coordinates and ∏ (p−1) over the interior ones.
This incorporates cusp multiplicities up to a common scale. The sum is
r N ∏ (p+1), where r is twice the weight. Use all divisors, including 1
and N. No splitting by character is necessary.

The local factors of the matrix before weighting are p^(e−|i−j|).
Multiplication by a tridiagonal matrix with diagonal p² at the ends,
p²+1 inside and off-diagonal −p gives (p²−1)p^e times the identity.
Taking column sums also gives precisely the weight rule. Tensoring proves
the two facts needed here, namely the budget and uniqueness.

Add two integer variables to turn the congruences into equations. Start
with unit columns. At a row a, take a Bézout combination v of the current
columns C with a(v) = g the gcd of a(C). All earlier row values are fixed.
The possible next values before imposing bounds are a(x)+kg for integers k.
For g positive, project each column C to C−(a(C)/g)v. These columns
generate the entire integral kernel within the current lattice. With
g zero keep all columns and take k=0 only. The direction and projection
are independent of the current partial solution x. Compute them once.

Now impose each equality, then on the cusp rows require 0 ≤ a(x)+kg ≤ B,
where B is the remaining budget. Deduct the row value on descent.
Even for negative x coordinates these are just floor divisions. The
branch count is at most 1+floor(B/g) when g>0, and at most one otherwise.
At a leaf there are no more directions by uniqueness. This gives a finite
algorithm in every weight and level. It does not promise uniform fast
running times for arbitrarily large divisor sets.

Background and related algorithms:
* S. Bhattacharya, https://arxiv.org/abs/1602.02814, §3 on cusp matrices,
  their tensor structure and inverses.
* J. Rouse and J. Webb, https://users.wfu.edu/rouseja/eta/ and
  https://users.wfu.edu/rouseja/cv/etaquos.pdf, including the classical
  modularity and order tests and enumeration by polytope or short vector
  methods for Γ₀. Here we slice the congruence lattice one row at a time.

## Reproducible example

The example below is companion Python 3.10+ code. The general correctness
and branch bound are proved for the Lean algorithm below. The timing and
example count are experimental. The Python variant stores the image of
each column under all rows with the original exponents appended, drops
zero columns and chooses a cusp with the largest available increment
(taking determined rows first). The Python test at N=60 and r=3 gives
1224 distinct vectors in under one second on the test machine. The
numbers of visited nodes by cusp depth, starting just after the equations,
are 1, 19, 190, 1330, 7315, 4261, 5666, 20246, 3339, 11324, 4260, 1224, 1224.

```python
from itertools import product
from math import prod, gcd
from collections import Counter


def factors(n):
    p=2
    while p*p<=n:
        k=0
        while n%p==0:
            k+=1
            n//=p
        if k: yield (p,k)
        p+=1
    if n>1: yield (n,1)


def axes(n):
    fac=list(factors(n))
    order=sorted((prod(p**i for (p,e),i in zip(fac,x)),x)
                 for x in product(*(range(e+1) for p,e in fac)))
    return fac,order


def egcd(a,b):
    if not b: return ((a>0)-(a<0),0)
    u,v=egcd(b,a%b)
    return v,u-(a//b)*v


def combine(v,w,a,b):
    return [a*x+b*y for x,y in zip(v,w)]


def triangular(N,r):
    if N<1 or r<0 or (r%2 and N%4):
        raise ValueError('Use positive N, nonnegative r, and 4 dividing N for odd r.')
    fac,order=axes(N)
    div=[d for d,_ in order]
    m=len(div)
    # Store each column in the coordinates (weight, two congruence
    # differences, weighted cusp orders, exponents).
    cols=[]
    for j,d in enumerate(div):
        row=[N*gcd(t,d)**2//(t*d)*prod(p-int(0<i<e) for (p,e),i in zip(fac,x))
             for t,x in order]
        cols.append([1,d,N//d]+row+[int(j==a) for a in range(m)])
    size=2*m+3
    for j in (1,2):
        cols.append([-24*int(i==j) for i in range(size)])
    base=[0]*size
    rows=list(range(3,3+m))
    pivots=[]

    def pivot(i):
        nonlocal cols
        v=[0]*size
        for c in sorted(cols,key=lambda w:abs(w[i])):
            a,b=egcd(v[i],c[i])
            v=combine(v,c,a,b)
        h=v[i]
        if h:
            cols=[x for c in cols if any(x:=combine(c,v,1,-(c[i]//h)))]
        return v

    for i,t in enumerate([r,0,0]):
        v=pivot(i)
        if (t-base[i])%v[i]:
            return div,[],None,0
        base=combine(base,v,1,(t-base[i])//v[i])
    while rows:
        i=max(rows,key=lambda k:gcd(*(v[k] for v in cols)) or float('inf'))
        rows.remove(i)
        pivots.append((i,pivot(i)))
    budget=r*N*prod(p+1 for p,_ in fac)
    return div,pivots,base,budget


def solve(N,r):
    div,pivots,x,budget=triangular(N,r)
    m=len(div)
    nodes=[0]*(m+1)
    def search(j,x,B):
        nodes[j]+=1
        if j==m:
            assert B==0
            yield tuple(x[-m:])
            return
        i,v=pivots[j]
        h=v[i]
        if not h:
            if 0<=x[i]<=B: yield from search(j+1,x,B-x[i])
            return
        for k in range(-(x[i]//h),(B-x[i])//h+1):
            y=combine(x,v,1,k)
            yield from search(j+1,y,B-y[i])
    return div, (search(0,x,budget) if x is not None else iter(())),nodes


def check(N,r,div,w):
    assert sum(w)==r
    assert sum(d*a for d,a in zip(div,w))%24==0
    assert sum(N//d*a for d,a in zip(div,w))%24==0
    for t in div:
        assert sum((N*gcd(d,t)**2//(d*t))*a for d,a in zip(div,w))>=0

div, it, nodes = solve(60,3)
answers = list(it)
for w in answers:
    check(60,3,div,w)
print(div, len(answers), len(set(answers)), nodes)
```
-/

open OMA.S_mo_356070 Finset Submodule
namespace EtaTree
variable {ι : Type} (a : Form ι) (C : ι → Vec ι)
noncomputable section

def lattice (C : ι → Vec ι) : Submodule ℤ (Vec ι) := span ℤ (Set.range C)

theorem col (j : ι) : C j ∈ lattice C := subset_span (Set.mem_range_self j)

theorem bez_mem (J : List ι) : bez a C J ∈ lattice C := by
  induction J with
  | nil => exact zero_mem _
  | cons j l ih =>
    rw [bez]
    exact add_mem (smul_mem _ _ ih) (smul_mem _ _ (col C j))

theorem height (j : ι) (J : List ι) :
    a (bez a C (j::J)) = Int.gcd (a (bez a C J)) (a (C j)) := by
  rw [bez, Int.gcd_eq_gcd_ab]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

theorem height_nn (J : List ι) : 0 ≤ a (bez a C J) := by
  cases J with
  | nil => simp [bez]
  | cons j J => rw [height]; positivity

theorem height_col (J : List ι) {j : ι} (hj : j ∈ J) :
    a (bez a C J) ∣ a (C j) := by
  induction J with
  | nil => simp at hj
  | cons k l ih =>
    rw [height]
    rcases List.mem_cons.mp hj with rfl|h
    · exact Int.gcd_dvd_right _ _
    · exact dvd_trans (Int.gcd_dvd_left _ _) (ih h)

theorem height_dvd {J : List ι} (hJ : ∀ j, j ∈ J) {x : Vec ι} (hx : x ∈ lattice C) :
    a (bez a C J) ∣ a x := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨j,rfl⟩ := h; exact height_col a C J (hJ j)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact dvd_add hx hy
  | smul k x _ hx => rw [map_smul,smul_eq_mul]; exact dvd_mul_of_dvd_right hx _

theorem proj_sub {J : List ι} (hJ : ∀ j, j ∈ J)
    {x : Vec ι} (hx : x ∈ lattice (project a C (bez a C J))) :
    x ∈ lattice C ∧ a x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨j,rfl⟩ := h
    refine ⟨sub_mem (col C j) (smul_mem _ _ (bez_mem a C J)),?_⟩
    rw [project,map_sub,map_smul,smul_eq_mul,Int.ediv_mul_cancel (height_col a C J (hJ j)),sub_self]
  | zero => simp
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1,by rw [map_add,hx.2,hy.2,zero_add]⟩
  | smul k x _ hx => exact ⟨smul_mem _ _ hx.1,by rw [map_smul,hx.2,smul_zero]⟩

theorem decomp (v : Vec ι) {x : Vec ι} (hx : x ∈ lattice C) :
    ∃ k : ℤ, x - k • v ∈ lattice (project a C v) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨j,rfl⟩ := h
    exact ⟨_,col (project a C v) j⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k,hk⟩ := hx
    obtain ⟨l,hl⟩ := hy
    refine ⟨k+l,?_⟩
    rw [add_smul,add_sub_add_comm]
    exact add_mem hk hl
  | smul t x _ hx =>
    obtain ⟨k,hk⟩ := hx
    exact ⟨t*k,by rw [mul_smul,← smul_sub]; exact smul_mem _ t hk⟩

theorem proj_full {J : List ι} (hJ : ∀ j, j ∈ J)
    {x : Vec ι} (hx : x ∈ lattice C) (h : a x = 0) :
    x ∈ lattice (project a C (bez a C J)) := by
  obtain ⟨k,hk⟩ := decomp a C (bez a C J) hx
  have hz := (proj_sub a C hJ hk).2
  rw [map_sub,h,map_smul,smul_eq_mul,zero_sub,neg_eq_zero,mul_eq_zero] at hz
  rcases hz with hz|hz
  · simpa [hz] using hk
  · have he : project a C (bez a C J) = C := by
      funext j
      simp [project,hz]
    rw [he]
    exact hx
end
end EtaTree

open OMA.S_mo_356070 Finset Submodule
namespace EtaTree
variable {s g lo hi k : ℤ}
theorem choices_iff (hg : 0 ≤ g) :
    k ∈ choices s g lo hi ↔ lo ≤ s+k*g ∧ s+k*g ≤ hi ∧ (g=0 → k=0) := by
  rcases hg.eq_or_lt with rfl|hg
  · simp only [choices,if_true,mul_zero,add_zero]
    split <;> simp_all
  have eq : -((s-lo)/g) ≤ k ∧ k ≤ (hi-s)/g ↔ lo ≤ s+k*g ∧ s+k*g ≤ hi := by
    rw [_root_.neg_le,Int.le_ediv_iff_mul_le hg,Int.le_ediv_iff_mul_le hg,neg_mul]
    omega
  rw [choices,if_neg hg.ne',← and_assoc,← eq]
  simp only [mem_image,mem_range]
  constructor
  · rintro ⟨n,hn,he⟩
    omega
  · rintro ⟨⟨h₁,h₂⟩,_⟩
    exact ⟨(k- -((s-lo)/g)).toNat,by omega,by omega⟩

theorem choices_card (s g lo hi : ℤ) (hg : 0 ≤ g) :
    (choices s g lo hi).card ≤ ((hi-lo)/g).toNat + 1 := by
  rcases hg.eq_or_lt with rfl|hg
  · unfold choices
    split_ifs <;> simp
  rw [choices,if_neg hg.ne']
  refine le_trans card_image_le ?_
  rw [card_range]
  have h : (hi-s)/g + (s-lo)/g ≤ (hi-lo)/g := by
    rw [Int.le_ediv_iff_mul_le hg,add_mul]
    linarith [(Int.le_ediv_iff_mul_le hg).mp (le_refl ((hi-s)/g)),
      (Int.le_ediv_iff_mul_le hg).mp (le_refl ((s-lo)/g))]
  omega

variable {ι : Type} (z : Vec ι)
def valid (B : ℤ) : List (Form ι × Option ℤ) → Prop
  | [] => True
  | (a,b)::l =>
    (bounds b B).1 ≤ a z ∧ a z ≤ (bounds b B).2 ∧ valid (B-charge b (a z)) l

theorem residual {J : List ι} (hJ : ∀ j, j ∈ J) (a : Form ι) (C : ι → Vec ι)
    (x : Vec ι) (h : z-x ∈ lattice C) {lo hi : ℤ} (hl : lo ≤ a z) (hh : a z ≤ hi) :
    ∃ k ∈ choices (a x) (a (bez a C J)) lo hi,
      let y := x+k • bez a C J
      a y = a z ∧ z-y ∈ lattice (project a C (bez a C J)) := by
  let v := bez a C J
  have hd : a v ∣ a z - a x := by rw [← map_sub];exact height_dvd a C hJ h
  let k := (a z - a x)/a v
  have he : a x + k * a v = a z := by rw [Int.ediv_mul_cancel hd]; ring
  refine ⟨k,(choices_iff (height_nn a C J)).mpr ?_,?_⟩
  · exact ⟨he.symm ▸ hl,he.symm ▸ hh, fun h => by simp [k,v,h]⟩
  · have h' : a (x+k • v) = a z := by rw [map_add,map_smul,smul_eq_mul];exact he
    refine ⟨h',proj_full a C hJ ?_ ?_⟩
    · rw [← sub_sub]
      exact sub_mem h (smul_mem _ k (bez_mem a C J))
    · rw [map_sub,h',sub_self]
end EtaTree

open OMA.S_mo_356070 Finset Submodule
namespace EtaTree
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : List ι}

def separates (C : ι → Vec ι) (l : List (Form ι × Option ℤ)) :=
  ∀ t ∈ lattice C, (∀ u ∈ l, u.1 t = 0) → t = 0

omit [Fintype ι] [DecidableEq ι] in
theorem descend {C : ι → Vec ι} {a : Form ι} {b : Option ℤ}
    {l : List (Form ι × Option ℤ)} (hJ : ∀ j, j ∈ J)
    (h : separates C ((a,b)::l)) : separates (project a C (bez a C J)) l := by
  intro t ht et
  obtain ⟨ht',hat⟩ := proj_sub a C hJ ht
  apply h t ht'
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hat
  exact et _ hu

theorem search (hJ : ∀ j, j ∈ J) (x z : Vec ι) (B : ℤ)
    (C : ι → Vec ι) (l : List (Form ι × Option ℤ)) (h : separates C l) :
    z ∈ walk x B (prepare J C l) ↔ z-x ∈ lattice C ∧ valid z B l := by
  induction l generalizing x C B with
  | nil =>
    rw [prepare,walk,mem_singleton,valid]
    exact ⟨fun e => ⟨by simp [e], trivial⟩,
      fun ⟨hz,_⟩ => sub_eq_zero.mp (h _ hz (by simp))⟩
  | cons u l ih =>
    obtain ⟨a,b⟩ := u
    rw [prepare,walk,valid]
    simp only [mem_biUnion]
    have step := ih (C := project a C (bez a C J))
    have sep := descend hJ h
    constructor
    · rintro ⟨k,hk,hk'⟩
      let y := x+k • bez a C J
      obtain ⟨ht,hh⟩ := (step y _ sep).mp hk'
      obtain ⟨hm,hz⟩ := proj_sub a C hJ ht
      rw [map_sub,sub_eq_zero] at hz
      obtain ⟨hl,hu,_⟩ := (choices_iff (height_nn a C J)).mp hk
      have hy : a y = a x + k * a (bez a C J) := by
        dsimp [y]; rw [map_add,map_smul,smul_eq_mul]
      refine ⟨?_,?_,?_,?_⟩
      · have hp := add_mem hm (smul_mem (lattice C) k (bez_mem a C J))
        convert hp using 1
        dsimp [y]
        abel
      · rw [hz,hy];exact hl
      · rw [hz,hy];exact hu
      · rw [hz];exact hh
    · rintro ⟨hz,hl,hu,hh⟩
      obtain ⟨k,hk,he,ht⟩ := residual z hJ a C x hz hl hu
      refine ⟨k,hk,(step _ _ sep).mpr ⟨ht,?_⟩⟩
      rw [he]
      exact hh

theorem all_cols (x : Vec ι) : x ∈ lattice (fun j => Pi.single j 1) := by
  have h : (fun j : ι => (Pi.single j 1 : Vec ι)) = Pi.basisFun ℤ ι := by
    funext j; rw [Pi.basisFun_apply]
  rw [h,lattice,Module.Basis.span_eq]
  exact mem_top
end EtaTree

open OMA.S_mo_356070 Finset
namespace EtaTree
section
variable {E : ℕ} (p : ℤ) (i j : Fin (E+1))

def down (i : Fin (E+1)) : Fin (E+1) := ⟨i.val-1,by omega⟩
def up (i : Fin (E+1)) : Fin (E+1) := ⟨min (i.val+1) E,by omega⟩

def tri (p : ℤ) (i j : Fin (E+1)) :=
  (if i=j then p^2+1 else 0) -
  (if down i = j then (if i.val=0 then 1 else p) else 0) -
  (if up i = j then (if i.val=E then 1 else p) else 0)

theorem tri_comm : tri p i j = tri p j i := by
  by_cases h : i=j
  · rw [h]
  rw [tri,tri,if_neg h,if_neg (Ne.symm h)]
  by_cases l : down i = j
  · have he : up j = i := by simp only [Fin.ext_iff,down,up] at *; omega
    have hi : i.val ≠ 0 := by simp only [Ne,Fin.ext_iff,down,up] at *;omega
    have hj : j.val ≠ E := by simp only [Ne,Fin.ext_iff,down,up] at *;omega
    have hr : up i ≠ j := by simp only [Ne,Fin.ext_iff,down,up] at *;omega
    have hs : down j ≠ i := by simp only [Ne,Fin.ext_iff,down,up] at *;omega
    simp [l,he,hi,hj,hr,hs]
  · have hl : up j ≠ i := by simp only [Ne,Fin.ext_iff,down,up] at *;omega
    by_cases r : up i = j
    · have he : down j = i := by simp only [Ne,Fin.ext_iff,down,up] at *; omega
      have hi : i.val ≠ E := by simp only [Ne,Fin.ext_iff,down,up] at *;omega
      have hj : j.val ≠ 0 := by simp only [Ne,Fin.ext_iff,down,up] at *;omega
      simp [l,r,he,hi,hj,hl]
    · have hr : down j ≠ i := by simp only [Ne,Fin.ext_iff,down,up] at *;omega
      simp [l,hl,r,hr]

theorem tri_total (hE : 0 < E) :
    ∑ k, tri p k i = (p-1)*mass p E i := by
  simp_rw [fun k => tri_comm p k i]
  simp only [tri,sum_sub_distrib,mass,sum_ite_eq,mem_univ,if_true]
  split_ifs <;> first | omega | ring

theorem lower_term :
    (if i.val = 0 then 1 else p) * power p E (down i) j =
    if j.val < i.val then p^2 * power p E i j else power p E i j := by
  by_cases h : i.val = 0
  · have he : down i = i := by simp [Fin.ext_iff,down,h]
    simp [h,he]
  rw [if_neg h,power,power]
  split
  · next hl =>
    have he : E - Nat.dist (down i).val j.val = E - Nat.dist i.val j.val + 1 := by
      simp only [Nat.dist,down]
      omega
    rw [he,pow_succ]
    ring
  · next hl =>
    have he : E - Nat.dist i.val j.val = E - Nat.dist (down i).val j.val + 1 := by
      simp only [Nat.dist,down]
      omega
    rw [he,pow_succ']

theorem upper_term :
    (if i.val = E then 1 else p) * power p E (up i) j =
    if i.val < j.val then p^2 * power p E i j else power p E i j := by
  by_cases h : i.val = E
  · have he : up i = i := by simp [Fin.ext_iff,up,h]
    have hn : ¬i.val < j.val := by omega
    rw [if_pos h,he,one_mul,if_neg hn]
  rw [if_neg h,power,power]
  split
  · next hl =>
    have he : E - Nat.dist (up i).val j.val = E - Nat.dist i.val j.val + 1 := by
      simp only [Nat.dist,up]
      omega
    rw [he,pow_succ]
    ring
  · next hl =>
    have he : E - Nat.dist i.val j.val = E - Nat.dist (up i).val j.val + 1 := by
      simp only [Nat.dist,up]
      omega
    rw [he,pow_succ']

theorem tri_power :
    ∑ k, tri p i k * power p E k j = if i=j then (p^2-1)*p^E else 0 := by
  have get (x : Fin (E+1)) (c : ℤ) :
      (∑ k, (if x=k then c else 0)*power p E k j) = c * power p E x j := by simp [ite_mul]
  simp only [tri,sub_mul,sum_sub_distrib,get]
  rw [lower_term,upper_term]
  rcases lt_trichotomy i.val j.val with h|h|h
  · simp only [if_neg h.not_gt,if_pos h,if_neg (ne_of_lt (show i < j from h))]
    ring
  · obtain rfl := Fin.ext h
    simp [power]
    ring
  · simp only [if_neg h.not_gt,if_pos h,if_neg (ne_of_gt (show j < i from h))]
    ring

theorem weighted_total (hp : 1 < p) (hE : 0 < E) :
    ∑ i, mass p E i * power p E i j = (p+1)*p^E := by
  apply mul_left_cancel₀ (show p-1 ≠ 0 by omega)
  rw [mul_sum]
  simp_rw [← mul_assoc,← tri_total p _ hE,sum_mul]
  rw [sum_comm]
  simp_rw [tri_power]
  simp only [sum_ite_eq',mem_univ,if_true]
  ring
end
end EtaTree

open OMA.S_mo_356070 Finset
namespace EtaTree
variable {n : ℕ} {p e : Fin n → ℕ}

theorem weight_pos (hp : ∀ k, 1 < p k) (i : Box e) : 0 < factor p i := by
  apply prod_pos
  intro k _
  have ht := hp k
  unfold mass
  split <;> omega

theorem valence (hp : ∀ k, 1 < p k) (he : ∀ k, 0 < e k) (j : Box e) :
    ∑ i, factor p i * entry p i j = ∏ k, (p k+1:ℤ)*(p k:ℤ)^e k := by
  simp only [OMA.S_mo_356070.factor,entry,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k i => mass (p k) (e k) i * power (p k) (e k) i (j k))]
  exact prod_congr rfl (fun k _ => weighted_total _ _ (by exact_mod_cast hp k) (he k))

def undo (p : Fin n → ℕ) (x y : Box e) := ∏ k, tri (p k) (x k) (y k)
def diag (p e : Fin n → ℕ) := ∏ k, ((p k:ℤ)^2-1)*(p k:ℤ)^e k

theorem diag_pos (hp : ∀ k, 1 < p k) : 0 < diag p e := by
  apply prod_pos
  intro k _
  have h : 1 < (p k:ℤ) := by exact_mod_cast hp k
  exact mul_pos (by nlinarith) (by positivity)

theorem invert (p : Fin n → ℕ) (x y : Box e) :
    ∑ i, undo p x i * entry p i y = if x=y then diag p e else 0 := by
  simp only [undo,entry,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k i => tri (p k) (x k) i * power (p k) (e k) i (y k))]
  simp_rw [tri_power]
  by_cases h : x=y
  · subst y; simp [diag]
  obtain ⟨k,hk⟩ : ∃ k, x k ≠ y k := not_forall.mp (fun e => h (funext e))
  rw [if_neg h]
  exact prod_eq_zero (mem_univ k) (by simp [hk])

theorem dot_eq (f : Box e → ℤ) (x : Vec (Slots e)) :
    dot f x = ∑ j, f j * x (slot j) := by
  simp [dot,LinearMap.sum_apply]

theorem cusp_eq (p : Fin n → ℕ) (i : Box e) (x : Vec (Slots e)) :
    cusp p i x = factor p i * ∑ j, entry p i j * x (slot j) := by
  simp [cusp,dot_eq]

theorem total (hp : ∀ k, 1 < p k) (he : ∀ k, 0 < e k) (x : Vec (Slots e))
    {r : ℕ} (hr : ∑ j, x (slot j) = r) : ∑ i, cusp p i x = budget p e r := by
  simp_rw [cusp_eq,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,valence hp he]
  rw [← mul_sum,hr,mul_comm]
  rfl

theorem recover (hp : ∀ k, 1 < p k) (x : Vec (Slots e)) (h : ∀ i, cusp p i x = 0) :
    ∀ j, x (slot j) = 0 := by
  intro j
  have hz (i : Box e) : ∑ t, entry p i t*x (slot t) = 0 := by
    have hi := h i
    rw [cusp_eq] at hi
    exact (mul_eq_zero.mp hi).resolve_left (weight_pos hp i).ne'
  have hz' : ∑ i, undo p j i * (∑ t, entry p i t*x (slot t)) = 0 := by simp [hz]
  simp_rw [mul_sum,← mul_assoc] at hz'
  rw [sum_comm] at hz'
  simp_rw [← sum_mul,invert] at hz'
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true] at hz'
  exact (mul_eq_zero.mp hz').resolve_left (diag_pos hp).ne'
end EtaTree

open OMA.S_mo_356070 Finset
namespace EtaTree
variable {n : ℕ} {p e : Fin n → ℕ} {r : ℕ} {L : List (Box e)}

theorem rank (hp : ∀ k, 1 < p k) (hL : ∀ i, i ∈ L) (r : ℕ) :
    separates (fun j => Pi.single j 1) (rows p r L) := by
  intro x _ hx
  have h (i : Box e) : cusp p i x = 0 :=
    hx (cusp p i,none) (List.mem_append_right _ (List.mem_map.mpr ⟨i,hL i,rfl⟩))
  have hz := recover hp x h
  have ha := hx (dot (level p) - (24:ℤ) • LinearMap.proj none,some 0)
    (List.mem_append_left _ (by simp [eqs]))
  have hb := hx (dot (colevel p) - (24:ℤ) • LinearMap.proj (some none),some 0)
    (List.mem_append_left _ (by simp [eqs]))
  simp [dot_eq,hz] at ha hb
  funext j
  rcases j with _|(_|j)
  · exact ha
  · exact hb
  · exact hz j

theorem valid_of_budget (x : Vec (Slots e)) (p : Fin n → ℕ) (L : List (Box e))
    (h : ∀ i, 0 ≤ cusp p i x) :
    valid x ((L.map fun i => cusp p i x).sum) (L.map fun i => (cusp p i,none)) := by
  induction L with
  | nil => trivial
  | cons i L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,valid]
    have hL : 0 ≤ (L.map fun i => cusp p i x).sum := by
      refine List.sum_nonneg ?_
      intro t ht
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
      exact h k
    refine ⟨h i, le_add_of_nonneg_right hL,?_⟩
    simpa [charge] using ih

theorem nn_of_valid (x : Vec (Slots e)) (p : Fin n → ℕ) (B : ℤ)
    (h : valid x B (L.map fun i => (cusp p i,none))) : ∀ i ∈ L, 0 ≤ cusp p i x := by
  induction L generalizing B with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,valid] at h
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact h.1
    · exact ih _ h.2.2 k hk

theorem valid_test (x : Vec (Slots e)) (p : Fin n → ℕ) (L : List (Box e)) (r : ℕ) :
    valid x (budget p e r) (rows p r L) ↔
    (∑ j, x (slot j)) = r ∧
    (∑ j, level p j * x (slot j)) = 24 * x none ∧
    (∑ j, colevel p j * x (slot j)) = 24 * x (some none) ∧
    valid x (budget p e r) (L.map fun i => (cusp p i,none)) := by
  simp only [rows,eqs,List.cons_append,List.nil_append,valid,charge,bounds,Option.isSome_some,
    if_true,sub_zero,dot_eq,one_mul,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
    exact ⟨by omega,by omega,by omega,h₇⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,h₄⟩

theorem valid_rows (hp : ∀ k, 1 < p k) (he : ∀ k, 0 < e k)
    (hL : L.Nodup) (hl : ∀ i, i ∈ L) (x : Vec (Slots e)) (r : ℕ) :
    valid x (budget p e r) (rows p r L) ↔
    (∑ j, x (slot j)) = r ∧
    (∑ j, level p j * x (slot j)) = 24 * x none ∧
    (∑ j, colevel p j * x (slot j)) = 24 * x (some none) ∧
    ∀ i, 0 ≤ ∑ j, entry p i j * x (slot j) := by
  rw [valid_test]
  refine and_congr_right fun hr => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h i
    have hi := nn_of_valid x p _ h i (hl i)
    rw [cusp_eq] at hi
    exact nonneg_of_mul_nonneg_right hi (weight_pos hp i)
  · intro h
    have hu : L.toFinset = univ := by ext i; simp [hl i]
    have hb : (L.map fun i => cusp p i x).sum = budget p e r := by
      rw [← List.sum_toFinset _ hL,hu]
      exact total hp he x hr
    rw [← hb]
    exact valid_of_budget x p L fun i => by
      rw [cusp_eq]
      exact mul_nonneg (weight_pos hp i).le (h i)
end EtaTree

open OMA.S_mo_356070 Finset
namespace EtaTree
variable {n : ℕ} {p e : Fin n → ℕ}

def liftRow (z : Vec (Box e)) (u v : ℤ) : Vec (Slots e)
  | none => u
  | some none => v
  | some (some j) => z j

theorem enumerate (hp : ∀ k, 1 < p k) (he : ∀ k, 0 < e k)
    (r : ℕ) (L : List (Box e)) (J : List (Slots e)) (hL : L.Nodup)
    (hl : ∀ i, i ∈ L) (hJ : ∀ j, j ∈ J) (z : Vec (Box e)) :
    z ∈ answer p r L J ↔ admissible p r z := by
  rw [answer,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (valid_rows hp he hL hl x r).mp
      ((search hJ 0 x _ _ _ (rank hp hl r)).mp hx).2
    exact ⟨h₁,⟨x none,h₂⟩,⟨x (some none),h₃⟩,h₄⟩
  · rintro ⟨h₁,⟨u,h₂⟩,⟨v,h₃⟩,h₄⟩
    refine ⟨liftRow z u v,(search hJ _ _ _ _ _ (rank hp hl r)).mpr
      ⟨all_cols _,(valid_rows hp he hL hl _ r).mpr ?_⟩,rfl⟩
    exact ⟨h₁,h₂,h₃,h₄⟩
end EtaTree

theorem OMA.solution : type_of% @OMA.S_mo_356070.main :=
  ⟨fun _ _ _ hp he => EtaTree.enumerate hp he,EtaTree.choices_card⟩
