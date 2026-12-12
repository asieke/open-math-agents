import FormalConjectures.ErdosProblems.«669»
import Mathlib

/-!
# A lattice construction and a sparse counting formula for k-rich lines

For any k primitive integer directions in a common open half-plane write
D for the sum of the absolute determinants over unordered pairs. We use
coordinates in which u+v is positive for every direction (u,v).
For all q ≥ 0 there are at least q² D lines with k or more points among
2(q+1)D + k points. Thus any such system gives lower density 1/(4D).

The parameters (M,B) of a line y = B−Mx are obtained by summing the
generators (u+v,v) with coefficients between 0 and q+1. Each pair of
directions gives a parallelogram by varying its two coefficients and
taking all intermediate directions at full weight. The open tiles are
disjoint by determinant projection. In the tile for a pair of determinant
d we explicitly give q²d integer parameters using a unimodular basis.
The corresponding lines hit all k test columns at x = v/(u+v).

For m = k−1 use t = floor(2m/7) centered half-integral slopes together
with h = m−t consecutive integer slopes and the vertical direction.
With a = floor((h−t−1)/2) the resulting budget is

    6D = h³ + 5h + 3th² + 5t³ + 7t + 3t(h−2a−t−1)².

This improves the consecutive-direction budget (m³+5m)/6 strictly for
all k ≥ 6. At k = 6, 8, 10 it gives densities 1/96, 1/236, 1/484.
The lower limiting density is at least 49/(30k³) for every fixed k ≥ 3.

For the optional limit the formula gives 1/6 at k = 3. At larger k the two
real abscissas below give an exact criterion, leaving the question whether
they always coincide open. The coefficient A(r) is the number of labelled
determinant patterns at n = r²+r+1 with a subset of their distinct incidence
rows of size at least k marked. It is computed using integer polynomials
and finite arithmetic tests. There are at most 2n³(2n³+1)^(2n+1) real-zero
tests, each potentially huge. Polynomial independence proves the error

    0 ≤ log₂ A(r) − F_k(n) ≤ (2n+1) log₂(2n³+1) = o(n²).

On the interval from c = 1/(4D) to 1/(k(k−1)) add to c the length where
the series with terms A(r) 2^(−s n²) diverges. The second constant uses
the length where the series with terms 2^(s n²)/A(r) converges instead.
If they agree the answer is their common value. Otherwise the limit does
not exist. Point deletion bounds the interpolation error between samples.
-/

-- Credit: @asieke

section

/- Common notation and elementary polynomial sums. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/266137
-- Shared machinery with the same author's companion proof of Erdős 669(ii).
-- This proof uses the at-least incidence rule and a different construction.
open Finset Filter Topology
open scoped EuclideanGeometry Classical

noncomputable section
namespace OrchardColumns

/-- Counting either exact (true) or at-least (false) incidences. -/
def accept (b : Bool) (k r : ℕ) := if b then r=k else k≤r

def rich (b : Bool) (k : ℕ) (S : Finset ℝ²) :=
  {L : AffineSubspace ℝ ℝ² |
    (∃ x ∈ (S:Set ℝ²), ∃ y ∈ (S:Set ℝ²), ∃ _ : x ≠ y, line[ℝ,x,y] = L) ∧
    accept b k ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard}

def best (b : Bool) (k n : ℕ) :=
  if b then Erdos669.maxLinesExactly k n else Erdos669.maxLinesAtLeast k n

def tallies (b : Bool) (k n : ℕ) :=
  {r | ∃ S : Finset ℝ², S.card=n ∧ (rich b k S).ncard=r}

lemma best_eq (b : Bool) (k n : ℕ) : best b k n = sSup (tallies b k n) := by
  cases b <;> rfl

lemma finite_lines (b : Bool) (k : ℕ) (S : Finset ℝ²) :
    (rich b k S).Finite ∧ (rich b k S).ncard ≤ S.card^2 := by
  let P := (S:Set ℝ²) ×ˢ (S:Set ℝ²)
  let f (p : ℝ² × ℝ²) := line[ℝ,p.1,p.2]
  have hf : P.Finite := S.finite_toSet.prod S.finite_toSet
  have hs : rich b k S ⊆ f '' P := by
    rintro L ⟨⟨x,hx,y,hy,_,rfl⟩,_⟩
    exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
  refine ⟨(hf.image f).subset hs,?_⟩
  apply (Set.ncard_le_ncard hs (hf.image f)).trans
  apply (Set.ncard_image_le hf).trans
  rw [Set.ncard_prod,Set.ncard_coe_finset,sq]

lemma bounded (b : Bool) (k n : ℕ) : BddAbove (tallies b k n) := by
  refine ⟨n^2,?_⟩
  rintro _ ⟨S,rfl,rfl⟩
  exact (finite_lines b k S).2

lemma realize (b : Bool) (k n : ℕ) :
    ∃ S : Finset ℝ², S.card = n ∧ (rich b k S).ncard = best b k n := by
  rw [best_eq]
  obtain ⟨S,hS⟩ := Infinite.exists_subset_card_eq ℝ² n
  exact Nat.sSup_mem (s:=tallies b k n) ⟨_,S,hS,rfl⟩ (bounded b k n)

def ratio (b : Bool) (k n : ℕ) : ℝ := (best b k n:ℝ)/(n:ℝ)^2

def xy (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x,y]

lemma xy₀ (x y : ℝ) : xy x y 0 = x := rfl
lemma xy₁ (x y : ℝ) : xy x y 1 = y := rfl

lemma quadratic (h : ℕ) (a b c : ℤ) :
    6*(∑ i ∈ range h, (a*(i:ℤ)^2 + b*i + c)) =
      a*h*((h:ℤ)-1)*(2*h-1) + 3*b*h*(h-1) + 6*c*h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ]
    push_cast
    linarith only [ih]

end OrchardColumns
end

end

section

/- Primitive directions and the disjoint open parallelograms of a plane zonotope.
For background see J. Richter-Gebert and G. M. Ziegler, Zonotopal tilings
and the Bohne-Dress theorem. We only need disjointness, which we prove by
separating the tiles using individual determinants. -/

open Finset
open scoped Classical
noncomputable section
namespace LatticeOrchard

structure Ray where
  u : ℤ
  v : ℤ
  pos : 0 < u + v
  primitive : ∃ a b : ℤ, u*b-v*a=1
deriving DecidableEq

def den (i : Ray) := i.u+i.v
def key (i : Ray) := (i.v:ℝ) / den i
def det (i j : Ray) := i.u*j.v-i.v*j.u
def gap (i j : Ray) := (det i j).toNat

lemma pos (i : Ray) : 0 < (den i:ℝ) := by exact_mod_cast i.pos

lemma det_swap (i j : Ray) : det j i = -det i j := by unfold det; ring
@[simp] lemma det_self (i : Ray) : det i i = 0 := by unfold det; ring

lemma ordered (i j : Ray) : key i < key j ↔ 0 < det i j := by
  rw [key,key,div_lt_div_iff₀ (pos i) (pos j)]
  unfold den det
  norm_cast
  constructor <;> intro h <;> linarith

lemma den_le {i j : Ray} (h : det i j = 0) : den i ≤ den j := by
  obtain ⟨a,b,hb⟩ := i.primitive
  have he : den j = den i * (j.u*b-j.v*a) := by
    unfold den
    unfold det at h
    linear_combination (a+b)*h - (j.u+j.v)*hb
  exact Int.le_of_dvd j.pos ⟨_,he⟩

theorem key_inj : Function.Injective key := by
  intro i j h
  have hd : det i j = 0 := by
    have h₁ := (ordered i j).not.mp (not_lt.mpr h.ge)
    have h₂ := (ordered j i).not.mp (not_lt.mpr h.le)
    rw [det_swap] at h₂
    omega
  have he := le_antisymm (den_le hd) (den_le (show det j i = 0 by rw [det_swap,hd,neg_zero]))
  rw [key,key,he] at h
  have hv : i.v = j.v := by exact_mod_cast (div_left_inj' (pos j).ne').mp h
  unfold den at he
  have hu : i.u=j.u := by omega
  cases i; cases j
  congr

def mass (G : Finset Ray) (c : Ray → ℝ) := ∑ i ∈ G, c i * den i
def level (G : Finset Ray) (c : Ray → ℝ) := ∑ i ∈ G, c i * i.v
def project (G : Finset Ray) (c : Ray → ℝ) (z : Ray) :=
  ∑ i ∈ G, c i * det z i

lemma project_eq (G : Finset Ray) (c : Ray → ℝ) (z : Ray) :
    project G c z = (den z:ℝ)*level G c-z.v*mass G c := by
  unfold project level mass
  rw [Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold det den
  push_cast
  ring

/-- Between the two variable generators all coefficients are full. Outside they are zero. -/
structure Tile (G : Finset Ray) (Q : ℝ) (i j : Ray) (c : Ray → ℝ) : Prop where
  left : i ∈ G
  right : j ∈ G
  lt : key i < key j
  li : 0 < c i ∧ c i < Q
  rj : 0 < c j ∧ c j < Q
  full : ∀ z, key i < key z → key z < key j → c z = Q
  zero : ∀ z, key z < key i ∨ key j < key z → c z = 0
  bound : ∀ z, 0 ≤ c z ∧ c z ≤ Q

variable {G : Finset Ray} {Q : ℝ} {i j k l : Ray} {c d : Ray → ℝ}

lemma det_neg {s z : Ray} (hz : key z < key s) : (det s z:ℝ) < 0 := by
  have h := (ordered _ _).mp hz
  rw [det_swap]
  exact_mod_cast (neg_neg_of_pos h)

lemma det_pos {s z : Ray} (hz : key s < key z) : 0 < (det s z:ℝ) := by
  exact_mod_cast (ordered _ _).mp hz

lemma separate (z : Ray)
    (hl : ∀ s, key s < key z → d s ≤ c s)
    (hr : ∀ s, key z < key s → c s ≤ d s)
    (he : ∃ s ∈ G, c s * (det z s:ℝ) < d s * (det z s:ℝ)) :
    project G c z < project G d z := by
  apply sum_lt_sum _ he
  intro s _
  rcases lt_trichotomy (key s) (key z) with h|h|h
  · exact mul_le_mul_of_nonpos_right (hl _ h) (det_neg h).le
  · simp [key_inj h]
  · exact mul_le_mul_of_nonneg_right (hr _ h) (det_pos h).le

lemma separate_left (h : Tile G Q i j c) (g : Tile G Q k l d)
    (hi : key i < key k) :
    project G c j < project G d j := by
  apply separate
  · intro s hs
    rcases lt_or_ge (key i) (key s) with h₁|h₁
    · rw [h.full _ h₁ hs]; exact (g.bound _).2
    · rw [g.zero _ (.inl (h₁.trans_lt hi))]; exact (h.bound _).1
  · intro s hs
    rw [h.zero _ (.inr hs)]; exact (g.bound _).1
  · refine ⟨i,h.left,?_⟩
    rw [g.zero _ (.inl hi),zero_mul]
    exact mul_neg_of_pos_of_neg h.li.1 (det_neg h.lt)

lemma separate_right (h : Tile G Q i j c) (g : Tile G Q i l d)
    (hj : key j < key l) : project G c i < project G d i := by
  apply separate
  · intro s hs
    rw [g.zero _ (.inl hs)]; exact (h.bound _).1
  · intro s hs
    rcases lt_or_ge (key s) (key l) with h₁|h₁
    · rw [g.full _ hs h₁]; exact (h.bound _).2
    · rw [h.zero _ (.inr (hj.trans_le h₁))]; exact (g.bound _).1
  · refine ⟨j,h.right,?_⟩
    rw [g.full _ h.lt hj]
    exact mul_lt_mul_of_pos_right h.rj.2 (det_pos h.lt)

theorem same_tile (h : Tile G Q i j c) (g : Tile G Q k l d) (hm : mass G c = mass G d)
    (hv : level G c = level G d) : i=k ∧ j=l := by
  have hp (s) : project G c s = project G d s := by rw [project_eq,project_eq,hm,hv]
  have hi : i=k := key_inj (le_antisymm (le_of_not_gt
    (fun a ↦ (separate_left g h a).ne (hp _).symm))
    (le_of_not_gt fun a ↦ (separate_left h g a).ne (hp _)))
  subst k
  exact ⟨rfl,key_inj (le_antisymm
    (le_of_not_gt fun a ↦ (separate_right g h a).ne (hp _).symm)
    (le_of_not_gt fun a ↦ (separate_right h g a).ne (hp _)))⟩

end LatticeOrchard
end

end

section

/- Integer points in the open tiles. -/

open Finset
open scoped Classical
noncomputable section
namespace LatticeOrchard

def area (G : Finset Ray) := ∑ i ∈ G, ∑ j ∈ G, gap i j

abbrev Slot := (_ : Ray × Ray) × ℕ × ℕ

def slots (G : Finset Ray) (q : ℕ) : Finset Slot :=
  (G ×ˢ G).sigma fun p ↦ range q ×ˢ range (q * gap p.1 p.2)

theorem slots_size (G : Finset Ray) (q : ℕ) : (slots G q).card = q^2 * area G := by
  simp only [slots,card_sigma,card_product,card_range,sum_product,area,sq,mul_sum,mul_assoc]

def Good (w : Ray → ℤ × ℤ) := ∀ i : Ray, i.u*(w i).2-i.v*(w i).1=1

lemma good_exists : ∃ w, Good w := by
  choose a b h using (fun i : Ray ↦ i.primitive)
  exact ⟨fun i ↦ (a i,b i),h⟩

variable (w : Ray → ℤ × ℤ)

def along (i j : Ray) := j.u*(w i).2-j.v*(w i).1

lemma resolve (hw : Good w) (i j z : Ray) :
    det z j = along w i j * det z i + det i j * (z.u*(w i).2-z.v*(w i).1) := by
  unfold det along
  linear_combination -(z.u*j.v-z.v*j.u)*(hw i)

/-- Within tile (i,j) write j = L i + d w where det(i,w)=1.
Take y=(t+1)/d and x=a+1−frac(L y). Both are in (0,q].
Then x i + y j has integer coordinates. -/
def second (i j : Ray) (t : ℕ) := ((t:ℝ)+1)/det i j
def stage (i j : Ray) (a t : ℕ) : ℤ := a+1+⌊(along w i j:ℝ)*second i j t⌋
def first (i j : Ray) (a t : ℕ) : ℝ := stage w i j a t - (along w i j:ℝ)*second i j t

def weight (q : ℕ) (p : Slot) (z : Ray) : ℝ :=
  let i := p.1.1
  let j := p.1.2
  (if z=i then first w i j p.2.1 p.2.2 else 0) +
  (if z=j then second i j p.2.2 else 0) +
  if key i < key z ∧ key z < key j then (q:ℝ)+1 else 0

variable {G : Finset Ray} {q a t : ℕ} {i j : Ray}

lemma slots_mem :
    (⟨(i,j),a,t⟩ : Slot) ∈ slots G q ↔ i ∈ G ∧ j ∈ G ∧ a < q ∧ t < q * gap i j := by
  simp [slots,and_assoc]

lemma first_pos (i j : Ray) {a q : ℕ} (ha : a < q) (t : ℕ) :
    0 < first w i j a t ∧ first w i j a t < (q:ℝ)+1 := by
  let b := (along w i j:ℝ)*second i j t
  have h₁ := Int.floor_le b
  have h₂ := Int.lt_floor_add_one b
  have h₃ : (a:ℝ)+1 ≤ q := by exact_mod_cast ha
  change 0 < ((a+1+⌊b⌋:ℤ):ℝ)-b ∧ ((a+1+⌊b⌋:ℤ):ℝ)-b < (q:ℝ)+1
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) a]

lemma det_of_member (ht : t < q * gap i j) : key i < key j := by
  apply (ordered i j).mpr
  by_contra! hn
  rw [gap,Int.toNat_of_nonpos hn,mul_zero] at ht
  omega

lemma second_pos (ht : t < q * gap i j) :
    0 < second i j t ∧ second i j t < (q:ℝ)+1 := by
  have hd := (ordered _ _).mp (det_of_member ht)
  have he : (t:ℤ)+1 ≤ (q:ℤ)*det i j := by
    have ht' : t+1 ≤ q*gap i j := ht
    rw [← Int.toNat_of_nonneg hd.le]
    exact_mod_cast ht'
  have hf : (t:ℝ)+1 ≤ (q:ℝ)*det i j := by exact_mod_cast he
  have hp := det_pos (det_of_member ht)
  exact ⟨div_pos (by positivity) hp, (div_lt_iff₀ hp).mpr (by linarith)⟩

lemma is_tile {p : Slot} (hp : p ∈ slots G q) :
    Tile G ((q:ℝ)+1) p.1.1 p.1.2 (weight w q p) := by
  rcases p with ⟨⟨i,j⟩,a,t⟩
  obtain ⟨hi,hj,ha,ht⟩ := slots_mem.mp hp
  have h := det_of_member ht
  have hn : i ≠ j := fun he ↦ h.ne (congrArg _ he)
  have h₁ := first_pos w i j ha t
  have h₂ := second_pos ht
  refine ⟨hi,hj,h,?_,?_,?_,?_,?_⟩
  · simpa [weight,hn] using h₁
  · simpa [weight,hn.symm] using h₂
  · intro z h₁ h₂
    have e₁ : z ≠ i := fun a ↦ h₁.ne (congrArg _ a.symm)
    have e₂ : z ≠ j := fun a ↦ h₂.ne (congrArg _ a)
    simp [weight,e₁,e₂,h₁,h₂]
  · intro z hz
    have e₁ : z ≠ i := by intro he; subst z; rcases hz with h'|h' <;> linarith
    have e₂ : z ≠ j := by intro he; subst z; rcases hz with h'|h' <;> linarith
    have hn : ¬ (key i < key z ∧ key z < key j) := by rintro ⟨h₃,h₄⟩; rcases hz with e|e <;> linarith
    simp [weight,e₁,e₂,hn]
  · intro z
    by_cases he : z=i
    · subst z; simpa [weight,hn] using And.intro h₁.1.le h₁.2.le
    by_cases he' : z=j
    · subst z; simpa [weight,hn.symm] using And.intro h₂.1.le h₂.2.le
    simp only [weight,if_neg he,if_neg he',zero_add]
    split <;> constructor <;> first | positivity | exact le_rfl

def base (G : Finset Ray) (q : ℕ) (i j z : Ray) : ℤ :=
  ∑ s ∈ G, if key i < key s ∧ key s < key j then ((q:ℤ)+1)*det z s else 0

lemma projection (hi : i ∈ G) (hj : j ∈ G) (q a t : ℕ) (z : Ray) :
    project G (weight w q ⟨(i,j),a,t⟩) z =
    first w i j a t * det z i + second i j t * det z j + base G q i j z := by
  simp only [project,weight,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',hi,hj,ite_true,
    base,Int.cast_sum,Int.cast_ite,Int.cast_zero,Int.cast_mul,Int.cast_add,Int.cast_natCast,
    Int.cast_one]

lemma integral (hw : Good w) {p : Slot} (hp : p ∈ slots G q) (z : Ray) :
    ∃ v : ℤ, project G (weight w q p) z = v := by
  rcases p with ⟨⟨i,j⟩,a,t⟩
  obtain ⟨hi,hj,_,ht⟩ := slots_mem.mp hp
  refine ⟨stage w i j a t * det z i + (t+1:ℤ)*(z.u*(w i).2-z.v*(w i).1) + base G q i j z,?_⟩
  rw [projection w hi hj,first,resolve w hw i j z]
  have hy : second i j t * det i j = (t:ℝ)+1 :=
    div_mul_cancel₀ _ (det_pos (det_of_member ht)).ne'
  push_cast
  linear_combination ((z.u:ℝ)*(w i).2-z.v*(w i).1)*hy

theorem slot_inj {p r : Slot} (hp : p ∈ slots G q) (hr : r ∈ slots G q)
    (hm : mass G (weight w q p) = mass G (weight w q r))
    (hv : level G (weight w q p) = level G (weight w q r)) : p = r := by
  obtain ⟨hi,hj⟩ := same_tile (is_tile w hp) (is_tile w hr) hm hv
  have hf (z) : project G (weight w q p) z = project G (weight w q r) z := by
    rw [project_eq,project_eq,hm,hv]
  rcases p with ⟨⟨i,j⟩,a,t⟩
  rcases r with ⟨⟨k,l⟩,b,s⟩
  change i = k at hi
  change j = l at hj
  subst k l
  obtain ⟨hi,hj,_,ht⟩ := slots_mem.mp hp
  have hd := det_pos (det_of_member ht)
  have he := hf i
  simp only [projection w hi hj,det_self,Int.cast_zero,mul_zero,zero_add,
    add_left_inj,mul_left_inj' hd.ne'] at he
  have hts : t=s := by
    rw [second,second,div_left_inj' hd.ne'] at he
    exact_mod_cast (add_right_cancel he)
  subst s
  have h' := hf j
  have h₀ : (det j i:ℝ) ≠ 0 := (det_neg (det_of_member ht)).ne
  rw [projection w hi hj,projection w hi hj,add_left_inj,add_left_inj,mul_left_inj' h₀,
    first,first,sub_left_inj,Int.cast_inj,stage,stage,add_left_inj,add_left_inj] at h'
  have hab : a=b := by exact_mod_cast h'
  subst b
  rfl

end LatticeOrchard
end

end

section

/- Real lines and their k column incidences. -/
open Finset OrchardColumns
open scoped EuclideanGeometry Classical
noncomputable section
namespace LatticeOrchard

def above (G : Finset Ray) (q : ℕ) (z : Ray) := (q+1) * ∑ i ∈ G, gap z i
def below (G : Finset Ray) (q : ℕ) (z : Ray) := (q+1) * ∑ i ∈ G, gap i z
def levels (G : Finset Ray) (q : ℕ) (z : Ray) := Icc (-(below G q z:ℤ)) (above G q z:ℤ)

lemma heights (G : Finset Ray) (q : ℕ) (z : Ray) :
    (levels G q z).card = above G q z + below G q z + 1 := by
  rw [levels,Int.card_Icc]
  omega

abbrev Label := (_ : Ray) × ℤ
def place (p : Label) := xy (key p.1) ((p.2:ℝ) / den p.1)
def field (G : Finset Ray) (q : ℕ) := (G.sigma (levels G q)).image place

lemma place_inj : Function.Injective place := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have he : key i = key j := congrArg (fun p : ℝ² ↦ p 0) h
  have hij := key_inj he
  subst j
  have hv : (a:ℝ)/den i = (b:ℝ)/den i := congrArg (fun p : ℝ² ↦ p 1) h
  have hab : a=b := by exact_mod_cast (div_left_inj' (pos i).ne').mp hv
  subst b
  rfl

theorem field_size (G : Finset Ray) (q : ℕ) :
    (field G q).card = 2*(q+1)*area G + G.card := by
  rw [field,card_image_of_injective _ place_inj,card_sigma]
  simp only [heights,sum_add_distrib,sum_const,smul_eq_mul,mul_one,above,below,← mul_sum]
  have he : (∑ z ∈ G, ∑ i ∈ G, gap i z) = area G := sum_comm
  rw [he]
  unfold area
  ring

lemma det_upper (z i : Ray) {u : ℝ} {q : ℕ} (hu : 0 ≤ u ∧ u ≤ (q:ℝ)+1) :
    u * det z i ≤ ((q:ℝ)+1)*gap z i := by
  have hs : (det z i:ℝ) ≤ gap z i := by
    unfold gap
    exact_mod_cast Int.self_le_toNat _
  exact (mul_le_mul_of_nonneg_left hs hu.1).trans
    (mul_le_mul_of_nonneg_right hu.2 (Nat.cast_nonneg _))

lemma limits {G : Finset Ray} {c : Ray → ℝ} {q : ℕ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ (q:ℝ)+1) (z : Ray) {v : ℤ}
    (hv : project G c z = v) : v ∈ levels G q z := by
  have h₁ : project G c z ≤ (above G q z:ℝ) := by
    unfold above project
    push_cast
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ det_upper z i (hc i)
  have h₂ : -project G c z ≤ (below G q z:ℝ) := by
    unfold below project
    push_cast
    rw [mul_sum,← sum_neg_distrib]
    apply sum_le_sum
    intro i _
    have h := det_upper i z (hc i)
    rwa [det_swap z i,Int.cast_neg,mul_neg] at h
  rw [hv] at h₁ h₂
  rw [levels,mem_Icc]
  exact ⟨by exact_mod_cast neg_le.mp h₂,by exact_mod_cast h₁⟩

def graph (a b : ℝ) := line[ℝ,xy 0 a,xy 1 b]

lemma graph_mem (a b x y : ℝ) :
    xy x y ∈ graph a b ↔ y = (1-x)*a+x*b := by
  rw [graph,mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r,hr⟩
    have hx := congrArg (fun p : ℝ² ↦ p 0) hr
    have hy := congrArg (fun p : ℝ² ↦ p 1) hr
    simp only [AffineMap.lineMap_apply_module,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
      xy₀,xy₁,mul_zero,mul_one,zero_add] at hx hy
    rw [← hx,hy]
  · intro h
    refine ⟨x,PiLp.ext ?_⟩
    intro i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module,xy₀,xy₁,h]

lemma graph_inj {a b c d : ℝ} (he : graph a b = graph c d) : a=c ∧ b=d := by
  have h₁ : xy 0 a ∈ graph c d := he ▸ (show xy 0 a ∈ graph a b from left_mem_affineSpan_pair ..)
  have h₂ : xy 1 b ∈ graph c d := he ▸ (show xy 1 b ∈ graph a b from right_mem_affineSpan_pair ..)
  simp [graph_mem] at h₁ h₂
  exact ⟨h₁,h₂⟩

def rayPoint (G : Finset Ray) (c : Ray → ℝ) (i : Ray) :=
  xy (key i) (project G c i / den i)
def carrier (G : Finset Ray) (c : Ray → ℝ) := graph (level G c) (level G c-mass G c)

lemma rayPoint_inj (G : Finset Ray) (c : Ray → ℝ) : Function.Injective (rayPoint G c) :=
  fun _ _ h ↦ key_inj (congrArg (fun p : ℝ² ↦ p 0) h)

lemma on_carrier (G : Finset Ray) (c : Ray → ℝ) (i : Ray) :
    rayPoint G c i ∈ carrier G c := by
  rw [rayPoint,carrier,graph_mem,project_eq,key]
  have hd := pos i
  field_simp
  ring

variable {G : Finset Ray} {w : Ray → ℤ × ℤ} {q : ℕ}

lemma belongs (hw : Good w) {p : Slot} (hp : p ∈ slots G q) {i : Ray} (hi : i ∈ G) :
    rayPoint G (weight w q p) i ∈ field G q := by
  obtain ⟨v,hv⟩ := integral w hw hp i
  exact mem_image.mpr ⟨⟨i,v⟩,mem_sigma.mpr ⟨hi,limits (is_tile w hp).bound _ hv⟩,
    by simp only [place,rayPoint,hv]⟩

lemma qualifies (hw : Good w) (hg : 2 ≤ G.card) {S : Finset ℝ²} (hs : field G q ⊆ S)
    {p : Slot} (hp : p ∈ slots G q) : carrier G (weight w q p) ∈ rich false G.card S := by
  let c := weight w q p
  have hi := rayPoint_inj G c
  obtain ⟨i,j,h₁,h₂,hij⟩ := one_lt_card_iff.mp hg
  refine ⟨⟨_,hs (belongs hw hp h₁),_,hs (belongs hw hp h₂),hi.ne hij,
    affineSpan_pair_eq_of_mem_of_mem_of_ne (on_carrier G c i) (on_carrier G c j) (hi.ne hij)⟩,?_⟩
  change G.card ≤ ((carrier G c:Set ℝ²) ∩ (S:Set ℝ²)).ncard
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn (rayPoint G c)
    (fun i h ↦ ⟨on_carrier G c i,hs (belongs hw hp h)⟩)
    hi.injOn (S.finite_toSet.inter_of_right _)

/-- For any collection of primitive directions the denominator is their
total pair determinant. Extra points can be added freely here. -/
theorem packing (hg : 2 ≤ G.card) {n : ℕ} (hn : 2*(q+1)*area G+G.card ≤ n) :
    q^2*area G ≤ best false G.card n := by
  obtain ⟨w,hw⟩ := good_exists
  obtain ⟨S,hs,he⟩ := Infinite.exists_superset_card_eq (field G q) n (by rwa [field_size])
  rw [best_eq]
  apply le_trans _ (le_csSup (bounded false G.card n) ⟨S,he,rfl⟩)
  rw [← slots_size,← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (fun p ↦ carrier G (weight w q p))
    (fun p hp ↦ qualifies hw hg hs hp) _ (finite_lines ..).1
  intro p hp r hr h
  obtain ⟨h₁,h₂⟩ := graph_inj h
  exact slot_inj w hp hr (by linarith) h₁

end LatticeOrchard
end

end

section

/- Counting the determinants of two interleaved families of primitive vectors.
The sum of pair determinants is the usual area expression for a centrally
symmetric lattice polygon, as in Bárány and Tokushige, The minimum area
of convex lattice n-gons. Here it directly counts the parameter slots. -/

open Finset
open scoped Classical
noncomputable section
namespace LatticeOrchard

lemma pair_weight (i j : Ray) : (gap i j:ℤ) + gap j i = |det i j| := by
  rw [← Nat.cast_add,gap,gap,det_swap i,Int.toNat_add_toNat_neg_eq_natAbs,Int.natCast_natAbs]

lemma area_union {G H : Finset Ray} (h : Disjoint G H) :
    (area (G ∪ H):ℤ) = area G + (area H:ℤ) + ∑ j ∈ H, ∑ i ∈ G, |det i j| := by
  simp only [area,Nat.cast_sum,Nat.cast_add,sum_union h,sum_add_distrib,← pair_weight]
  rw [sum_comm (s:=G) (t:=H)]
  ring

lemma area_insert {G : Finset Ray} {j : Ray} (h : j ∉ G) :
    (area (insert j G):ℤ) = area G + ∑ i ∈ G, |det i j| := by
  have he := area_union (G:=G) (H:={j}) (by simpa using h)
  have hz : area {j} = 0 := by simp [area,gap]
  simpa [hz] using he

def run (f : ℕ → Ray) (h : ℕ) := (range h).image f

lemma run_size {f : ℕ → Ray} (hf : Function.Injective f) (h : ℕ) :
    (run f h).card = h := by rw [run,card_image_of_injective _ hf,card_range]

lemma run_area {f : ℕ → Ray} (hf : Function.Injective f) (d : ℤ) (hd : 0 ≤ d)
    (he : ∀ i j : ℕ, det (f i) (f j) = d*((j:ℤ)-i)) (h : ℕ) :
    6 * (area (run f h):ℤ) = d*((h:ℤ)^3-h) := by
  induction h with
  | zero => simp [area,run]
  | succ h ih =>
    have hn : f h ∉ run f h := by
      intro hh
      obtain ⟨i,hi,heq⟩ := mem_image.mp hh
      exact (mem_range.mp hi).ne (hf heq)
    rw [show run f (h+1)=insert (f h) (run f h) by rw [run,range_add_one,image_insert,run],
      area_insert hn,run,sum_image hf.injOn]
    have hs : (∑ i ∈ range h, |det (f i) (f h)|) =
        ∑ i ∈ range h, (0*(i:ℤ)^2 + (-d)*i + d*h) := by
      apply sum_congr rfl
      intro i hi
      rw [he,abs_of_nonneg (mul_nonneg hd (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hi).le)))]
      ring
    rw [hs]
    push_cast
    unfold run at ih
    linarith only [ih,OrchardColumns.quadratic h 0 (-d) (d*h)]

def whole (i : ℕ) : Ray :=
  ⟨1,i,by omega,0,1,by ring⟩

def half (a j : ℕ) : Ray :=
  ⟨2,2*(a+j:ℤ)+1,by omega,1,a+j+1,by ring⟩

def pole : Ray := ⟨0,1,by decide,-1,0,by decide⟩

lemma whole_inj : Function.Injective whole := by
  intro i j h
  have he : (i:ℤ) = j := congrArg Ray.v h
  omega

lemma half_inj (a : ℕ) : Function.Injective (half a) := by
  intro i j h
  have he := congrArg Ray.v h
  simp only [half] at he
  omega

lemma layers (h t a : ℕ) : Disjoint (run whole h) (run (half a) t) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,he⟩ := mem_image.mp hj
  exact absurd (congrArg Ray.u he) (by decide : (2:ℤ) ≠ 1)

lemma no_pole (h t a : ℕ) : pole ∉ run whole h ∪ run (half a) t := by
  intro hp
  rcases mem_union.mp hp with h₁|h₁
  · obtain ⟨i,_,he⟩ := mem_image.mp h₁
    exact absurd (congrArg Ray.u he) (by decide : (1:ℤ) ≠ 0)
  · obtain ⟨i,_,he⟩ := mem_image.mp h₁
    exact absurd (congrArg Ray.u he) (by decide : (2:ℤ) ≠ 0)

def mixed (h t a : ℕ) := insert pole (run whole h ∪ run (half a) t)

theorem mixed_size (h t a : ℕ) : (mixed h t a).card = h+t+1 := by
  rw [mixed,card_insert_of_notMem (no_pole h t a),card_union_of_disjoint (layers ..),
    run_size whole_inj,run_size (half_inj a)]

lemma pole_cost (h t a : ℕ) :
    (∑ i ∈ run whole h ∪ run (half a) t, |det i pole|) = h + 2*(t:ℤ) := by
  rw [sum_union (layers ..),run,run,sum_image whole_inj.injOn,sum_image (half_inj a).injOn]
  simp [det,pole,half,whole,mul_comm]

lemma odd_total (m : ℕ) : (∑ i ∈ range m, (2*(i:ℤ)+1)) = (m:ℤ)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

lemma odd_reverse (m : ℕ) :
    (∑ i ∈ range m, (2*(m:ℤ)-1-2*i)) = (m:ℤ)^2 := by
  have ht := odd_total m
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at ht ⊢
  linarith

lemma middle {h a j : ℕ} (hj : a+j+1 ≤ h) :
    (∑ i ∈ range h, |det (whole i) (half a j)|) =
      ((a:ℤ)+j+1)^2 + ((h:ℤ)-(a+j+1))^2 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hj
  subst h
  rw [sum_range_add]
  have h₁ : (∑ i ∈ range (a+j+1), |det (whole i) (half a j)|) = ((a:ℤ)+j+1)^2 := by
    convert odd_reverse (a+j+1) using 1
    · refine sum_congr rfl fun i hi ↦ ?_
      have := mem_range.mp hi
      simp only [det,whole,half]
      rw [abs_of_nonneg (by omega)]
      push_cast
      ring
    · push_cast; rfl
  have h₂ : (∑ i ∈ range r, |det (whole (a+j+1+i)) (half a j)|) = (r:ℤ)^2 := by
    rw [← odd_total]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [det,whole,half]
    rw [abs_of_nonpos (by omega)]
    push_cast
    ring
  rw [h₁,h₂]
  push_cast
  ring

lemma cross_cost {h t a : ℕ} (ha : a+t ≤ h) :
    6 * (∑ j ∈ run (half a) t, ∑ i ∈ run whole h, |det i j|) =
      3*(t:ℤ)*h^2+t*((t:ℤ)^2-1)+3*t*((h:ℤ)-2*a-t-1)^2 := by
  rw [run,sum_image (half_inj a).injOn]
  have he : (∑ j ∈ range t, ∑ i ∈ run whole h, |det i (half a j)|) =
      ∑ j ∈ range t, (2*(j:ℤ)^2+(4*(a:ℤ)+4-2*h)*j+(((a:ℤ)+1)^2+((h:ℤ)-a-1)^2)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have := mem_range.mp hj
    rw [run,sum_image whole_inj.injOn,middle (by omega)]
    ring
  rw [he,OrchardColumns.quadratic]
  ring

theorem mixed_area {h t a : ℕ} (ha : a+t ≤ h) :
    6 * (area (mixed h t a):ℤ) = (h:ℤ)^3 + 5*h + 3*t*(h:ℤ)^2 + 5*(t:ℤ)^3 + 7*t +
      3*t*((h:ℤ)-2*a-t-1)^2 := by
  rw [mixed,area_insert (no_pole h t a),pole_cost,area_union (layers ..)]
  have h₁ := run_area whole_inj 1 (by decide) (by intros; simp [whole,det]) h
  have h₂ := run_area (half_inj a) 4 (by decide) (by intros; simp only [half,det]; ring) t
  linarith only [cross_cost ha,h₁,h₂]

end LatticeOrchard
end

end

section

/- Choosing the populations. The leading cubic of the determinant sum is
minimized when two sevenths of the finite directions are half-integral. -/

open Finset
noncomputable section
namespace LatticeOrchard

def tCount (m : ℕ) := 2*m/7
def hCount (m : ℕ) := m-tCount m
def offset (m : ℕ) := (hCount m-tCount m-1)/2
def design (m : ℕ) := mixed (hCount m) (tCount m) (offset m)
def budget (m : ℕ) := area (design m)
def density (m : ℕ) : ℝ := 1/(4*(budget m:ℝ))

theorem design_size (m : ℕ) : (design m).card = m+1 := by
  rw [design,mixed_size]
  unfold hCount tCount
  omega

def parity (m : ℕ) : ℤ := (hCount m:ℤ)-2*offset m-tCount m-1

variable {m : ℕ}
lemma parity_small (hm : 1 ≤ m) : 0 ≤ parity m ∧ parity m ≤ 1 := by
  unfold parity offset hCount tCount
  omega

lemma formula (hm : 1 ≤ m) :
    6*(budget m:ℤ) = (m:ℤ)^3-3*m*(tCount m:ℤ)^2+7*(tCount m:ℤ)^3 +
      5*m+2*tCount m+3*tCount m*(parity m)^2 := by
  have h : offset m + tCount m ≤ hCount m := by
    unfold offset hCount tCount; omega
  have hh : (hCount m:ℤ) = m-(tCount m:ℤ) := by unfold hCount tCount; omega
  rw [budget,design,mixed_area h,parity,hh]
  ring

lemma optimized (hm : 1 ≤ m) :
    294*(budget m:ℤ) = 45*(m:ℤ)^3+(7*(tCount m:ℤ)-2*m)^2*(7*(tCount m:ℤ)+m) +
      49*(5*(m:ℤ)+2*tCount m+3*tCount m*(parity m)^2) := by
  linear_combination 49*(formula hm)

lemma small_error (hm : 1 ≤ m) :
    45*(m:ℤ)^3 < 294*(budget m:ℤ) ∧ 294*(budget m:ℤ) ≤ 45*(m:ℤ)^3+441*m := by
  rw [optimized hm]
  have h₁ : (7*(tCount m:ℤ)-2*m)^2 ≤ 36 := by
    have hh : -6 ≤ 7*(tCount m:ℤ)-2*m ∧ 7*(tCount m:ℤ)-2*m ≤ 0 := by
      unfold tCount; omega
    nlinarith
  have h₂ : (parity m)^2 ≤ 1 := by obtain ⟨h₁,h₂⟩ := parity_small hm; nlinarith
  have h₃ : 7*(tCount m:ℤ) ≤ 2*m := by unfold tCount; omega
  have h₄ : 0 < (m:ℤ) := by omega
  have h₅ : 0 ≤ (tCount m:ℤ) := by omega
  constructor
  · have ha : 0 ≤ (7*(tCount m:ℤ)-2*m)^2*(7*(tCount m:ℤ)+m) := by positivity
    have hb : 0 ≤ (tCount m:ℤ)*(parity m)^2 := by positivity
    linarith
  · linarith [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 7*(tCount m:ℤ)+m),
      mul_le_mul_of_nonneg_left h₂ h₅]

lemma budget_pos (hm : 1 ≤ m) : 0 < budget m := by
  have hh := (small_error hm).1
  have h : 0 ≤ (m:ℤ)^3 := by positivity
  omega

/-- The increased half-slope population saves a cubic-order amount.
The inequality is strict from six columns on. -/
theorem saving (hm : 5 ≤ m) :
    6*(budget m:ℤ) < (m:ℤ)^3+5*m := by
  rw [formula (by omega)]
  obtain ⟨h₁,h₂⟩ := parity_small (by omega : 1 ≤ m)
  have h₃ : 1 ≤ (tCount m:ℤ) := by unfold tCount; omega
  have h₄ : 6 ≤ 3*(m:ℤ)-7*tCount m := by
    rcases eq_or_lt_of_le hm with h|h
    · subst m; decide
    · unfold tCount; omega
  have he : 0 < (tCount m:ℤ)*((3*m-7*(tCount m:ℤ))*tCount m-2-3*(parity m)^2) := by
    apply mul_pos (by omega)
    nlinarith
  linarith

lemma uniform_budget (hm : 2 ≤ m) :
    196*(budget m:ℤ) ≤ 30*((m:ℤ)+1)^3 := by
  rcases eq_or_lt_of_le hm with hm|hm
  · subst m
    have he := formula (show 1 ≤ 2 by decide)
    norm_num [tCount] at he ⊢
    linarith
  have he := (small_error (by omega : 1 ≤ m)).2
  have hx : (3:ℤ) ≤ m := by omega
  nlinarith

theorem uniform_density (hm : 2 ≤ m) :
    49/(30*((m:ℝ)+1)^3) ≤ density m := by
  have hp : 0 < (budget m:ℝ) := by exact_mod_cast budget_pos (by omega : 1 ≤ m)
  have h : 196*(budget m:ℝ) ≤ 30*((m:ℝ)+1)^3 := by exact_mod_cast uniform_budget hm
  apply (div_le_div_iff₀ (by positivity) (by positivity : 0 < 4*(budget m:ℝ))).mpr
  linarith

lemma sample_values : budget 3 = 7 ∧ budget 5 = 24 ∧ budget 7 = 59 ∧ budget 9 = 121 := by
  have h := formula (show 1≤3 by decide)
  have i := formula (show 1≤5 by decide)
  have j := formula (show 1≤7 by decide)
  have l := formula (show 1≤9 by decide)
  norm_num [parity,offset,hCount,tCount] at h i j l
  omega

end LatticeOrchard
end

end

section

/- From all finite sizes to the lower endpoint. -/

open Filter Topology OrchardColumns
noncomputable section
namespace LatticeOrchard

theorem finite_bound {m q n : ℕ} (hm : 1 ≤ m)
    (hn : 2*(q+1)*budget m + (m+1) ≤ n) :
    q^2*budget m ≤ best false (m+1) n := by
  have h := packing (G:=design m) (q:=q) (n:=n) (by rw [design_size]; omega)
    (by rw [design_size]; exact hn)
  rw [design_size] at h
  exact h

def overhead (m : ℕ) := 4*budget m + (m+1)

lemma quadratic_rate {m n : ℕ} (hm : 1 ≤ m) (hn : overhead m ≤ n) :
    density m * (1-(overhead m:ℝ)/n)^2 ≤ ratio false (m+1) n := by
  let d := budget m
  let c := 2*d+(m+1)
  let q := (n-c)/(2*d)
  have hd : 0 < d := budget_pos hm
  have he : overhead m = 2*d+c := by unfold overhead c d; omega
  have hp : 0 < n := by omega
  have h₁ : 2*d*q+c ≤ n ∧ n ≤ 2*d*q+overhead m := by
    have hs := Nat.mod_add_div (n-c) (2*d)
    have hl := Nat.mod_lt (n-c) (by omega : 0<2*d)
    unfold q
    omega
  have h₂ : q^2*d ≤ best false (m+1) n := by
    apply finite_bound hm
    change 2*(q+1)*d+(m+1) ≤ n
    rw [show 2*(q+1)*d+(m+1) = 2*d*q+c by unfold c; ring]
    exact h₁.1
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hp
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ha : (overhead m:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (n:ℝ) ≤ 2*d*q+(overhead m:ℝ) := by exact_mod_cast h₁.2
  have hc : (q:ℝ)^2*d ≤ (best false (m+1) n:ℝ) := by exact_mod_cast h₂
  have he' : ((n:ℝ)-overhead m)^2 ≤ (2*d*(q:ℝ))^2 :=
    (sq_le_sq₀ (by linarith) (by positivity)).mpr (by linarith)
  change 1/(4*(d:ℝ)) * (1-(overhead m:ℝ)/n)^2 ≤ (best false (m+1) n:ℝ)/(n:ℝ)^2
  field_simp
  linarith only [he',mul_le_mul_of_nonneg_right hc hd'.le]

theorem lower_density {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : s < density m) :
    ∀ᶠ n in atTop, s < ratio false (m+1) n := by
  have h : Tendsto (fun n : ℕ ↦ density m * (1-(overhead m:ℝ)/n)^2)
      atTop (𝓝 (density m)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (overhead m:ℝ))).pow 2
        |>.const_mul (density m)
  filter_upwards [h.eventually_const_lt hs,eventually_ge_atTop (overhead m)] with n ht hn
  exact ht.trans_le (quadratic_rate hm hn)

/-- For every fixed k ≥ 3 the lower limiting density is at least 49/(30k³). -/
theorem uniform {k : ℕ} (hk : 3 ≤ k) {s : ℝ} (hs : s < 49/(30*(k:ℝ)^3)) :
    ∀ᶠ n in atTop, s < ratio false k n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  push_cast at hs
  exact lower_density (by omega) (hs.trans_le (uniform_density (by omega)))

end LatticeOrchard
end

end

section

/- Arithmetic decision of real incidence patterns. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/261151
-- Reuse the real-zero test from Erdős 217 by the same author, along with
-- the orientation, separation and coordinate lemmas. We impose a variable
-- pattern of vanishing determinants in place of general position.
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
namespace OrchardData
open EuclideanGeometry

section Arithmetic
variable {R : Type} [CommRing R]
def cross (a b c d : R) := a*d-b*c
end Arithmetic

def area (p q r : ℝ²) :=
  cross (q 0-p 0) (q 1-p 1) (r 0-p 0) (r 1-p 1)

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

open Finset MvPolynomial RealSieve EuclideanGeometry
open scoped EuclideanGeometry

abbrev Vars (n k : ℕ) := Option (Fin k ×ₗ Fin n)

local instance order669 (n k : ℕ) : LinearOrder (Vars n k) := inferInstanceAs (LinearOrder (WithBot (Fin k ×ₗ Fin n)))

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

end OrchardData
end

end

section

/- A zero-pattern bound by the linear independence method of
L. Rónyai, L. Babai and M. K. Ganapathy, On the number of zero-patterns
of a sequence of polynomials, https://people.cs.uchicago.edu/~laci/papers/zero.pdf .
Here a coordinatewise degree box suffices. -/

open Finset MvPolynomial
open scoped Classical

noncomputable section
namespace PatternBound

variable {σ ι : Type} [Fintype ι]

lemma in_box [Fintype σ] {D : ℕ} (p : ι → MvPolynomial σ ℤ) (hp : ∀ i, (p i).totalDegree ≤ D)
    (hi : LinearIndependent ℤ p) : Fintype.card ι ≤ (D+1)^Fintype.card σ := by
  let code (t : σ → Fin (D+1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun s ↦ (t s).val)
  let v (i : ι) (t : σ → Fin (D+1)) := coeff (code t) (p i)
  have hv : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply Fintype.linearIndependent_iff.mp hi g
    apply MvPolynomial.ext
    intro m
    rw [coeff_sum,coeff_zero]
    by_cases hm : ∀ s, m s ≤ D
    · let t (s : σ) : Fin (D+1) := ⟨m s,Nat.lt_succ_of_le (hm s)⟩
      have he : code t = m := Finsupp.ext fun s ↦ rfl
      have ha := congrFun hg t
      simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,v,he] at ha
      simpa only [coeff_smul] using ha
    · refine sum_eq_zero fun i _ ↦ ?_
      have hs := restrictTotalDegree_le_restrictDegree σ ℤ D
        ((mem_restrictTotalDegree σ D (p i)).mpr (hp i))
      have hz : coeff m (p i) = 0 := by
        by_contra he
        exact hm ((mem_restrictDegree σ _ D).mp hs m (mem_support_iff.mpr he))
      rw [coeff_smul,hz,smul_zero]
  simpa only [Module.finrank_pi,Fintype.card_fun,Fintype.card_fin]
    using hv.fintype_card_le_finrank

variable {τ : Type}

lemma product_degree (p : τ → MvPolynomial σ ℤ) (h : ∀ i, (p i).totalDegree ≤ 2)
    (a : Finset τ) : (∏ i ∈ a, p i).totalDegree ≤ 2*a.card := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi]
    exact (totalDegree_mul _ _).trans (by have := h i; omega)

/-- A nonzero support specifies a product. Evaluate any supposed
relation at a witness for a smallest support with nonzero coefficient. -/
lemma independent (p : τ → MvPolynomial σ ℤ) {A : Finset (Finset τ)}
    (hw : ∀ S ∈ A, ∃ x : σ → ℝ, ∀ T ∈ A, (∀ i ∈ T, aeval x (p i) ≠ 0) ↔ T ⊆ S) :
    LinearIndependent ℤ (fun S : ↥A ↦ ∏ i ∈ S.val, p i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  by_contra hS
  let B := univ.filter (fun T : ↥A ↦ g T ≠ 0)
  obtain ⟨U,hU,hm⟩ := exists_min_image B (fun T ↦ T.val.card)
    ⟨S,mem_filter.mpr ⟨mem_univ _,hS⟩⟩
  obtain ⟨x,hx⟩ := hw U.val U.property
  have he := congrArg (aeval x) hg
  simp only [map_sum,map_zero,map_mul,map_intCast,map_prod,zsmul_eq_mul] at he
  rw [sum_eq_single_of_mem U (mem_univ U)] at he
  · have hu : (g U:ℝ) ≠ 0 := by exact_mod_cast (mem_filter.mp hU).2
    exact mul_ne_zero hu (prod_ne_zero_iff.mpr ((hx U U.property).mpr (Subset.refl _))) he
  · intro T _ hTU
    by_cases ht : g T = 0
    · simp [ht]
    have h₁ := hm T (mem_filter.mpr ⟨mem_univ _,ht⟩)
    have hz : (∏ i ∈ T.val, aeval x (p i)) = 0 := by
      by_contra hn
      have h₂ := (hx T.val T.property).mp (prod_ne_zero_iff.mp hn)
      exact hTU (Subtype.ext (eq_of_subset_of_card_le h₂ h₁))
    rw [hz,mul_zero]

theorem count [Fintype σ] [Fintype τ] (p : τ → MvPolynomial σ ℤ) (hp : ∀ i, (p i).totalDegree ≤ 2)
    (A : Finset (Finset τ))
    (hw : ∀ S ∈ A, ∃ x : σ → ℝ, ∀ T ∈ A, (∀ i ∈ T, aeval x (p i) ≠ 0) ↔ T ⊆ S) :
    A.card ≤ (2*Fintype.card τ+1)^Fintype.card σ := by
  have h := in_box (D:=2*Fintype.card τ) _ (fun T : ↥A ↦
    (product_degree p hp T.val).trans (Nat.mul_le_mul_left 2 (card_le_univ _)))
    (independent p hw)
  simpa using h

end PatternBound
end

end

section

/- Generate the realizable records one determinant at a time. -/

open Finset MvPolynomial
open scoped EuclideanGeometry Classical
noncomputable section
namespace OrchardData
open RealSieve
local instance orderData (n k : ℕ) : LinearOrder (Vars n k) :=
  inferInstanceAs (LinearOrder (WithBot (Fin k ×ₗ Fin n)))

variable {n : ℕ}
abbrev Tr (n : ℕ) := Fin n × Fin n × Fin n

def detP (t : Tr n) := orient t.1 t.2.1 t.2.2
def value (p : Fin n → ℝ²) (t : Tr n) := area (p t.1) (p t.2.1) (p t.2.2)

def pattern (W : Finset (Tr n)) (p : Fin n → ℝ²) :=
  W.filter (fun t ↦ value p t ≠ 0)

def nonzeros (A : Finset (Tr n)) (p : Fin n → ℝ²) :=
  injectivity p * ∏ t ∈ A, value p t

def energy (W A : Finset (Tr n)) : RealSieve.Poly (Vars 2 n) :=
  (X none * (sep 2 n * ∏ t ∈ A, detP t) - 1)^2 +
  ∑ t ∈ W \ A, detP t ^ 2

lemma energy_eval (x : Vars 2 n → ℝ) (W A : Finset (Tr n)) :
    aeval x (energy W A) = (x none * nonzeros A (pts x) - 1)^2 +
      ∑ t ∈ W \ A, value (pts x) t ^ 2 := by
  simp only [energy,nonzeros,map_add,map_pow,map_sub,map_mul,map_one,MvPolynomial.aeval_X,
    sep_eval,map_prod,detP,orient_eval,map_sum,value]

lemma enn (W A : Finset (Tr n)) (x : Vars 2 n → ℝ) : 0 ≤ aeval x (energy W A) := by
  rw [energy_eval]
  exact add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

lemma classify (p : Fin n → ℝ²) {W A : Finset (Tr n)} (hA : A ⊆ W) :
    nonzeros A p ≠ 0 ∧ (∀ t ∈ W \ A, value p t = 0) ↔
      Function.Injective p ∧ pattern W p = A := by
  simp only [nonzeros,mul_ne_zero_iff,sep_ne,prod_ne_zero_iff]
  constructor
  · rintro ⟨⟨hp,ht⟩,he⟩
    refine ⟨hp,?_⟩
    ext t
    rw [pattern,mem_filter]
    exact ⟨fun h => by_contra fun hn => h.2 (he t (mem_sdiff.mpr ⟨h.1,hn⟩)),
      fun h => ⟨hA h,ht t h⟩⟩
  · rintro ⟨hp,rfl⟩
    refine ⟨⟨hp,fun t h => (mem_filter.mp h).2⟩,?_⟩
    intro t ht
    by_contra he
    exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,he⟩)

-- Adapted from the real-feasibility argument for Erdős 217 cited above.
lemma realizable {W A : Finset (Tr n)} (hA : A ⊆ W) : 0 < test (energy W A) ↔
    ∃ p : Fin n → ℝ², Function.Injective p ∧ pattern W p = A := by
  rw [feasible _ (enn W A)]
  constructor
  · rintro ⟨x,hx⟩
    rw [energy_eval] at hx
    have hs : (∑ t ∈ W \ A, value (pts x) t ^ 2) = 0 :=
      le_antisymm (by linarith [sq_nonneg (x none * nonzeros A (pts x) - 1)])
        (sum_nonneg fun _ _ => sq_nonneg _)
    refine ⟨pts x,(classify _ hA).mp ⟨?_,?_⟩⟩
    · intro h
      rw [hs,h] at hx
      norm_num at hx
    · intro t ht
      exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg _)).mp hs t ht)
  · rintro ⟨p,h⟩
    obtain ⟨hn,he⟩ := (classify p hA).mpr h
    let x : Vars 2 n → ℝ := fun v => match v with
      | none => (nonzeros A p)⁻¹
      | some a => p (ofLex a).1 (ofLex a).2
    have hl : pts x = p := by ext i j; rfl
    refine ⟨x,?_⟩
    rw [energy_eval,hl,show x none = (nonzeros A p)⁻¹ from rfl,
      inv_mul_cancel₀ hn,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact sum_eq_zero fun t ht => sq_eq_zero_iff.mpr (he t ht)

def branch (t : Tr n) (V : Finset (Finset (Tr n))) :=
  V ∪ V.image (insert t)

def records : List (Tr n) → Finset (Finset (Tr n))
  | [] => {∅}
  | t::l => (branch t (records l)).filter (fun A ↦ 0 < test (energy (insert t l.toFinset) A))

lemma restriction {W A : Finset (Tr n)} {p : Fin n → ℝ²} {t : Tr n}
    (he : pattern (insert t W) p = A) :
    A = pattern W p ∨ A = insert t (pattern W p) := by
  subst A
  simp only [pattern,filter_insert]
  split <;> simp

theorem mem_records (l : List (Tr n)) (A : Finset (Tr n)) :
    A ∈ records l ↔ ∃ p : Fin n → ℝ², Function.Injective p ∧ pattern l.toFinset p = A := by
  induction l generalizing A with
  | nil =>
    constructor
    · simp only [records,mem_singleton]
      rintro rfl
      let p : Fin n → ℝ² := fun i ↦ WithLp.toLp 2 fun _ ↦ (i.val:ℝ)
      refine ⟨p,?_,by simp [pattern]⟩
      intro i j hij
      have ht : (i.val:ℝ) = j.val := congrArg (fun a : ℝ² ↦ a 0) hij
      exact Fin.ext (by exact_mod_cast ht)
    · rintro ⟨p,_,rfl⟩
      simp [records,pattern]
  | cons t l ih =>
    rw [records,List.toFinset_cons,mem_filter]
    have hs (B : Finset (Tr n)) (hB : B ∈ records l) : B ⊆ l.toFinset := by
      obtain ⟨p,_,rfl⟩ := (ih B).mp hB
      exact filter_subset _ _
    have hb : A ∈ branch t (records l) → A ⊆ insert t l.toFinset := by
      intro ha
      rcases mem_union.mp ha with ha|ha
      · exact (hs _ ha).trans (subset_insert _ _)
      obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
      exact insert_subset_insert t (hs _ hB)
    constructor
    · rintro ⟨h₁,h₂⟩
      exact (realizable (hb h₁)).mp h₂
    · rintro ⟨p,hp,rfl⟩
      have hu : pattern l.toFinset p ∈ records l := (ih _).mpr ⟨p,hp,rfl⟩
      refine ⟨?_,(realizable (filter_subset _ _)).mpr ⟨p,hp,rfl⟩⟩
      rcases restriction (W:=l.toFinset) (t:=t) (p:=p) rfl with h|h
      · rw [h]; exact mem_union_left _ hu
      · rw [h]; exact mem_union_right _ (mem_image_of_mem _ hu)

lemma det_degree (t : Tr n) : (detP t).totalDegree ≤ 2 := by
  have hd (i j : Fin n) (l : Fin 2) : (delta i j l).totalDegree ≤ 1 := by
    unfold delta
    exact (totalDegree_sub _ _).trans (by simp)
  unfold detP orient cross
  apply (totalDegree_sub _ _).trans
  exact max_le ((totalDegree_mul _ _).trans (Nat.add_le_add (hd ..) (hd ..)))
    ((totalDegree_mul _ _).trans (Nat.add_le_add (hd ..) (hd ..)))

def bound (n : ℕ) := (2*n^3+1)^(2*n+1)

theorem records_bound (l : List (Tr n)) : (records l).card ≤ bound n := by
  have h := PatternBound.count detP det_degree (records l)
  have hv : Fintype.card (Vars 2 n) = 2*n+1 := by
    simp [Vars,mul_comm]
  have ht : Fintype.card (Tr n) = n^3 := by simp [Tr,pow_succ,mul_assoc]
  rw [hv,ht] at h
  apply h
  intro S hS
  obtain ⟨p,_,rfl⟩ := (mem_records l S).mp hS
  let x : Vars 2 n → ℝ := fun v => match v with
    | none => 0
    | some a => p (ofLex a).1 (ofLex a).2
  have hl : pts x = p := by ext i j; rfl
  refine ⟨x,?_⟩
  intro T hT
  obtain ⟨q,_,rfl⟩ := (mem_records l T).mp hT
  simp only [detP,orient_eval,hl]
  exact ⟨fun ha i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,ha _ hi⟩,
    fun ha i hi => (mem_filter.mp (ha hi)).2⟩

/-- Number of calls to the real-zero test, with one evaluation of each prefix table. -/
def calls : List (Tr n) → ℕ
  | [] => 0
  | t::l => calls l + (branch t (records l)).card

theorem calls_bound (l : List (Tr n)) : calls l ≤ 2*l.length*bound n := by
  induction l with
  | nil => simp [calls]
  | cons t l ih =>
    rw [calls,List.length_cons,mul_add,mul_one,add_mul,two_mul (bound n)]
    apply Nat.add_le_add ih
    exact (card_union_le ..).trans
      (Nat.add_le_add (records_bound l) (card_image_le.trans (records_bound l)))

end OrchardData
end

end

section

/- Reading the incidence rows and decorating them independently. -/

open Finset OrchardColumns
open scoped EuclideanGeometry Classical
noncomputable section
namespace OrchardData

variable {n : ℕ}

def tests (n : ℕ) := (List.finRange n).flatMap fun i ↦
  (List.finRange n).flatMap fun j ↦ (List.finRange n).map fun l ↦ (i,j,l)

lemma tests_eq : (tests n).toFinset = (univ : Finset (Tr n)) := by
  ext ⟨i,j,l⟩
  simp [tests]

lemma tests_length : (tests n).length = n^3 := by
  simp [tests,List.length_flatMap,pow_succ,mul_assoc]

def archive (n : ℕ) := records (tests n)

theorem stage_budget (n : ℕ) : calls (tests n) ≤ 2*n^3*bound n := by
  rw [← tests_length]
  exact calls_bound _

lemma archived (A : Finset (Tr n)) :
    A ∈ archive n ↔ ∃ p : Fin n → ℝ², Function.Injective p ∧ pattern univ p = A := by
  rw [archive,mem_records,tests_eq]

def knots (p : Fin n → ℝ²) := univ.image p

lemma card_knots {p : Fin n → ℝ²} (hp : Function.Injective p) : (knots p).card = n := by
  rw [knots,card_image_of_injective _ hp,card_univ,Fintype.card_fin]

lemma label (S : Finset ℝ²) (hS : S.card = n) :
    ∃ p : Fin n → ℝ², Function.Injective p ∧ knots p = S := by
  let e := (equivFinOfCardEq hS).symm
  let p := fun i ↦ (e i).val
  refine ⟨p,Subtype.val_injective.comp e.injective,?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (e i).property
  · intro h
    exact mem_image.mpr ⟨e.symm ⟨x,h⟩,mem_univ _,by simp [p]⟩

def row (A : Finset (Tr n)) (ij : Fin n × Fin n) :=
  univ.filter (fun l ↦ (ij.1,ij.2,l) ∉ A)

def rows (b : Bool) (k : ℕ) (A : Finset (Tr n)) :=
  (univ.offDiag.image (row A)).filter (fun r ↦ accept b k r.card)

def traceOf (p : Fin n → ℝ²) (L : AffineSubspace ℝ ℝ²) :=
  univ.filter fun l ↦ p l ∈ L

lemma row_eq {p : Fin n → ℝ²} (hp : Function.Injective p) {i j : Fin n} (h : i ≠ j) :
    row (pattern univ p) (i,j) = traceOf p line[ℝ,p i,p j] := by
  ext l
  simp only [row,pattern,value,mem_filter,mem_univ,true_and,ne_eq,not_not,area_zero,traceOf]
  exact ⟨fun hc ↦ hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (hp.ne h),
    fun hm ↦ collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ..)
      (right_mem_affineSpan_pair ..) hm⟩

lemma trace_size {p : Fin n → ℝ²} (hp : Function.Injective p) (L : AffineSubspace ℝ ℝ²) :
    (traceOf p L).card = ((L : Set ℝ²) ∩ (knots p : Set ℝ²)).ncard := by
  have he : (L : Set ℝ²) ∩ (knots p : Set ℝ²) = p '' (traceOf p L : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨hl,hs⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hl⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(mem_filter.mp hi).2,mem_image_of_mem _ (mem_univ _)⟩
  rw [he,Set.InjOn.ncard_image hp.injOn,Set.ncard_coe_finset]

variable {b : Bool} {k : ℕ}

lemma generators {p : Fin n → ℝ²} {L : AffineSubspace ℝ ℝ²} (h : L ∈ rich b k (knots p)) :
    ∃ i j, i ≠ j ∧ line[ℝ,p i,p j] = L := by
  obtain ⟨x,hx,y,hy,hne,he⟩ := h.1
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact ⟨i,j,fun hij ↦ hne (congrArg p hij),he⟩

lemma trace_le {p : Fin n → ℝ²} {L M : AffineSubspace ℝ ℝ²} (h : L ∈ rich b k (knots p))
    (he : traceOf p L = traceOf p M) : L ≤ M := by
  have ht (i : Fin n) (hi : p i ∈ L) : p i ∈ M := by
    have hx : i ∈ traceOf p M := he ▸ (show i ∈ traceOf p L from mem_filter.mpr ⟨mem_univ _,hi⟩)
    exact (mem_filter.mp hx).2
  obtain ⟨i,j,_,rfl⟩ := generators h
  exact affineSpan_pair_le_of_mem_of_mem (ht i (left_mem_affineSpan_pair ..))
    (ht j (right_mem_affineSpan_pair ..))

theorem rows_size (b : Bool) (k : ℕ) {p : Fin n → ℝ²} (hp : Function.Injective p) :
    (rows b k (pattern univ p)).card = (rich b k (knots p)).ncard := by
  have he : (rows b k (pattern univ p) : Set (Finset (Fin n))) =
      traceOf p '' rich b k (knots p) := by
    ext r
    constructor
    · intro hr
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp h₁
      have hij' : i ≠ j := (mem_offDiag.mp hij).2.2
      rw [row_eq hp hij',trace_size hp] at h₂
      exact ⟨_,⟨⟨_,mem_image_of_mem _ (mem_univ i),_,mem_image_of_mem _ (mem_univ j),
        hp.ne hij',rfl⟩,h₂⟩,(row_eq hp hij').symm⟩
    · rintro ⟨L,hL,rfl⟩
      obtain ⟨i,j,hij,rfl⟩ := generators hL
      apply mem_filter.mpr
      refine ⟨mem_image.mpr ⟨(i,j),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hij⟩,
        row_eq hp hij⟩,?_⟩
      rw [trace_size hp]
      exact hL.2
  rw [← Set.ncard_coe_finset,he]
  exact Set.InjOn.ncard_image fun _ hL _ hM h ↦ le_antisymm (trace_le hL h) (trace_le hM h.symm)

/-- Count every realizable labelled record with an arbitrary subset of its eligible rows marked.
A power of two evaluates each inner cardinality, without generating the subsets. -/
def marked (b : Bool) (k n : ℕ) :=
  ∑ A ∈ archive n, (rows b k A).powerset.card

theorem marked_lower (b : Bool) (k n : ℕ) : 2^best b k n ≤ marked b k n := by
  obtain ⟨S,hS,he⟩ := realize b k n
  obtain ⟨p,hp,rfl⟩ := label S hS
  have ha : pattern univ p ∈ archive n := (archived _).mpr ⟨p,hp,rfl⟩
  apply le_trans _ (single_le_sum (f:=fun A ↦ (rows b k A).powerset.card)
    (fun _ _ ↦ Nat.zero_le _) ha)
  rw [card_powerset,rows_size b k hp,he]

theorem marked_upper (b : Bool) (k n : ℕ) :
    marked b k n ≤ bound n * 2^best b k n := by
  calc
    marked b k n ≤ ∑ _A ∈ archive n, 2^best b k n := by
      apply sum_le_sum
      intro A hA
      obtain ⟨p,hp,rfl⟩ := (archived _).mp hA
      rw [card_powerset,rows_size b k hp,best_eq]
      exact Nat.pow_le_pow_right (by decide)
        (le_csSup (bounded b k n) ⟨_,card_knots hp,rfl⟩)
    _ ≤ bound n * 2^best b k n := by
      rw [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (records_bound _)

end OrchardData
end

end

section

/- The cost of the archive is negligible on the quadratic scale. -/

open Filter Topology OrchardColumns OrchardData
noncomputable section
namespace OrchardEntropy

theorem archive_cost :
    (fun n : ℕ ↦ Real.log (bound n:ℝ)) =o[atTop] (fun n ↦ (n:ℝ)^2) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε he
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hg := (Asymptotics.isLittleO_iff.mp Real.isLittleO_log_id_atTop)
    (show 0 < ε/30 by positivity)
  filter_upwards [ht.eventually hg,eventually_ge_atTop 1] with n hl hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith)
  simp only [id,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg
    (show 0 ≤ (n:ℝ)+1 by positivity)] at hl
  have h₀ : 0 ≤ Real.log (bound n:ℝ) := Real.log_nonneg (by
    exact_mod_cast (show 0 < bound n by unfold bound; positivity))
  have h₁ : 2*(n:ℝ)^3+1 ≤ ((n:ℝ)+1)^4 := by
    nlinarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3, sq_nonneg ((n:ℝ)^2)]
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow] at h₂
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h₀,abs_of_nonneg (by positivity)]
  unfold bound
  push_cast
  rw [Real.log_pow]
  push_cast at h₂ ⊢
  calc
    _ ≤ (3*n:ℝ) * (4 * (ε/30 * ((n:ℝ)+1))) :=
      mul_le_mul (by linarith) (h₂.trans (by gcongr)) (Real.log_nonneg (by
        have h := pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3; linarith)) (by positivity)
    _ ≤ ε*(n:ℝ)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ ε*n by positivity) (sub_nonneg.mpr hn'),
        show 0 ≤ ε*(n:ℝ)^2 by positivity]

def scale (n : ℕ) := (n:ℝ)^2 * Real.log 2

lemma log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma scale_pos {n : ℕ} (hn : 1≤n) : 0 < scale n :=
  mul_pos (by have : 0<n := hn; positivity) log_two

def counts (b : Bool) (k n : ℕ) : ℝ := marked b k n

lemma counts_pos (b : Bool) (k n : ℕ) : 0 < counts b k n := by
  have hn : 0 < marked b k n := lt_of_lt_of_le (by positivity) (marked_lower b k n)
  exact Nat.cast_pos.mpr hn

def slope (A : ℕ → ℝ) (n : ℕ) := Real.log (A n) / scale n

lemma entropy (b : Bool) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ slope (counts b k) n - ratio b k n ∧
    slope (counts b k) n - ratio b k n ≤ Real.log (bound n:ℝ) / scale n := by
  have h₁ : (2:ℝ)^best b k n ≤ counts b k n := by
    unfold counts
    exact_mod_cast marked_lower b k n
  have h₂ : counts b k n ≤ (bound n:ℝ) * 2^best b k n := by
    unfold counts
    exact_mod_cast marked_upper b k n
  have hp : 0 < (bound n:ℝ) := by unfold bound; positivity
  have h₃ := Real.log_le_log (by positivity) h₁
  have h₄ := Real.log_le_log (counts_pos ..) h₂
  rw [Real.log_pow] at h₃
  rw [Real.log_mul hp.ne' (by positivity),Real.log_pow] at h₄
  have hr : ratio b k n = (best b k n:ℝ)*Real.log 2 / scale n := by
    unfold ratio scale
    rw [mul_div_mul_right _ _ log_two.ne']
  rw [hr,slope,← sub_div]
  exact ⟨div_nonneg (sub_nonneg.mpr h₃) (scale_pos hn).le,
    (div_le_div_iff_of_pos_right (scale_pos hn)).mpr (by linarith)⟩

theorem error_zero (b : Bool) (k : ℕ) :
    Tendsto (fun n ↦ slope (counts b k) n - ratio b k n) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ Real.log (bound n:ℝ) / scale n) atTop (𝓝 0) := by
    simpa only [scale,div_div,zero_div] using
      archive_cost.tendsto_div_nhds_zero.div_const (Real.log 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    ((eventually_ge_atTop 1).mono fun _ hn ↦ (entropy b k hn).1)
    ((eventually_ge_atTop 1).mono fun _ hn ↦ (entropy b k hn).2)

lemma tends (b : Bool) (k : ℕ) (x : ℝ) :
    Tendsto (slope (counts b k)) atTop (𝓝 x) ↔ Tendsto (ratio b k) atTop (𝓝 x) := by
  constructor
  · intro h
    simpa using h.sub (error_zero b k)
  · intro h
    simpa using (error_zero b k).add h

end OrchardEntropy
end

end

section

/- Recover all sizes from a thin sequence of coefficients by point deletion. -/

open Finset Filter Topology
open scoped EuclideanGeometry Classical
noncomputable section
namespace OrchardColumns

lemma deletion (b : Bool) (k n : ℕ) : best b k (n+1) ≤ best b k n + n := by
  obtain ⟨S,hS,hb⟩ := realize b k (n+1)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  let T := S.erase x
  let f (y : ℝ²) := line[ℝ,x,y]
  have hT : T.card = n := by simp [T,card_erase_of_mem hx,hS]
  have hsub : rich b k S ⊆ rich b k T ∪ (f '' (T : Set ℝ²)) := by
    rintro L ⟨⟨u,hu,v,hv,huv,rfl⟩,hp⟩
    by_cases h : x ∈ line[ℝ,u,v]
    · right
      by_cases hxu : x = u
      · subst u
        exact ⟨v,mem_erase.mpr ⟨huv.symm,hv⟩,rfl⟩
      exact ⟨u,mem_erase.mpr ⟨Ne.symm hxu,hu⟩,
        affineSpan_pair_eq_of_mem_of_mem_of_ne h (left_mem_affineSpan_pair ..) hxu⟩
    left
    have hu' : u ≠ x := fun e ↦ h (e ▸ left_mem_affineSpan_pair ℝ u v)
    have hv' : v ≠ x := fun e ↦ h (e ▸ right_mem_affineSpan_pair ℝ u v)
    have he : (line[ℝ,u,v] : Set ℝ²) ∩ (T : Set ℝ²) = (line[ℝ,u,v] : Set ℝ²) ∩ S := by
      ext y
      constructor
      · rintro ⟨hy,ht⟩
        exact ⟨hy,(mem_erase.mp ht).2⟩
      · rintro ⟨hy,hs⟩
        exact ⟨hy,mem_erase.mpr ⟨by rintro rfl; contradiction,hs⟩⟩
    exact ⟨⟨u,mem_erase.mpr ⟨hu',hu⟩,v,mem_erase.mpr ⟨hv',hv⟩,huv,rfl⟩,by rwa [he]⟩
  rw [← hb,best_eq]
  exact (Set.ncard_le_ncard hsub ((finite_lines ..).1.union (T.finite_toSet.image f))).trans
    ((Set.ncard_union_le ..).trans (Nat.add_le_add (le_csSup (bounded b k n) ⟨_,hT,rfl⟩)
      ((Set.ncard_image_le T.finite_toSet).trans_eq ((Set.ncard_coe_finset T).trans hT))))

lemma over_interval (b : Bool) (k : ℕ) {m n : ℕ} (h : m ≤ n) :
    best b k n ≤ best b k m + (n-m)*n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    apply (deletion b k n).trans
    rw [show n+1-m = n-m+1 by omega,add_mul,one_mul,mul_add,mul_one]
    omega

lemma rate_change (b : Bool) (k : ℕ) {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    ratio b k n ≤ ratio b k m + ((n:ℝ)-m)/m := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn' : (m:ℝ) ≤ n := by exact_mod_cast h
  have hₙ : 0 < (n:ℝ) := hm'.trans_le hn'
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (over_interval b k h)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h] at hi
  unfold ratio
  calc
    _ ≤ ((best b k m:ℝ) + ((n:ℝ)-m)*n)/n^2 :=
      div_le_div_of_nonneg_right hi (by positivity)
    _ = (best b k m:ℝ)/n^2 + ((n:ℝ)-m)/n := by field_simp
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hn') hm' hn')

def sample (r : ℕ) := r^2+r+1

lemma odd_sample (r : ℕ) : Odd (sample r) := by
  unfold sample
  rcases Nat.even_or_odd r with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact ⟨2*t^2+t,by ring⟩
  · exact ⟨2*t^2+3*t+1,by ring⟩

lemma sample_top : Tendsto sample atTop atTop :=
  tendsto_atTop_mono (fun r ↦ show r ≤ sample r by unfold sample; omega) tendsto_id

lemma sqrt_top : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop (m*m)] with n hn
  exact Nat.le_sqrt.mpr hn

lemma square_window (b : Bool) (k : ℕ) {n : ℕ} (hn : 4≤n) :
    ratio b k (sample (n.sqrt+1)) - 6/(n.sqrt:ℝ) ≤ ratio b k n ∧
    ratio b k n ≤ ratio b k (sample (n.sqrt-1)) + 6/(n.sqrt:ℝ) := by
  let r := n.sqrt
  have hr : 2 ≤ r := Nat.le_sqrt.mpr hn
  have hl : r*r ≤ n := Nat.sqrt_le _
  have hu : n < (r+1)*(r+1) := Nat.lt_succ_sqrt _
  have he : sample (r-1) + r = r*r + 1 := by
    unfold sample
    have ht : r-1+1 = r := by omega
    nlinarith
  have hl' : sample (r-1) ≤ n := by omega
  have hu' : n ≤ sample (r+1) := by unfold sample; nlinarith
  have hpos : 0 < sample (r-1) := by unfold sample; omega
  have hp : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hₙ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm : 0 < (sample (r-1):ℝ) := by exact_mod_cast hpos
  constructor
  · apply sub_le_iff_le_add.mpr
    apply (rate_change b k (by omega : 0<n) hu').trans
    apply add_le_add_right
    apply (div_le_div_iff₀ hₙ hp).mpr
    have hc : sample (r+1)*r ≤ n*r+6*n := by
      unfold sample
      nlinarith [Nat.mul_le_mul_right r hl]
    have hd : (sample (r+1):ℝ)*r ≤ (n:ℝ)*r+6*n := by exact_mod_cast hc
    linarith
  · apply (rate_change b k hpos hl').trans
    apply add_le_add_right
    apply (div_le_div_iff₀ hm hp).mpr
    have hc : n*r ≤ sample (r-1)*r + 6*sample (r-1) := by
      nlinarith [Nat.mul_le_mul_right r (Nat.le_of_lt_succ (show n < r*r+2*r+1 by nlinarith)),
        congrArg (· * r) he]
    have hd : (n:ℝ)*r ≤ (sample (r-1):ℝ)*r + 6*sample (r-1) := by exact_mod_cast hc
    linarith

theorem sample_limit (b : Bool) (k : ℕ) (x : ℝ) :
    Tendsto (fun r ↦ ratio b k (sample r)) atTop (𝓝 x) ↔
      Tendsto (ratio b k) atTop (𝓝 x) := by
  constructor
  · intro h
    have ha : Tendsto (fun n : ℕ ↦ n.sqrt+1) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) sqrt_top
    have hb : Tendsto (fun n : ℕ ↦ n.sqrt-1) atTop atTop := by
      apply tendsto_atTop.mpr
      intro m
      filter_upwards [sqrt_top.eventually (eventually_ge_atTop (m+1))] with n hn
      omega
    have hc := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp sqrt_top).const_div_atTop 6
    have h₁ := (h.comp ha).sub hc
    have h₂ := (h.comp hb).add hc
    rw [sub_zero] at h₁
    rw [add_zero] at h₂
    exact h₁.squeeze' h₂ ((eventually_ge_atTop 4).mono fun _ hn ↦ (square_window b k hn).1)
      ((eventually_ge_atTop 4).mono fun _ hn ↦ (square_window b k hn).2)
  · exact fun h ↦ h.comp sample_top

end OrchardColumns
end

end

section

/- The two real abscissas. Convergence at either endpoint is immaterial. -/

open MeasureTheory Filter Topology OrchardColumns
noncomputable section
namespace OrchardEntropy

def speed (A : ℕ → ℝ) (r : ℕ) := Real.log (A r) / scale (sample r)

lemma sample_scale_pos (n : ℕ) : 0 < scale (sample n) := scale_pos (by unfold sample; omega)

def series (A : ℕ → ℝ) (s : ℝ) :=
  Summable (fun n ↦ A n / Real.exp (s * scale (sample n)))

variable {A : ℕ → ℝ} {s t : ℝ}

lemma series_mono (ha : ∀ n, 0 < A n) (h : s ≤ t) (hs : series A s) :
    series A t := by
  refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (ha n).le (Real.exp_pos _).le)
    (fun n ↦ ?_) (show Summable (fun n ↦ A n / Real.exp (s * scale (sample n))) from hs)
  exact div_le_div_of_nonneg_left (ha n).le (Real.exp_pos _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h
      (mul_nonneg (sq_nonneg _) log_two.le)))

lemma eventually_of_series (ha : ∀ n, 0 < A n) (hs : series A s) :
    ∀ᶠ n in atTop, speed A n < s := by
  unfold series at hs
  filter_upwards [hs.tendsto_atTop_zero.eventually_lt_const zero_lt_one] with n hn
  apply (div_lt_iff₀ (sample_scale_pos n)).mpr
  rw [div_lt_one (Real.exp_pos _)] at hn
  simpa only [Real.log_exp] using Real.log_lt_log (ha n) hn

lemma series_of_gap (ha : ∀ n, 0 < A n) (hst : t < s)
    (ht : ∀ᶠ n in atTop, speed A n ≤ t) : series A s := by
  have hd : (t-s)*Real.log 2 < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hst) log_two
  apply Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hd))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ht,eventually_ge_atTop 1] with n hn h
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast h
  have h₂ := (div_le_iff₀ (sample_scale_pos n)).mp hn
  have h₀ : (n:ℝ) ≤ sample n := by exact_mod_cast (show n ≤ sample n by unfold sample; omega)
  have h₃ := mul_le_mul_of_nonpos_right (show (n:ℝ) ≤ (sample n:ℝ)^2 by nlinarith) hd.le
  rw [Real.norm_eq_abs,abs_of_pos (div_pos (ha n) (Real.exp_pos _)),← Real.exp_nat_mul,
    ← Real.exp_log (ha n),← Real.exp_sub,Real.exp_le_exp]
  unfold scale at h₂ ⊢
  linarith

lemma reciprocal (ha : ∀ n, 0 < A n) : ∀ n, 0 < A⁻¹ n :=
  fun n ↦ inv_pos.mpr (ha n)

lemma inv_speed (A : ℕ → ℝ) (n : ℕ) : speed A⁻¹ n = -speed A n := by
  simp only [speed,Pi.inv_apply,Real.log_inv,neg_div]

/-- The first series uses the coefficients, the second uses their reciprocals. -/
def directRegion (A : ℕ → ℝ) (c d : ℝ) := {s ∈ Set.Icc c d | ¬series A s}
def reciprocalRegion (A : ℕ → ℝ) (c d : ℝ) := {s ∈ Set.Icc c d | series A⁻¹ (-s)}

def upper (A : ℕ → ℝ) (c d : ℝ) := c + volume.real (directRegion A c d)
def lower (A : ℕ → ℝ) (c d : ℝ) := c + volume.real (reciprocalRegion A c d)

open scoped Classical in
def value (A : ℕ → ℝ) (c d : ℝ) : Option ℝ :=
  if upper A c d = lower A c d then some (upper A c d) else none

variable {c d x : ℝ}

lemma finite_interval {I : Set ℝ} (h : I ⊆ Set.Icc c d) : volume I ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt (measure_mono h) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))

lemma span_le {I : Set ℝ} (h : I ⊆ Set.Icc c x) (hx : c ≤ x) :
    c + volume.real I ≤ x := by
  have hw := measureReal_mono (μ:=volume) h (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hx)] at hw
  linarith

lemma le_span {I : Set ℝ} (h : Set.Ico c x ⊆ I) (hi : I ⊆ Set.Icc c d) :
    x ≤ c + volume.real I := by
  have hw := measureReal_mono h (finite_interval hi)
  rw [Real.volume_real_Ico] at hw
  linarith [le_max_left (x-c) 0]

lemma upper_of_tendsto (ha : ∀ n, 0 < A n) (hx : Tendsto (speed A) atTop (𝓝 x))
    (hcx : c ≤ x) (hxd : x ≤ d) : upper A c d = x := by
  apply le_antisymm
  · apply span_le _ hcx
    rintro s ⟨hs,hn⟩
    refine ⟨hs.1,le_of_not_gt fun h ↦ hn ?_⟩
    obtain ⟨t,h₁,h₂⟩ := exists_between h
    exact series_of_gap ha h₂ (hx.eventually_le_const h₁)
  · apply le_span _ (show directRegion A c d ⊆ Set.Icc c d from fun _ hu ↦ hu.1)
    rintro s ⟨hs,h⟩
    refine ⟨⟨hs,h.le.trans hxd⟩,fun h' ↦ ?_⟩
    obtain ⟨n,h₁,h₂⟩ := ((eventually_of_series ha h').and (hx.eventually_const_lt h)).exists
    exact (lt_asymm h₁ h₂)

lemma lower_of_tendsto (ha : ∀ n, 0 < A n) (hx : Tendsto (speed A) atTop (𝓝 x))
    (hcx : c ≤ x) (hxd : x ≤ d) : lower A c d = x := by
  apply le_antisymm
  · apply span_le _ hcx
    rintro s ⟨hs,hg⟩
    refine ⟨hs.1,le_of_not_gt fun h ↦ ?_⟩
    obtain ⟨n,h₁,h₂⟩ := ((eventually_of_series (reciprocal ha) hg).and
      (hx.eventually_lt_const h)).exists
    rw [inv_speed,neg_lt_neg_iff] at h₁
    exact lt_asymm h₁ h₂
  · apply le_span _ (show reciprocalRegion A c d ⊆ Set.Icc c d from fun _ hu ↦ hu.1)
    rintro s ⟨hs,h⟩
    obtain ⟨t,h₁,h₂⟩ := exists_between h
    refine ⟨⟨hs,h.le.trans hxd⟩,series_of_gap (reciprocal ha) (neg_lt_neg h₁) ?_⟩
    filter_upwards [hx.eventually_const_le h₂] with n hn
    rw [inv_speed]
    exact neg_le_neg hn

lemma above (ha : ∀ n, 0 < A n) (hu : upper A c d < t) (ht : t ≤ d) :
    ∀ᶠ n in atTop, speed A n < t := by
  apply eventually_of_series ha
  by_contra hn
  apply hu.not_ge
  apply le_span _ (show directRegion A c d ⊆ Set.Icc c d from fun _ h ↦ h.1)
  rintro s ⟨hs,h⟩
  exact ⟨⟨hs,h.le.trans ht⟩,fun hg ↦ hn (series_mono ha h.le hg)⟩

lemma below (ha : ∀ n, 0 < A n) (hl : t < lower A c d) (ht : c ≤ t) :
    ∀ᶠ n in atTop, t < speed A n := by
  have hg : series A⁻¹ (-t) := by
    by_contra hn
    apply hl.not_ge
    apply span_le _ ht
    rintro s ⟨hs,h⟩
    exact ⟨hs.1,le_of_not_gt fun h' ↦ hn (series_mono (reciprocal ha) (neg_le_neg h'.le) h)⟩
  filter_upwards [eventually_of_series (reciprocal ha) hg] with n hn
  rwa [inv_speed,neg_lt_neg_iff] at hn

theorem criterion (ha : ∀ n, 0 < A n)
    (hc : ∀ t < c, ∀ᶠ n in atTop, t < speed A n)
    (hd : ∀ t > d, ∀ᶠ n in atTop, speed A n < t) :
    value A c d = some x ↔ Tendsto (speed A) atTop (𝓝 x) := by
  unfold value
  constructor
  · split
    next he =>
      intro hx
      have hux := Option.some.inj hx
      refine tendsto_order.mpr ⟨fun t ht ↦ ?_,fun t ht ↦ ?_⟩
      · by_cases h : t < c
        · exact hc t h
        exact below ha (by rw [← he,hux]; exact ht) (le_of_not_gt h)
      · by_cases h : d < t
        · exact hd t h
        exact above ha (by rw [hux]; exact ht) (le_of_not_gt h)
    · simp
  · intro hx
    have hcx : c ≤ x := by
      by_contra! h
      obtain ⟨t,h₁,h₂⟩ := exists_between h
      obtain ⟨n,h₃,h₄⟩ := ((hc t h₂).and (hx.eventually_lt_const h₁)).exists
      exact lt_asymm h₃ h₄
    have hxd : x ≤ d := by
      by_contra! h
      obtain ⟨t,h₁,h₂⟩ := exists_between h
      obtain ⟨n,h₃,h₄⟩ := ((hd t h₁).and (hx.eventually_const_lt h₂)).exists
      exact lt_asymm h₃ h₄
    rw [upper_of_tendsto ha hx hcx hxd,lower_of_tendsto ha hx hcx hxd,if_pos rfl]

end OrchardEntropy
end

end

section

/- The known odd-order construction for the three-point case. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos669.erdos_669.variants.burr_grunbaum_sloane_exactly.lean#L11-L432 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos669.erdos_669.variants.burr_grunbaum_sloane_exactly.lean#L506-L533 (via LTS Wiki)
-- Nodal cubic from @jes5199, following the proof for Erdős 211.
-- We use only odd sizes and obtain the remaining sizes by deletion.

namespace OrchardCubic

open EuclideanGeometry
open scoped Classical

open scoped Classical in
/-- Distinct lines containing two distinct points of the configuration. -/
noncomputable def determinedLines (s : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  s.offDiag.image fun p => line[ℝ, p.1, p.2]

/-- Membership means that two distinct points of the configuration generate the line. -/
theorem mem_determinedLines {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ determinedLines s ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L := by
  classical
  simp only [determinedLines, Finset.mem_image, Finset.mem_offDiag]
  aesop

/-- A span of two distinct points is a geometric line. -/
theorem isLine_pair {a b : ℝ²} (hab : a ≠ b) : IsLine (line[ℝ, a, b]) := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

/-- Two distinct points on a geometric line span the whole line. -/
theorem line_pair_eq {a b : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact (isLine_pair hab).trans hL.symm

/-- Every determined line is one-dimensional. -/
theorem isLine_of_mem_determinedLines {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ determinedLines s) : IsLine L := by
  obtain ⟨a, _, b, _, hab, rfl⟩ := mem_determinedLines.mp hL
  exact isLine_pair hab

/-- The finite image counts precisely all geometric lines containing at least two points. -/
theorem determinedLines_eq {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ determinedLines s ↔ IsLine L ∧ 2 ≤ ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard := by
  classical
  have hcard : ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard =
      (s.filter fun p => p ∈ L).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  rw [hcard]
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hab, heq⟩ := mem_determinedLines.mp h
    refine ⟨isLine_of_mem_determinedLines h, ?_⟩
    apply Nat.succ_le_iff.mpr
    apply Finset.one_lt_card.mpr
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, heq ▸ left_mem_affineSpan_pair ℝ a b⟩,
      b, Finset.mem_filter.mpr ⟨hb, heq ▸ right_mem_affineSpan_pair ℝ a b⟩, hab⟩
  · rintro ⟨hL, hcard⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hcard)
    exact mem_determinedLines.mpr ⟨a, (Finset.mem_filter.mp ha).1,
      b, (Finset.mem_filter.mp hb).1,
      hab, line_pair_eq hL (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab⟩

open scoped Classical in
/-- The fiber over a geometric line consists of the ordered pairs of distinct incident points. -/
theorem pair_fiber_eq {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : IsLine L) :
    (s.offDiag.filter fun p => line[ℝ, p.1, p.2] = L) =
      (s.filter fun p => p ∈ L).offDiag := by
  classical
  ext p
  simp only [Finset.mem_filter, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨ha, hb, hab⟩, heq⟩
    exact ⟨⟨ha, heq ▸ left_mem_affineSpan_pair ℝ p.1 p.2⟩,
      ⟨hb, heq ▸ right_mem_affineSpan_pair ℝ p.1 p.2⟩, hab⟩
  · rintro ⟨⟨ha, haL⟩, ⟨hb, hbL⟩, hab⟩
    exact ⟨⟨ha, hb, hab⟩, line_pair_eq hL haL hbL hab⟩

open scoped Classical in
/-- Exact double counting: each ordered pair belongs to its unique determined line. -/
theorem ordered_pair_count (s : Finset ℝ²) :
    s.card * (s.card - 1) = ∑ L ∈ determinedLines s,
      (s.filter fun p => p ∈ L).card * ((s.filter fun p => p ∈ L).card - 1) := by
  classical
  have h := Finset.card_eq_sum_card_image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]) s.offDiag
  have hoff : s.offDiag.card = s.card * (s.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hoff] at h
  calc
    s.card * (s.card - 1) = _ := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro L hL
      rw [pair_fiber_eq (isLine_of_mem_determinedLines hL), Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]

noncomputable def X (t : ℝ) : ℝ := t / (1 + t ^ 2)

noncomputable def pt (t : ℝ) : ℝ² := WithLp.toLp 2 ![X t, t - X t]

lemma pt0 (t : ℝ) : pt t 0 = X t := rfl
lemma pt1 (t : ℝ) : pt t 1 = t - X t := rfl

lemma pt_inj {a b : ℝ} (h : pt a = pt b) : a = b := by
  have h0 := congrArg (fun p : ℝ² => p 0) h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  simp only [pt0, pt1] at h0 h1
  linarith

lemma key (a b c : ℝ) :
    (X b - X a) * (c - a) - (X c - X a) * (b - a) =
      (b - a) * (c - a) * (c - b) * (a + b + c - a * b * c) /
        ((1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2)) := by
  have ha : (1 + a ^ 2) ≠ 0 := by positivity
  have hb : (1 + b ^ 2) ≠ 0 := by positivity
  have hc : (1 + c ^ 2) ≠ 0 := by positivity
  unfold X
  field_simp
  ring

lemma mem_line_iff {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pt c ∈ line[ℝ, pt a, pt b] ↔ a + b + c = a * b * c := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have hden : ((1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2)) ≠ 0 := by positivity
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, hr⟩
    have h0 := congrArg (fun p : ℝ² => p 0) hr
    have h1 := congrArg (fun p : ℝ² => p 1) hr
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      pt0, pt1] at h0 h1
    have hs : c - a = r * (b - a) := by linarith
    have hD : (X b - X a) * (c - a) - (X c - X a) * (b - a) = 0 := by
      rw [hs, ← h0]; ring
    rw [key, div_eq_zero_iff] at hD
    linarith [(mul_eq_zero.mp (hD.resolve_right hden)).resolve_left
      (mul_ne_zero (mul_ne_zero hba hca) hcb)]
  · intro h
    refine ⟨(c - a) / (b - a), ?_⟩
    have hD : (X b - X a) * (c - a) - (X c - X a) * (b - a) = 0 := by
      rw [key]
      have : a + b + c - a * b * c = 0 := by linarith
      rw [this]; simp
    set r := (c - a) / (b - a) with hrdef
    have hr : r * (b - a) = c - a := div_mul_cancel₀ _ hba
    have e0 : (1 - r) * X a + r * X b = X c := by
      have : (r * (X b - X a)) * (b - a) = (X c - X a) * (b - a) := by
        rw [mul_right_comm, hr]; linarith
      have := mul_right_cancel₀ hba this
      linarith
    ext i
    fin_cases i <;> simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one, pt0, pt1] <;> linarith

lemma tan_identity {α β γ : ℝ} (ha : Real.cos α ≠ 0) (hb : Real.cos β ≠ 0)
    (hc : Real.cos γ ≠ 0) :
    Real.tan α + Real.tan β + Real.tan γ - Real.tan α * Real.tan β * Real.tan γ =
      Real.sin (α + β + γ) / (Real.cos α * Real.cos β * Real.cos γ) := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
    Real.sin_add, Real.sin_add, Real.cos_add]
  field_simp
  ring

/-- the parameter of index k -/
noncomputable def θ (m : ℕ) (k : ℤ) : ℝ := (k : ℝ) * Real.pi / (2 * m + 1)

noncomputable def P (m : ℕ) (k : ℤ) : ℝ² := pt (Real.tan (θ m k))

def I (m : ℕ) : Finset ℤ := Finset.Icc (-(m : ℤ)) m

noncomputable def S (m : ℕ) : Finset ℝ² := (I m).image (P m)

lemma θ_mem {m : ℕ} {k : ℤ} (hk : k ∈ I m) : θ m k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  simp only [I, Finset.mem_Icc] at hk
  have hk1 : (-(m : ℝ)) ≤ k := by exact_mod_cast hk.1
  have hk2 : (k : ℝ) ≤ m := by exact_mod_cast hk.2
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) < 2 * m + 1 := by positivity
  unfold θ
  constructor
  · rw [lt_div_iff₀ hn]; nlinarith
  · rw [div_lt_iff₀ hn]; nlinarith

lemma cos_ne {m : ℕ} {k : ℤ} (hk : k ∈ I m) : Real.cos (θ m k) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo (θ_mem hk)).ne'

lemma tan_inj {m : ℕ} {k l : ℤ} (hk : k ∈ I m) (hl : l ∈ I m)
    (h : Real.tan (θ m k) = Real.tan (θ m l)) : k = l := by
  have := Real.injOn_tan (θ_mem hk) (θ_mem hl) h
  unfold θ at this
  have hn : (0 : ℝ) < 2 * m + 1 := by positivity
  have hpi := Real.pi_pos
  rw [div_left_inj' hn.ne'] at this
  exact_mod_cast mul_right_cancel₀ hpi.ne' this

lemma P_inj {m : ℕ} {k l : ℤ} (hk : k ∈ I m) (hl : l ∈ I m) (h : P m k = P m l) : k = l :=
  tan_inj hk hl (pt_inj h)

lemma uniq {m : ℕ} {a b : ℤ} (ha : a ∈ I m) (hb : b ∈ I m) (h : (2 * (m : ℤ) + 1) ∣ a - b) :
    a = b := by
  simp only [I, Finset.mem_Icc] at ha hb
  obtain ⟨u, hu⟩ := h
  rcases lt_trichotomy u 0 with hu0 | hu0 | hu0
  · nlinarith
  · subst hu0; linarith
  · nlinarith

lemma sin_zero_iff (m : ℕ) (i j l : ℤ) :
    Real.sin (θ m i + θ m j + θ m l) = 0 ↔ (2 * (m : ℤ) + 1) ∣ i + j + l := by
  have hn : (0 : ℝ) < 2 * m + 1 := by positivity
  have hpi := Real.pi_pos
  have hsum : θ m i + θ m j + θ m l = ((i + j + l : ℤ) : ℝ) * Real.pi / (2 * m + 1) := by
    unfold θ; push_cast; ring
  rw [hsum, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [eq_div_iff hn.ne'] at hu
    have : ((u : ℝ) * (2 * m + 1)) * Real.pi = ((i + j + l : ℤ) : ℝ) * Real.pi := by
      linarith
    have := mul_right_cancel₀ hpi.ne' this
    have : (((i + j + l : ℤ)) : ℝ) = ((2 * (m : ℤ) + 1) * u : ℤ) := by
      push_cast at this ⊢; linarith
    exact_mod_cast this
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [hu, eq_div_iff hn.ne']
    push_cast
    ring

lemma idx_line {m : ℕ} {i j l : ℤ} (hi : i ∈ I m) (hj : j ∈ I m) (hl : l ∈ I m)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    P m l ∈ line[ℝ, P m i, P m j] ↔ (2 * (m : ℤ) + 1) ∣ i + j + l := by
  unfold P
  rw [mem_line_iff (fun h => hij (tan_inj hi hj h)) (fun h => hil (tan_inj hi hl h))
    (fun h => hjl (tan_inj hj hl h)), ← sin_zero_iff]
  have e := tan_identity (cos_ne hi) (cos_ne hj) (cos_ne hl)
  have hc : Real.cos (θ m i) * Real.cos (θ m j) * Real.cos (θ m l) ≠ 0 := by
    have := cos_ne hi; have := cos_ne hj; have := cos_ne hl; positivity
  constructor
  · intro h
    have : Real.sin (θ m i + θ m j + θ m l) / (Real.cos (θ m i) * Real.cos (θ m j) *
        Real.cos (θ m l)) = 0 := by rw [← e]; linarith
    exact (div_eq_zero_iff.mp this).resolve_right hc
  · intro h
    have : Real.tan (θ m i) + Real.tan (θ m j) + Real.tan (θ m l) -
        Real.tan (θ m i) * Real.tan (θ m j) * Real.tan (θ m l) = 0 := by rw [e, h]; simp
    linarith

/-- reduction into the window -/
def w (m : ℕ) (z : ℤ) : ℤ := (z + m) % (2 * (m : ℤ) + 1) - m

lemma w_mem (m : ℕ) (z : ℤ) : w m z ∈ I m := by
  have hn : (0 : ℤ) < (2 * (m : ℤ) + 1) := by positivity
  have h1 := Int.emod_nonneg (z + m) hn.ne'
  have h2 := Int.emod_lt_of_pos (z + m) hn
  simp only [I, Finset.mem_Icc, w]
  constructor <;> omega

lemma w_dvd (m : ℕ) (z : ℤ) : (2 * (m : ℤ) + 1) ∣ z - w m z := by
  unfold w
  rw [Int.emod_def]
  exact ⟨(z + m) / (2 * (m : ℤ) + 1), by ring⟩

lemma filter_card (m : ℕ) (L : AffineSubspace ℝ ℝ²) :
    ((S m).filter fun p => p ∈ L).card = ((I m).filter fun k => P m k ∈ L).card := by
  unfold S
  rw [Finset.filter_image]
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  exact P_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab

lemma card_S (m : ℕ) : (S m).card = 2 * m + 1 := by
  unfold S
  rw [Finset.card_image_of_injOn (fun a ha b hb hab => P_inj ha hb hab)]
  simp only [I, Int.card_Icc]
  omega

lemma le_three (m : ℕ) (L : AffineSubspace ℝ ℝ²) (hL : IsLine L) :
    ((S m).filter fun p => p ∈ L).card ≤ 3 := by
  rw [filter_card]
  by_contra hc
  push Not at hc
  set J := (I m).filter fun k => P m k ∈ L with hJ
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
  have hc2 : 1 < ((J.erase i).erase j).card := by
    have h1 := Finset.card_erase_of_mem hi
    have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)
    omega
  obtain ⟨l, hl, q, hq, hlq⟩ := Finset.one_lt_card.mp hc2
  simp only [Finset.mem_erase] at hl hq
  have hiJ := Finset.mem_filter.mp hi
  have hjJ := Finset.mem_filter.mp hj
  have hlJ := Finset.mem_filter.mp hl.2.2
  have hqJ := Finset.mem_filter.mp hq.2.2
  have hLeq : line[ℝ, P m i, P m j] = L :=
    line_pair_eq hL hiJ.2 hjJ.2 (fun h => hij (P_inj hiJ.1 hjJ.1 h))
  have d1 := (idx_line hiJ.1 hjJ.1 hlJ.1 hij (Ne.symm hl.2.1) (Ne.symm hl.1)).mp
    (hLeq ▸ hlJ.2)
  have d2 := (idx_line hiJ.1 hjJ.1 hqJ.1 hij (Ne.symm hq.2.1) (Ne.symm hq.1)).mp
    (hLeq ▸ hqJ.2)
  apply hlq
  apply uniq hlJ.1 hqJ.1
  have := dvd_sub d1 d2
  rwa [show i + j + l - (i + j + q) = l - q by ring] at this

lemma ge_two (m : ℕ) {L : AffineSubspace ℝ ℝ²} (hL : L ∈ determinedLines (S m)) :
    2 ≤ ((S m).filter fun p => p ∈ L).card := by
  have h := (determinedLines_eq.mp hL).2
  have hc : (((S m) : Set ℝ²) ∩ (L : Set ℝ²)).ncard = ((S m).filter fun p => p ∈ L).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  rwa [hc] at h

/-- the index set of the points of `S m` on `L` -/
noncomputable def g (m : ℕ) (L : AffineSubspace ℝ ℝ²) : Finset ℤ :=
  (I m).filter fun k => P m k ∈ L

lemma g_two {m : ℕ} {L : AffineSubspace ℝ ℝ²} (hL : L ∈ determinedLines (S m))
    (h3 : ((S m).filter fun p => p ∈ L).card ≠ 3) :
    ∃ i j, i ≠ j ∧ g m L = {i, j} := by
  have h2 := ge_two m hL
  have h3' := le_three m L (isLine_of_mem_determinedLines hL)
  rw [filter_card] at h2 h3 h3'
  have : (g m L).card = 2 := by unfold g; omega
  exact Finset.card_eq_two.mp this

lemma D2_le (m : ℕ) :
    ((determinedLines (S m)).filter fun L => ¬ ((S m).filter fun p => p ∈ L).card = 3).card ≤
      2 * m + 1 := by
  set T : Finset (Finset ℤ) := (I m).image (fun i => ({i, w m (-2 * i)} : Finset ℤ)) with hT
  have hTc : T.card ≤ 2 * m + 1 := by
    refine Finset.card_image_le.trans ?_
    simp only [I, Int.card_Icc]
    omega
  refine le_trans (Finset.card_le_card_of_injOn (g m) ?_ ?_) hTc
  · intro L hL
    have hL' := Finset.mem_filter.mp hL
    obtain ⟨i, j, hij, hg⟩ := g_two hL'.1 hL'.2
    have hi : i ∈ g m L := by rw [hg]; simp
    have hj : j ∈ g m L := by rw [hg]; simp
    have hiJ := Finset.mem_filter.mp hi
    have hjJ := Finset.mem_filter.mp hj
    have hLeq : line[ℝ, P m i, P m j] = L :=
      line_pair_eq (isLine_of_mem_determinedLines hL'.1) hiJ.2 hjJ.2
        (fun h => hij (P_inj hiJ.1 hjJ.1 h))
    set l := w m (-(i + j)) with hl
    have hlI : l ∈ I m := w_mem m _
    have hdl : (2 * (m : ℤ) + 1) ∣ i + j + l := by
      have := w_dvd m (-(i + j))
      have e : i + j + l = -(-(i + j) - w m (-(i + j))) := by rw [hl]; ring
      rw [e]
      exact (dvd_neg).mpr this
    have hlij : l = i ∨ l = j := by
      by_contra hne
      push Not at hne
      have hmem := (idx_line hiJ.1 hjJ.1 hlI hij (Ne.symm hne.1) (Ne.symm hne.2)).mpr hdl
      rw [hLeq] at hmem
      have : l ∈ g m L := Finset.mem_filter.mpr ⟨hlI, hmem⟩
      rw [hg] at this
      simp at this
      tauto
    have key : ∀ a b, b ∈ I m → l = a → a + b = i + j → b = w m (-2 * a) := fun a b hb h hs =>
      uniq hb (w_mem m _) (by
        rw [show b - w m (-2 * a) = (i + j + l) + (-2 * a - w m (-2 * a)) by rw [h, ← hs]; ring]
        exact dvd_add hdl (w_dvd m _))
    rw [hT, Finset.mem_coe, Finset.mem_image]
    rcases hlij with h | h
    · exact ⟨i, hiJ.1, by rw [hg, key i j hjJ.1 h rfl]⟩
    · exact ⟨j, hjJ.1, by rw [hg, key j i hiJ.1 h (add_comm _ _), Finset.pair_comm]⟩
  · intro L hL L' hL' hgg
    have hL1 := Finset.mem_filter.mp hL
    have hL1' := Finset.mem_filter.mp hL'
    obtain ⟨i, j, hij, hg⟩ := g_two hL1.1 hL1.2
    have hi : i ∈ g m L := by rw [hg]; simp
    have hj : j ∈ g m L := by rw [hg]; simp
    have hi' : i ∈ g m L' := by rw [← hgg]; exact hi
    have hj' : j ∈ g m L' := by rw [← hgg]; exact hj
    have hiJ := Finset.mem_filter.mp hi
    have hjJ := Finset.mem_filter.mp hj
    have hiJ' := Finset.mem_filter.mp hi'
    have hjJ' := Finset.mem_filter.mp hj'
    have hne : P m i ≠ P m j := fun h => hij (P_inj hiJ.1 hjJ.1 h)
    rw [← line_pair_eq (isLine_of_mem_determinedLines hL1.1) hiJ.2 hjJ.2 hne,
      ← line_pair_eq (isLine_of_mem_determinedLines hL1'.1) hiJ'.2 hjJ'.2 hne]

lemma count (m : ℕ) :
    6 * ((determinedLines (S m)).filter fun L => ((S m).filter fun p => p ∈ L).card = 3).card +
      2 * ((determinedLines (S m)).filter
        fun L => ¬ ((S m).filter fun p => p ∈ L).card = 3).card = (2 * m + 1) * (2 * m) := by
  have h := ordered_pair_count (S m)
  rw [card_S, ← Finset.sum_filter_add_sum_filter_not _
    (fun L => ((S m).filter fun p => p ∈ L).card = 3)] at h
  have e1 : ∑ L ∈ (determinedLines (S m)).filter
      (fun L => ((S m).filter fun p => p ∈ L).card = 3),
      ((S m).filter fun p => p ∈ L).card * (((S m).filter fun p => p ∈ L).card - 1) =
      ∑ L ∈ (determinedLines (S m)).filter
      (fun L => ((S m).filter fun p => p ∈ L).card = 3), 6 := by
    apply Finset.sum_congr rfl
    intro L hL
    rw [(Finset.mem_filter.mp hL).2]
  have e2 : ∑ L ∈ (determinedLines (S m)).filter
      (fun L => ¬ ((S m).filter fun p => p ∈ L).card = 3),
      ((S m).filter fun p => p ∈ L).card * (((S m).filter fun p => p ∈ L).card - 1) =
      ∑ L ∈ (determinedLines (S m)).filter
      (fun L => ¬ ((S m).filter fun p => p ∈ L).card = 3), 2 := by
    apply Finset.sum_congr rfl
    intro L hL
    have hL' := Finset.mem_filter.mp hL
    have h2 := ge_two m hL'.1
    have h3 := le_three m L (isLine_of_mem_determinedLines hL'.1)
    have : ((S m).filter fun p => p ∈ L).card = 2 := by omega
    rw [this]
  rw [e1, e2, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h
  have e3 : 2 * m + 1 - 1 = 2 * m := by omega
  rw [e3] at h
  linarith

end OrchardCubic

namespace OrchardProof
open scoped EuclideanGeometry

lemma lower_bound_odd_exactly {n : ℕ} (hn : Odd n) (_hn3 : 3 ≤ n) :
    n.choose 2 ≤ 3 * Erdos669.maxLinesExactly 3 n + 2 * n := by
  classical
  obtain ⟨m, rfl⟩ := hn
  let s := OrchardCubic.S m
  let T := (OrchardCubic.determinedLines s).filter (fun L =>
    (s.filter (fun p => p ∈ L)).card = 3)
  have hset : (T : Set (AffineSubspace ℝ ℝ²)) = EuclideanGeometry.linesWithPointsFor 3 (s : Set ℝ²) := by
    ext L
    simp only [T, Finset.mem_coe, Finset.mem_filter, OrchardCubic.mem_determinedLines]
    have hcard : ((L : Set ℝ²) ∩ (s : Set ℝ²)).ncard = (s.filter (fun p => p ∈ L)).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext p
      simp [and_comm]
    constructor
    · rintro ⟨⟨a, ha, b, hb, hab, heq⟩, hthree⟩
      exact ⟨⟨a, ha, b, hb, hab, heq⟩, hcard.trans hthree⟩
    · rintro ⟨⟨a, ha, b, hb, hab, heq⟩, hthree⟩
      exact ⟨⟨a, ha, b, hb, hab, heq⟩, hcard.symm.trans hthree⟩
  have hmax : T.card ≤ Erdos669.maxLinesExactly 3 (2 * m + 1) := by
    apply le_csSup (Erdos669.lineCountsExactly_bddAbove _ _)
    exact ⟨s, OrchardCubic.card_S m, by rw [← hset, Set.ncard_coe_finset]⟩
  have hcount := OrchardCubic.count m
  have hD2 := OrchardCubic.D2_le m
  change 6 * T.card + _ = _ at hcount
  rw [Nat.choose_two_right, show 2 * m + 1 - 1 = 2 * m by omega]
  omega

end OrchardProof

end

section

/- Uniform upper endpoint and the special case k = 3. -/
open Filter Topology
open scoped EuclideanGeometry Classical
noncomputable section
namespace OrchardColumns

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos669.erdos_669.variants.upper_bound.lean#L17-L52 (via LTS Wiki)
-- Adapted pair packing argument, applied simultaneously to both incidence rules.
lemma pairs (b : Bool) {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    best b k n * k.choose 2 ≤ n.choose 2 := by
    have hk' : 0 < k.choose 2 := Nat.choose_pos hk
    rw [best_eq]
    apply (Nat.le_div_iff_mul_le hk').mp
    apply csSup_le'
    rintro _ ⟨S, rfl, rfl⟩
    apply (Nat.le_div_iff_mul_le hk').mpr
    let T := rich b k S
    have ht : T.Finite := (finite_lines ..).1
    let P (L : AffineSubspace ℝ ℝ²) := (S.filter (· ∈ L)).powersetCard 2
    rw [Set.ncard_eq_toFinset_card T ht]
    calc
      _ ≤ ∑ L ∈ ht.toFinset, (P L).card := Finset.card_nsmul_le_sum _ _ _ fun L h => by
        have he : (↑(S.filter (· ∈ L)) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
          ext; simp [and_comm]
        rw [Finset.card_powersetCard]
        apply Nat.choose_le_choose
        rw [← Set.ncard_coe_finset, he]
        have ha := (ht.mem_toFinset.mp h).2
        cases b
        · exact ha
        · exact (show _ = k from ha).ge
      _ = (ht.toFinset.biUnion P).card := (Finset.card_biUnion (by
        intro L hL M hM hne
        apply Finset.disjoint_left.mpr
        intro U hU hV
        obtain ⟨hU, hc⟩ := Finset.mem_powersetCard.mp hU
        have hV := (Finset.mem_powersetCard.mp hV).1
        obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < U.card)
        have span (L) (hL : L ∈ ht.toFinset) (hp : p ∈ S.filter (· ∈ L))
            (hq : q ∈ S.filter (· ∈ L)) : affineSpan ℝ {p, q} = L := by
          obtain ⟨a, _, b, _, _, rfl⟩ := (ht.mem_toFinset.mp hL).1
          exact affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hp).2
            (Finset.mem_filter.mp hq).2 hpq
        exact hne ((span L hL (hU hp) (hU hq)).symm.trans (span M hM (hV hp) (hV hq))))).symm
      _ ≤ _ := (Finset.card_le_card (Finset.biUnion_subset.mpr fun L _ =>
        Finset.powersetCard_mono (S.filter_subset _))).trans_eq (Finset.card_powersetCard _ _)

def ceiling (k : ℕ) : ℝ := 1 / ((k:ℝ)*((k:ℝ)-1))

lemma ceiling_bound (b : Bool) {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 0<n) :
    ratio b k n ≤ ceiling k := by
  have h₁ : (best b k n:ℝ) * (k.choose 2:ℝ) ≤ n.choose 2 := by exact_mod_cast pairs b hk n
  rw [Nat.cast_choose_two,Nat.cast_choose_two] at h₁
  have h₂ : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h₃ : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold ratio ceiling
  apply (div_le_div_iff₀ (by positivity) (mul_pos (by linarith) (by linarith))).mpr
  linarith

lemma exact_le (b : Bool) (k n : ℕ) : Erdos669.maxLinesExactly k n ≤ best b k n := by
  obtain ⟨S,hS,he⟩ := realize true k n
  change best true k n ≤ _
  rw [← he,best_eq]
  have hs : rich true k S ⊆ rich b k S := by
    rintro L ⟨hL,h⟩
    have ht : ((L:Set ℝ²) ∩ (S:Set ℝ²)).ncard = k := h
    exact ⟨hL,by rw [accept,ht]; split <;> simp⟩
  exact (Set.ncard_le_ncard hs (finite_lines ..).1).trans (le_csSup (bounded b k n) ⟨_,hS,rfl⟩)

theorem cubic (b : Bool) : Tendsto (ratio b 3) atTop (𝓝 (1/6)) := by
  rw [← sample_limit]
  have h : Tendsto (fun r ↦ (1:ℝ)/6 - 1/sample r) atTop (𝓝 (1/6)) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)/6)).sub
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).comp sample_top).const_div_atTop 1)
  apply h.squeeze' tendsto_const_nhds
  · filter_upwards [sample_top.eventually (eventually_ge_atTop 3)] with r hr
    have hp : 0 < (sample r:ℝ) := by exact_mod_cast (by omega : 0<sample r)
    have hc := OrchardProof.lower_bound_odd_exactly (odd_sample r) hr
    have hb := exact_le b 3 (sample r)
    have hi : ((sample r).choose 2:ℝ) ≤ 3*(best b 3 (sample r):ℝ) + 2*sample r := by
      exact_mod_cast (show (sample r).choose 2 ≤ 3*best b 3 (sample r)+2*sample r by omega)
    rw [Nat.cast_choose_two] at hi
    unfold ratio
    field_simp
    linarith
  · filter_upwards [sample_top.eventually (eventually_ge_atTop 1)] with r hr
    have := ceiling_bound b (by decide : 2≤3) hr
    norm_num [ceiling] at this ⊢
    exact this

end OrchardColumns
end

end

section

/- Evaluation of the sparse series formula. -/
open Filter Topology OrchardColumns
noncomputable section
namespace OrchardEntropy

/-- Labelled determinant records of size r²+r+1 with a subset of eligible rows marked. -/
def coefficients (b : Bool) (k r : ℕ) := counts b k (sample r)

lemma sampled (b : Bool) (k : ℕ) (x : ℝ) :
    Tendsto (speed (coefficients b k)) atTop (𝓝 x) ↔ Tendsto (ratio b k) atTop (𝓝 x) := by
  have h := (error_zero b k).comp sample_top
  rw [← sample_limit]
  change Tendsto (fun r ↦ slope (counts b k) (sample r)) atTop (𝓝 x) ↔ _
  constructor
  · intro hs
    simpa only [Function.comp_def,sub_sub_cancel,sub_zero] using hs.sub h
  · intro hr
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using h.add hr

theorem evaluate (b : Bool) {k : ℕ} (hk : 3 ≤ k) (x : ℝ) {c : ℝ}
    (hc : ∀ t<c, ∀ᶠ n in atTop, t < ratio b k n) :
    value (coefficients b k) c (ceiling k) = some x ↔ Tendsto (ratio b k) atTop (𝓝 x) := by
  refine Iff.trans (criterion (fun r ↦ counts_pos b k (sample r)) ?_ ?_) (sampled b k x)
  · intro t ht
    filter_upwards [sample_top.eventually (hc t ht)] with r hr
    exact hr.trans_le (sub_nonneg.mp (entropy b k (by unfold sample; omega : 1 ≤ sample r)).1)
  · intro t ht
    have he := (error_zero b k).eventually_lt_const (sub_pos.mpr ht)
    filter_upwards [sample_top.eventually he] with r hr
    change slope (counts b k) (sample r) < t
    have h := ceiling_bound b (by omega : 2 ≤ k) (by unfold sample; omega : 0 < sample r)
    linarith

theorem special (b : Bool) (x : ℝ) :
    some (1/6:ℝ) = some x ↔ Tendsto (ratio b 3) atTop (𝓝 x) := by
  constructor
  · intro h
    rw [← Option.some.inj h]
    exact cubic b
  · intro h
    exact congrArg some (tendsto_nhds_unique (cubic b) h)

end OrchardEntropy
end

end

/-- Two abscissas computed solely from finite arithmetic coefficients.
Their equality is the exact convergence criterion. -/
noncomputable def OMA.answer : ℕ → Option ℝ := fun k ↦
  if k=3 then some (1/6) else
    OrchardEntropy.value (OrchardEntropy.coefficients false k)
      (LatticeOrchard.density (k-1)) (OrchardColumns.ceiling k)

theorem OMA.solution : Erdos669.erdos_669.parts.i.answer = OMA.answer →
    type_of% @Erdos669.erdos_669.parts.i := by
  intro h
  rw [h]
  intro k hk x
  unfold OMA.answer
  by_cases he : k=3
  · subst k
    rw [if_pos rfl]
    exact OrchardEntropy.special false x
  rw [if_neg he]
  apply OrchardEntropy.evaluate false hk x
  intro t ht
  have hl := LatticeOrchard.lower_density (by omega : 0 < k-1) ht
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at hl
  exact hl
