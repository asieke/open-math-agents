import FormalConjectures.ErdosProblems.«669»
import Mathlib

/-!
# Decorated incidences and a lower bound for the generalized orchard problem

First we give an explicit family with k columns of unequal heights. With
D = k−1 + binom(k,3), the family gives at least

    4D floor(n/(4D))²

lines of exactly k points, for every n. Thus the lower asymptotic
constant is at least 1/(4D). In particular this gives 1/28 for k = 4.

We use line parameters (a,b) for y = (1−x)a + xb. The columns test
a+i b for i = 0,...,k−2, and b itself. Make the admissible region in
parameter space a lattice zonotope with one generator perpendicular to
each test direction. The proof below counts directly by horizontal
sections in parameter space.

For the optional limit we give an exact counting-series formula. It
includes the known value 1/6 for k = 3. For k ≥ 4 it expresses both
endpoints by real abscissas of series with explicit arithmetic
coefficients. It does not settle whether those two abscissas always agree.

For r = 0,1,... put n = r²+r+1. Form a table of zero patterns of ordered
triple determinants on n labels by branching on the next determinant and
discarding infeasible branches. A nonnegative integer polynomial and a
finite rational-grid test using Macaulay matrices decide feasibility.
Each row of the incidence data records the zeros for a fixed distinct
pair. Count each pattern with an arbitrary subset of its distinct rows of
size k marked. Call the resulting positive integer A(r). No optimization
occurs in these coefficients.

A linear independence argument bounds the number of unmarked patterns
at every stage by B(n) = (2n³+1)^(2n+1). There are at most 2n³B(n)
real-zero tests for this coefficient, although a single test can be
extremely large. Each marking count is a power of two. Consequently

    0 ≤ log₂ A(r) − f_k(n) ≤ log₂ B(n) = o(n²).

Let c = 1/(4D) and d = 1/(k(k−1)). The upper endpoint is c plus the
length in [c,d] on which the series with terms A(r) 2^(−s n²) diverges.
The lower endpoint is c plus the length there on which the series with
terms 2^(s n²)/A(r) converges. Exponential comparison recovers the two
sides of the limit test. A one-point deletion estimate with explicit
error 6/floor(√n) between samples proves that these sparse coefficients
suffice for the full sequence. Thus equality of the two constants yields
their common value, and inequality certifies nonexistence.
-/

-- Credit: @asieke

section

open Finset
open scoped EuclideanGeometry

namespace OrchardColumns

/-- h finite test slopes and an extra test at x=1. -/
def areaIndex (h : ℕ) := h + (h+1).choose 3

lemma six_area (h : ℕ) : 6*(areaIndex h:ℤ) = (h:ℤ)^3+5*h := by
  cases h with
  | zero => decide
  | succ h =>
    have he := Nat.descFactorial_eq_factorial_mul_choose (h+1+1) 3
    norm_num [Nat.descFactorial_succ,Nat.factorial] at he
    rw [show h+1+1-2 = h by omega] at he
    have hh : ((h:ℤ)+1+1)*((h:ℤ)+1)*h = 6*((h+1+1).choose 3:ℤ) := by
      exact_mod_cast (show (h+1+1)*(h+1)*h = 6*(h+1+1).choose 3 by nlinarith [he])
    unfold areaIndex
    push_cast
    linarith

lemma quadratic (h : ℕ) (a b c : ℤ) :
    6*(∑ i ∈ range h, (a*(i:ℤ)^2 + b*i + c)) =
      a*h*((h:ℤ)-1)*(2*h-1) + 3*b*h*(h-1) + 6*c*h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ]
    push_cast
    linarith only [ih]

def bottom (h q i : ℕ) : ℤ := -(q:ℤ)*(h-1-i)*(h-i)
def top (q i : ℕ) : ℤ := 2*(q:ℤ)+q*i*(i+1)

def column (h q e i : ℕ) : Finset ℤ :=
  if i=h then Ico 0 (↑(2*q*h+e:ℕ):ℤ) else Ico (bottom h q i) (top q i)

abbrev Site := (_i : ℕ) × ℤ

def sites (h q e : ℕ) : Finset Site := (range (h+1)).sigma (column h q e)

lemma column_size {h q e i : ℕ} (hi : i < h) :
    ((column h q e i).card:ℤ) =
    2*(q:ℤ)*i^2 + (2*q-2*q*h)*i + (2*q+q*((h:ℤ)^2-h)) := by
  have h₁ : 0 ≤ (h:ℤ)-1-i := by omega
  have h₂ : 0 ≤ (h:ℤ)-i := by omega
  have hb : bottom h q i ≤ 0 := by
    rw [bottom,neg_mul,neg_mul]
    exact neg_nonpos.mpr (by positivity)
  have ht : 0 ≤ top q i := by unfold top; positivity
  rw [column,if_neg hi.ne,Int.card_Ico,Int.toNat_of_nonneg (by omega),top,bottom]
  ring

lemma sites_size (h q e : ℕ) : (sites h q e).card = 4*q*areaIndex h+e := by
  zify
  rw [sites,card_sigma,sum_range_succ,Nat.cast_add,Nat.cast_sum]
  have he : ((column h q e h).card:ℤ) = 2*(q:ℤ)*h+e := by
    simp [column]
    positivity
  rw [he,sum_congr rfl (fun i hi ↦ column_size (h:=h) (q:=q) (e:=e) (mem_range.mp hi))]
  linarith only [quadratic h (2*(q:ℤ)) (2*q-2*q*h) (2*q+q*((h:ℤ)^2-h)),
    congrArg (fun z : ℤ ↦ (q:ℤ)*z) (six_area h)]

/-- The slope parameter is b = 2qu+t, split into blocks of width 2q. -/
def rise (q t u : ℕ) := 2*q*u+t
def penalty (q t u : ℕ) : ℤ := (q:ℤ)*u*(u-1)+u*t

def intercepts (h q t u : ℕ) : Finset ℤ :=
  Ico (penalty q t u - ((h:ℤ)-1)*rise q t u) (2*(q:ℤ) - penalty q t u)

abbrev Param := (_t : ℕ) × (_u : ℕ) × ℤ

def family (h q : ℕ) : Finset Param :=
  (range (2*q)).sigma (fun t ↦ (range h).sigma (intercepts h q t))

def slope (q : ℕ) (p : Param) := rise q p.1 p.2.1
def intercept (p : Param) := p.2.2

lemma intercept_bound (h q t u : ℕ) :
    -2*(q:ℤ)*u^2 + (2*q*h-2*t)*u + (2*q+((h:ℤ)-1)*t)
      ≤ ((intercepts h q t u).card:ℤ) := by
  rw [intercepts,Int.card_Ico]
  apply le_trans _ (Int.self_le_toNat _)
  unfold penalty rise
  push_cast
  exact le_of_eq (by ring)

lemma block_size (h q t : ℕ) :
    2*q*areaIndex h ≤ ∑ u ∈ range h, (intercepts h q t u).card := by
  zify
  apply le_trans _ (sum_le_sum (s:=range h) (fun i _ ↦ intercept_bound h q t i))
  linarith only [quadratic h (-2*(q:ℤ)) (2*q*h-2*t) (2*q+((h:ℤ)-1)*t),
    congrArg (fun z : ℤ ↦ (q:ℤ)*z) (six_area h)]

lemma family_size (h q : ℕ) : 4*q^2*areaIndex h ≤ (family h q).card := by
  simp only [family,card_sigma]
  have hh := sum_le_sum (s:=range (2*q)) fun t _ ↦ block_size h q t
  rw [sum_const,card_range,smul_eq_mul] at hh
  exact le_trans (le_of_eq (by ring)) hh

lemma rise_lt {h q t u : ℕ} (ht : t < 2*q) (hu : u < h) :
    rise q t u < 2*q*h := by
  unfold rise
  have h₁ := Nat.mul_le_mul_left (2*q) (show u+1 ≤ h by omega)
  rw [Nat.mul_succ] at h₁
  omega

lemma penalty_bound {q t : ℕ} (ht : t<2*q) (u : ℕ) (i : ℤ) :
    i*rise q t u - (q:ℤ)*i*(i+1) ≤ penalty q t u := by
  have hh : (t:ℤ) < 2*q := by exact_mod_cast ht
  have h : 0 ≤ (i-u)*((q:ℤ)*(i-u+1)-t) := by
    by_cases h₁ : (u:ℤ) = i
    · rw [h₁, sub_self,zero_mul]
    rcases lt_or_gt_of_ne h₁ with h₂|h₂
    · apply mul_nonneg (by omega)
      nlinarith [mul_nonneg (Int.natCast_nonneg q) (show 0 ≤ i-u-1 by omega)]
    · apply mul_nonneg_of_nonpos_of_nonpos (by omega)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg q) (show i-u+1 ≤ 0 by omega)]
  unfold rise penalty
  push_cast
  linarith only [h]

lemma in_column {h q e : ℕ} {p : Param} (hp : p ∈ family h q)
    (i : ℕ) (hi : i < h) :
    intercept p + i*(slope q p:ℤ) ∈ column h q e i := by
  obtain ⟨ht,hu⟩ := mem_sigma.mp hp
  obtain ⟨hu,ha⟩ := mem_sigma.mp hu
  have h₁ := mem_range.mp ht
  obtain ⟨hal,hah⟩ := mem_Ico.mp ha
  rw [column,if_neg hi.ne,mem_Ico]
  unfold bottom top intercept slope
  constructor
  · linarith only [hal,penalty_bound h₁ p.2.1 ((h:ℤ)-1-i)]
  · linarith only [hah,penalty_bound h₁ p.2.1 i]

end OrchardColumns

end

section

/- Realizing the integer parameter family in the Euclidean plane. -/

open Finset
open scoped EuclideanGeometry Classical

noncomputable section
namespace OrchardColumns

def xy (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x,y]

lemma xy₀ (x y : ℝ) : xy x y 0 = x := rfl
lemma xy₁ (x y : ℝ) : xy x y 1 = y := rfl

def abscissa (h i : ℕ) : ℝ := if i = h then 1 else i/((i:ℝ)+1)

lemma abscissa_inj (h : ℕ) : Function.Injective (abscissa h) := by
  intro i j he
  unfold abscissa at he
  have lt (t : ℕ) : (t:ℝ)/(t+1) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  split_ifs at he with hi hj
  · omega
  · exact False.elim ((lt j).ne he.symm)
  · exact False.elim ((lt i).ne he)
  · rw [div_eq_div_iff (by positivity) (by positivity)] at he
    exact_mod_cast (show (i:ℝ) = j by linarith)

def point (h : ℕ) (p : Site) : ℝ² :=
  xy (abscissa h p.1) (if p.1=h then p.2 else (p.2:ℝ)/(p.1+1))

lemma point_inj (h : ℕ) : Function.Injective (point h) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have hx := congrArg (fun p : ℝ² ↦ p 0) he
  have hy := congrArg (fun p : ℝ² ↦ p 1) he
  simp only [point,xy₀,xy₁] at hx hy
  have hij := abscissa_inj h hx
  subst j
  have huv : u = v := by
    split at hy
    · exact_mod_cast hy
    · field_simp at hy
      exact_mod_cast hy
  rw [huv]

def cloud (h q e : ℕ) := (sites h q e).image (point h)

lemma cloud_size (h q e : ℕ) : (cloud h q e).card = 4*q*areaIndex h + e := by
  rw [cloud,card_image_of_injective _ (point_inj h),sites_size]

def beam (a b : ℤ) := line[ℝ,xy 0 a,xy 1 b]

lemma beam_mem (a b : ℤ) (x y : ℝ) :
    xy x y ∈ beam a b ↔ y = (1-x)*a+x*b := by
  rw [beam,mem_affineSpan_pair_iff_exists_lineMap_eq]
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

lemma beam_eq {a b c d : ℤ} (he : beam a b = beam c d) : a=c ∧ b=d := by
  have h₁ : xy 0 a ∈ beam c d := he ▸ (show xy 0 a ∈ beam a b from left_mem_affineSpan_pair ..)
  have h₂ : xy 1 b ∈ beam c d := he ▸ (show xy 1 b ∈ beam a b from right_mem_affineSpan_pair ..)
  simp [beam_mem] at h₁ h₂
  exact ⟨h₁,h₂⟩

def hit (h : ℕ) (a b : ℤ) (i : ℕ) : Site := ⟨i,if i=h then b else a + i*b⟩

lemma hit_inj (h : ℕ) (a b : ℤ) : Function.Injective (hit h a b) :=
  fun _ _ he ↦ congrArg Sigma.fst he

lemma is_hit {h : ℕ} {p : Site} {a b : ℤ} :
    point h p ∈ beam a b ↔ p = hit h a b p.1 := by
  obtain ⟨i,u⟩ := p
  simp only [point,beam_mem,hit,abscissa,Sigma.mk.injEq,heq_eq_eq,true_and]
  split
  · simp
  · constructor
    · intro he
      field_simp at he
      exact_mod_cast (show (u:ℝ) = a + i*(b:ℝ) by linarith)
    · intro he
      rw [he]
      push_cast
      field_simp
      ring

lemma valid {h q e : ℕ} {p : Param} (hp : p ∈ family h q)
    {i : ℕ} (hi : i ∈ range (h+1)) :
    hit h (intercept p) (slope q p) i ∈ sites h q e := by
  rw [sites,mem_sigma]
  refine ⟨hi,?_⟩
  unfold hit
  simp only
  split
  next he =>
    obtain ⟨ht,hu⟩ := mem_sigma.mp hp
    have h₁ := rise_lt (mem_range.mp ht) (mem_range.mp (mem_sigma.mp hu).1)
    rw [he,column,if_pos rfl,mem_Ico,slope]
    omega
  next he =>
    exact in_column hp i (by have := mem_range.mp hi; omega)

lemma beam_count {h q e : ℕ} {p : Param} (hp : p ∈ family h q) :
    (↑(beam (intercept p) (slope q p)) ∩ (cloud h q e : Set ℝ²)).ncard = h+1 := by
  let f := point h ∘ hit h (intercept p) (slope q p)
  have he : (↑(beam (intercept p) (slope q p)) ∩ (cloud h q e : Set ℝ²)) =
      ↑((range (h+1)).image f) := by
    ext x
    simp only [Set.mem_inter_iff,AffineSubspace.mem_coe,cloud,mem_coe,mem_image]
    constructor
    · rintro ⟨hx,j,hj,rfl⟩
      exact ⟨j.1,(mem_sigma.mp hj).1,congrArg (point h) (is_hit.mp hx).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨is_hit.mpr rfl,_,valid hp hi,rfl⟩
  rw [he,Set.ncard_coe_finset,card_image_of_injective _
    ((point_inj h).comp (hit_inj _ _ _)),card_range]

def mapLine (q : ℕ) (p : Param) := beam (intercept p) (slope q p)

lemma mapLine_inj (h q : ℕ) : Set.InjOn (mapLine q) ↑(family h q) := by
  rintro ⟨t,u,a⟩ hp ⟨v,w,c⟩ hs he
  obtain ⟨h₁,h₂⟩ := beam_eq he
  have ht : t < 2*q := mem_range.mp (mem_sigma.mp hp).1
  have hv : v < 2*q := mem_range.mp (mem_sigma.mp hs).1
  have h₃ : 2*q*u+t = 2*q*w+v := Int.ofNat_inj.mp h₂
  have h₄ := congrArg (·%(2*q)) h₃
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hv] at h₄
  have h₅ := congrArg (·/(2*q)) h₃
  simp only [Nat.mul_add_div (by omega : 0<2*q),Nat.div_eq_of_lt ht,Nat.div_eq_of_lt hv,
    add_zero] at h₅
  change a=c at h₁
  rw [h₁,h₄,h₅]

lemma counts {h q e : ℕ} (hh : 0<h) {p : Param} (hp : p ∈ family h q) :
    mapLine q p ∈ EuclideanGeometry.linesWithPointsFor (h+1) (cloud h q e) := by
  have h₁ := valid (e:=e) hp (mem_range.mpr (by omega : 0<h+1))
  have h₂ := valid (e:=e) hp (mem_range.mpr (by omega : h<h+1))
  have h₃ : xy 0 (intercept p) ∈ cloud h q e := by
    refine mem_image.mpr ⟨_,h₁,?_⟩
    simp [point,hit,abscissa,hh.ne]
  have h₄ : xy 1 (slope q p) ∈ cloud h q e := by
    refine mem_image.mpr ⟨_,h₂,?_⟩
    simp [point,hit,abscissa]
  refine ⟨⟨_,h₃,_,h₄,?_,rfl⟩,beam_count hp⟩
  intro he
  have := congrArg (fun x : ℝ² ↦ x 0) he
  simp [xy₀] at this

end OrchardColumns
end

end

section

/- Explicit finite and asymptotic estimates. -/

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

lemma best_upper (b : Bool) (k n : ℕ) : best b k n ≤ n^2 := by
  obtain ⟨S,hS,he⟩ := realize b k n
  rw [← he,← hS]
  exact (finite_lines b k S).2

lemma cloud_lower (b : Bool) {h : ℕ} (hh : 0<h) (q e : ℕ) :
    4*q^2*areaIndex h ≤ (rich b (h+1) (cloud h q e)).ncard := by
  apply (family_size h q).trans
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (mapLine q) _ (mapLine_inj h q) (finite_lines ..).1
  intro p hp
  have h₁ := counts (e:=e) hh hp
  exact ⟨h₁.1,by rw [accept,h₁.2]; split <;> simp⟩

theorem lower (b : Bool) {h : ℕ} (hh : 0<h) (n : ℕ) :
    4*(n/(4*areaIndex h))^2*areaIndex h ≤ best b (h+1) n := by
  let q := n/(4*areaIndex h)
  let e := n%(4*areaIndex h)
  have he : (cloud h q e).card = n := by
    rw [cloud_size,mul_right_comm,add_comm]
    exact Nat.mod_add_div _ _
  rw [best_eq]
  exact (cloud_lower b hh q e).trans (le_csSup (bounded b _ _) ⟨_,he,rfl⟩)

def coefficient (h : ℕ) : ℝ := 1/(4*(areaIndex h:ℝ))
def ratio (b : Bool) (k n : ℕ) : ℝ := (best b k n:ℝ)/(n:ℝ)^2

/-- The construction improves the equal-height k by m array. -/
theorem improves {h : ℕ} (hh : 2 ≤ h) :
    1/(((h:ℝ)+1)^2*h) < coefficient h := by
  have h₁ : 0 < areaIndex h := by unfold areaIndex; omega
  apply one_div_lt_one_div_of_lt (by positivity)
  have h₂ : 6*(areaIndex h:ℝ) = (h:ℝ)^3+5*h := by exact_mod_cast six_area h
  have h₃ : (2:ℝ) ≤ h := by exact_mod_cast hh
  have h₄ : 0 < (h:ℝ)*((h:ℝ)-1)*((h:ℝ)+7) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith only [h₂,h₄]

lemma rate (b : Bool) {h : ℕ} (hh : 0<h) :
    ∀ᶠ n : ℕ in atTop, coefficient h * (1-4*(areaIndex h:ℝ)/n)^2 ≤ ratio b (h+1) n := by
  let d := areaIndex h
  have hd : 0<d := by unfold d areaIndex; omega
  filter_upwards [eventually_ge_atTop (4*d)] with n hn
  let q := n/(4*d)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₀ : (4:ℝ)*d ≤ n := by exact_mod_cast hn
  have h₁ : n ≤ 4*d + 4*d*q := by
    have h₁ := Nat.mod_add_div n (4*d)
    have h₂ := Nat.mod_lt n (by omega : 0<4*d)
    unfold q
    omega
  have h₂ : (n:ℝ) ≤ 4*d + 4*d*q := by exact_mod_cast h₁
  have h₃ : 4*(q:ℝ)^2*d ≤ (best b (h+1) n:ℝ) := by
    unfold q d; exact_mod_cast lower b hh n
  have h₄ : ((n:ℝ)-4*d)^2 ≤ (4*d*q:ℝ)^2 := by
    apply (sq_le_sq₀ (by linarith) (by positivity)).mpr
    linarith
  change 1/(4*(d:ℝ)) * (1-4*(d:ℝ)/n)^2 ≤ (best b (h+1) n:ℝ)/(n:ℝ)^2
  field_simp
  linarith only [h₄,mul_le_mul_of_nonneg_right h₃ hd'.le]

theorem lower_density (b : Bool) {h : ℕ} (hh : 0<h) {t : ℝ} (ht : t < coefficient h) :
    ∀ᶠ n : ℕ in atTop, t < ratio b (h+1) n := by
  have hl : Tendsto (fun n : ℕ ↦ coefficient h * (1-4*(areaIndex h:ℝ)/n)^2)
      atTop (𝓝 (coefficient h)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (4*(areaIndex h:ℝ)))).pow 2
        |>.const_mul (coefficient h)
  filter_upwards [hl.eventually (lt_mem_nhds ht),rate b hh] with n h₁ h₂
  exact lt_of_lt_of_le h₁ h₂

end OrchardColumns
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
    OrchardEntropy.value (OrchardEntropy.coefficients true k)
      (OrchardColumns.coefficient (k-1)) (OrchardColumns.ceiling k)

theorem OMA.solution : Erdos669.erdos_669.parts.ii.answer = OMA.answer →
    type_of% @Erdos669.erdos_669.parts.ii := by
  intro h
  rw [h]
  intro k hk x
  unfold OMA.answer
  by_cases he : k=3
  · subst k
    rw [if_pos rfl]
    exact OrchardEntropy.special true x
  rw [if_neg he]
  apply OrchardEntropy.evaluate true hk x
  intro t ht
  have hl := OrchardColumns.lower_density true (by omega : 0 < k-1) ht
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at hl
  exact hl
