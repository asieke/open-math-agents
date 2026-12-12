import FormalConjectures.GreensOpenProblems.«5»

/-!
# The exponent in Green 5 as a sparse soft-collision rate

This gives an exact analytic expression for the exponent. Its sharp
numerical evaluation remains open, in particular whether it equals 11/14.
The self-contained numerical bounds proved here are 1/2 and 8/9.
The classification-based 11/14 lower bound of Kedlaya is stronger than
the elementary lower bound used here.

For n ≥ 2, take all labelled nonabelian simple tables on n points.
The test passes uses just finite equations and closure tests. For each
such table t do the following.

* For every mask S of size at most ⌈n^(8/9)⌉ compute T, the number of
  ordered pairs in S with table entry in S. Give S weight 2^(−T).
  There is no hard exclusion and the temperature is fixed.
* Set H = 1 + log(sum of weights) and D = 1 − log H / log n.
* Set R(n) = log(1 + sum over tables of exp(n⁴ D)) / n⁴.
  The answer is 1 − limsup R(n).

Here log is natural. The finite sums do not search for an extremum.
They have no test for a product-free set, and collisions are allowed
with nonzero weight. They only use masks of size O(n^(8/9)). The
number of masks per table is subexponential, proved in subexponential.
Generating the tables themselves by this formula is enormously more
expensive, and no overall subexponential algorithm is claimed.

The key comparison for a group of order n with maximum product-free
size A, writing b = 1 + ⌊log₂ n⌋, q = 2(1 + ⌊√b⌋), is

    log(2) min(A, ⌈n^(8/9)⌉) ≤ H ≤ (2 + log(2)(q³ + q²)) A.

To prove the upper bound, delete the identity and keep each remaining
point independently with probability 1/q. Delete one vertex of each
surviving triple. Off the diagonal the expected collision cost is
discounted by q³, and the diagonal error costs at most |S|/q².
This gives T ≥ b|S| − q³ A − q². The weight bound sums by the binomial
formula. The same sampling inequality at a different q gives the
square-root guarantee without classification.

For the outer rate, the soft aggregate lies between every D and the
largest of zero and the D's plus 2/n. The masks can be cut off at the
stated power because the SL₂ family obstructs every larger exponent.
Nonabelian simple groups suffice by passage to a simple quotient,
the linear estimate in cyclic prime order and pullback along the
quotient map. The remaining polylogarithmic loss has zero exponent.

This file adapts three pieces of Lean from this repository, with thanks
to their authors. The pinned color count card_fun_zero is from
@luciusacarr in Green5.green_5.variants.kedlaya.R1.H2. The quotient
and abelian lemmas are from @justusklocke-cloud in the reduction
Green5.green_5.variants.kedlaya.R1, generalized to all exponents ≤ 1.
The included Gowers argument for SL₂ is @kintonc's proof in
Green5.green_5.variants.gowers_sl_two, with the conclusion renamed.
-/

/- Elementary sampling inequality for multiplication tables. -/

namespace SoftTriples
open Finset

private lemma card_fun_zero {X : Type*} [Fintype X] [DecidableEq X] (q : ℕ) [NeZero q]
    (U : Finset X) :
    (Finset.univ.filter fun f : X → Fin q => ∀ u ∈ U, f u = 0).card =
      q ^ (Fintype.card X - U.card) := by
  classical
  let A := {f : X → Fin q // ∀ u ∈ U, f u = 0}
  let B := {x : X // x ∉ U} → Fin q
  let φ : A → B := fun f x => f.1 x.1
  let ψ : B → A := fun g => ⟨fun x => if hx : x ∈ U then 0 else g ⟨x, hx⟩, fun u hu => by simp [hu]⟩
  have heq : Equiv A B :=
    { toFun := φ
      invFun := ψ
      left_inv := fun f => by
        apply Subtype.ext
        funext x
        dsimp [φ, ψ]
        by_cases hx : x ∈ U
        · simp [hx, f.2 x hx]
        · simp [hx]
      right_inv := fun g => by
        funext x
        dsimp [φ, ψ]
        simp [x.2] }
  have hcardB : Fintype.card {x : X // x ∉ U} = Fintype.card X - U.card := by
    rw [Fintype.card_subtype]
    have hsplit := Finset.card_sdiff_add_card_inter (Finset.univ : Finset X) U
    simp only [Finset.univ_inter] at hsplit
    have hfilter : Finset.univ.filter (fun x : X => x ∉ U) = Finset.univ \ U := by
      ext x; simp
    rw [hfilter]
    rw [Finset.card_univ] at hsplit
    omega
  calc
    (Finset.univ.filter fun f : X → Fin q => ∀ u ∈ U, f u = 0).card
        = Fintype.card A := (Fintype.card_subtype _).symm
    _ = Fintype.card B := Fintype.card_congr heq
    _ = q ^ Fintype.card {x : X // x ∉ U} := by
        rw [Fintype.card_fun, Fintype.card_fin]
    _ = q ^ (Fintype.card X - U.card) := by rw [hcardB]

variable {G : Type} [Fintype G] [DecidableEq G]

lemma pins (q : ℕ) [NeZero q] {ι : Type} (s : Finset ι) (L : ι → Finset G)
    (h : ∀ i ∈ s, (L i).card ≤ 3) :
    q ^ 3 * ∑ f : G → Fin q, (s.filter (fun i => ∀ x ∈ L i, f x = 0)).card =
      q ^ Fintype.card G * ∑ i ∈ s, q ^ (3 - (L i).card) := by
  simp only [card_filter]
  rw [sum_comm, mul_sum, mul_sum]
  apply sum_congr rfl; intro i hi
  rw [← card_filter, card_fun_zero, ← pow_add, ← pow_add]
  congr 1
  have := card_le_univ (L i)
  have := h i hi
  omega

def hits (t : G → G → G) (s : Finset G) : Finset (G × G) :=
  (s ×ˢ s).filter fun z => t z.1 z.2 ∈ s

variable [Group G]

noncomputable def maximumSize (G : Type) [Group G] [Fintype G] : ℕ := by
  classical
  exact (univ.filter (fun s : Finset G => IsProductFree (s : Set G))).sup Finset.card

omit [DecidableEq G] in
lemma below {s : Finset G} (h : IsProductFree (s : Set G)) : s.card ≤ maximumSize G := by
  classical
  exact le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ _,h⟩)

omit [DecidableEq G] in
lemma attains (G : Type) [Group G] [Fintype G] :
    ∃ s : Finset G, IsProductFree (s : Set G) ∧ s.card = maximumSize G := by
  classical
  let F := univ.filter (fun s : Finset G => IsProductFree (s : Set G))
  have h : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,isProductFree_iff.mpr (by simp)⟩⟩
  obtain ⟨s,hs,he⟩ := exists_mem_eq_sup F h Finset.card
  exact ⟨s,(mem_filter.mp hs).2,he.symm⟩

omit [DecidableEq G] in
lemma positive (G : Type) [Group G] [Fintype G] [Nontrivial G] : 0 < maximumSize G := by
  obtain ⟨x,hx⟩ := exists_ne (1:G)
  have h : IsProductFree (({x} : Finset G) : Set G) := by
    rw [isProductFree_iff];simp [hx]
  exact Nat.one_le_iff_ne_zero.mp (by simpa using below h) |> Nat.pos_of_ne_zero

def vertices (z : G × G) : Finset G := {z.1,z.2,z.1*z.2}

lemma sampling (s : Finset G) (q : ℕ) [NeZero q] :
    q^2 * s.card ≤ q^3 * maximumSize G + q^2 + q * s.card + (hits (· * ·) s).card := by
  let A := s.erase 1
  let B := hits (· * ·) A
  let V (f : G → Fin q) := A.filter fun i => ∀ x ∈ ({i} : Finset G), f x = 0
  let E (f : G → Fin q) := B.filter fun z => ∀ x ∈ vertices z, f x = 0
  have del (f) : (V f).card ≤ maximumSize G + (E f).card := by
    let J := (V f) \ (E f).image Prod.fst
    have hj : IsProductFree (J : Set G) := by
      rw [isProductFree_iff]
      intro x hx y hy hxy
      simp only [J, mem_coe, mem_sdiff, V, mem_filter] at hx hy hxy
      refine hx.2 (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨?_,?_⟩,rfl⟩)
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hx.1.1,hy.1.1⟩,hxy.1.1⟩
      · simp [vertices,hx.1.2 x (by simp),hy.1.2 y (by simp),hxy.1.2 (x*y) (by simp)]
    rw [← card_sdiff_add_card_inter (V f) ((E f).image Prod.fst)]
    exact Nat.add_le_add (below hj) ((card_le_card inter_subset_right).trans card_image_le)
  have hV : q^3 * ∑ f, (V f).card = q^Fintype.card G * (q^2 * A.card) := by
    simpa [V,mul_comm] using pins q A (fun i => ({i} : Finset G)) (by simp)
  have hE : q^3 * ∑ f, (E f).card ≤ q^Fintype.card G * (B.card + q * A.card) := by
    rw [show q^3 * ∑ f, (E f).card = _ from pins q B vertices (by
      intro z _
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two)))]
    gcongr
    have hsum : ∑ z ∈ B, q ^ (3 - (vertices z).card) ≤
        ∑ z ∈ B, (1 + if z.1 = z.2 then q else 0) := by
      apply sum_le_sum
      rintro ⟨x,y⟩ h
      obtain ⟨hxy,_⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      have nx := (mem_erase.mp hx).1
      have ny := (mem_erase.mp hy).1
      have h1 : x ≠ x*y := by simpa using ny
      have h2 : y ≠ x*y := by simpa using nx
      by_cases h : x = y
      · subst y; simp [vertices,h1]
      · simp [vertices,h,h1,h2]
    refine hsum.trans ?_
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm _ q]
    have sub : B.filter (fun z => z.1 = z.2) ⊆ A.image (fun x => (x,x)) := by
      rintro ⟨x,y⟩ h
      obtain ⟨hb,he⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨x,(mem_product.mp (mem_filter.mp hb).1).1, Prod.ext rfl he⟩
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_image_le)) _
  have hdel := Nat.mul_le_mul_left (q^3) (sum_le_sum (s:=univ) (fun f _ => del f))
  rw [hV,sum_add_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
    smul_eq_mul,mul_add] at hdel
  have hh : q^2 * A.card ≤ q^3 * maximumSize G + (B.card + q * A.card) := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (NeZero.pos q) (Fintype.card G))
    exact hdel.trans ((Nat.add_le_add_left hE _).trans_eq (by ring))
  have hs : s.card ≤ A.card + 1 := by unfold A;rw [card_erase_eq_ite];split <;> omega
  have sub : B ⊆ hits (· * ·) s := by
    intro z hz
    obtain ⟨hp,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨product_subset_product (erase_subset _ _) (erase_subset _ _) hp,
      erase_subset _ _ hz'⟩
  have h1 := Nat.mul_le_mul_left (q^2) hs
  rw [mul_add,mul_one] at h1
  have h2 := Nat.mul_le_mul_left q (card_le_card (show A ⊆ s from erase_subset _ _))
  have h3 := card_le_card sub
  omega

end SoftTriples

/- Truncated collision entropy at fixed temperature. -/

noncomputable section
namespace SoftTriples
open Finset
variable {G : Type} [Fintype G] [DecidableEq G]

def cap (n : ℕ) := ⌈(n:ℝ) ^ ((8:ℝ)/9)⌉₊
def masks (G : Type) [Fintype G] [DecidableEq G] : Finset (Finset G) :=
  (range (cap (Fintype.card G) + 1)).biUnion fun k => powersetCard k univ

lemma masks_spec (G : Type) [Fintype G] [DecidableEq G] : masks G =
    univ.powerset.filter fun s => s.card ≤ cap (Fintype.card G) := by
  ext s
  constructor
  · intro h
    obtain ⟨k,hk,h⟩ := mem_biUnion.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr hs,hc.trans_le (Nat.lt_succ_iff.mp (mem_range.mp hk))⟩
  · intro h
    obtain ⟨hs,hc⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨s.card,mem_range.mpr (Nat.lt_succ_of_le hc),
      mem_powersetCard.mpr ⟨mem_powerset.mp hs,rfl⟩⟩

def weight (t : G → G → G) (s : Finset G) : ℝ :=
  ((2:ℝ) ^ (hits t s).card)⁻¹
def Z (t : G → G → G) : ℝ := ∑ s ∈ masks G, weight t s
def heat (t : G → G → G) : ℝ := 1 + Real.log (Z t)

omit [Fintype G] in
lemma weight_pos (t : G → G → G) (s : Finset G) : 0 < weight t s := by
  unfold weight; positivity

lemma Z_ge (t : G → G → G) : 1 ≤ Z t := by
  have he : (∅ : Finset G) ∈ masks G := by simp [masks_spec]
  simpa [Z,weight,hits] using single_le_sum (f:=weight t) (fun s _ => (weight_pos t s).le) he

lemma heat_ge (t : G → G → G) : 1 ≤ heat t := by
  exact le_add_of_nonneg_right (Real.log_nonneg (Z_ge t))

variable [Group G]
lemma lower_heat (G : Type) [Fintype G] [DecidableEq G] [Group G] :
    (min (maximumSize G) (cap (Fintype.card G)) : ℕ) * Real.log 2 ≤ heat (G:=G) (· * ·) := by
  obtain ⟨s,hs,hsc⟩ := attains G
  obtain ⟨U,hU,hUc⟩ := exists_subset_card_eq (show min (maximumSize G) (cap (Fintype.card G)) ≤
    s.card from hsc.symm ▸ min_le_left _ _)
  have hw (T) (hT : T ∈ U.powerset) : weight (· * ·) T = 1 := by
    have hsub := (mem_powerset.mp hT).trans hU
    have hem : hits (· * ·) T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,y⟩ h
      obtain ⟨h,hxy⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp h
      exact isProductFree_iff.mp hs x (hsub hx) y (hsub hy) (hsub hxy)
    simp [weight,hem]
  have hh : (2:ℝ)^U.card ≤ Z (G:=G) (· * ·) := by
    have sub : U.powerset ⊆ masks G := by
      rw [masks_spec]
      exact fun T h => mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
        (card_le_card (mem_powerset.mp h)).trans (hUc.trans_le (min_le_right _ _))⟩
    calc
      _ = ∑ _T ∈ U.powerset, (1:ℝ) := by simp
      _ = ∑ T ∈ U.powerset, weight (· * ·) T := (sum_congr rfl hw).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun T _ _ => (weight_pos _ T).le)
  have hh' := Real.log_le_log (by positivity) hh
  rw [Real.log_pow,hUc] at hh'
  exact hh'.trans (le_add_of_nonneg_left zero_le_one)

def bits (n : ℕ) := Nat.log 2 n + 1
def colors (n : ℕ) := 2 * ((bits n).sqrt + 1)
def loss (n : ℕ) : ℝ := 2 + ((colors n:ℝ)^3 + (colors n:ℝ)^2) * Real.log 2

lemma collision (s : Finset G) :
    bits (Fintype.card G) * s.card ≤
    (colors (Fintype.card G)) ^ 3 * maximumSize G + (colors (Fintype.card G)) ^ 2 +
      (hits (· * ·) s).card := by
  let n := Fintype.card G
  let q := colors n
  have hq : 2 ≤ q := by unfold q colors;omega
  have hq2 : q + bits n ≤ q^2 := by
    have hh : 4 * bits n ≤ q^2 := by
      unfold q colors; nlinarith [Nat.lt_succ_sqrt (bits n)]
    nlinarith
  let : NeZero q := ⟨by omega⟩
  have hh := (Nat.mul_le_mul_right s.card hq2).trans (sampling s q)
  rw [add_mul] at hh
  change bits n * s.card ≤ q^3 * maximumSize G + q^2 + _
  omega

lemma Z_bound (G : Type) [Fintype G] [DecidableEq G] [Group G] :
    Z (G:=G) (· * ·) ≤
      2 ^ (colors (Fintype.card G) ^ 3 * maximumSize G + colors (Fintype.card G) ^ 2) * Real.exp 1 := by
  let n := Fintype.card G
  let b := bits n
  let K := colors n ^ 3 * maximumSize G + colors n ^ 2
  let r : ℝ := (2^b)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hnr : (n:ℝ) * r ≤ 1 := by
    rw [show r = _ from (rfl : r = (2^b)⁻¹),← div_eq_mul_inv,div_le_one (by positivity)]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hw (s : Finset G) : weight (· * ·) s ≤ (2:ℝ)^K * r^s.card := by
    unfold weight r
    rw [inv_pow,← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
      ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by rw [add_comm];exact collision s)
  have hr' : (∑ s ∈ masks G, r^s.card) ≤ Real.exp 1 := by
    calc
      _ ≤ ∑ s ∈ (univ : Finset G).powerset, r^s.card :=
        sum_le_sum_of_subset_of_nonneg (by rw [masks_spec];apply filter_subset) (fun _ _ _ => by positivity)
      _ = ∏ _x : G, (1+r) := by
        simpa using (prod_one_add (f:=fun _ : G => r) univ).symm
      _ = (1+r)^n := by simp [n]
      _ ≤ (Real.exp r)^n := pow_le_pow_left₀ (by positivity) (by rw [add_comm];exact Real.add_one_le_exp _) _
      _ ≤ _ := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr hnr
  exact (sum_le_sum (s:=masks G) fun s _ => hw s).trans
    (by rw [← mul_sum];exact mul_le_mul_of_nonneg_left hr' (by positivity))

lemma upper_heat (G : Type) [Fintype G] [DecidableEq G] [Group G] [Nontrivial G] :
    heat (G:=G) (· * ·) ≤ loss (Fintype.card G) * maximumSize G := by
  have hh := Real.log_le_log (lt_of_lt_of_le zero_lt_one (Z_ge _)) (Z_bound G)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp] at hh
  push_cast at hh
  have hx : (1:ℝ) ≤ maximumSize G := by exact_mod_cast (show 1 ≤ maximumSize G from positive G)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hu : 0 ≤ (colors (Fintype.card G):ℝ)^2 * Real.log 2 := by positivity
  unfold loss heat
  nlinarith [mul_le_mul_of_nonneg_left hx hu]

end SoftTriples
end

/- Simple tables and a smooth aggregate over all labelled tables. -/

namespace SoftTriples
open Finset
abbrev Table (n : ℕ) := Fin n → Fin n → Fin n
variable {n : ℕ}

def passes {α : Type} [Fintype α] [DecidableEq α] (t : α → α → α) : Prop :=
  (∃ x y, t x y ≠ t y x) ∧ (∀ x y z, t (t x y) z = t x (t y z)) ∧
  ∃ e, ∃ v : α → α, (∀ x, t e x = x) ∧ (∀ x, t (v x) x = e) ∧
    ∀ M : Finset α, e ∈ M → (∀ x ∈ M, v x ∈ M) →
    (∀ x ∈ M, ∀ y ∈ M, t x y ∈ M) →
    (∀ x ∈ M, ∀ y, t (t y x) (v y) ∈ M) → (∀ x ∈ M, x = e) ∨ ∀ x, x ∈ M

instance (t : Table n) : Decidable (passes t) := by unfold passes; infer_instance

lemma table_of_simple {α : Type} [Fintype α] [DecidableEq α] [Group α] [IsSimpleGroup α]
    (h : ¬∀ x y : α, x*y = y*x) : passes (α:=α) (· * ·) := by
  push Not at h
  refine ⟨h,mul_assoc,1,Inv.inv,one_mul,inv_mul_cancel,?_⟩
  intro M he hv hm hc
  let N : Subgroup α :=
    {carrier:=M, one_mem':=he, inv_mem':=fun {x} => hv x, mul_mem':=fun {x y} hx hy => hm x hx y hy}
  have hn : N.Normal := ⟨hc⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N hn with h|h
  · exact Or.inl ((Subgroup.eq_bot_iff_forall _).mp h)
  · exact Or.inr (fun x => show x ∈ N by rw [h];exact Subgroup.mem_top x)

lemma decode {α : Type} [Fintype α] [DecidableEq α] (t : α → α → α) (h : passes t) :
    ∃ (_ : Group α), ∀ x y, x*y = t x y := by
  obtain ⟨_,ha,e,v,he,hv,_⟩ := h
  let : Mul α := ⟨t⟩
  let : Inv α := ⟨v⟩
  let : One α := ⟨e⟩
  exact ⟨Group.ofLeftAxioms ha he hv,fun _ _ => rfl⟩

def tables (n : ℕ) := univ.filter (passes (α:=Fin n))

noncomputable section
def sample (t : Table n) := 1 - Real.log (heat t) / Real.log n
def total (n : ℕ) := 1 + ∑ t ∈ tables n, Real.exp ((n:ℝ)^4 * sample t)
def reading (n : ℕ) := Real.log (total n) / (n:ℝ)^4

lemma total_ge (n : ℕ) : 1 ≤ total n :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma reading_ge (n : ℕ) : 0 ≤ reading n :=
  div_nonneg (Real.log_nonneg (total_ge n)) (by positivity)

lemma sample_le (hn : 1 < n) {t : Table n} (ht : passes t) : sample t ≤ reading n := by
  have hh : Real.exp ((n:ℝ)^4 * sample t) ≤ total n :=
    (single_le_sum (s:=tables n) (f:=fun u => Real.exp ((n:ℝ)^4 * sample u))
      (fun _ _ => (Real.exp_pos _).le) (mem_filter.mpr ⟨mem_univ _,ht⟩)).trans
        (le_add_of_nonneg_left zero_le_one)
  rw [reading,le_div_iff₀ (by positivity),mul_comm]
  simpa using Real.log_le_log (Real.exp_pos _) hh

lemma reading_le (hn : 1 < n) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ t : Table n, passes t → sample t ≤ d) : reading n ≤ d + 2/n := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  let x := (n:ℝ)
  let K := Real.exp (x^4 * d)
  have hk : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  have hc : ((tables n).card : ℝ) ≤ Real.exp (x^3) := by
    have hl : (tables n).card ≤ (n ^ n) ^ n := by
      simpa only [Fintype.card_fun,Fintype.card_fin] using card_le_univ (tables n)
    calc
      _ ≤ (x ^ n) ^ n := by unfold x;exact_mod_cast hl
      _ ≤ (Real.exp x ^ n)^n := by
        gcongr
        linarith [Real.add_one_le_exp x]
      _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul];congr 1;unfold x;ring
  have hu : total n ≤ Real.exp (2*x^3+x^4*d) := by
    have hp : 1 ≤ Real.exp (x^3) := Real.one_le_exp_iff.mpr (by positivity)
    calc
      _ ≤ K + ∑ _t ∈ tables n, K := by
        unfold total
        apply add_le_add hk
        exact sum_le_sum fun t ht => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (h t (mem_filter.mp ht).2) (by positivity))
      _ = (1+((tables n).card:ℝ))*K := by rw [sum_const,nsmul_eq_mul,add_mul,one_mul]
      _ ≤ (2 * Real.exp (x^3))*K := by gcongr;linarith
      _ ≤ (Real.exp (x^3)*Real.exp (x^3))*K := by
        have hx : 1 ≤ x^3 := one_le_pow₀ hn'.le
        have he : 2 ≤ Real.exp (x^3) := by linarith [Real.add_one_le_exp (x^3)]
        gcongr
      _ = _ := by rw [two_mul,Real.exp_add,Real.exp_add]
  have hh := Real.log_le_log (lt_of_lt_of_le zero_lt_one (total_ge _)) hu
  rw [Real.log_exp] at hh
  rw [reading,div_le_iff₀ (by positivity)]
  exact hh.trans_eq (by unfold x;field_simp;ring)

end
end SoftTriples

/- Quantitative bounds on the cost per table and on the entropy loss. -/

namespace SoftTriples
open Finset Filter Topology
variable {n : ℕ}

theorem masks_card (hn : 1 < n) :
    (masks (Fin n)).card ≤ n^(2 * cap n) := by
  let B := cap n
  have sub : masks (Fin n) ⊆ (range (B+1)).biUnion fun s => powersetCard s univ := by
    intro S h
    rw [masks_spec] at h
    have hs := (mem_filter.mp h).2
    rw [Fintype.card_fin] at hs
    exact mem_biUnion.mpr ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le hs),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _s ∈ range (B+1), n^B := by
      apply sum_le_sum
      intro s hs
      rw [card_powersetCard, card_univ,Fintype.card_fin]
      exact (Nat.choose_le_pow n s).trans (Nat.pow_le_pow_right (by omega)
        (Nat.lt_succ_iff.mp (mem_range.mp hs)))
    _ = (B+1) * n^B := by simp
    _ ≤ n^B * n^B := Nat.mul_le_mul_right _ (show B+1 ≤ n^B from
      (show B+1 ≤ 2^B from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hn _))
    _ = n^(2*B) := by rw [two_mul,pow_add]

lemma count_log_bound (hn : 1 < n) :
    Real.log ((masks (Fin n)).card:ℝ) / n ≤ 4 * (Real.log n / (n:ℝ)^((1:ℝ)/9)) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hm : 0 < (masks (Fin n)).card := card_pos.mpr ⟨∅,by simp [masks_spec]⟩
  have hu := Real.log_le_log (by positivity)
    (show ((masks (Fin n)).card:ℝ) ≤ (n:ℝ)^(2*cap n) by exact_mod_cast masks_card hn)
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hu
  have hc : (cap n:ℝ) ≤ 2 * (n:ℝ)^((8:ℝ)/9) := by
    have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) ((8:ℝ)/9))
    have h2 := Real.one_le_rpow hn'.le (show (0:ℝ) ≤ 8/9 by norm_num)
    unfold cap;linarith
  refine (div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)).trans ?_
  calc
    _ ≤ 2 * (2 * (n:ℝ)^((8:ℝ)/9)) * Real.log n / n := by
      have := Real.log_nonneg hn'.le
      gcongr
    _ = _ := by
      field_simp
      have hw : (n:ℝ)^((8:ℝ)/9) * (n:ℝ)^((1:ℝ)/9) = n := by
        rw [← Real.rpow_add (by positivity : (0:ℝ) < n)]
        norm_num
      linear_combination 4 * Real.log n * hw

theorem subexponential :
    Tendsto (fun n : ℕ => Real.log ((masks (Fin n)).card:ℝ) / n) atTop (𝓝 0) := by
  have ht := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/9 by norm_num)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul 4
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [eventually_gt_atTop 1] with n hn using count_log_bound hn

lemma loss_nonneg (n : ℕ) : 0 ≤ loss n := by
  have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  unfold loss;positivity

lemma loss_bound (hn : 1 < n) (hl : 1 ≤ Real.log n) :
    loss n ≤ 600 * (Real.log n)^3 := by
  have hx := Real.log_le_log (by positivity)
    (show (2:ℝ)^(Nat.log 2 n) ≤ n by exact_mod_cast Nat.pow_log_le_self _ (by omega : n ≠ 0))
  rw [Real.log_pow] at hx
  have hx' : (Nat.log 2 n:ℝ) ≤ 2 * Real.log n := by
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n)]
  have hc : (colors n:ℝ) ≤ 8 * Real.log n := by
    have hh : colors n ≤ 2 * (Nat.log 2 n + 2) := by
      unfold colors bits; have := Nat.sqrt_le_self (Nat.log 2 n + 1);omega
    have hh' : (colors n:ℝ) ≤ 2*((Nat.log 2 n:ℝ)+2) := by exact_mod_cast hh
    linarith
  have hh : ((colors n:ℝ)^3 + (colors n:ℝ)^2) * Real.log 2 ≤
      (8 * Real.log n)^3 + (8 * Real.log n)^2 := by
    apply (mul_le_of_le_one_right (by positivity) (Real.log_two_lt_d9.le.trans (by norm_num))).trans
    gcongr
  unfold loss
  nlinarith [one_le_pow₀ (n:=3) hl,pow_le_pow_right₀ hl (by decide : 2 ≤ 3)]

theorem loss_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, loss n ≤ (n:ℝ)^δ := by
  have hh := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ((isLittleO_log_rpow_rpow_atTop 3 hd).bound
    (show (0:ℝ) < 1/600 by norm_num))
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 1,ht.eventually (eventually_ge_atTop 1),hh] with n hn hl hx
  refine (loss_bound hn hl).trans ?_
  change ‖Real.log n ^ (3:ℝ)‖ ≤ 1/600 * ‖(n:ℝ)^δ‖ at hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hx
  norm_num at hx
  linarith

end SoftTriples

/- Gowers's upper bound via SL₂. From @kintonc, repository PR 2901. -/

section
open scoped MatrixGroups Matrix InnerProductSpace Pointwise
open Matrix Finset

namespace Green5GowersSL2

/- ### Part 1: Elementary matrices and Frobenius lower bound for `SL(2, ZMod p)` -/

section SL2Generation

variable {p : ℕ} [Fact p.Prime]

/-- Upper unipotent elementary matrix `[[1, b], [0, 1]]` in `SL(2, ZMod p)`. -/
private def q0 (b : ZMod p) : SL(2, ZMod p) :=
  ⟨!![1, b; 0, 1], by simp [det_fin_two]⟩

/-- Lower unipotent elementary matrix `[[1, 0], [c, 1]]` in `SL(2, ZMod p)`. -/
private def q1 (c : ZMod p) : SL(2, ZMod p) :=
  ⟨!![1, 0; c, 1], by simp [det_fin_two]⟩

/-- Weyl element `[[0, -1], [1, 0]]` in `SL(2, ZMod p)`. -/
private def q2 : SL(2, ZMod p) :=
  ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

/-- Diagonal torus element `[[a, 0], [0, a⁻¹]]` in `SL(2, ZMod p)`. -/
private def q3 (a : (ZMod p)ˣ) : SL(2, ZMod p) :=
  ⟨!![(a : ZMod p), 0; 0, ((a⁻¹ : (ZMod p)ˣ) : ZMod p)], by
    simp [-ZMod.inv_coe_unit, det_fin_two]⟩

private lemma q4 : q0 (0 : ZMod p) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q0]

private lemma q5 (b₁ b₂ : ZMod p) : q0 (b₁ + b₂) = q0 b₁ * q0 b₂ := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [q0, mul_apply, Fin.sum_univ_two]
  ring

private lemma q6 (n : ℕ) : (q0 (1 : ZMod p)) ^ n = q0 (n : ZMod p) := by
  induction n with
  | zero => simp [q4]
  | succ k ih =>
    rw [pow_succ, ih, ← q5, Nat.cast_succ]

private lemma q7 (b : ZMod p) : q0 b = (q0 (1 : ZMod p)) ^ b.val := by
  rw [q6, ZMod.natCast_zmod_val]

private lemma q8 : (q0 (1 : ZMod p)) ^ p = 1 := by
  rw [q6, ZMod.natCast_self, q4]

private lemma q9 (c₁ c₂ : ZMod p) : q1 (c₁ + c₂) = q1 c₁ * q1 c₂ := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [q1, mul_apply, Fin.sum_univ_two]

private lemma q10 : q1 (0 : ZMod p) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q1]

private lemma q11 (c : ZMod p) :
    q1 c = (q2 (p := p)) * q0 (-c) * (q2 (p := p))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [q1, q2, q0, mul_apply, Fin.sum_univ_two]

private lemma q12 (a : (ZMod p)ˣ) :
    q0 (1 : ZMod p) * (q3 a)⁻¹ = (q3 a)⁻¹ * q0 ((a : ZMod p) ^ 2) := by
  have h : q3 a * q0 (1 : ZMod p) = q0 ((a : ZMod p) ^ 2) * q3 a := by
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [-ZMod.inv_coe_unit, q3, q0, mul_apply, Fin.sum_univ_two, sq]
  calc
    q0 (1 : ZMod p) * (q3 a)⁻¹
        = (q3 a)⁻¹ * (q3 a * q0 (1 : ZMod p)) * (q3 a)⁻¹ := by group
    _ = (q3 a)⁻¹ * (q0 ((a : ZMod p) ^ 2) * q3 a) * (q3 a)⁻¹ := by rw [h]
    _ = (q3 a)⁻¹ * q0 ((a : ZMod p) ^ 2) := by group

private lemma q13 (M : SL(2, ZMod p)) (hc : M.1 1 0 ≠ 0) :
    M = q0 ((M.1 0 0 - 1) / M.1 1 0) * q1 (M.1 1 0) * q0 ((M.1 1 1 - 1) / M.1 1 0) := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← det_fin_two]
    exact Matrix.SpecialLinearGroup.det_coe M
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [q0, q1, mul_apply, Fin.sum_univ_two]
  · field_simp [hc]
    ring
  · field_simp [hc]
    linear_combination -hdet
  · field_simp [hc]
    ring

private lemma q14 {H : Type*} [Monoid H]
    (ρ : SL(2, ZMod p) →* H) (hU : ρ (q0 (1 : ZMod p)) = 1) (M : SL(2, ZMod p)) :
    ρ M = 1 := by
  have hUall : ∀ b : ZMod p, ρ (q0 b) = 1 := fun b => by
    rw [q7, map_pow, hU, one_pow]
  have hLall : ∀ c : ZMod p, ρ (q1 c) = 1 := fun c => by
    rw [q11, map_mul, map_mul, hUall (-c), mul_one, ← map_mul, mul_inv_cancel, map_one]
  have hne : ∀ N : SL(2, ZMod p), N.1 1 0 ≠ 0 → ρ N = 1 := fun N hN => by
    rw [q13 N hN, map_mul, map_mul, hUall, hLall, hUall, one_mul, one_mul]
  by_cases hc : M.1 1 0 = 0
  · have ha : M.1 0 0 ≠ 0 := by
      intro h0
      have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
        rw [← det_fin_two]
        exact Matrix.SpecialLinearGroup.det_coe M
      rw [h0, hc] at hdet
      simp at hdet
    let N : SL(2, ZMod p) := q1 (-1) * M
    have hNc : N.1 1 0 ≠ 0 := by
      have hval : N.1 1 0 = -M.1 0 0 := by
        simp only [N, Matrix.SpecialLinearGroup.coe_mul]
        simp [q1, mul_apply, Fin.sum_univ_two, hc]
      rw [hval]
      exact neg_ne_zero.mpr ha
    have hM : M = q1 (1 : ZMod p) * N := by
      simp only [N, ← mul_assoc, ← q9, add_neg_cancel, q10, one_mul]
    rw [hM, map_mul, hLall 1, hne N hNc, one_mul]
  · exact hne M hc

end SL2Generation

section FrobeniusLowerBound

variable {p : ℕ} [Fact p.Prime]

/-- The additive character `k ↦ exp(2πi k / p)` on `ZMod p`. -/
private noncomputable def q15 (k : ZMod p) : ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ k.val

private lemma q16 :
    (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ p = 1 := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← Complex.exp_nat_mul]
  have harg : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hp]
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma q17 (n : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ (n % p) =
      (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p]
  rw [pow_add, pow_mul, q16, one_pow, one_mul]

private lemma q18 (n : ℕ) :
    q15 (p := p) (n : ZMod p) = (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ n := by
  simp only [q15, ZMod.val_natCast, q17]

private lemma q19 : q15 (p := p) 0 = 1 := by
  simp [q15]

private lemma q20 (a b : ZMod p) :
    q15 (a + b) = q15 a * q15 b := by
  simp only [q15, ZMod.val_add, q17, pow_add]

private lemma q21 (a b : ZMod p) :
    (q15 a) ^ b.val = q15 (a * b) := by
  calc
    (q15 a) ^ b.val
        = (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ (a.val * b.val) := by
          simp only [q15, ← pow_mul]
    _ = q15 ((a.val * b.val : ℕ) : ZMod p) := (q18 _).symm
    _ = q15 (a * b) := by simp

private lemma q22 : Function.Injective (q15 (p := p)) := by
  intro a b hab
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hdiff : q15 (a - b) = 1 := by
    have hmul : q15 (a - b) * q15 b = q15 b := by
      rw [← q20, sub_add_cancel, hab]
    have hne : q15 b ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    exact mul_right_cancel₀ hne (by simpa using hmul)
  simp only [q15, ← Complex.exp_nat_mul] at hdiff
  rw [Complex.exp_eq_one_iff] at hdiff
  rcases hdiff with ⟨n, hn⟩
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hratio : ((a - b).val : ℂ) / (p : ℂ) = (n : ℂ) := by
    apply mul_right_cancel₀ h2piI
    calc
      ((a - b).val : ℂ) / (p : ℂ) * (2 * Real.pi * Complex.I)
          = ((a - b).val : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
  have hEqC : ((a - b).val : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hpC).mp hratio
  have hEqR : ((a - b).val : ℝ) = (n : ℝ) * (p : ℝ) := by
    exact_mod_cast hEqC
  have hlt : ((a - b).val : ℝ) < (p : ℝ) := by exact_mod_cast (a - b).val_lt
  have hge : (0 : ℝ) ≤ ((a - b).val : ℝ) := Nat.cast_nonneg _
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hn0 : n = 0 := by
    have h1 : (0 : ℝ) ≤ (n : ℝ) := by nlinarith
    have h2 : (n : ℝ) < 1 := by nlinarith
    have h1z : (0 : ℤ) ≤ n := by exact_mod_cast h1
    have h2z : n < 1 := by exact_mod_cast h2
    omega
  have hval0 : (a - b).val = 0 := by
    rw [hn0, Int.cast_zero, zero_mul] at hEqR
    exact_mod_cast hEqR
  have hsub0 : a - b = 0 := by
    rw [← ZMod.natCast_zmod_val (a - b), hval0, Nat.cast_zero]
  exact sub_eq_zero.mp hsub0

private lemma q23 (m : ZMod p) :
    ∑ j : ZMod p, q15 (j * m) = if m = 0 then (p : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [q19]
  · have hne : q15 m ≠ 1 := by
      intro h
      exact hm (q22 (h.trans q19.symm))
    have hshift : q15 m * ∑ j : ZMod p, q15 (j * m) = ∑ j : ZMod p, q15 (j * m) := by
      rw [mul_sum]
      calc
        ∑ j : ZMod p, q15 m * q15 (j * m)
            = ∑ j : ZMod p, q15 ((j + 1) * m) := by
              refine sum_congr rfl fun j _ => ?_
              rw [← q20]
              congr 1; ring
        _ = ∑ j : ZMod p, q15 (j * m) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun _ => rfl
    have hmul0 : (q15 m - 1) * ∑ j : ZMod p, q15 (j * m) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne)

/-- Frobenius (1901) lower bound: every nontrivial finite-dimensional complex representation
of `SL(2, ZMod p)` has dimension at least `(p - 1) / 2`. -/
private theorem frobenius_sl2_dim_lower_bound
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : SL(2, ZMod p) →* Module.End ℂ V) (hnt : ∃ g, ρ g ≠ 1) :
    (p - 1) / 2 ≤ Module.finrank ℂ V := by
  set A : Module.End ℂ V := ρ (q0 (1 : ZMod p))
  have hA_ne : A ≠ 1 := by
    intro h1
    rcases hnt with ⟨g, hg⟩
    exact hg (q14 ρ h1 g)
  have hAp : A ^ p = 1 := by
    rw [← map_pow, q8, map_one]
  have hApow_mod : ∀ n : ℕ, A ^ (n % p) = A ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n p]
    rw [pow_add, pow_mul, hAp, one_pow, one_mul]
  -- Define Fourier projectors `P k` onto the `q15 k`-eigenspace of `A`.
  let P : ZMod p → Module.End ℂ V := fun k =>
    ((p : ℂ)⁻¹) • ∑ j : ZMod p, q15 (-j * k) • A ^ j.val
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hsumP : ∑ k : ZMod p, P k = 1 := by
    simp only [P, ← smul_sum]
    rw [sum_comm]
    have hinner : ∀ j : ZMod p,
        ∑ k : ZMod p, q15 (-j * k) • A ^ j.val =
          (if j = 0 then (p : ℂ) else 0) • A ^ j.val := fun j => by
      rw [← sum_smul]
      have hsumj : ∑ k : ZMod p, q15 (-j * k) = if j = 0 then (p : ℂ) else 0 := by
        have hrew : ∑ k : ZMod p, q15 (-j * k) = ∑ k : ZMod p, q15 (k * (-j)) := by
          refine sum_congr rfl fun k _ => ?_
          congr 1; ring
        rw [hrew, q23]
        simp
      rw [hsumj]
    simp_rw [hinner]
    simp [hpC]
  have hAP : ∀ k : ZMod p, A * P k = q15 k • P k := fun k => by
    dsimp only [P]
    rw [mul_smul_comm, smul_comm (q15 k) (p : ℂ)⁻¹]
    congr 1
    rw [mul_sum, smul_sum]
    have hstep : ∀ j : ZMod p,
        A * (q15 (-j * k) • A ^ j.val) = q15 (-j * k) • A ^ (j + 1).val := fun j => by
      rw [mul_smul_comm, ← pow_succ']
      have hv : (j + 1).val = (j.val + 1) % p := by
        have hcast : j + 1 = ((j.val + 1 : ℕ) : ZMod p) := by simp
        rw [hcast, ZMod.val_natCast]
      rw [hv, hApow_mod]
    simp_rw [hstep]
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun j => ?_
    change q15 (-j * k) • A ^ (j + 1).val =
      q15 k • (q15 (-(j + 1) * k) • A ^ (j + 1).val)
    rw [smul_smul, ← q20]
    congr 2
    ring
  -- Find a nontrivial eigenvalue `q15 k₀` (`k₀ ≠ 0`) with eigenvector `v₀ ≠ 0`.
  have hex_k : ∃ k₀ : ZMod p, k₀ ≠ 0 ∧ P k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hP0 : P 0 = 1 := by
      rw [← hsumP, sum_eq_single (0 : ZMod p)]
      · intro k _ hk; exact hall k hk
      · intro h0; exact absurd (mem_univ _) h0
    have hA1 : A = 1 := by
      calc
        A = A * 1 := (mul_one A).symm
        _ = A * P 0 := by rw [hP0]
        _ = q15 0 • P 0 := hAP 0
        _ = 1 := by rw [q19, one_smul, hP0]
    exact hA_ne hA1
  rcases hex_k with ⟨k₀, hk₀, hPk₀⟩
  have hex_w : ∃ w : V, P k₀ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hPk₀ (LinearMap.ext h)
  rcases hex_w with ⟨w, hw⟩
  set v₀ : V := P k₀ w
  have hv₀_ne : v₀ ≠ 0 := hw
  have hv₀_eig : A v₀ = q15 k₀ • v₀ := by
    change (A * P k₀) w = q15 k₀ • (P k₀ w)
    rw [hAP k₀, LinearMap.smul_apply]
  have hv₀_pow : ∀ n : ℕ, (A ^ n) v₀ = (q15 k₀) ^ n • v₀ := fun n => by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv₀_eig, smul_smul, pow_succ]
  -- Conjugate `v₀` by `q3 a` to obtain eigenvectors for all `k₀ * a^2`.
  let vec : (ZMod p)ˣ → V := fun a => ρ (q3 a)⁻¹ v₀
  have hvec_ne : ∀ a : (ZMod p)ˣ, vec a ≠ 0 := fun a h => by
    have hback : ρ (q3 a) (vec a) = v₀ := by
      change (ρ (q3 a) * ρ (q3 a)⁻¹) v₀ = v₀
      rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [h, map_zero] at hback
    exact hv₀_ne hback.symm
  have hvec_eig : ∀ a : (ZMod p)ˣ,
      A.HasEigenvector (q15 (k₀ * (a : ZMod p) ^ 2)) (vec a) := fun a => by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, hvec_ne a⟩
    calc
      A (vec a) = (ρ (q0 (1 : ZMod p)) * ρ (q3 a)⁻¹) v₀ := rfl
      _ = ρ (q0 (1 : ZMod p) * (q3 a)⁻¹) v₀ := by rw [← map_mul]
      _ = ρ ((q3 a)⁻¹ * q0 ((a : ZMod p) ^ 2)) v₀ := by rw [q12]
      _ = ρ (q3 a)⁻¹ (ρ (q0 ((a : ZMod p) ^ 2)) v₀) := by rw [map_mul, Module.End.mul_apply]
      _ = ρ (q3 a)⁻¹ ((A ^ ((a : ZMod p) ^ 2).val) v₀) := by
            rw [q7 ((a : ZMod p) ^ 2), map_pow]
      _ = ρ (q3 a)⁻¹ (((q15 k₀) ^ ((a : ZMod p) ^ 2).val) • v₀) := by rw [hv₀_pow]
      _ = q15 (k₀ * (a : ZMod p) ^ 2) • vec a := by
            rw [map_smul, q21]
  -- Count the distinct eigenvalues `{q15 (k₀ * a^2) | a ∈ (ZMod p)ˣ}`.
  let f : (ZMod p)ˣ → ZMod p := fun a => k₀ * (a : ZMod p) ^ 2
  let S_sq : Finset (ZMod p) := univ.image f
  have hcard_sq : (p - 1) / 2 ≤ S_sq.card := by
    have hfiber : ∀ y ∈ S_sq, (univ.filter (fun a : (ZMod p)ˣ => f a = y)).card ≤ 2 := by
      intro y hy
      rcases mem_image.mp hy with ⟨a₀, _, rfl⟩
      have hsub : univ.filter (fun a : (ZMod p)ˣ => f a = f a₀) ⊆ ({a₀, -a₀} : Finset _) := by
        intro a ha
        simp only [mem_filter, mem_univ, true_and, f] at ha
        have hsq : (a : ZMod p) ^ 2 = (a₀ : ZMod p) ^ 2 := mul_left_cancel₀ hk₀ ha
        have hmul0 : ((a : ZMod p) - (a₀ : ZMod p)) * ((a : ZMod p) + (a₀ : ZMod p)) = 0 := by
          linear_combination hsq
        rcases mul_eq_zero.mp hmul0 with hsub0 | hadd0
        · have : a = a₀ := Units.ext (sub_eq_zero.mp hsub0)
          simp [this]
        · have : a = -a₀ := Units.ext (eq_neg_of_add_eq_zero_left hadd0)
          simp [this]
      exact (card_le_card hsub).trans card_le_two
    have hsum_fibers :
        Fintype.card (ZMod p)ˣ = ∑ y ∈ S_sq, (univ.filter (fun a : (ZMod p)ˣ => f a = y)).card := by
      simpa [card_univ] using
        (card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod p)ˣ)) (t := S_sq)
          (f := f) (fun a _ => mem_image_of_mem f (mem_univ a)))
    have hle : p - 1 ≤ S_sq.card * 2 := by
      rw [← ZMod.card_units p, hsum_fibers]
      calc
        ∑ y ∈ S_sq, (univ.filter (fun a : (ZMod p)ˣ => f a = y)).card
            ≤ ∑ _y ∈ S_sq, 2 := sum_le_sum hfiber
        _ = S_sq.card * 2 := by simp
    exact Nat.div_le_of_le_mul (by omega)
  let μs : Finset ℂ := S_sq.image q15
  let μSet : Set ℂ := (μs : Set ℂ)
  have hcard_μs : (p - 1) / 2 ≤ μs.card := by
    rw [card_image_of_injective S_sq q22]
    exact hcard_sq
  have hex_a : ∀ μ : μSet, ∃ a : (ZMod p)ˣ, q15 (k₀ * (a : ZMod p) ^ 2) = μ.1 := by
    intro ⟨μ, hμ⟩
    have hμ' : μ ∈ μs := hμ
    rcases mem_image.mp hμ' with ⟨y, hy, rfl⟩
    rcases mem_image.mp hy with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  let xs : μSet → V := fun μ => vec (Classical.choose (hex_a μ))
  have hxs : ∀ μ : μSet, A.HasEigenvector μ.1 (xs μ) := fun μ => by
    have hspec := Classical.choose_spec (hex_a μ)
    simpa [xs, hspec] using hvec_eig (Classical.choose (hex_a μ))
  have hli : LinearIndependent ℂ xs := Module.End.eigenvectors_linearIndependent A μSet xs hxs
  calc
    (p - 1) / 2 ≤ μs.card := hcard_μs
    _ = Fintype.card μSet := (Fintype.card_coe μs).symm
    _ ≤ Module.finrank ℂ V := hli.fintype_card_le_finrank

end FrobeniusLowerBound

/- ### Part 2: Cardinality upper bound for `SL(2, ZMod p)` -/

private lemma card_sl2_le_cube (p : ℕ) [Fact p.Prime] :
    Fintype.card (SL(2, ZMod p)) ≤ p ^ 3 := by
  let φ : SL(2, ZMod p) → ZMod p × ZMod p × ZMod p := fun M =>
    if M.1 0 0 = 0 then (0, M.1 0 1, M.1 1 1) else (M.1 0 0, M.1 0 1, M.1 1 0)
  have hφ : Function.Injective φ := by
    intro M N hMN
    have hdetM : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
      rw [← det_fin_two]
      exact Matrix.SpecialLinearGroup.det_coe M
    have hdetN : N.1 0 0 * N.1 1 1 - N.1 0 1 * N.1 1 0 = 1 := by
      rw [← det_fin_two]
      exact Matrix.SpecialLinearGroup.det_coe N
    have h00 : M.1 0 0 = N.1 0 0 := by
      have h1 := congrArg Prod.fst hMN
      dsimp only [φ] at h1
      split_ifs at h1 with hM hN <;> simp_all
    by_cases hM : M.1 0 0 = 0
    · have hN : N.1 0 0 = 0 := h00.symm.trans hM
      simp only [φ, hM, hN, ↓reduceIte, Prod.mk.injEq] at hMN
      rcases hMN with ⟨_, h01, h11⟩
      rw [hM, zero_mul, zero_sub] at hdetM
      rw [hN, zero_mul, zero_sub] at hdetN
      have hb_ne : M.1 0 1 ≠ 0 := by
        intro hb0
        rw [hb0, zero_mul, neg_zero] at hdetM
        exact zero_ne_one hdetM
      have h10 : M.1 1 0 = N.1 1 0 := by
        apply mul_left_cancel₀ hb_ne
        rw [h01] at hdetM
        rw [h01]
        linear_combination hdetN - hdetM
      ext i j
      fin_cases i <;> fin_cases j <;> assumption
    · have hN : N.1 0 0 ≠ 0 := fun h => hM (h00.trans h)
      simp only [φ, hM, hN, ↓reduceIte, Prod.mk.injEq] at hMN
      rcases hMN with ⟨_, h01, h10⟩
      have h11 : M.1 1 1 = N.1 1 1 := by
        apply mul_left_cancel₀ hM
        rw [h00, h01, h10] at hdetM
        rw [h00]
        linear_combination hdetM - hdetN
      ext i j
      fin_cases i <;> fin_cases j <;> assumption
  calc
    Fintype.card (SL(2, ZMod p)) ≤ Fintype.card (ZMod p × ZMod p × ZMod p) :=
      Fintype.card_le_of_injective φ hφ
    _ = p ^ 3 := by
      simp [Fintype.card_prod, ZMod.card, pow_succ, mul_assoc]

/- ### Part 3: Gowers (2008) spectral mixing bound for product-free sets -/

section GowersMixing

private lemma q24 {G : Type} [Fintype G]
    (A : Matrix G G ℂ) (u v : G → ℂ) :
    (A *ᵥ u) ⬝ᵥ star v = u ⬝ᵥ star (Aᴴ *ᵥ v) := by
  simp only [dotProduct, mulVec, conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

private lemma gowers_productFree_bound {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (d : ℕ)
    (hrep : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : G →* Module.End ℂ V), (∃ g, ρ g ≠ 1) → d ≤ Module.finrank ℂ V)
    (S : Finset G) (hS : IsProductFree (S : Set G)) (hSne : S.Nonempty) :
    (d : ℝ) * (S.card : ℝ) ^ 3 ≤ (Fintype.card G : ℝ) ^ 3 := by
  set n : ℕ := Fintype.card G
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have : Nonempty G := ⟨hSne.choose⟩
  have hn_pos_nat : 0 < n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos_nat.ne'
  -- Adjacency matrix `R` for right multiplication by `S`, and projection `Q` orthogonal to `1`.
  let R : Matrix G G ℂ := of fun x y => if x⁻¹ * y ∈ S then 1 else 0
  let P₀ : Matrix G G ℂ := of fun _ _ => (n : ℂ)⁻¹
  let Q : Matrix G G ℂ := (1 : Matrix G G ℂ) - P₀
  let H : Matrix G G ℂ := Rᴴ * R
  let H' : Matrix G G ℂ := Q * H * Q
  let oneVec : G → ℂ := fun _ => 1
  -- Basic algebraic identities for `P₀`, `Q`, `R`, `H'`.
  have hP₀_herm : P₀.IsHermitian := by
    ext x y
    simp [P₀, conjTranspose_apply]
  have hQ_herm : Q.IsHermitian := isHermitian_one.sub hP₀_herm
  have hP₀_sq : P₀ * P₀ = P₀ := by
    ext x y
    simp only [P₀, mul_apply, of_apply, sum_const, card_univ,
      nsmul_eq_mul]
    change (n : ℂ) * ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) = (n : ℂ)⁻¹
    rw [← mul_assoc, mul_inv_cancel₀ hnC, one_mul]
  have hQ_sq : Q * Q = Q := by
    simp only [Q, mul_sub, sub_mul, mul_one, one_mul, hP₀_sq]
    abel
  have hH'_eq : H' = (R * Q)ᴴ * (R * Q) := by
    simp only [H', H, conjTranspose_mul, hQ_herm.eq, mul_assoc]
  have hH'_herm : H'.IsHermitian := by
    show H'ᴴ = H'
    rw [hH'_eq, conjTranspose_mul, conjTranspose_conjTranspose]
  have hP₀_one : P₀ *ᵥ oneVec = oneVec := by
    ext x
    simp only [P₀, oneVec, mulVec, dotProduct, of_apply, mul_one,
      sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hnC
  have hQ_one : Q *ᵥ oneVec = 0 := by
    simp [Q, sub_mulVec, hP₀_one]
  have hH'_one : H' *ᵥ oneVec = 0 := by
    simp [H', ← mulVec_mulVec, hQ_one]
  have hR_one : R *ᵥ oneVec = (S.card : ℂ) • oneVec := by
    ext x
    simp only [R, oneVec, mulVec, dotProduct, of_apply, mul_one, Pi.smul_apply,
      smul_eq_mul]
    calc
      ∑ y : G, (if x⁻¹ * y ∈ S then (1 : ℂ) else 0)
          = ∑ y : G, (if y ∈ S then (1 : ℂ) else 0) :=
            Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun _ => rfl
      _ = (S.card : ℂ) := by simp
  have hRstar_one : Rᴴ *ᵥ oneVec = (S.card : ℂ) • oneVec := by
    ext x
    simp only [R, oneVec, mulVec, dotProduct, conjTranspose_apply, of_apply,
      mul_one, Pi.smul_apply, smul_eq_mul]
    have hstar : ∀ y : G, star (if y⁻¹ * x ∈ S then (1 : ℂ) else 0) = if y⁻¹ * x ∈ S then 1 else 0 := by
      intro y; split_ifs <;> simp
    simp_rw [hstar]
    let e : G ≃ G :=
      { toFun := fun y => y⁻¹ * x
        invFun := fun s => x * s⁻¹
        left_inv := fun y => by group
        right_inv := fun s => by group }
    calc
      ∑ y : G, (if y⁻¹ * x ∈ S then (1 : ℂ) else 0)
          = ∑ s : G, (if s ∈ S then (1 : ℂ) else 0) :=
            Fintype.sum_equiv e _ _ fun _ => rfl
      _ = (S.card : ℂ) := by simp
  -- Left regular representation on `G → ℂ` commutes with `R`, `Rᴴ`, `P₀`, `Q`, and `H'`.
  let leftTrans : G →* Module.End ℂ (G → ℂ) :=
    { toFun := fun g =>
        { toFun := fun f x => f (g⁻¹ * x)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by ext f x; simp
      map_mul' := fun g₁ g₂ => by ext f x; simp [mul_assoc] }
  have hcomm_R : ∀ (g : G) (f : G → ℂ), R *ᵥ (leftTrans g f) = leftTrans g (R *ᵥ f) := by
    intro g f
    ext x
    simp only [R, leftTrans, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      mulVec, dotProduct, of_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun y => ?_
    simp [mul_assoc]
  have hcomm_Rstar : ∀ (g : G) (f : G → ℂ), Rᴴ *ᵥ (leftTrans g f) = leftTrans g (Rᴴ *ᵥ f) := by
    intro g f
    ext x
    simp only [R, leftTrans, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      mulVec, dotProduct, conjTranspose_apply, of_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun y => ?_
    simp [mul_assoc]
  have hcomm_P₀ : ∀ (g : G) (f : G → ℂ), P₀ *ᵥ (leftTrans g f) = leftTrans g (P₀ *ᵥ f) := by
    intro g f
    ext x
    simp only [P₀, leftTrans, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      mulVec, dotProduct, of_apply]
    exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun _ => rfl
  have hcomm_Q : ∀ (g : G) (f : G → ℂ), Q *ᵥ (leftTrans g f) = leftTrans g (Q *ᵥ f) := by
    intro g f
    simp only [Q, sub_mulVec, one_mulVec, hcomm_P₀, map_sub]
  have hcomm_H' : ∀ (g : G) (f : G → ℂ), H' *ᵥ (leftTrans g f) = leftTrans g (H' *ᵥ f) := by
    intro g f
    simp only [H', H, ← mulVec_mulVec, hcomm_Q, hcomm_R, hcomm_Rstar]
  -- Trace of `H'`: `tr(H') = n * |S| - |S|^2`.
  have hH_trace : H.trace = (n : ℂ) * (S.card : ℂ) := by
    simp only [H, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, R,
      Matrix.of_apply]
    have hdiag : ∀ x : G, ∑ y : G, star (if y⁻¹ * x ∈ S then (1 : ℂ) else 0) *
        (if y⁻¹ * x ∈ S then (1 : ℂ) else 0) = (S.card : ℂ) := fun x => by
      have hterm : ∀ y : G, star (if y⁻¹ * x ∈ S then (1 : ℂ) else 0) *
          (if y⁻¹ * x ∈ S then (1 : ℂ) else 0) = if y⁻¹ * x ∈ S then (1 : ℂ) else 0 := by
        intro y; split_ifs <;> simp
      simp_rw [hterm]
      let e : G ≃ G :=
        { toFun := fun y => y⁻¹ * x
          invFun := fun s => x * s⁻¹
          left_inv := fun y => by group
          right_inv := fun s => by group }
      calc
        ∑ y : G, (if y⁻¹ * x ∈ S then (1 : ℂ) else 0)
            = ∑ s : G, (if s ∈ S then (1 : ℂ) else 0) :=
              Fintype.sum_equiv e _ _ fun _ => rfl
        _ = (S.card : ℂ) := by simp
    simp_rw [hdiag]
    simp [n]
  have hP₀H_trace : (P₀ * H).trace = (S.card : ℂ) ^ 2 := by
    have hH_col : ∀ x : G, ∑ y : G, H y x = (S.card : ℂ) ^ 2 := fun x => by
      calc
        ∑ y : G, H y x = ∑ y : G, ∑ z : G, Rᴴ y z * R z x := by
          simp [H, mul_apply]
        _ = ∑ z : G, (∑ y : G, Rᴴ y z) * R z x := by
          rw [sum_comm]
          refine sum_congr rfl fun z _ => by rw [sum_mul]
        _ = ∑ z : G, (S.card : ℂ) * R z x := by
          refine sum_congr rfl fun z _ => ?_
          congr 1
          simp only [R, conjTranspose_apply, of_apply]
          have hst : ∀ y : G, star (if z⁻¹ * y ∈ S then (1 : ℂ) else 0) =
              if z⁻¹ * y ∈ S then (1 : ℂ) else 0 := by
            intro y; split_ifs <;> simp
          simp_rw [hst]
          calc
            ∑ y : G, (if z⁻¹ * y ∈ S then (1 : ℂ) else 0)
                = ∑ s : G, (if s ∈ S then (1 : ℂ) else 0) :=
                  Fintype.sum_equiv (Equiv.mulLeft z⁻¹) _ _ fun _ => rfl
            _ = (S.card : ℂ) := by simp
        _ = (S.card : ℂ) * ∑ z : G, R z x := by rw [← mul_sum]
        _ = (S.card : ℂ) * (S.card : ℂ) := by
          congr 1
          simp only [R, of_apply]
          let e : G ≃ G :=
            { toFun := fun z => z⁻¹ * x
              invFun := fun s => x * s⁻¹
              left_inv := fun z => by group
              right_inv := fun s => by group }
          calc
            ∑ z : G, (if z⁻¹ * x ∈ S then (1 : ℂ) else 0)
                = ∑ s : G, (if s ∈ S then (1 : ℂ) else 0) :=
                  Fintype.sum_equiv e _ _ fun _ => rfl
            _ = (S.card : ℂ) := by simp
        _ = (S.card : ℂ) ^ 2 := by ring
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P₀, Matrix.of_apply, ← Finset.mul_sum]
    simp_rw [hH_col]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    change (n : ℂ)⁻¹ * ((n : ℂ) * (S.card : ℂ) ^ 2) = (S.card : ℂ) ^ 2
    rw [← mul_assoc, inv_mul_cancel₀ hnC, one_mul]
  have hH'_trace : H'.trace = (n : ℂ) * (S.card : ℂ) - (S.card : ℂ) ^ 2 := by
    calc
      H'.trace = ((Q * H) * Q).trace := rfl
      _ = (Q * (Q * H)).trace := trace_mul_comm (Q * H) Q
      _ = ((Q * Q) * H).trace := by rw [mul_assoc]
      _ = (Q * H).trace := by rw [hQ_sq]
      _ = (H - P₀ * H).trace := by simp [Q, sub_mul]
      _ = H.trace - (P₀ * H).trace := trace_sub H (P₀ * H)
      _ = (n : ℂ) * (S.card : ℂ) - (S.card : ℂ) ^ 2 := by rw [hH_trace, hP₀H_trace]
  -- Spectral decomposition of `H'`.
  let b : OrthonormalBasis G ℂ (EuclideanSpace ℂ G) := hH'_herm.eigenvectorBasis
  let μ : G → ℝ := hH'_herm.eigenvalues
  have hinner_RQ : ∀ v : EuclideanSpace ℂ G,
      inner ℂ v (WithLp.toLp 2 (H' *ᵥ v.ofLp)) =
        inner ℂ (WithLp.toLp 2 ((R * Q) *ᵥ v.ofLp)) (WithLp.toLp 2 ((R * Q) *ᵥ v.ofLp)) := by
    intro v
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (H' *ᵥ v.ofLp) ⬝ᵥ star v.ofLp =
      ((R * Q) *ᵥ v.ofLp) ⬝ᵥ star ((R * Q) *ᵥ v.ofLp)
    rw [q24 (R * Q) v.ofLp ((R * Q) *ᵥ v.ofLp),
      mulVec_mulVec, ← hH'_eq, q24 H' v.ofLp v.ofLp, hH'_herm.eq]
  have hμ_nonneg : ∀ i : G, 0 ≤ μ i := fun i => by
    have heig : WithLp.toLp 2 (H' *ᵥ (b i).ofLp) = (μ i : ℂ) • b i := by
      ext x
      have hx := congrFun (hH'_herm.mulVec_eigenvectorBasis i) x
      simpa [μ, b, Complex.real_smul] using hx
    have hinner_i : (inner ℂ (b i) (WithLp.toLp 2 (H' *ᵥ (b i).ofLp))).re = μ i := by
      rw [heig, inner_smul_right]
      have hself : inner ℂ (b i) (b i) = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
        simp
      rw [hself, mul_one, Complex.ofReal_re]
    have hnorm_i : (inner ℂ (b i) (WithLp.toLp 2 (H' *ᵥ (b i).ofLp))).re =
        ‖WithLp.toLp 2 ((R * Q) *ᵥ (b i).ofLp)‖ ^ 2 := by
      rw [hinner_RQ (b i)]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← hinner_i, hnorm_i]
    exact sq_nonneg _
  have hsum_μ : ∑ i : G, μ i ≤ (n : ℝ) * (S.card : ℝ) := by
    have htrC : H'.trace = ∑ i : G, (μ i : ℂ) := hH'_herm.trace_eq_sum_eigenvalues
    have htrR : ∑ i : G, μ i = (H'.trace).re := by
      rw [htrC, Complex.re_sum]
      simp
    rw [htrR, hH'_trace]
    have hre : ((n : ℂ) * (S.card : ℂ) - (S.card : ℂ) ^ 2).re =
        (n : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2 := by
      have hcast : ((n : ℂ) * (S.card : ℂ) - (S.card : ℂ) ^ 2) =
          (((n : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hre]
    nlinarith
  rcases exists_max_image univ μ univ_nonempty with ⟨i₀, _, hi₀_max⟩
  set lam : ℝ := μ i₀
  have hμ_le_lam : ∀ i : G, μ i ≤ lam := fun i => hi₀_max i (mem_univ i)
  -- Action of `H'` in the eigenbasis `b`.
  have hrepr_H' : ∀ (v : EuclideanSpace ℂ G) (i : G),
      (b.repr (WithLp.toLp 2 (H' *ᵥ v.ofLp))).ofLp i = (μ i : ℂ) * (b.repr v).ofLp i := by
    intro v i
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (H' *ᵥ v.ofLp) ⬝ᵥ star (b i).ofLp = (μ i : ℂ) * (v.ofLp ⬝ᵥ star (b i).ofLp)
    rw [q24, hH'_herm.eq, hH'_herm.mulVec_eigenvectorBasis i]
    simp only [star_smul, star_trivial, dotProduct_smul, Complex.real_smul]
    rfl
  -- Rayleigh quotient bound: `‖R *ᵥ (Q *ᵥ v)‖^2 ≤ lam * ‖v‖^2`.
  have hRayleigh : ∀ v : EuclideanSpace ℂ G,
      ‖WithLp.toLp 2 ((R * Q) *ᵥ v.ofLp)‖ ^ 2 ≤ lam * ‖v‖ ^ 2 := by
    intro v
    have hnorm_RQ :
        ‖WithLp.toLp 2 ((R * Q) *ᵥ v.ofLp)‖ ^ 2 =
          (inner ℂ v (WithLp.toLp 2 (H' *ᵥ v.ofLp))).re := by
      rw [hinner_RQ v]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [hnorm_RQ, ← b.repr.inner_map_map, PiLp.inner_apply]
    simp_rw [hrepr_H']
    rw [Complex.re_sum]
    have hterm_re : ∀ i : G,
        (inner ℂ ((b.repr v).ofLp i) ((μ i : ℂ) * (b.repr v).ofLp i)).re =
          μ i * ‖(b.repr v).ofLp i‖ ^ 2 := fun i => by
      rw [RCLike.inner_apply]
      have hmul : ((μ i : ℂ) * (b.repr v).ofLp i) * (starRingEnd ℂ) ((b.repr v).ofLp i) =
          ((μ i * ‖(b.repr v).ofLp i‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
      rw [hmul, Complex.ofReal_re]
    simp_rw [hterm_re]
    have hnorm_v : ‖v‖ ^ 2 = ∑ i : G, ‖(b.repr v).ofLp i‖ ^ 2 := by
      rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    rw [hnorm_v, mul_sum]
    refine sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (hμ_le_lam i) (sq_nonneg _)
  -- Decompose indicator `indS = f₀ + (|S|/n) • 1` and apply product-freeness.
  let indS : G → ℂ := fun x => if x ∈ S then 1 else 0
  let f₀ : G → ℂ := Q *ᵥ indS
  have hQf₀ : Q *ᵥ f₀ = f₀ := by
    simp only [f₀, mulVec_mulVec, hQ_sq]
  have hP₀_indS : P₀ *ᵥ indS = ((S.card : ℂ) / (n : ℂ)) • oneVec := by
    ext x
    simp only [P₀, indS, oneVec, mulVec, dotProduct, of_apply, Pi.smul_apply,
      smul_eq_mul, mul_one, ← mul_sum]
    have hsumS : ∑ y : G, (if y ∈ S then (1 : ℂ) else 0) = (S.card : ℂ) := by simp
    rw [hsumS, div_eq_inv_mul]
  have hindS_decomp : indS = f₀ + ((S.card : ℂ) / (n : ℂ)) • oneVec := by
    have h1 : f₀ = indS - P₀ *ᵥ indS := by simp [f₀, Q, sub_mulVec]
    rw [h1, hP₀_indS, sub_add_cancel]
  have hindS_dot_self : indS ⬝ᵥ star indS = (S.card : ℂ) := by
    simp only [dotProduct, indS, Pi.star_apply]
    have hterm : ∀ x : G, (if x ∈ S then (1 : ℂ) else 0) * star (if x ∈ S then (1 : ℂ) else 0) =
        if x ∈ S then (1 : ℂ) else 0 := by
      intro x; split_ifs <;> simp
    simp_rw [hterm]
    simp
  have hindS_dot_one : indS ⬝ᵥ star oneVec = (S.card : ℂ) := by
    simp [dotProduct, indS, oneVec]
  have hf₀_dot_one : f₀ ⬝ᵥ star oneVec = 0 := by
    simp only [f₀, q24, hQ_herm.eq, hQ_one, star_zero, dotProduct_zero]
  have hone_dot_f₀ : oneVec ⬝ᵥ star f₀ = 0 := by
    have h : star (f₀ ⬝ᵥ star oneVec) = 0 := by rw [hf₀_dot_one, star_zero]
    simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, mul_comm] using h
  have hf₀_norm_sq : ‖WithLp.toLp 2 f₀‖ ^ 2 ≤ (S.card : ℝ) := by
    have hnorm : ‖WithLp.toLp 2 f₀‖ ^ 2 = (f₀ ⬝ᵥ star f₀).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct]
      rfl
    have hdot : f₀ ⬝ᵥ star f₀ = (S.card : ℂ) - (S.card : ℂ) ^ 2 / (n : ℂ) := by
      calc
        f₀ ⬝ᵥ star f₀ = (Q *ᵥ indS) ⬝ᵥ star (Q *ᵥ indS) := rfl
        _ = indS ⬝ᵥ star (Qᴴ *ᵥ (Q *ᵥ indS)) := q24 Q indS (Q *ᵥ indS)
        _ = indS ⬝ᵥ star (Q *ᵥ indS) := by rw [hQ_herm.eq, mulVec_mulVec, hQ_sq]
        _ = indS ⬝ᵥ star (indS - ((S.card : ℂ) / (n : ℂ)) • oneVec) := by
              simp [Q, sub_mulVec, hP₀_indS]
        _ = indS ⬝ᵥ star indS - ((S.card : ℂ) / (n : ℂ)) * (indS ⬝ᵥ star oneVec) := by
              simp only [star_sub, dotProduct_sub, star_smul, dotProduct_smul, smul_eq_mul]
              have hsc : star ((S.card : ℂ) / (n : ℂ)) = (S.card : ℂ) / (n : ℂ) := by simp
              rw [hsc]
        _ = (S.card : ℂ) - (S.card : ℂ) ^ 2 / (n : ℂ) := by
              rw [hindS_dot_self, hindS_dot_one]; ring
    rw [hnorm, hdot]
    have hre : ((S.card : ℂ) - (S.card : ℂ) ^ 2 / (n : ℂ)).re =
        (S.card : ℝ) - (S.card : ℝ) ^ 2 / (n : ℝ) := by
      have hcast : ((S.card : ℂ) - (S.card : ℂ) ^ 2 / (n : ℂ)) =
          (((S.card : ℝ) - (S.card : ℝ) ^ 2 / (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hre]
    have hdiv : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 / (n : ℝ) := div_nonneg (sq_nonneg _) hn_pos.le
    linarith
  -- Product-freeness gives `(R *ᵥ indS) ⬝ᵥ star indS = 0`.
  have hprod_free : (R *ᵥ indS) ⬝ᵥ star indS = 0 := by
    simp only [dotProduct, mulVec, R, indS, of_apply, Pi.star_apply]
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte, star_one, mul_one]
      refine sum_eq_zero fun y _ => ?_
      by_cases hxy : x⁻¹ * y ∈ S
      · by_cases hy : y ∈ S
        · exfalso
          have hmem : y ∈ (S : Set G) * (S : Set G) := by
            refine Set.mem_mul.mpr ⟨x, hx, x⁻¹ * y, hxy, ?_⟩
            group
          exact Set.disjoint_left.mp hS hmem hy
        · simp [hxy, hy]
      · simp [hxy]
    · simp [hx]
  -- Extract `-(|S|^3 / n) = (R *ᵥ f₀) ⬝ᵥ star f₀`.
  have hcross : (R *ᵥ f₀) ⬝ᵥ star f₀ = -((S.card : ℂ) ^ 3 / (n : ℂ)) := by
    set c : ℂ := (S.card : ℂ) / (n : ℂ)
    have hc_star : star c = c := by simp [c]
    have hR_one_dot : (R *ᵥ oneVec) ⬝ᵥ star f₀ = 0 := by
      rw [hR_one, smul_dotProduct, smul_eq_mul, hone_dot_f₀, mul_zero]
    have hRf₀_one : (R *ᵥ f₀) ⬝ᵥ star oneVec = 0 := by
      rw [q24, hRstar_one, star_smul, dotProduct_smul, smul_eq_mul,
        hf₀_dot_one, mul_zero]
    have hone_dot_one : oneVec ⬝ᵥ star oneVec = (n : ℂ) := by
      simp [dotProduct, oneVec, n]
    have hR_const : (R *ᵥ (c • oneVec)) ⬝ᵥ star (c • oneVec) = (S.card : ℂ) ^ 3 / (n : ℂ) := by
      rw [mulVec_smul, hR_one, smul_smul, star_smul, hc_star, smul_dotProduct,
        dotProduct_smul, hone_dot_one, smul_eq_mul, smul_eq_mul]
      simp only [c]
      field_simp [hnC]
    have hexp : (R *ᵥ indS) ⬝ᵥ star indS =
        (R *ᵥ f₀) ⬝ᵥ star f₀ + (S.card : ℂ) ^ 3 / (n : ℂ) := by
      conv_lhs => rw [hindS_decomp]
      rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add, hR_const,
        mulVec_smul, smul_dotProduct, hR_one_dot, smul_zero,
        star_smul, dotProduct_smul, hRf₀_one, smul_zero]
      ring
    rw [hprod_free] at hexp
    linear_combination -hexp
  -- Apply Cauchy-Schwarz + Rayleigh quotient bound.
  have hCS_bound : (S.card : ℝ) ^ 6 / (n : ℝ) ^ 2 ≤ lam * (S.card : ℝ) ^ 2 := by
    have hinner_norm :
        ‖inner ℂ (WithLp.toLp 2 f₀) (WithLp.toLp 2 (R *ᵥ f₀))‖ = (S.card : ℝ) ^ 3 / (n : ℝ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change ‖(R *ᵥ f₀) ⬝ᵥ star f₀‖ = (S.card : ℝ) ^ 3 / (n : ℝ)
      rw [hcross, norm_neg, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    have hcs : (S.card : ℝ) ^ 3 / (n : ℝ) ≤
        ‖WithLp.toLp 2 f₀‖ * ‖WithLp.toLp 2 (R *ᵥ f₀)‖ := by
      rw [← hinner_norm]
      exact norm_inner_le_norm (WithLp.toLp 2 f₀) (WithLp.toLp 2 (R *ᵥ f₀))
    have hsq : ((S.card : ℝ) ^ 3 / (n : ℝ)) ^ 2 ≤
        ‖WithLp.toLp 2 f₀‖ ^ 2 * ‖WithLp.toLp 2 (R *ᵥ f₀)‖ ^ 2 := by
      have hnonneg : (0 : ℝ) ≤ (S.card : ℝ) ^ 3 / (n : ℝ) :=
        div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) hn_pos.le
      calc
        ((S.card : ℝ) ^ 3 / (n : ℝ)) ^ 2
            ≤ (‖WithLp.toLp 2 f₀‖ * ‖WithLp.toLp 2 (R *ᵥ f₀)‖) ^ 2 :=
              pow_le_pow_left₀ hnonneg hcs 2
        _ = ‖WithLp.toLp 2 f₀‖ ^ 2 * ‖WithLp.toLp 2 (R *ᵥ f₀)‖ ^ 2 := by ring
    have hRf₀_norm : ‖WithLp.toLp 2 (R *ᵥ f₀)‖ ^ 2 ≤ lam * ‖WithLp.toLp 2 f₀‖ ^ 2 := by
      have hRQ : (R * Q) *ᵥ f₀ = R *ᵥ f₀ := by rw [← mulVec_mulVec, hQf₀]
      simpa [hRQ] using hRayleigh (WithLp.toLp 2 f₀)
    have hlam_nonneg : 0 ≤ lam := hμ_nonneg i₀
    calc
      (S.card : ℝ) ^ 6 / (n : ℝ) ^ 2 = ((S.card : ℝ) ^ 3 / (n : ℝ)) ^ 2 := by ring
      _ ≤ ‖WithLp.toLp 2 f₀‖ ^ 2 * ‖WithLp.toLp 2 (R *ᵥ f₀)‖ ^ 2 := hsq
      _ ≤ ‖WithLp.toLp 2 f₀‖ ^ 2 * (lam * ‖WithLp.toLp 2 f₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hRf₀_norm (sq_nonneg _)
      _ = lam * (‖WithLp.toLp 2 f₀‖ ^ 2) ^ 2 := by ring
      _ ≤ lam * (S.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hf₀_norm_sq 2) hlam_nonneg
  have hlam_pos : 0 < lam := by
    by_contra hle
    push Not at hle
    have h1 : lam * (S.card : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
    have h2 : (0 : ℝ) < (S.card : ℝ) ^ 6 / (n : ℝ) ^ 2 :=
      div_pos (pow_pos hSpos 6) (pow_pos hn_pos 2)
    linarith
  -- Construct the nontrivial representation of `G` on the `lam`-eigenspace `Vlam` of `H'`.
  let Vlam : Submodule ℂ (G → ℂ) := LinearMap.ker (H'.mulVecLin - (lam : ℂ) • LinearMap.id)
  have hmem_Vlam : ∀ v : G → ℂ, v ∈ Vlam ↔ H' *ᵥ v = (lam : ℂ) • v := fun v => by
    simp [Vlam, LinearMap.mem_ker, sub_eq_zero]
  have hVlam_inv : ∀ g : G, ∀ v ∈ Vlam, leftTrans g v ∈ Vlam := by
    intro g v hv
    rw [hmem_Vlam] at hv ⊢
    rw [hcomm_H', hv, map_smul]
  let ρ : G →* Module.End ℂ Vlam :=
    { toFun := fun g => (leftTrans g).restrict (hVlam_inv g)
      map_one' := by
        ext ⟨v, hv⟩
        simp [leftTrans]
      map_mul' := fun g₁ g₂ => by
        ext ⟨v, hv⟩
        simp [leftTrans, mul_assoc] }
  have hρ_nontriv : ∃ g : G, ρ g ≠ 1 := by
    by_contra hall
    push Not at hall
    have hvmax_mem : (b i₀).ofLp ∈ Vlam := by
      rw [hmem_Vlam]
      have h := hH'_herm.mulVec_eigenvectorBasis i₀
      ext x
      have hx := congrFun h x
      simpa [b, lam, μ, Complex.real_smul] using hx
    have hvmax_ne : (b i₀).ofLp ≠ 0 := by
      intro h0
      have hnorm1 : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
      have hb0 : b i₀ = 0 := by
        ext x
        exact congrFun h0 x
      rw [hb0, norm_zero] at hnorm1
      norm_num at hnorm1
    have hconst : ∀ g : G, (b i₀).ofLp g = (b i₀).ofLp 1 := fun g => by
      have hg := congrArg (fun T : Module.End ℂ Vlam => (T ⟨(b i₀).ofLp, hvmax_mem⟩).1 1) (hall g⁻¹)
      simpa [ρ, leftTrans] using hg
    have hv_eq : (b i₀).ofLp = ((b i₀).ofLp 1) • oneVec := by
      ext g
      simp [oneVec, hconst g]
    have hzero : (lam : ℂ) • (b i₀).ofLp = 0 := by
      rw [← (hmem_Vlam _).mp hvmax_mem, hv_eq, mulVec_smul, hH'_one, smul_zero]
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    exact hvmax_ne ((smul_eq_zero.mp hzero).resolve_left hlamC)
  have hd_le_dim : d ≤ Module.finrank ℂ Vlam := hrep Vlam ρ hρ_nontriv
  -- Upper bound `Module.finrank ℂ Vlam` by the multiplicity of `lam` among `μ`.
  let Ilam : Finset G := univ.filter (fun i => μ i = lam)
  have hdim_le_mult : Module.finrank ℂ Vlam ≤ Ilam.card := by
    let gens : Set (G → ℂ) := (Ilam.image (fun i => (b i).ofLp) : Finset (G → ℂ))
    have hle_span : Vlam ≤ Submodule.span ℂ gens := by
      intro v hv
      have hv_eq : H' *ᵥ v = (lam : ℂ) • v := (hmem_Vlam v).mp hv
      let ve : EuclideanSpace ℂ G := WithLp.toLp 2 v
      have hcoeff0 : ∀ i : G, μ i ≠ lam → (b.repr ve).ofLp i = 0 := by
        intro i hi
        have h1 : (b.repr (WithLp.toLp 2 (H' *ᵥ ve.ofLp))).ofLp i = (μ i : ℂ) * (b.repr ve).ofLp i :=
          hrepr_H' ve i
        have h2 : (b.repr (WithLp.toLp 2 (H' *ᵥ ve.ofLp))).ofLp i = (lam : ℂ) * (b.repr ve).ofLp i := by
          have hto : WithLp.toLp 2 (H' *ᵥ ve.ofLp) = (lam : ℂ) • ve := by
            ext x
            exact congrFun hv_eq x
          rw [hto, map_smul]
          rfl
        have hdiff : ((μ i : ℂ) - (lam : ℂ)) * (b.repr ve).ofLp i = 0 := by
          linear_combination h1.symm.trans h2
        have hne : (μ i : ℂ) - (lam : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (fun h => hi (Complex.ofReal_injective h))
        exact (mul_eq_zero.mp hdiff).resolve_left hne
      have hv_sum : v = ∑ i ∈ Ilam, (b.repr ve).ofLp i • (b i).ofLp := by
        have hrepr_sum : (∑ i : G, (b.repr ve).ofLp i • b i).ofLp = ve.ofLp :=
          congrArg WithLp.ofLp (b.sum_repr ve)
        rw [WithLp.ofLp_sum] at hrepr_sum
        simp_rw [WithLp.ofLp_smul] at hrepr_sum
        change ve.ofLp = ∑ i ∈ Ilam, (b.repr ve).ofLp i • (b i).ofLp
        rw [← hrepr_sum]
        symm
        refine sum_subset (filter_subset _ _) fun i _ hi => ?_
        have hne : μ i ≠ lam := by
          simpa [Ilam] using hi
        simp [hcoeff0 i hne]
      rw [hv_sum]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _ hi))
    calc
      Module.finrank ℂ Vlam ≤ Module.finrank ℂ (Submodule.span ℂ gens) :=
        Submodule.finrank_mono hle_span
      _ ≤ gens.toFinset.card := finrank_span_le_card gens
      _ = (Ilam.image (fun i => (b i).ofLp)).card := by simp [gens]
      _ ≤ Ilam.card := card_image_le
  -- Combine `d * lam ≤ n * |S|` with `|S|^6 / n^2 ≤ lam * |S|^2`.
  have hdlam : (d : ℝ) * lam ≤ (n : ℝ) * (S.card : ℝ) := by
    have h1 : (d : ℝ) * lam ≤ (Ilam.card : ℝ) * lam :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd_le_dim.trans hdim_le_mult)) hlam_pos.le
    have h2 : (Ilam.card : ℝ) * lam = ∑ i ∈ Ilam, μ i := by
      have hcongr : ∑ i ∈ Ilam, μ i = ∑ _i ∈ Ilam, lam :=
        sum_congr rfl fun i hi => (mem_filter.mp hi).2
      rw [hcongr, sum_const, nsmul_eq_mul]
    have h3 : ∑ i ∈ Ilam, μ i ≤ ∑ i : G, μ i :=
      sum_le_univ_sum_of_nonneg hμ_nonneg
    linarith
  have hd_mul : (d : ℝ) * ((S.card : ℝ) ^ 6 / (n : ℝ) ^ 2) ≤ (n : ℝ) * (S.card : ℝ) ^ 3 := by
    calc
      (d : ℝ) * ((S.card : ℝ) ^ 6 / (n : ℝ) ^ 2)
          ≤ (d : ℝ) * (lam * (S.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hCS_bound (Nat.cast_nonneg d)
      _ = ((d : ℝ) * lam) * (S.card : ℝ) ^ 2 := by ring
      _ ≤ ((n : ℝ) * (S.card : ℝ)) * (S.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hdlam (sq_nonneg _)
      _ = (n : ℝ) * (S.card : ℝ) ^ 3 := by ring
  have hclear : (d : ℝ) * (S.card : ℝ) ^ 6 ≤ (n : ℝ) ^ 3 * (S.card : ℝ) ^ 3 := by
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn_pos 2
    have hmul := mul_le_mul_of_nonneg_right hd_mul hn2.le
    have hlhs : (d : ℝ) * ((S.card : ℝ) ^ 6 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 =
        (d : ℝ) * (S.card : ℝ) ^ 6 := by
      rw [mul_assoc, div_mul_cancel₀ _ hn2.ne']
    linarith
  have hS3 : (0 : ℝ) < (S.card : ℝ) ^ 3 := pow_pos hSpos 3
  nlinarith

end GowersMixing

end Green5GowersSL2

/-- Solution to `Green5.green_5.variants.gowers_sl_two` (Gowers 2008). -/
theorem soft_gowers : ∃ C > (0:ℝ), ∀ (p : ℕ) [Fact p.Prime], ∀ S : Finset (SL(2,ZMod p)),
    IsProductFree (S : Set (SL(2,ZMod p))) →
      (S.card : ℝ) ≤ C * (Fintype.card (SL(2,ZMod p)) : ℝ) ^ ((8 : ℝ) / 9) := by
  refine ⟨3, by norm_num, ?_⟩
  intro p _ S hS
  set n : ℕ := Fintype.card (SL(2, ZMod p))
  have hn_pos_nat : 0 < n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hpow9 : (3 * (n : ℝ) ^ ((8 : ℝ) / 9)) ^ (9 : ℕ) = (3 : ℝ) ^ (9 : ℕ) * (n : ℝ) ^ (8 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((8 : ℝ) / 9)),
      ← Real.rpow_mul hn_pos.le]
    norm_num
  have hle_of_pow9 : (S.card : ℝ) ^ (9 : ℕ) ≤ (3 : ℝ) ^ (9 : ℕ) * (n : ℝ) ^ (8 : ℕ) →
      (S.card : ℝ) ≤ 3 * (n : ℝ) ^ ((8 : ℝ) / 9) := fun h => by
    apply le_of_pow_le_pow_left₀ (by norm_num : (9 : ℕ) ≠ 0) (by positivity)
    rw [hpow9]
    exact h
  have hn_le_p3 : n ≤ p ^ 3 := Green5GowersSL2.card_sl2_le_cube p
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp only [card_empty, Nat.cast_zero]
    positivity
  · by_cases hp2 : p = 2
    · apply hle_of_pow9
      have hS_le_n : (S.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (card_le_univ S)
      have hn_le_8 : (n : ℝ) ≤ 8 := by
        have : n ≤ 8 := by simpa [hp2] using hn_le_p3
        exact_mod_cast this
      calc
        (S.card : ℝ) ^ (9 : ℕ) ≤ (n : ℝ) ^ (9 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hS_le_n 9
        _ = (n : ℝ) * (n : ℝ) ^ (8 : ℕ) := by ring
        _ ≤ 8 * (n : ℝ) ^ (8 : ℕ) := mul_le_mul_of_nonneg_right hn_le_8 (by positivity)
        _ ≤ (3 : ℝ) ^ (9 : ℕ) * (n : ℝ) ^ (8 : ℕ) := by
          have : (8 : ℝ) ≤ (3 : ℝ) ^ (9 : ℕ) := by norm_num
          exact mul_le_mul_of_nonneg_right this (by positivity)
    · apply hle_of_pow9
      have hp_prime : p.Prime := Fact.out
      have hp_odd : p % 2 = 1 := by
        rcases hp_prime.eq_two_or_odd with rfl | hodd
        · exact absurd rfl hp2
        · exact hodd
      have hp_ge3 : 3 ≤ p := by
        have := hp_prime.two_le
        omega
      set d : ℕ := (p - 1) / 2
      have hp_le_3d : p ≤ 3 * d := by omega
      have hn_le_27d3 : (n : ℝ) ≤ 27 * (d : ℝ) ^ 3 := by
        have hnat : n ≤ 27 * d ^ 3 := by
          calc
            n ≤ p ^ 3 := hn_le_p3
            _ ≤ (3 * d) ^ 3 := Nat.pow_le_pow_left hp_le_3d 3
            _ = 27 * d ^ 3 := by ring
        exact_mod_cast hnat
      have hmix : (d : ℝ) * (S.card : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 :=
        Green5GowersSL2.gowers_productFree_bound d
          (fun V _ _ _ ρ hnt => Green5GowersSL2.frobenius_sl2_dim_lower_bound ρ hnt)
          S hS hSne
      have hcube : (d : ℝ) ^ 3 * (S.card : ℝ) ^ 9 ≤ (n : ℝ) ^ 9 := by
        have h1 : ((d : ℝ) * (S.card : ℝ) ^ 3) ^ 3 ≤ ((n : ℝ) ^ 3) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hmix 3
        linarith
      have hmul_n : (n : ℝ) * (S.card : ℝ) ^ 9 ≤ 27 * (n : ℝ) ^ 9 := by
        calc
          (n : ℝ) * (S.card : ℝ) ^ 9 ≤ (27 * (d : ℝ) ^ 3) * (S.card : ℝ) ^ 9 :=
            mul_le_mul_of_nonneg_right hn_le_27d3 (by positivity)
          _ = 27 * ((d : ℝ) ^ 3 * (S.card : ℝ) ^ 9) := by ring
          _ ≤ 27 * (n : ℝ) ^ 9 := by linarith
      have hS9_le_27 : (S.card : ℝ) ^ 9 ≤ 27 * (n : ℝ) ^ 8 := by
        have : (n : ℝ) * (S.card : ℝ) ^ 9 ≤ (n : ℝ) * (27 * (n : ℝ) ^ 8) := by
          linarith
        exact le_of_mul_le_mul_left this hn_pos
      have h27 : (27 : ℝ) ≤ (3 : ℝ) ^ (9 : ℕ) := by norm_num
      calc
        (S.card : ℝ) ^ (9 : ℕ) ≤ 27 * (n : ℝ) ^ (8 : ℕ) := hS9_le_27
        _ ≤ (3 : ℝ) ^ (9 : ℕ) * (n : ℝ) ^ (8 : ℕ) :=
          mul_le_mul_of_nonneg_right h27 (by positivity)
end

/- A square-root guarantee directly from the sampling inequality,
and an exponent obstruction from SL₂. -/

namespace SoftTriples
open Finset Filter
open scoped MatrixGroups

def achievable : Set ℝ := {a : ℝ | ∃ c > (0:ℝ), ∀ (G : Type) [Group G] [Fintype G],
  Nontrivial G → ∃ S : Finset G, IsProductFree (S : Set G) ∧
    c * (Fintype.card G : ℝ)^a ≤ (S.card:ℝ)}

lemma root_bound (G : Type) [Group G] [Fintype G] [Nontrivial G] :
    (1/64:ℝ) * (Fintype.card G:ℝ)^((1:ℝ)/2) ≤ maximumSize G := by
  classical
  let n := Fintype.card G
  let q := 4 * (n.sqrt+1)
  have hn : 2 ≤ n := Fintype.one_lt_card
  have hq : 4 ≤ q := by unfold q;omega
  have hx : 16 * n ≤ q^2 := by unfold q;nlinarith [Nat.lt_succ_sqrt n]
  let : NeZero q := ⟨by omega⟩
  have hh := sampling (univ : Finset G) q
  rw [card_univ] at hh
  have hu : (hits (· * ·) (univ : Finset G)).card ≤ n^2 := by
    simpa [Fintype.card_prod,pow_two,n] using card_le_univ (hits (· * ·) (univ : Finset G))
  have hy : n ≤ 8 * q * maximumSize G := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q^2 by positivity)
    change q^2 * n ≤ q^3 * maximumSize G + q^2 + q*n + _ at hh
    nlinarith only [hu,hh,Nat.mul_le_mul_left (q^2) hn,Nat.mul_le_mul_left (q*n) hq,
      Nat.mul_le_mul_left n hx,Nat.zero_le (q^3 * maximumSize G)]
  have hroot : (1:ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hroot' : (n.sqrt:ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity),pow_two]
    exact_mod_cast Nat.sqrt_le n
  have hqr : (q:ℝ) ≤ 8 * Real.sqrt n := by
    unfold q;push_cast;linarith
  have hr : (n:ℝ) ≤ 8 * q * (maximumSize G:ℝ) := by exact_mod_cast hy
  rw [← Real.sqrt_eq_rpow]
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt n by linarith)
  change Real.sqrt n * (1/64 * Real.sqrt n) ≤ _
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hqr (Nat.cast_nonneg (α:=ℝ) (maximumSize G))]

lemma half : (1/2:ℝ) ∈ achievable := by
  refine ⟨1/64,by norm_num,?_⟩
  intro G _ _ h
  obtain ⟨s,hs,hc⟩ := attains G
  exact ⟨s,hs,by rw [hc];exact root_bound G⟩

lemma obstruction {a : ℝ} (ha : a ∈ achievable) : a ≤ (8:ℝ)/9 := by
  obtain ⟨c,hc,h⟩ := ha
  obtain ⟨C,hC,hG⟩ := soft_gowers
  by_contra! hh
  have ht := (tendsto_rpow_atTop (by linarith : (0:ℝ) < a - 8/9)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨m,hm⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop (C/c)))
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes m
  let : Fact p.Prime := ⟨hp'⟩
  let n := Fintype.card (SL(2,ZMod p))
  let f : ZMod p → SL(2,ZMod p) := fun b =>
    ⟨!![1,b;0,1],by simp [Matrix.det_fin_two]⟩
  have hf : Function.Injective f := fun _ _ he => congrArg (fun M : SL(2,ZMod p) => M.val 0 1) he
  have hn : p ≤ n := by simpa [ZMod.card] using Fintype.card_le_of_injective f hf
  have hN : (0:ℝ) < n := by exact_mod_cast (show 0 < n from Fintype.card_pos)
  have hu : C/c < (n:ℝ)^(a - 8/9) := hm n (hp.trans hn)
  rw [Real.rpow_sub hN] at hu
  have hnt : Nontrivial (SL(2,ZMod p)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (hp'.two_le.trans hn)
  obtain ⟨s,hs,hsize⟩ := h (SL(2,ZMod p)) hnt
  have hbound : c * (n:ℝ)^a ≤ C * (n:ℝ)^((8:ℝ)/9) := hsize.trans (hG p s hs)
  exact (not_lt_of_ge (by rw [mul_comm]; exact hbound)) ((div_lt_div_iff₀ hc (by positivity)).mp hu)

end SoftTriples

/- Reduction to nonabelian simple groups. This part adapts the
simple quotient and abelian arguments from @justusklocke-cloud. -/

namespace SoftTriples
open Filter

private theorem abelian_simple (Q : Type) [Group Q] [Fintype Q] (hs : IsSimpleGroup Q)
    (hc : ∀ x y : Q, x * y = y * x) :
    ∃ T : Finset Q, IsProductFree (T : Set Q) ∧
      (1 / 4 : ℝ) * Fintype.card Q ≤ (T.card : ℝ) := by
  classical
  let : CommGroup Q := { ‹Group Q› with mul_comm := hc }
  obtain ⟨p, hp, ⟨e⟩⟩ := exists_prime_addEquiv_ZMod (G := Q)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  let I := Finset.Icc (p / 3 + 1) (2 * p / 3)
  let f : Q ≃ ZMod p := Additive.ofMul.trans e.toEquiv
  have f_mul (x y : Q) : f (x * y) = f x + f y :=
    e.map_add (Additive.ofMul x) (Additive.ofMul y)
  let g (m : ℕ) : Q := f.symm (m : ZMod p)
  have fg (m : ℕ) : f (g m) = (m : ZMod p) := f.apply_symm_apply _
  have mlt {m : ℕ} (hm : m ∈ I) : m < p := by
    have hr := (Finset.mem_Icc.mp hm).2
    omega
  have val (m : ℕ) (hm : m ∈ I) : (f (g m)).val = m := by
    rw [fg, ZMod.val_natCast_of_lt (mlt hm)]
  let T := I.image g
  refine ⟨T, ?_, ?_⟩
  · rw [isProductFree_iff]
    intro x hx y hy hxy
    change x ∈ I.image g at hx
    change y ∈ I.image g at hy
    change x * y ∈ I.image g at hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hxy
    have hsum : f (g c) = f (g a) + f (g b) := (congrArg f heq).trans (f_mul _ _)
    have hbounda := Finset.mem_Icc.mp ha
    have hboundb := Finset.mem_Icc.mp hb
    have hboundc := Finset.mem_Icc.mp hc
    have he := congrArg ZMod.val hsum
    rw [val c hc] at he
    by_cases hab : a + b < p
    · rw [ZMod.val_add_of_lt (by rwa [val a ha, val b hb]), val a ha, val b hb] at he
      omega
    · rw [ZMod.val_add_of_le (by rw [val a ha, val b hb]; omega), val a ha, val b hb] at he
      omega
  · have hT : T.card = I.card := Finset.card_image_of_injOn fun a ha b hb hab => by
      have he := congrArg (fun q : Q => (f q).val) hab
      rwa [val a ha, val b hb] at he
    have hQ : Fintype.card Q = p := (Fintype.card_congr f).trans (ZMod.card p)
    have hN : p ≤ 4 * I.card := by
      rw [Nat.card_Icc]
      rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 from by omega) with h | h | h <;>
        omega
    have hR : (p : ℝ) ≤ 4 * (I.card : ℝ) := by exact_mod_cast hN
    rw [hQ, hT]
    linarith

private theorem pullback_product_free {G Q : Type} [Group G] [Fintype G] [Group Q] [Fintype Q]
    (f : G →* Q) (hf : Function.Surjective f) {a : ℝ} (ha : a ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (T : Finset Q) (hT : IsProductFree (T : Set Q))
    (hcard : c * (Fintype.card Q : ℝ) ^ a ≤ (T.card : ℝ)) :
    ∃ S : Finset G, IsProductFree (S : Set G) ∧
      c * (Fintype.card G : ℝ) ^ a ≤ (S.card : ℝ) := by
  classical
  let S : Finset G := Finset.univ.filter (fun g => f g ∈ T)
  let k := (Finset.univ.filter (fun g : G => f g = 1)).card
  have hk : 1 ≤ k := by
    exact Finset.card_pos.mpr ⟨1, by simp⟩
  have hcount (U : Finset Q) :
      (Finset.univ.filter (fun g : G => f g ∈ U)).card = U.card * k := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ U (fun g : G => f g)]
    apply Finset.sum_const_nat
    intro u _
    exact MonoidHom.card_fiber_eq_of_mem_range f (hf u) (hf 1)
  have hS : S.card = T.card * k := hcount T
  have hG : Fintype.card G = Fintype.card Q * k := by
    simpa using hcount Finset.univ
  refine ⟨S, isProductFree_iff.mpr ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and, map_mul] at hx hy hxy
    exact isProductFree_iff.mp hT (f x) hx (f y) hy hxy
  · have hkpow : (k : ℝ) ^ a ≤ (k : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) ha
    rw [hG, hS, Nat.cast_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hkpow (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _))

private theorem simple_quotient (G : Type) [Group G] [Fintype G] (hG : Nontrivial G) :
    ∃ (N : Subgroup G) (_ : N.Normal), IsSimpleGroup (G ⧸ N) := by
  classical
  let : Nontrivial G := hG
  let : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let S : Set (Subgroup G) := {H | H.Normal ∧ H ≠ ⊤}
  have hb : (⊥ : Subgroup G) ∈ S := ⟨inferInstance, bot_ne_top⟩
  obtain ⟨N, -, hN⟩ := S.toFinite.exists_le_maximal hb
  have hn : N.Normal := hN.prop.1
  let f := QuotientGroup.mk' N
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
  have : Nontrivial (G ⧸ N) := not_subsingleton_iff_nontrivial.mp fun h =>
    hN.prop.2 (QuotientGroup.subgroup_eq_top_of_subsingleton N h)
  refine ⟨N, hn, ⟨?_⟩⟩
  intro H hH
  by_cases htop : H = ⊤
  · exact Or.inr htop
  left
  have hproper : H.comap f ≠ ⊤ := by
    intro heq
    exact htop ((Subgroup.comap_injective hf) (heq.trans (Subgroup.comap_top f).symm))
  have hcomap : H.comap f = N := (hN.eq_of_le ⟨hH.comap f, hproper⟩
    (QuotientGroup.le_comap_mk' N H)).symm
  apply Subgroup.comap_injective hf
  simpa [f] using hcomap

def op (G : Type) [Group G] : G → G → G := (· * ·)

lemma transfer {a : ℝ} (ha : a ≤ 1)
    (h : ∀ᶠ n : ℕ in atTop, ∀ (_ : Group (Fin n)), passes (op (Fin n)) →
      (n:ℝ)^a ≤ maximumSize (Fin n)) : a ∈ achievable := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let c := 1 / ((N:ℝ)+4)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by simp)
  refine ⟨c,hc,?_⟩
  intro G _ _ hG
  obtain ⟨H,hH,hs⟩ := simple_quotient G hG
  let : H.Normal := hH
  let Q := G ⧸ H
  let : Fintype Q := Fintype.ofFinite _
  let n := Fintype.card Q
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from Fintype.card_pos)
  have hp : (n:ℝ)^a ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn ha
  suffices hh : ∃ S : Finset Q, IsProductFree (S : Set Q) ∧ c * (n:ℝ)^a ≤ S.card by
    obtain ⟨S,hS,hu⟩ := hh
    exact pullback_product_free (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H) ha hc.le S hS hu
  by_cases hab : ∀ x y : Q, x*y = y*x
  · obtain ⟨S,hS,hu⟩ := abelian_simple Q hs hab
    exact ⟨S,hS,(mul_le_mul hc' hp (by positivity) (by norm_num)).trans hu⟩
  by_cases hlarge : N ≤ n
  · let e : Fin n ≃ Q := (Fintype.equivFin Q).symm
    let grp : Group (Fin n) := e.group
    let : Mul (Fin n) := grp.toMul
    let f : @MulEquiv (Fin n) Q grp.toMul _ := e.mulEquiv
    let : IsSimpleGroup (Fin n) := f.isSimpleGroup
    have hnc : ¬∀ x y : Fin n, op (Fin n) x y = op (Fin n) y x := by
      intro hh;apply hab;intro x y
      exact f.symm.injective (by rw [map_mul,map_mul];exact hh _ _)
    have hh := hN n hlarge inferInstance (table_of_simple hnc)
    obtain ⟨S,hS,hu⟩ := attains (Fin n)
    have he : c * (Fintype.card (Fin n):ℝ)^a ≤ S.card := by
      rw [Fintype.card_fin,hu]
      exact (mul_le_of_le_one_left (by positivity) (by linarith : c ≤ 1)).trans hh
    exact pullback_product_free f.symm.toMonoidHom f.symm.surjective ha hc.le S hS he
  obtain ⟨S,hS,hu⟩ := attains Q
  refine ⟨S,hS,?_⟩
  have h1 : (1:ℝ) ≤ S.card := by rw [hu];exact_mod_cast (show 1 ≤ maximumSize Q from positive Q)
  refine (mul_le_mul_of_nonneg_left hp hc.le).trans (le_trans ?_ h1)
  unfold c
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  have : (n:ℝ) < N := by exact_mod_cast lt_of_not_ge hlarge
  linarith

end SoftTriples

/- Identification of the exponent with a logarithmic rate. -/

noncomputable section
namespace SoftTriples
open Finset Filter Topology
variable {n : ℕ} {a : ℝ}

def rate := 1 - limsup reading atTop

lemma sample_iff (hn : 1 < n) (t : Table n) :
    sample t ≤ 1 - a ↔ (n:ℝ)^a ≤ heat t := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < heat t := lt_of_lt_of_le zero_lt_one (heat_ge t)
  rw [sample, sub_le_sub_iff_left, le_div_iff₀ (Real.log_pos hn'),
    ← Real.log_rpow (by positivity), Real.log_le_log_iff (by positivity) hh]

lemma reading_bounded : IsBoundedUnder (· ≤ ·) atTop reading := by
  refine isBoundedUnder_of_eventually_le (a:=(3:ℝ)) ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  refine (reading_le hn (d:=1) (by norm_num) ?_).trans ?_
  · intro t _
    exact sub_le_self _ (div_nonneg (Real.log_nonneg (heat_ge t)) (Real.log_nonneg hn'.le))
  · have : 2 / (n:ℝ) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith

lemma rate_le_one : rate ≤ 1 := by
  have h : 0 ≤ limsup reading atTop := by
    apply le_limsup_of_le reading_bounded
    intro b hb
    obtain ⟨n,hn⟩ := hb.exists
    exact (reading_ge n).trans hn
  exact sub_le_self _ h

lemma smooth_upper (ha : a ∈ achievable) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 < n → ∀ t : Table n, passes t →
      c * (n:ℝ)^a ≤ heat t := by
  have hab := obstruction ha
  obtain ⟨c,hc,h⟩ := ha
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨min c 1 * Real.log 2,by positivity,?_⟩
  intro n hn t ht
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  obtain ⟨grp,hg⟩ := decode t ht
  have hnt : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn)
  obtain ⟨S,hS,hs⟩ := h (Fin n) hnt
  have hx := lower_heat (Fin n)
  rw [Fintype.card_fin] at hs hx
  have he : op (Fin n) = t := funext fun i => funext (hg i)
  change _ ≤ heat (op (Fin n)) at hx
  rw [he,Nat.cast_min] at hx
  rw [mul_right_comm]
  apply le_trans _ hx
  apply mul_le_mul_of_nonneg_right _ h2.le
  apply le_min
  · exact (mul_le_mul_of_nonneg_right (min_le_left c 1) (by positivity)).trans
      (hs.trans (Nat.cast_le.mpr (below hS)))
  · exact (mul_le_of_le_one_left (by positivity) (min_le_right c 1)).trans
      ((Real.rpow_le_rpow_of_exponent_le hn'.le hab).trans (Nat.le_ceil _))

lemma forward (ha : a ∈ achievable) : a ≤ rate := by
  obtain ⟨c,hc,h⟩ := smooth_upper ha
  have hau := obstruction ha
  by_contra! hh
  obtain ⟨b,hb,hb'⟩ := exists_between hh
  obtain ⟨d,hd,hd'⟩ := exists_between hb
  have ht := ((tendsto_rpow_atTop (sub_pos.mpr hb')).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop (1/c))
  have hv := (show Tendsto (fun n : ℕ => 2/(n:ℝ)) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (sub_pos.mpr hd'))
  suffices hlim : limsup reading atTop ≤ 1-d by unfold rate at hd; linarith
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ reading_ge)
  filter_upwards [eventually_gt_atTop 1,ht,hv] with n hn he hr
  refine (reading_le hn (d:=1-b) (by linarith) ?_).trans (by linarith)
  intro t htt
  apply (sample_iff hn t).mpr
  refine le_trans ?_ (h n hn t htt)
  change 1/c ≤ (n:ℝ)^(a-b) at he
  rw [Real.rpow_sub (by positivity)] at he
  have he' := (div_le_div_iff₀ hc (by positivity)).mp he
  rwa [one_mul,mul_comm _ c] at he'

lemma backward (ha : a < rate) : a ∈ achievable := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  have hl : limsup reading atTop < 1-b := by unfold rate at hb';linarith
  apply transfer (ha.le.trans rate_le_one)
  filter_upwards [eventually_gt_atTop 1, eventually_lt_of_limsup_lt hl reading_bounded,
    loss_small (sub_pos.mpr hb)] with n hn hr hh
  intro grp hg
  have hnt : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn)
  have h1 := (sample_iff hn (op (Fin n))).mp ((sample_le hn hg).trans hr.le)
  have h2 := upper_heat (Fin n)
  rw [Fintype.card_fin] at h2
  have hy := (h1.trans h2).trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^(b-a) by positivity)
  rw [← Real.rpow_add (by positivity),sub_add_cancel]
  exact hy

theorem identification : IsLUB achievable rate := by
  refine ⟨fun _ => forward,fun b hb => ?_⟩
  by_contra! hh
  obtain ⟨a,ha,ha'⟩ := exists_between hh
  exact ha.not_ge (hb (backward ha'))

theorem interval : (1:ℝ)/2 ≤ rate ∧ rate ≤ 8/9 :=
  ⟨forward half,identification.2 fun _ h => obstruction h⟩

end SoftTriples
end

noncomputable def OMA.answer : ℝ := 1 - Filter.limsup SoftTriples.reading Filter.atTop

theorem OMA.solution : Green5.green_5.answer = OMA.answer → type_of% @Green5.green_5 := by
  intro h
  rw [h]
  exact SoftTriples.identification
