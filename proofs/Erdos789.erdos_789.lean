import FormalConjectures.ErdosProblems.«789»
import Mathlib

/-!
# The subset-sum threshold by sparse rational rank tests

Credit: @asieke

We obtain an exact formula for h(n), taking exp(O(n^(3/2) log(n+2)))
bit operations with direct enumeration. This is a computational answer.
It leaves open whether h(n) is of square root order.

## The cutoff

We give the finite bound h(n) ≤ floor(sqrt(3n)) using a centered interval
and the layer-counting idea for the classical square root upper bound
(Straus, 1966, cited in the problem). For a k-set of integers there are
at least t(k−t)+1 sums of t distinct members. Indeed, on adjoining a new
maximum, replace one member of a maximizing t-set in t possible ways.
For a separating set the nonempty layers are disjoint, hence they use
at least (k³+5k)/6 integers. In a centered interval of length n the sum
of the absolute values of k elements is at most kn/2, bounding the
available range. Zero, negative numbers and all small n are included.

## The formula

For 1 ≤ k ≤ floor(sqrt(3n)) take all tables of at most n rows of the form
1_S − 1_T on n labels with |S|,|T| ≤ k. Keep a table if its rational row
space contains no difference between distinct unit vectors. For this
table count the k-element supports B such that no row

  1_S − 1_T,   ∅ ≠ S,T ⊆ B,   |S| ≠ |T|

belongs to the row space. Multiply these counts over the kept tables.
The answer is the number of nonzero products.

All span tests are just rational ranks (compare before and after adding
a row). There are (n+2)^O(k) possible rows and (n+2)^O(nk) tables.
One can stop a product at its first zero factor. The quotient construction
proves that every kept table has an integer realization respecting all
its required equalities. A single rational functional avoiding the finite
list of differences, followed by clearing denominators, suffices. In the
other direction we keep a basis only of the short relations, so no longer
rows enter the enumeration. No bound on the original integers is needed.

The basis extraction argument below adapts the same author's submission
on the Sidon fraction, https://github.com/lefttosolve2/open-math-agents/pull/261682
(proofs/Erdos757.erdos_757.lean). Here the realizations must be integral.
-/

/- # Counting a layer of restricted sums -/
open Finset
namespace SparseSums

def Good (B : Finset ℤ) :=
  ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
    ∑ a ∈ T, a = ∑ a ∈ S, a → T.card = S.card

def layer (B : Finset ℤ) (t : ℕ) : Finset ℤ :=
  (powersetCard t B).image fun S => ∑ a ∈ S, a

lemma layer_card (B : Finset ℤ) (t : ℕ) (ht : t ≤ B.card) :
    t * (B.card - t) + 1 ≤ (layer B t).card := by
  by_cases h : t = B.card
  · rw [h, Nat.sub_self,mul_zero,zero_add, Nat.one_le_iff_ne_zero]
    apply card_ne_zero.mpr
    exact ⟨_,mem_image.mpr ⟨B,mem_powersetCard.mpr ⟨Subset.rfl,rfl⟩,rfl⟩⟩
  have hB : B.Nonempty := card_pos.mp (by omega)
  let x := B.max' hB
  let C := B.erase x
  have hx : x ∈ B := B.max'_mem hB
  have he : C.card+1 = B.card := card_erase_add_one hx
  have ht' : t ≤ C.card := by omega
  have hn := powersetCard_nonempty.mpr ht'
  obtain ⟨S,hS,hmax⟩ := (powersetCard t C).exists_max_image (fun T => ∑ a ∈ T, a) hn
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
  let f := fun a => x + (∑ b ∈ S, b) - a
  have fi : Function.Injective f := by intro a b hab; unfold f at hab; omega
  have hdis : Disjoint (layer C t) (S.image f) := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hv
    obtain ⟨a,ha,hf⟩ := mem_image.mp hv'
    have hlt : a < x := lt_of_le_of_ne (le_max' _ _ (mem_erase.mp (hs ha)).2)
      (mem_erase.mp (hs ha)).1
    unfold f at hf
    have := hmax T hT
    omega
  have hsub : layer C t ∪ S.image f ⊆ layer B t := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · obtain ⟨T,hT,rfl⟩ := mem_image.mp hv
      obtain ⟨ha,hb⟩ := mem_powersetCard.mp hT
      exact mem_image.mpr ⟨T,mem_powersetCard.mpr ⟨ha.trans (erase_subset _ _),hb⟩,rfl⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    have hn' : x ∉ S.erase a := fun h' =>
      notMem_erase _ _ (hs (mem_erase.mp h').2)
    refine mem_image.mpr ⟨insert x (S.erase a),mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · exact insert_subset_iff.mpr ⟨hx,(erase_subset _ _).trans (hs.trans (erase_subset _ _))⟩
    · rw [card_insert_of_notMem hn',card_erase_add_one ha,hc]
    · rw [sum_insert hn',sum_erase_eq_sub ha]
      unfold f; ring
  have hu := card_le_card hsub
  rw [card_union_of_disjoint hdis,card_image_of_injective _ fi,hc] at hu
  have ih := layer_card C t ht'
  rw [← he,show C.card + 1 - t = C.card - t + 1 by omega,mul_add,mul_one]
  omega
termination_by B.card
decreasing_by exact card_erase_lt_of_mem hx

lemma layers (k : ℕ) :
    6 * (∑ t ∈ Icc 1 k, (t * (k - t) + 1)) = k^3 + 5*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    have ht : (∑ t ∈ Icc 1 k, t) * 2 = (k+1)*k := by
      have hh : Icc 1 k = (range (k+1)).erase 0 := by
        ext; simp only [mem_Icc,mem_erase,mem_range]; omega
      rw [hh]
      have h' := sum_erase_add (range (k+1)) (fun i => i) (mem_range.mpr (Nat.succ_pos k))
      simp only [add_zero] at h'
      rw [h',sum_range_id_mul_two,Nat.add_sub_cancel]
    rw [he,sum_insert (by simp),Nat.sub_self,mul_zero,zero_add]
    have he' : (∑ t ∈ Icc 1 k, (t * (k + 1 - t) + 1)) =
        (∑ t ∈ Icc 1 k, (t * (k - t) + 1)) + ∑ t ∈ Icc 1 k, t := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      have := (mem_Icc.mp ht).2
      rw [show k+1-t = k-t+1 by omega]
      ring
    rw [he']
    nlinarith

end SparseSums

/- # A centered interval imposes a square root cutoff -/
open Finset
namespace SparseSums

lemma total (B : Finset ℤ) (h : Good B) :
    B.card^3 + 5*B.card ≤ 6 * ((Icc 1 B.card).biUnion (layer B)).card := by
  have hd : (↑(Icc 1 B.card) : Set ℕ).PairwiseDisjoint (layer B) := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro a hai haj
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hai
    obtain ⟨T,hT,hv⟩ := mem_image.mp haj
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hS
    obtain ⟨ht,hf⟩ := mem_powersetCard.mp hT
    have hp : S.Nonempty := card_pos.mp (he.symm ▸ (mem_Icc.mp hi).1)
    have hq : T.Nonempty := card_pos.mp (hf.symm ▸ (mem_Icc.mp hj).1)
    exact hij (he.symm.trans ((h S hs T ht hq hp hv.symm).trans hf))
  rw [card_biUnion hd,← layers]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun _ ht => layer_card B _ (mem_Icc.mp ht).2)

def centered (n : ℕ) : Finset ℤ := Icc (-((n:ℤ)/2)) (n - (n:ℤ)/2 - 1)

lemma centered_card (n : ℕ) : (centered n).card = n := by
  rw [centered,Int.card_Icc]; omega

lemma ceiling {n : ℕ} {B : Finset ℤ} (hb : B ⊆ centered n) (h : Good B) :
    B.card ≤ Nat.sqrt (3*n) := by
  let w := ∑ a ∈ B, min a 0
  let u := ∑ a ∈ B, max a 0
  have hsub : (Icc 1 B.card).biUnion (layer B) ⊆ Icc w u := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hi
    have hs := (mem_powersetCard.mp hS).1
    apply mem_Icc.mpr
    have hw : w ≤ ∑ i ∈ S, min i 0 := by
      unfold w
      rw [← sum_sdiff hs]
      exact add_le_of_nonpos_left (sum_nonpos fun _ _ => min_le_right _ _)
    exact ⟨hw.trans (sum_le_sum fun i _ => min_le_left _ _),
      (sum_le_sum fun i _ => le_max_left i (0:ℤ)).trans
        (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => le_max_right _ _))⟩
  have hwidth : 2*(u-w) ≤ (B.card:ℤ)*n := by
    calc
      _ = ∑ a ∈ B, 2*(max a 0 - min a 0) := by rw [← mul_sum,sum_sub_distrib]
      _ ≤ ∑ _a ∈ B, (n:ℤ) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨h1,h2⟩ := mem_Icc.mp (hb ha)
        omega
      _ = _ := by simp
  have hu : 2 * (Icc w u).card ≤ B.card*n+2 := by
    rw [Int.card_Icc]
    have he : 2*(u-w) ≤ (↑(B.card*n):ℤ) := by simpa using hwidth
    omega
  have ht := (total B h).trans (Nat.mul_le_mul_left _ (card_le_card hsub))
  rw [Nat.le_sqrt]
  by_cases hn : B.card ≤ 1
  · have hh : B.card ≤ n := (card_le_card hb).trans_eq (centered_card n)
    nlinarith
  by_contra! hf
  nlinarith [Nat.mul_le_mul_right B.card hf]

lemma exists_best (n : ℕ) :
    Erdos789.IsSubsetSumSeparatingCard n (Erdos789.subsetSumThreshold n) ∧ Erdos789.subsetSumThreshold n ≤ Nat.sqrt (3*n) := by
  have h0 : Erdos789.IsSubsetSumSeparatingCard n 0 := by
    intro A _
    refine ⟨∅,empty_subset _,Nat.zero_le _,?_⟩
    intro T hT S hS hs
    simp [subset_empty.mp hS] at hs
  have hb (k) (hk : Erdos789.IsSubsetSumSeparatingCard n k) : k ≤ Nat.sqrt (3*n) := by
    obtain ⟨B,hs,hc,he⟩ := hk _ (centered_card n)
    exact hc.trans (ceiling hs he)
  have hm : Erdos789.IsSubsetSumSeparatingCard n (Erdos789.subsetSumThreshold n) :=
    Nat.sSup_mem (s := {k | Erdos789.IsSubsetSumSeparatingCard n k}) ⟨0,h0⟩ ⟨_,hb⟩
  exact ⟨hm,hb _ hm⟩
end SparseSums

/- # Sparse generating systems for all relevant short relations -/
open Finset
open scoped Classical
noncomputable section
namespace SparseSums
variable {n : ℕ}
abbrev Row (n : ℕ) := Fin n → ℚ
abbrev Sub (n : ℕ) := Finset (Fin n)
abbrev Table (n : ℕ) := Finset (Row n)

def vec (i : Fin n) := Pi.basisFun ℚ (Fin n) i
def row (U V : Sub n) : Row n := (∑ i ∈ U, vec i) - ∑ i ∈ V, vec i
def short (n k : ℕ) := (range (k+1)).biUnion fun j => powersetCard j (univ : Sub n)
def rows (n k : ℕ) :=
  (short n k ×ˢ short n k).image (fun s => row s.1 s.2)
def tables (n k : ℕ) := (range (n+1)).biUnion fun j => powersetCard j (rows n k)
def space (D : Table n) := Submodule.span ℚ (D : Set (Row n))
def valid (D : Table n) := ∀ i j, i ≠ j → vec i - vec j ∉ space D

def clean (D : Table n) (B : Sub n) :=
  ∀ S ⊆ B, ∀ T ⊆ B, T.Nonempty → S.Nonempty →
    row S T ∈ space D → S.card = T.card

def count (D : Table n) (k : ℕ) :=
  #((powersetCard k (univ : Sub n)).filter (clean D))

def pass (n k : ℕ) := ∏ D ∈ (tables n k).filter valid, count D k
def formula (n : ℕ) := #((Icc 1 (Nat.sqrt (3*n))).filter (fun k => pass n k ≠ 0))

lemma short_mem {S : Sub n} {k : ℕ} (h : S.card ≤ k) : S ∈ short n k :=
  mem_biUnion.mpr ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le h),
    mem_powersetCard.mpr ⟨subset_univ S,rfl⟩⟩

lemma basis_rows (R : Table n) (L : Row n →ₗ[ℚ] ℚ) :
    ∃ D : Table n, D.card ≤ n ∧ D ⊆ R ∧ space D ≤ LinearMap.ker L ∧
      ∀ r ∈ R, L r = 0 → r ∈ space D := by
  let S := (R : Set (Row n)) ∩ (LinearMap.ker L : Set (Row n))
  obtain ⟨B,hB,hspan,hli⟩ := exists_linearIndependent ℚ S
  have hs : B.Finite := R.finite_toSet.subset (fun _ hx => (hB hx).1)
  let D := hs.toFinset
  have he : (D : Set (Row n)) = B := hs.coe_toFinset
  have hc : D.card ≤ n := by
    let _ := hs.fintype
    have h := hli.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at h
    rwa [← Set.ncard_coe_finset,he,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  have hd : D ⊆ R := fun _ hx => (hB (hs.mem_toFinset.mp hx)).1
  have hD : space D = Submodule.span ℚ S := by rw [space,he,hspan]
  refine ⟨D,hc,hd,?_,?_⟩
  · rw [hD,Submodule.span_le]
    exact Set.inter_subset_right
  · intro r hr hl
    rw [hD]
    exact Submodule.subset_span ⟨hr,hl⟩

lemma compress (k : ℕ) (v : Fin n → ℤ) (hi : Function.Injective v) :
    ∃ D ∈ tables n k, valid D ∧
      ∀ S T : Sub n, S.card ≤ k → T.card ≤ k →
        ∑ i ∈ S, v i = ∑ i ∈ T, v i → row S T ∈ space D := by
  let L := (Pi.basisFun ℚ (Fin n)).constr ℚ (fun i => (v i:ℚ))
  have hL (i : Fin n) : L (vec i) = v i := Module.Basis.constr_basis _ _ _ _
  obtain ⟨D,hc,hd,hk,hr⟩ := basis_rows (rows n k) L
  refine ⟨D,mem_biUnion.mpr ⟨D.card,mem_range.mpr (by omega),
    mem_powersetCard.mpr ⟨hd,rfl⟩⟩,?_,?_⟩
  · intro i j hij he
    have ht := hk he
    rw [LinearMap.mem_ker,map_sub,hL,hL,sub_eq_zero] at ht
    exact hij (hi (by exact_mod_cast ht))
  intro S T hs ht he
  apply hr _ (mem_image.mpr ⟨(S,T),mem_product.mpr ⟨short_mem hs,short_mem ht⟩,rfl⟩)
  simp only [row,map_sub,map_sum,hL,sub_eq_zero]
  exact_mod_cast he

lemma scale (q : Fin n → ℚ) :
    ∃ (v : Fin n → ℤ) (c : ℚ), 0 < c ∧ ∀ i, (v i : ℚ) = c * q i := by
  let M := ∏ i, (q i).den
  have hm : 0 < M := prod_pos fun i _ => (q i).den_pos
  have he (i) : ∃ z : ℤ, (z:ℚ) = (M:ℚ) * q i := by
    obtain ⟨d,hd⟩ := dvd_prod_of_mem (fun i => (q i).den) (mem_univ i)
    refine ⟨(d:ℤ)*(q i).num,?_⟩
    change M = _ at hd
    rw [hd,Nat.cast_mul,mul_comm ((q i).den:ℚ),mul_assoc,Rat.den_mul_eq_num]
    simp
  choose v hv using he
  exact ⟨v,M,by positivity,hv⟩

lemma realize (D : Table n) (hd : valid D) :
    ∃ v : Fin n → ℤ, Function.Injective v ∧
      ∀ S T, row S T ∈ space D → ∑ i ∈ S, v i = ∑ i ∈ T, v i := by
  let F := (space D).mkQ
  let I := {s : Fin n × Fin n // s.1 ≠ s.2}
  let f := fun s : I => F (vec s.val.1 - vec s.val.2)
  have hf (s : I) : f s ≠ 0 := fun h => hd _ _ s.property
    ((Submodule.Quotient.mk_eq_zero (space D)).mp h)
  obtain ⟨g,hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) f hf
  let L := g.comp F
  obtain ⟨v,c,hc,hv⟩ := scale (fun i => L (vec i))
  refine ⟨v,?_,?_⟩
  · intro i j he
    by_contra hn
    apply hg ⟨(i,j),hn⟩
    change L (vec i - vec j) = 0
    rw [map_sub,sub_eq_zero]
    exact mul_left_cancel₀ hc.ne' ((hv i).symm.trans ((congrArg Int.cast he).trans (hv j)))
  intro S T hr
  have hl : L (row S T) = 0 := by
    have hx : F (row S T) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hr
    exact (congrArg g hx).trans (map_zero g)
  simp only [row,map_sub,map_sum,sub_eq_zero] at hl
  have he : ∑ i ∈ S, (v i:ℚ) = ∑ i ∈ T, (v i:ℚ) := by
    simp_rw [hv]
    rw [← mul_sum,← mul_sum,hl]
  exact_mod_cast he

end SparseSums
end

/- # Exact product criterion -/
open Finset
open scoped Classical
noncomputable section
namespace SparseSums
variable {n k : ℕ}

lemma transfer {v : Fin n → ℤ} (hi : Function.Injective v) {B : Sub n} :
    Good (B.image v) ↔ ∀ S ⊆ B, ∀ T ⊆ B, T.Nonempty → S.Nonempty →
      ∑ i ∈ S, v i = ∑ i ∈ T, v i → S.card = T.card := by
  constructor
  · intro h S hs T ht hn hm he
    have hh := h (S.image v) (image_mono v hs) (T.image v) (image_mono v ht)
      (hn.image v) (hm.image v) (by rw [sum_image hi.injOn,sum_image hi.injOn,he])
    rwa [card_image_of_injective _ hi,card_image_of_injective _ hi] at hh
  intro h S hs T ht hn hm he
  have lift (U) (hu : U ⊆ B.image v) : ∃ V ⊆ B, V.image v = U := by
    refine ⟨B.filter (fun i => v i ∈ U),filter_subset _ _,?_⟩
    ext a
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hb).2
    intro ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (hu ha)
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,ha⟩,rfl⟩
  obtain ⟨R,hr,rfl⟩ := lift S hs
  obtain ⟨D,hd,rfl⟩ := lift T ht
  rw [sum_image hi.injOn,sum_image hi.injOn] at he
  rw [card_image_of_injective _ hi,card_image_of_injective _ hi]
  exact h R hr D hd (image_nonempty.mp hn) (image_nonempty.mp hm) he

lemma nonzero :
    pass n k ≠ 0 ↔ ∀ D ∈ tables n k, valid D →
      ∃ B : Sub n, B.card = k ∧ clean D B := by
  simp only [pass, prod_ne_zero_iff, mem_filter, and_imp, count, Ne, ← Nat.pos_iff_ne_zero,
    card_pos, Finset.Nonempty,mem_powersetCard,subset_univ,true_and]

lemma criterion : pass n k ≠ 0 ↔ Erdos789.IsSubsetSumSeparatingCard n k := by
  rw [nonzero]
  constructor
  · intro h A ha
    let e := (equivFinOfCardEq ha).symm
    let v := fun i => (e i).val
    have hi : Function.Injective v := Subtype.val_injective.comp e.injective
    obtain ⟨D,hD,hv,hc⟩ := compress k v hi
    obtain ⟨B,hb,hs⟩ := h D hD hv
    refine ⟨B.image v,?_,by rw [card_image_of_injective _ hi,hb],?_⟩
    · intro a h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (e i).property
    apply (transfer hi).mpr
    intro S hS T hT hn hm he
    exact hs S hS T hT hn hm (hc S T ((card_le_card hS).trans_eq hb)
      ((card_le_card hT).trans_eq hb) he)
  intro h D _ hd
  obtain ⟨v,hi,hv⟩ := realize D hd
  let A := univ.image v
  have ha : A.card = n := by simp [A,card_image_of_injective _ hi]
  obtain ⟨B,hb,hk,hs⟩ := h A ha
  obtain ⟨C,hc⟩ := powersetCard_nonempty.mpr hk
  obtain ⟨hcb,hck⟩ := mem_powersetCard.mp hc
  let X := univ.filter (fun i => v i ∈ C)
  have hx : X.image v = C := by
    ext a
    constructor
    · intro h'
      obtain ⟨i,hi',rfl⟩ := mem_image.mp h'
      exact (mem_filter.mp hi').2
    intro h'
    obtain ⟨i,hi',rfl⟩ := mem_image.mp (hb (hcb h'))
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi',h'⟩,rfl⟩
  have hg : Good (X.image v) := by
    rw [hx]
    exact fun S hS T hT => hs S (hS.trans hcb) T (hT.trans hcb)
  refine ⟨X,by rw [← card_image_of_injective X hi,hx,hck],?_⟩
  exact fun S hS T hT hn hm he => (transfer hi).mp hg S hS T hT hn hm (hv _ _ he)

lemma lower_set (n k : ℕ) :
    Erdos789.IsSubsetSumSeparatingCard n k ↔ k ≤ Erdos789.subsetSumThreshold n := by
  constructor
  · intro h
    have hb : BddAbove {m | Erdos789.IsSubsetSumSeparatingCard n m} := by
      refine ⟨n,fun m hm => ?_⟩
      obtain ⟨B,hs,hc,_⟩ := hm _ (centered_card n)
      exact (hc.trans (card_le_card hs)).trans_eq (centered_card n)
    exact le_csSup hb h
  intro h A ha
  obtain ⟨B,hs,hc,hg⟩ := (exists_best n).1 A ha
  exact ⟨B,hs,h.trans hc,hg⟩

theorem exact_count (n : ℕ) : formula n = Erdos789.subsetSumThreshold n := by
  have he : (Icc 1 (Nat.sqrt (3*n))).filter (fun k => pass n k ≠ 0) =
      Icc 1 (Erdos789.subsetSumThreshold n) := by
    ext i
    simp only [mem_filter,mem_Icc,criterion,lower_set]
    have := (exists_best n).2
    omega
  rw [formula,he,Nat.card_Icc]
  omega

end SparseSums
end


noncomputable def OMA.answer : ℕ → ℝ := fun n => SparseSums.formula n

theorem OMA.solution : Erdos789.erdos_789.answer = OMA.answer →
    type_of% @Erdos789.erdos_789 := by
  intro h
  rw [h]
  have he : OMA.answer = fun n => (Erdos789.subsetSumThreshold n : ℝ) := by
    funext n
    simp only [OMA.answer,SparseSums.exact_count]
  rw [he]
