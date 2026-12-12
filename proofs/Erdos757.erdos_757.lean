import FormalConjectures.ErdosProblems.«757»

/-!
# Rational relation matrices and the Sidon fraction

A labeled configuration of n real points has the same pair relations as
a quotient of ℚⁿ by at most n elementary four-term rows. Conversely each
such quotient can be realized inside the real numbers. We use this to
obtain a convergent rational series by finite incidence calculations.

For each n take at most n rows of the form e_a − e_b − e_x + e_y.
Work modulo their rational row space. Retain matrices for which the unit
vectors remain distinct and each four unit vectors give at least eleven
ordered differences. Every comparison here is a rational span test.

Collect the supports in the sense of label sets {a,b,x,y} of all nontrivial
four-term relations in the row space. For each k sum over subcollections J
the signed binomial coefficient (−1)^|J| choose(n−r,k−r), where r is the
size of their union. This gives the coefficient of order k for the matrix.

At stage m inspect the grid i/m! for i = 1,...,m!. For each grid point q,
multiply the coefficients of order ceil(q n) over the retained matrices for
all n ≤ m. The fraction of nonzero products is stage m. These rational
numbers decrease from 1. Subtracting the series of consecutive drops gives
the desired constant. The factorial mesh captures every breakpoint exactly
at each finite stage. The formula does not assume a bound on the size of
a worst configuration, nor provide a rate of convergence.
-/

open Finset Filter
open scoped Pointwise Classical

namespace RelationMatrices
noncomputable section

variable {n : ℕ}

abbrev Row (n : ℕ) := Fin n → ℚ
abbrev MatrixRows (n : ℕ) := Finset (Row n)
abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Quad (n : ℕ) := Pair n × Pair n

def unitRow (i : Fin n) := Pi.basisFun ℚ (Fin n) i

def relation (p : Quad n) : Row n :=
  unitRow p.1.1 - unitRow p.1.2 - (unitRow p.2.1 - unitRow p.2.2)

def rows (n : ℕ) : MatrixRows n := univ.image relation

def matrices (n : ℕ) := (range (n+1)).biUnion fun k => powersetCard k (rows n)

def space (D : MatrixRows n) := Submodule.span ℚ (D : Set (Row n))

abbrev Model (D : MatrixRows n) := Row n ⧸ space D

def point (D : MatrixRows n) (i : Fin n) : Model D := (space D).mkQ (unitRow i)

def Matches (D : MatrixRows n) (v : Fin n → ℝ) : Prop :=
  ∀ a b x y, point D a - point D b = point D x - point D y ↔ v a - v b = v x - v y

lemma rel_iff (D : MatrixRows n) (a b x y : Fin n) :
    point D a - point D b = point D x - point D y ↔ relation ((a,b),(x,y)) ∈ space D := by
  unfold point
  rw [← map_sub, ← map_sub]
  exact Submodule.Quotient.eq (space D)

lemma compress (v : Fin n → ℝ) : ∃ D ∈ matrices n, Matches D v := by
  let L := (Pi.basisFun ℚ (Fin n)).constr ℚ v
  let S : Set (Row n) := (rows n : Set (Row n)) ∩ LinearMap.ker L
  obtain ⟨B,hB,hspan,hli⟩ := exists_linearIndependent ℚ S
  have hs : B.Finite := (rows n).finite_toSet.subset (fun x hx => (hB hx).1)
  let D := hs.toFinset
  have he : (D : Set (Row n)) = B := hs.coe_toFinset
  have hc : #D ≤ n := by
    let _ := hs.fintype
    have h := hli.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_fin] at h
    rwa [← Set.ncard_coe_finset, he, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hd : D ⊆ rows n := fun x hx => (hB (hs.mem_toFinset.mp hx)).1
  have hD : space D = Submodule.span ℚ S := by rw [space, he, hspan]
  have hker : space D ≤ LinearMap.ker L := by
    rw [hD, Submodule.span_le]
    exact Set.inter_subset_right
  refine ⟨D, mem_biUnion.mpr ⟨#D, mem_range.mpr (by omega),
    mem_powersetCard.mpr ⟨hd,rfl⟩⟩, ?_⟩
  intro a b x y
  have hL (i : Fin n) : L (unitRow i) = v i := Module.Basis.constr_basis _ _ _ _
  have hr : relation ((a,b),(x,y)) ∈ LinearMap.ker L ↔ v a - v b = v x - v y := by
    rw [LinearMap.mem_ker, relation, map_sub, map_sub, map_sub, hL, hL, hL, hL,
      sub_eq_zero]
  rw [rel_iff, ← hr]
  refine ⟨fun h => hker h, fun h => ?_⟩
  rw [hD]
  exact Submodule.subset_span ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,h⟩

lemma realize (D : MatrixRows n) : ∃ v : Fin n → ℝ, Matches D v := by
  have h : Module.rank ℚ (Model D) < Module.rank ℚ ℝ := by
    rw [Real.rank_rat_real]
    exact (Module.rank_lt_aleph0 _ _).trans Cardinal.aleph0_lt_continuum
  obtain ⟨f,hf⟩ := Module.Free.exists_linearMap_injective_of_rank_lt h
  refine ⟨fun i => f (point D i), fun a b x y => ?_⟩
  rw [← map_sub, ← map_sub, hf.eq_iff]

lemma Matches.eq_iff {v : Fin n → ℝ} {D : MatrixRows n} (h : Matches D v) (a b : Fin n) :
    point D a = point D b ↔ v a = v b := by
  simpa [sub_eq_zero] using h a b b b

lemma Matches.inj_iff {v : Fin n → ℝ} {D : MatrixRows n} (h : Matches D v) :
    Function.Injective (point D) ↔ Function.Injective v := by
  exact ⟨fun hi i j e => hi ((h.eq_iff i j).mpr e), fun hi i j e => hi ((h.eq_iff i j).mp e)⟩

lemma count_classes {I A B : Type} [DecidableEq A] [DecidableEq B]
    (f : I → A) (g : I → B) (h : ∀ x y, f x = f y ↔ g x = g y) (s : Finset I) :
    #(s.image f) = #(s.image g) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    have he : f i ∈ s.image f ↔ g i ∈ s.image g := by simp only [mem_image, h]
    rw [image_insert, image_insert]
    by_cases hi : f i ∈ s.image f
    · rwa [insert_eq_of_mem hi, insert_eq_of_mem (he.mp hi)]
    · rw [card_insert_of_notMem hi, card_insert_of_notMem (he.not.mp hi), ih]

def tests (D : MatrixRows n) : Prop :=
  Function.Injective (point D) ∧
  ∀ T ∈ powersetCard 4 (univ : Finset (Fin n)),
    11 ≤ #((T ×ˢ T).image (fun p => point D p.1 - point D p.2))

def Good (A : Set ℝ) : Prop :=
  ∀ B ⊆ A, B.ncard = 4 → 11 ≤ (B-B).ncard

variable {D : MatrixRows n} {v : Fin n → ℝ}

lemma diff_size (h : Matches D v) (T : Finset (Fin n)) :
    #((T ×ˢ T).image (fun p => point D p.1 - point D p.2)) =
    (v '' (T : Set (Fin n)) - v '' (T : Set (Fin n))).ncard := by
  rw [count_classes _ (fun p : Pair n => v p.1 - v p.2) (fun p q => h _ _ _ _),
    ← Set.ncard_coe_finset]
  congr 1
  ext z
  rw [Set.mem_sub]
  constructor
  · intro hz
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hz
    exact ⟨v a,⟨a,(mem_product.mp hp).1,rfl⟩,v b,⟨b,(mem_product.mp hp).2,rfl⟩,rfl⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩

lemma label_subset {S : Set ℝ} (hS : S ⊆ Set.range v) :
    ∃ T : Finset (Fin n), v '' (T : Set (Fin n)) = S := by
  refine ⟨univ.filter (fun a => v a ∈ S), ?_⟩
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (mem_filter.mp ha).2
  · intro hx
    obtain ⟨a,rfl⟩ := hS hx
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

lemma test_iff (h : Matches D v) :
    tests D ↔ Function.Injective v ∧ Good (Set.range v) := by
  rw [tests, h.inj_iff]
  refine and_congr_right fun hi => ?_
  constructor
  · intro ht S hs hc
    obtain ⟨T,rfl⟩ := label_subset hs
    rw [Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset] at hc
    rw [← diff_size h]
    exact ht T (mem_powersetCard.mpr ⟨subset_univ _,hc⟩)
  · intro hg T ht
    rw [diff_size h]
    exact hg _ (Set.image_subset_range _ _) (by
      rw [Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset]
      exact (mem_powersetCard.mp ht).2)

/- Signed counts for the relation hypergraph. -/

def obstructs (D : MatrixRows n) (p : Quad n) : Prop :=
  relation p ∈ space D ∧
  ¬((p.1.1 = p.1.2 ∧ p.2.2 = p.2.1) ∨ (p.1.1 = p.2.1 ∧ p.2.2 = p.1.2))

def labels (p : Quad n) : Finset (Fin n) := {p.1.1,p.1.2,p.2.1,p.2.2}

def clauses (D : MatrixRows n) := (univ.filter (obstructs D)).image labels

def hits (D : MatrixRows n) (T : Finset (Fin n)) := (clauses D).filter (· ⊆ T)

lemma sidon_iff (h : Matches D v) (hi : Function.Injective v) (T : Finset (Fin n)) :
    IsSidon (v '' (T : Set (Fin n))) ↔ hits D T = ∅ := by
  constructor
  · intro hs
    apply eq_empty_iff_forall_notMem.mpr
    intro C hc
    obtain ⟨hm,ht⟩ := mem_filter.mp hc
    obtain ⟨⟨⟨a,b⟩,x,y⟩,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨he,hn⟩ := (mem_filter.mp hp).2
    have he' := (h a b x y).mp ((rel_iff D a b x y).mpr he)
    apply hn
    have hh (z : Fin n) (hz : z ∈ labels ((a,b),(x,y))) :
        v z ∈ v '' (T : Set (Fin n)) := ⟨z,ht hz,rfl⟩
    have e := hs _ (hh a (by simp [labels])) _ (hh b (by simp [labels]))
      _ (hh y (by simp [labels])) _ (hh x (by simp [labels])) (by linarith)
    simpa only [hi.eq_iff] using e
  · rintro he _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨x,hx,rfl⟩ e
    simp only [hi.eq_iff]
    by_contra hbad
    let p : Quad n := ((a,b),(x,y))
    have hp : obstructs D p :=
      ⟨(rel_iff _ _ _ _ _).mp ((h a b x y).mpr (by linarith)),hbad⟩
    have hT : labels p ⊆ T := by
      change a ∈ T at ha
      change b ∈ T at hb
      change x ∈ T at hx
      change y ∈ T at hy
      simp [p,labels,insert_subset_iff,ha,hb,hx,hy]
    have hm : labels p ∈ hits D T :=
      mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩,hT⟩
    simp [he] at hm

def chooseRest (n k r : ℕ) := if r ≤ k then (n-r).choose (k-r) else 0

def coeff (D : MatrixRows n) (k : ℕ) : ℤ :=
  ∑ J ∈ (clauses D).powerset, (-1 : ℤ)^#J * chooseRest n k #(J.biUnion id)

lemma joint (R : Finset (Fin n)) (k : ℕ) :
    #((powersetCard k univ).filter (fun T => R ⊆ T)) = chooseRest n k #R := by
  unfold chooseRest
  split
  next h =>
    let M := (univ : Finset (Fin n)) \ R
    have he : ((powersetCard k univ).filter fun T => R ⊆ T) =
        (powersetCard (k-#R) M).image (R ∪ ·) := by
      ext T
      constructor
      · intro ht
        obtain ⟨hm,hs⟩ := mem_filter.mp ht
        exact mem_image.mpr ⟨T \ R,mem_powersetCard.mpr
          ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,
            by rw [card_sdiff_of_subset hs,(mem_powersetCard.mp hm).2]⟩,
          union_sdiff_of_subset hs⟩
      · intro ht
        obtain ⟨U,hU,rfl⟩ := mem_image.mp ht
        obtain ⟨hu,he⟩ := mem_powersetCard.mp hU
        have hd : Disjoint R U := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hu hj)).2 hi
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
          by rw [card_union_of_disjoint hd]; omega⟩,subset_union_left⟩
    rw [he, card_image_of_injOn, card_powersetCard]
    · simp [M,card_sdiff_of_subset]
    · intro U hU W hW e
      have hU' := (mem_powersetCard.mp hU).1
      have hW' := (mem_powersetCard.mp hW).1
      ext i
      have hu : i ∈ U → i ∉ R := fun hi => (mem_sdiff.mp (hU' hi)).2
      have hw : i ∈ W → i ∉ R := fun hi => (mem_sdiff.mp (hW' hi)).2
      change R ∪ U = R ∪ W at e
      have hiff : i ∈ R ∪ U ↔ i ∈ R ∪ W := by rw [e]
      simp only [mem_union] at hiff
      tauto
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨hm,hs⟩ := mem_filter.mp ht
    exact h ((card_le_card hs).trans_eq (mem_powersetCard.mp hm).2)

lemma signed_eq (D : MatrixRows n) (k : ℕ) :
    coeff D k = #((powersetCard k univ).filter fun T => hits D T = ∅) := by
  have hs (J : Finset (Finset (Fin n))) (h : J ∈ (clauses D).powerset) :
      (-1 : ℤ)^#J * chooseRest n k #(J.biUnion id) =
      ∑ T ∈ powersetCard k univ, if J ⊆ hits D T then (-1:ℤ)^#J else 0 := by
    have he (T : Finset (Fin n)) : J ⊆ hits D T ↔ J.biUnion id ⊆ T := by
      rw [biUnion_subset_iff_forall_subset]
      exact ⟨fun h _ hi => (mem_filter.mp (h hi)).2, fun he _ hi =>
        mem_filter.mpr ⟨mem_powerset.mp h hi, he _ hi⟩⟩
    simp_rw [he]
    rw [← sum_filter, sum_const, nsmul_eq_mul, joint, mul_comm]
  unfold coeff
  rw [sum_congr rfl hs, sum_comm, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun T _ => ?_
  have he : ((clauses D).powerset.filter fun J => J ⊆ hits D T) = (hits D T).powerset := by
    ext J
    simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
    exact fun h => Subset.trans h (filter_subset _ _)
  rw [← sum_filter, he, sum_powerset_neg_one_pow_card]
  simp

def Meets (A : Set ℝ) (c : ℝ) : Prop :=
  ∃ S ⊆ A, IsSidon S ∧ c * A.ncard ≤ (S.ncard : ℝ)

lemma coeff_iff (h : Matches D v) (hi : Function.Injective v) (c : ℝ) :
    coeff D ⌈c * n⌉₊ ≠ 0 ↔ Meets (Set.range v) c := by
  rw [signed_eq, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
  have hc : (Set.range v).ncard = n := by
    rw [Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card, Fintype.card_fin]
  constructor
  · rintro ⟨T,hT⟩
    obtain ⟨hm,he⟩ := mem_filter.mp hT
    refine ⟨v '' (T : Set (Fin n)), Set.image_subset_range _ _, (sidon_iff h hi T).mpr he, ?_⟩
    rw [hc, Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset, (mem_powersetCard.mp hm).2]
    exact Nat.le_ceil _
  · rintro ⟨S,hs,hS,hl⟩
    obtain ⟨T,rfl⟩ := label_subset hs
    rw [hc, Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset] at hl
    obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hl)
    exact ⟨U,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,
      (sidon_iff h hi U).mp (Set.IsSidon.subset hS (Set.image_mono hu))⟩⟩

lemma enumeration (A : Set ℝ) (ha : A.Finite) :
    ∃ v : Fin A.ncard → ℝ, Function.Injective v ∧ Set.range v = A := by
  let _ := ha.fintype
  let g : Fin A.ncard ≃ A :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])).symm
  refine ⟨fun i => (g i).val, Subtype.val_injective.comp g.injective, ?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (g i).property
  · intro hx
    obtain ⟨i,he⟩ := g.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val he⟩

def valid (n : ℕ) := (matrices n).filter tests

def productAt (m : ℕ) (c : ℝ) : ℤ :=
  ∏ n ∈ range (m+1), ∏ D ∈ valid n, coeff D ⌈c * n⌉₊

def Works (m : ℕ) (c : ℝ) : Prop :=
  ∀ A : Set ℝ, A.Finite → A.ncard ≤ m → Good A → Meets A c

lemma product_iff (m : ℕ) (c : ℝ) : productAt m c ≠ 0 ↔ Works m c := by
  simp only [productAt, prod_ne_zero_iff, mem_range, Nat.lt_succ_iff]
  constructor
  · intro hp A ha hn hg
    obtain ⟨v,hv,he⟩ := enumeration A ha
    obtain ⟨D,hD,hm⟩ := compress v
    have ht : tests D := (test_iff hm).mpr ⟨hv,he.symm ▸ hg⟩
    exact he ▸ (coeff_iff hm hv c).mp (hp _ hn D (mem_filter.mpr ⟨hD,ht⟩))
  · intro hw n hn D hD
    obtain ⟨v,hv⟩ := realize D
    obtain ⟨hi,hg⟩ := (test_iff hv).mp (mem_filter.mp hD).2
    exact (coeff_iff hv hi c).mpr (hw _ (Set.finite_range v) (by
      rwa [Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card,Fintype.card_fin]) hg)

lemma Works.lower {m : ℕ} {c r : ℝ} (h : Works m c) (hr : r ≤ c) : Works m r := by
  intro A ha hn hg
  obtain ⟨S,hS,hs,hc⟩ := h A ha hn hg
  exact ⟨S,hS,hs,(mul_le_mul_of_nonneg_right hr (by positivity)).trans hc⟩

lemma works_zero (m : ℕ) : Works m 0 := by
  intro A _ _ _
  exact ⟨∅,Set.empty_subset _, by simp [IsSidon],by simp⟩

lemma admissible_le_one {c : ℝ} (h : Erdos757.IsAdmissible c) : c ≤ 1 := by
  have hg : Good ({0} : Set ℝ) := by
    intro B hb hc
    have := Set.ncard_le_ncard hb
    simp [hc] at this
  obtain ⟨S,hS,_,hc⟩ := h (Set.finite_singleton 0) hg
  have hs := Set.ncard_le_ncard hS
  simp only [Set.ncard_singleton, Nat.cast_one, mul_one] at hc hs
  exact hc.trans (by exact_mod_cast hs)

/- On configurations up to size m all breakpoints lie on the mesh 1/m!. -/

def mesh (m i : ℕ) : ℝ := (i : ℝ) / m.factorial

def passes (m : ℕ) :=
  (Icc 1 m.factorial).filter fun i => productAt m (mesh m i) ≠ 0

def stage (m : ℕ) := mesh m #(passes m)

lemma mesh_mono (m : ℕ) : Monotone (mesh m) := by
  intro i j h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

lemma mesh_one (m : ℕ) : mesh m m.factorial = 1 := by
  unfold mesh
  exact div_self (by positivity)

lemma stage_le (m : ℕ) : stage m ≤ 1 := by
  rw [stage, ← mesh_one m]
  apply mesh_mono
  simpa using card_le_card (show passes m ⊆ Icc 1 m.factorial from filter_subset _ _)

lemma stage_works (m : ℕ) : Works m (stage m) := by
  by_cases h : (passes m).Nonempty
  · let i := (passes m).max' h
    have hi : i ∈ passes m := max'_mem _ _
    have hs : passes m ⊆ Icc 1 i := fun j hj =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hj).1).1, le_max' _ _ hj⟩
    have hc : #(passes m) ≤ i := by simpa using card_le_card hs
    exact ((product_iff m _).mp (mem_filter.mp hi).2).lower (mesh_mono m hc)
  · simpa [stage, mesh, not_nonempty_iff_eq_empty.mp h] using works_zero m

lemma rounded {m n k : ℕ} {c : ℝ} (hn : n ≤ m) (h : c * n ≤ (k : ℝ)) :
    mesh m ⌈c * m.factorial⌉₊ * n ≤ k := by
  by_cases he : n = 0
  · simp [he]
  obtain ⟨d,hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero he) hn
  have hk : ⌈c * m.factorial⌉₊ ≤ k*d := by
    rw [Nat.ceil_le, hd, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have hm : (0:ℝ) < m.factorial := by positivity
  rw [mesh, div_mul_eq_mul_div, div_le_iff₀ hm]
  calc
    _ ≤ ((k*d : ℕ) : ℝ) * n := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
    _ = _ := by rw [hd]; push_cast; ring

lemma stage_ge {m : ℕ} {c : ℝ} (hc : c ≤ 1) (hw : Works m c) : c ≤ stage m := by
  let q := ⌈c * m.factorial⌉₊
  have hq : q ≤ m.factorial := Nat.ceil_le.mpr
    (by simpa using mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ m.factorial by positivity))
  have h : Works m (mesh m q) := by
    intro A ha hn hg
    obtain ⟨S,hS,hs,hl⟩ := hw A ha hn hg
    exact ⟨S,hS,hs,rounded hn hl⟩
  have hs : Icc 1 q ⊆ passes m := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu.trans hq⟩,
      (product_iff _ _).mpr (h.lower (mesh_mono m hu))⟩
  have hh : q ≤ #(passes m) := by simpa using card_le_card hs
  exact (le_div_iff₀ (show (0:ℝ) < m.factorial by positivity)).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hh))

lemma decreasing : Antitone stage := by
  intro i j hij
  exact stage_ge (stage_le j) fun A ha hn => stage_works j A ha (hn.trans hij)

lemma stage_zero : stage 0 = 1 := by
  refine le_antisymm (stage_le _) (stage_ge le_rfl ?_)
  intro A _ hA _
  exact ⟨∅,Set.empty_subset _,by simp [IsSidon],by simp [Nat.eq_zero_of_le_zero hA]⟩

lemma glb : IsGLB (Set.range stage) (sSup {c | Erdos757.IsAdmissible c}) := by
  have hne : {c | Erdos757.IsAdmissible c}.Nonempty :=
    ⟨0,fun {A} ha hg => works_zero A.ncard A ha le_rfl hg⟩
  have hb : BddAbove {c | Erdos757.IsAdmissible c} :=
    ⟨1, fun _ h => admissible_le_one h⟩
  constructor
  · rintro _ ⟨m,rfl⟩
    apply csSup_le hne
    intro c hc
    exact stage_ge (admissible_le_one hc) fun _ ha _ hg => hc ha hg
  · intro c hc
    apply le_csSup hb
    intro A ha hg
    exact ((stage_works A.ncard).lower (hc (Set.mem_range_self _))) A ha le_rfl hg

lemma sum_gains : HasSum (fun j => stage j - stage (j+1))
    (1 - sSup {c | Erdos757.IsAdmissible c}) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => sub_nonneg.mpr (decreasing j.le_succ))]
  simp only [sum_range_sub', stage_zero]
  exact tendsto_const_nhds.sub (tendsto_atTop_isGLB decreasing glb)

end
end RelationMatrices

open RelationMatrices

noncomputable def OMA.answer : ℝ :=
  1 - ∑' j : ℕ, (stage j - stage (j+1))

theorem OMA.solution :
    Erdos757.erdos_757.answer = OMA.answer → type_of% @Erdos757.erdos_757 := by
  intro e _
  rw [e, OMA.answer, sum_gains.tsum_eq]
  ring
