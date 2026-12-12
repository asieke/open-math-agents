import FormalConjectures.ErdosProblems.«1183»
import Mathlib

/-!
# A two-sided partition sum for the Erdős–Ulam lattice problem

Let Q be 2^(2^n) and b = Q^3 + 1. Index an array by bit masks on the
vertices of the Boolean lattice. At mask L put b^popcount(L) if all
pairs of set bits have both their meet and join set, and zero otherwise.
Take the subset zeta transform Z. Compute the harmonic mean of the Q
numbers Z(A) Z(complement A). Let D be the integer order
of this mean, in base b. Only rational arithmetic and finite sums are
needed. The zeta transform can be evaluated by one pass per bit, adding
at each mask containing that bit the entry with that bit removed.
The number of masks is doubly exponential in n.

We prove f ≤ D ≤ 2f. The quantity D measures simultaneous packing in
the two colours, allowing a different size in each. The choice of base
absorbs both partition multiplicities and the cost of harmonic averaging.
Importantly D(m+n) ≥ D(m)+D(n)−1. The two coloured packings concatenate
on adjacent intervals, losing a boundary point in at most one colour.
Thus either the normalized capacity (D−1)/n converges to a finite slope C
with f(n) ≤ Cn+1 at every positive n, or f(n)/n tends to infinity.
Any finite block yields a lower certificate for the slope via repetition.

A second result is the explicit finite bound

  f(n) ≤ 2n (floor(log₂ n) + floor(log₂ (floor(log₂ n)+1)) + 8) + 2.

In fact 4(2k+1)^(2n) < 2^k suffices for f(n) < k. The key is a direct
two-tag encoding without needing a poset representation theorem.
Splitting any oversized family at a nonconstant bit leaves a smaller
closed family of at least half the size. Project a small sublattice to
all but one bit. Among the projections occurring with last bit zero,
the largest one determines all others by intersection. Dually the
smallest projection with last bit one determines that slice by union.
Allow empty slices. Each bit therefore costs only two tags among at
most 2k+1 options each. Finish with a union bound on colourings.

Credit for the halving and counting approach to @grigiq in the desk
notes of 5 December 2026. That hand argument gives a better leading
coefficient via a finer poset encoding. See also P. Chojecki,
https://www.ulam.ai/research/erdos1183.pdf . The explicit computation
above does not decide between linear and superlinear growth.
-/

namespace Bands
open Finset

abbrev Vert (n : ℕ) := Finset (Fin n)
abbrev Mask (n : ℕ) := Finset (Vert n)

variable {n : ℕ}
abbrev closed (L : Mask n) : Prop := ∀ a ∈ L, ∀ b ∈ L, a ∪ b ∈ L ∧ a ∩ b ∈ L
def table (A : Mask n) := A.powerset.filter closed
def cap (A : Mask n) := (table A).sup card
def both (A : Mask n) := cap A + cap Aᶜ
def mass (n : ℕ) := (univ : Finset (Mask n)).inf' univ_nonempty both

lemma mem {A L : Mask n} : L ∈ table A ↔ L ⊆ A ∧ closed L := by
  simp [table]

lemma sub_iff {L : Mask n} : IsSublattice (L : Set (Vert n)) ↔ closed L := by
  constructor
  · intro h a ha b hb
    exact ⟨h.1 ha hb,h.2 ha hb⟩
  · intro h
    exact ⟨fun _ ha _ hb => (h _ ha _ hb).1,fun _ ha _ hb => (h _ ha _ hb).2⟩

lemma table_ne (A : Mask n) : (table A).Nonempty :=
  ⟨∅,mem.mpr ⟨empty_subset _,by simp [closed]⟩⟩

lemma cap_le {A L : Mask n} (h : L ∈ table A) : L.card ≤ cap A := le_sup h

lemma attain (A : Mask n) : ∃ L ∈ table A, cap A = L.card :=
  exists_mem_eq_sup _ (table_ne A) _

lemma opt (n : ℕ) : ∃ A : Mask n, mass n = both A := by
  obtain ⟨A,_,h⟩ := exists_mem_eq_inf' univ_nonempty (both (n:=n))
  exact ⟨A,h⟩

lemma lower (A : Mask n) : mass n ≤ both A := inf'_le _ (mem_univ A)

def radix (n : ℕ) := Fintype.card (Mask n) ^ 3 + 1

def zeta (A : Mask n) : ℕ := ∑ L ∈ table A, radix n ^ L.card

lemma zeta_bounds (A : Mask n) :
    radix n ^ cap A ≤ zeta A ∧
    zeta A ≤ Fintype.card (Mask n) * radix n ^ cap A := by
  obtain ⟨L,hL,he⟩ := attain A
  have hr : 0 < radix n := by unfold radix; omega
  constructor
  · rw [he]
    exact single_le_sum (f:=fun B : Mask n => radix n ^ B.card) (fun _ _ => Nat.zero_le _) hL
  · refine le_trans (sum_le_card_nsmul _ _ _ (fun B hB =>
      Nat.pow_le_pow_right hr (cap_le hB))) ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_univ _)

def work (A : Mask n) := zeta A * zeta Aᶜ

lemma work_bounds (A : Mask n) :
    radix n ^ both A ≤ work A ∧
    work A ≤ Fintype.card (Mask n) ^ 2 * radix n ^ both A := by
  rw [work,both,pow_add]
  obtain ⟨hl,hu⟩ := zeta_bounds A
  obtain ⟨hl',hu'⟩ := zeta_bounds Aᶜ
  exact ⟨Nat.mul_le_mul hl hl',(Nat.mul_le_mul hu hu').trans_eq (by ring)⟩

def resistance (n : ℕ) : ℚ := ∑ A : Mask n, (work A : ℚ)⁻¹
def digits (n : ℕ) : ℕ := Nat.log (radix n) ⌊(Fintype.card (Mask n) : ℚ) / resistance n⌋₊

lemma work_pos (A : Mask n) : 0 < work A :=
  (pow_pos (Nat.succ_pos _) _).trans_le (work_bounds A).1

lemma decode (n : ℕ) : digits n = mass n := by
  let b := radix n
  let q := Fintype.card (Mask n)
  have hq : 0 < q := Fintype.card_pos
  have hb : 1 < b := Nat.lt_add_of_pos_left (pow_pos hq _)
  have hbp : 0 < b := by omega
  have hw (A : Mask n) : (0:ℚ) < work A := by exact_mod_cast work_pos A
  have hR : 0 < resistance n :=
    sum_pos (fun A _ => inv_pos.mpr (hw A)) univ_nonempty
  have hu : resistance n ≤ (q:ℚ) * ((b:ℚ)^mass n)⁻¹ := by
    have h (A : Mask n) (_ : A ∈ univ) : (work A : ℚ)⁻¹ ≤ ((b:ℚ)^mass n)⁻¹ := by
      rw [← one_div,← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (Nat.pow_le_pow_right hbp (lower A)).trans (work_bounds A).1
    simpa [resistance,q] using sum_le_card_nsmul univ _ _ h
  obtain ⟨A,he⟩ := opt n
  have hl : (work A : ℚ)⁻¹ ≤ resistance n :=
    single_le_sum (f:=fun U : Mask n => (work U : ℚ)⁻¹)
      (fun U _ => (inv_pos.mpr (hw U)).le) (mem_univ A)
  apply le_antisymm
  · apply Nat.lt_succ_iff.mp
    apply Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _)
    refine (Nat.floor_lt (by positivity)).mpr ?_
    have hk : q * work A < b ^ (mass n + 1) := by
      refine (Nat.mul_le_mul_left q (work_bounds A).2).trans_lt ?_
      rw [he,pow_succ]
      change q * (q ^ 2 * b ^ both A) < b ^ both A * (q^3+1)
      nlinarith only [pow_pos hbp (both A)]
    calc
      (q:ℚ) / resistance n ≤ (q:ℚ) / (work A : ℚ)⁻¹ :=
        div_le_div_of_nonneg_left (by positivity) (inv_pos.mpr (hw A)) hl
      _ < ↑(b ^ (mass n+1)) := by rw [div_inv_eq_mul]; exact_mod_cast hk
  · apply Nat.le_log_of_pow_le hb
    apply Nat.le_floor
    rw [Nat.cast_pow,le_div_iff₀ hR]
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (b:ℚ)^mass n)).trans_eq
      (by field_simp; rfl)

end Bands

namespace Bands
open Finset

variable {n : ℕ}

lemma score_le (k : ℕ)
    (hk : ∀ c : Vert n → Bool, ∃ L : Mask n,
      k ≤ L.card ∧ Erdos1183.IsMonochromatic c L ∧ IsSublattice (L : Set (Vert n))) :
    k ≤ Erdos1183.f n := by
  refine le_csSup ⟨Fintype.card (Vert n),?_⟩ hk
  intro m hm
  obtain ⟨L,hL,_⟩ := hm fun _ => true
  exact hL.trans (card_le_univ _)

lemma max_score (n : ℕ) (c : Vert n → Bool) :
    ∃ L : Mask n, Erdos1183.f n ≤ L.card ∧ Erdos1183.IsMonochromatic c L ∧ IsSublattice (L : Set (Vert n)) := by
  let S := {m : ℕ | ∀ c : Vert n → Bool, ∃ L : Mask n,
    m ≤ L.card ∧ Erdos1183.IsMonochromatic c L ∧ IsSublattice (L : Set (Vert n))}
  have hn : S.Nonempty := ⟨0, fun _ => ⟨∅,Nat.zero_le _,⟨true,by simp⟩,
    sub_iff.mpr (by simp [closed])⟩⟩
  have hb : BddAbove S := ⟨Fintype.card (Vert n),by
    intro m hm
    obtain ⟨L,hL,_⟩ := hm fun _ => true
    exact hL.trans (card_le_univ _)⟩
  exact (Nat.sSup_mem hn hb) c

theorem comparison (n : ℕ) : Erdos1183.f n ≤ mass n ∧ mass n ≤ 2 * Erdos1183.f n := by
  constructor
  · obtain ⟨A,he⟩ := opt n
    obtain ⟨L,hL,⟨b,hb⟩,hsub⟩ := max_score n (fun x => decide (x ∈ A))
    rw [he,both]
    cases b
    · apply hL.trans
      apply le_add_left
      apply cap_le
      exact mem.mpr ⟨fun x hx => mem_compl.mpr (by simpa using hb x hx),sub_iff.mp hsub⟩
    · apply hL.trans
      apply le_add_right
      apply cap_le
      exact mem.mpr ⟨fun x hx => by simpa using hb x hx,sub_iff.mp hsub⟩
  · suffices hh : (mass n + 1) / 2 ≤ Erdos1183.f n by omega
    apply score_le
    intro c
    let A := univ.filter fun x => c x = true
    obtain ⟨L,hL,hl⟩ := attain A
    obtain ⟨R,hR,hr⟩ := attain Aᶜ
    have hm := lower A
    rw [both,hl,hr] at hm
    by_cases h : (mass n + 1) / 2 ≤ L.card
    · exact ⟨L,h,⟨true,fun x hx => (mem_filter.mp ((mem.mp hL).1 hx)).2⟩,
        sub_iff.mpr (mem.mp hL).2⟩
    · refine ⟨R,by omega,⟨false,fun x hx => ?_⟩,sub_iff.mpr (mem.mp hR).2⟩
      have hh := mem_compl.mp ((mem.mp hR).1 hx)
      simpa [A] using hh

end Bands

namespace Bands
open Finset
variable {m n r : ℕ}

structure Move (m n : ℕ) where
  f : Vert m → Vert n
  inj : Function.Injective f
  join : ∀ a b, f (a ∪ b) = f a ∪ f b
  meet : ∀ a b, f (a ∩ b) = f a ∩ f b

def pull (e : Move m n) (A : Mask n) : Mask m := univ.filter fun x => e.f x ∈ A

lemma lift_cap (e : Move m n) (A : Mask n) :
    ∃ L ∈ table A, cap (pull e A) = L.card ∧ ∀ y ∈ L, ∃ x, e.f x = y := by
  obtain ⟨U,hu,he⟩ := attain (pull e A)
  obtain ⟨hs,hc⟩ := mem.mp hu
  refine ⟨U.image e.f,mem.mpr ⟨?_,?_⟩,by rw [card_image_of_injective _ e.inj,he],?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp (hs hx)).2
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact ⟨mem_image.mpr ⟨_,(hc _ hx _ hy).1,e.join x y⟩,
      mem_image.mpr ⟨_,(hc _ hx _ hy).2,e.meet x y⟩⟩
  · intro y hy
    obtain ⟨x,_,h⟩ := mem_image.mp hy
    exact ⟨x,h⟩

lemma concat (l : Move m r) (u : Move n r) (c : Vert r)
    (hl : ∀ x, l.f x ⊆ c) (hu : ∀ y, c ⊆ u.f y) (A : Mask r) :
    cap (pull l A) + cap (pull u A) ≤ cap A + if c ∈ A then 1 else 0 := by
  obtain ⟨L,hL,he,hlo⟩ := lift_cap l A
  obtain ⟨U,hU,he',hup⟩ := lift_cap u A
  obtain ⟨hs,hc⟩ := mem.mp hL
  obtain ⟨ht,hd⟩ := mem.mp hU
  have h1 (x) (hx : x ∈ L) : x ⊆ c := by obtain ⟨i,rfl⟩ := hlo x hx; exact hl i
  have h2 (x) (hx : x ∈ U) : c ⊆ x := by obtain ⟨i,rfl⟩ := hup x hx; exact hu i
  have hcross (x) (hx : x ∈ L) (y) (hy : y ∈ U) :
      x ∪ y ∈ L ∪ U ∧ x ∩ y ∈ L ∪ U := by
    have hxy := (h1 x hx).trans (h2 y hy)
    rw [union_eq_right.mpr hxy,inter_eq_left.mpr hxy]
    exact ⟨mem_union_right _ hy,mem_union_left _ hx⟩
  have hh : L ∪ U ∈ table A := by
    refine mem.mpr ⟨union_subset hs ht,?_⟩
    intro x hx y hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact ⟨mem_union_left _ (hc _ hx _ hy).1,mem_union_left _ (hc _ hx _ hy).2⟩
    · exact hcross x hx y hy
    · rw [union_comm x y,inter_comm x y]
      exact hcross y hy x hx
    · exact ⟨mem_union_right _ (hd _ hx _ hy).1,mem_union_right _ (hd _ hx _ hy).2⟩
  have heq (x) (hx : x ∈ L ∩ U) : x = c :=
    Subset.antisymm (h1 _ (mem_inter.mp hx).1) (h2 _ (mem_inter.mp hx).2)
  rw [he,he',← card_union_add_card_inter]
  apply Nat.add_le_add (cap_le hh)
  split
  · exact card_le_one.mpr fun a ha b hb => (heq a ha).trans (heq b hb).symm
  next h =>
    have hz : L ∩ U = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
      h (heq a ha ▸ hs (mem_inter.mp ha).1)
    simp [hz]

def lo (m n : ℕ) : Move m (m+n) where
  f := image (Fin.castAdd n)
  inj := image_injective (Fin.castAdd_injective _ _)
  join _ _ := image_union _ _
  meet _ _ := image_inter _ _ (Fin.castAdd_injective _ _)

def mid (m n : ℕ) : Vert (m+n) := (lo m n).f univ

def hi (m n : ℕ) : Move n (m+n) where
  f y := mid m n ∪ image (Fin.natAdd m) y
  inj := by
    have h (y : Vert n) (i : Fin n) :
        Fin.natAdd m i ∈ mid m n ∪ image (Fin.natAdd m) y ↔ i ∈ y := by
      have hh : Fin.natAdd m i ∈ image (Fin.natAdd m) y ↔ i ∈ y := by
        simp [mem_image, (Fin.natAdd_injective n m).eq_iff]
      rw [mem_union,hh,or_iff_right_iff_imp]
      intro hv
      obtain ⟨j,_,he⟩ := mem_image.mp hv
      have h' := congrArg Fin.val he
      simp only [Fin.val_castAdd,Fin.val_natAdd] at h'
      omega
    intro a b hab
    dsimp only at hab
    ext i
    rw [← h a i,hab,h]
  join := by intro a b; rw [image_union]; exact union_union_distrib_left _ _ _
  meet := by intro a b; rw [image_inter _ _ (Fin.natAdd_injective _ _),union_inter_distrib_left]

theorem mass_add (m n : ℕ) : mass m + mass n ≤ mass (m+n) + 1 := by
  obtain ⟨A,hA⟩ := opt (m+n)
  have hl (x) : (lo m n).f x ⊆ mid m n := image_mono _ (subset_univ x)
  have hu (x) : mid m n ⊆ (hi m n).f x := subset_union_left
  have h := concat _ _ _ hl hu A
  have h' := concat _ _ _ hl hu Aᶜ
  have he {k : ℕ} (e : Move k (m+n)) : pull e Aᶜ = (pull e A)ᶜ := by
    ext i
    simp [pull]
  rw [he,he] at h'
  rw [hA,both]
  refine (Nat.add_le_add (lower (pull (lo m n) A)) (lower (pull (hi m n) A))).trans ?_
  unfold both
  by_cases hmid : mid m n ∈ A <;> simp [hmid] at h h' <;> omega

end Bands

namespace Bands
open Finset
variable {n : ℕ}

def slice (L : Mask n) (i : Fin n) (b : Bool) :=
  L.filter fun x => decide (i ∈ x) = b

def proj (i : Fin n) (L : Mask n) := L.image fun x => x.erase i

lemma slice_closed {L : Mask n} (h : closed L) (i : Fin n) (b : Bool) :
    closed (slice L i b) := by
  intro a ha c hc
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  obtain ⟨hc,hf⟩ := mem_filter.mp hc
  obtain ⟨hj,hm⟩ := h _ ha _ hc
  cases b <;> simp_all [slice]

lemma proj_closed {L : Mask n} (h : closed L) (i : Fin n) :
    closed (proj i L) := by
  intro a ha c hc
  obtain ⟨a,ha₁,rfl⟩ := mem_image.mp ha
  obtain ⟨c,hc₁,rfl⟩ := mem_image.mp hc
  exact ⟨mem_image.mpr ⟨_,(h a ha₁ c hc₁).1,by ext; simp; tauto⟩,
    mem_image.mpr ⟨_,(h a ha₁ c hc₁).2,by ext; simp; tauto⟩⟩

def tags (P : Mask n) := insert (none : Option (Vert n)) (P.image some)

def band (P : Mask n) (v : Option (Vert n)) (b : Bool) : Mask n :=
  match v with
  | none => ∅
  | some a => P.filter fun x => if b then a ⊆ x else x ⊆ a

lemma encode_slice {L : Mask n} (h : closed L) (i : Fin n) (b : Bool) :
    ∃ v ∈ tags (proj i L), proj i (slice L i b) = band (proj i L) v b := by
  let T := slice L i b
  have ht := slice_closed h i b
  by_cases he : T.Nonempty
  · have hex : ∃ a ∈ T, ∀ y ∈ T, if b then a ⊆ y else y ⊆ a := by
      cases b
      · obtain ⟨a,ha,hu⟩ := exists_max_image T card he
        refine ⟨a,ha,fun y hy => ?_⟩
        have hh : a = a ∪ y := eq_of_subset_of_card_le subset_union_left
          (hu _ (ht _ ha _ hy).1)
        exact hh.symm ▸ (show y ⊆ a ∪ y from subset_union_right)
      · obtain ⟨a,ha,hu⟩ := exists_min_image T card he
        refine ⟨a,ha,fun y hy => ?_⟩
        have hh : a ∩ y = a := eq_of_subset_of_card_le inter_subset_left
          (hu _ (ht _ ha _ hy).2)
        exact hh ▸ (show a ∩ y ⊆ y from inter_subset_right)
    obtain ⟨a,ha,hu⟩ := hex
    obtain ⟨hal,hb⟩ := mem_filter.mp ha
    refine ⟨some (a.erase i),mem_insert_of_mem (mem_image_of_mem _
      (show a.erase i ∈ proj i L from mem_image_of_mem _ hal)),?_⟩
    ext x
    rw [band,mem_filter]
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have hc := hu _ hy
      exact ⟨mem_image_of_mem _ (mem_filter.mp hy).1, by
        cases b <;> exact erase_subset_erase i hc⟩
    · rintro ⟨hx,hc⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      cases b
      · simp at hb hc
        refine mem_image.mpr ⟨y ∩ a,mem_filter.mpr ⟨(h _ hy _ hal).2,by simp [hb]⟩,?_⟩
        ext j
        simp only [mem_erase,mem_inter]
        exact ⟨fun hj => ⟨hj.1,hj.2.1⟩,fun hj => ⟨hj.1,hj.2,(mem_erase.mp (hc
          (mem_erase.mpr hj))).2⟩⟩
      · simp at hb hc
        refine mem_image.mpr ⟨y ∪ a,mem_filter.mpr ⟨(h _ hy _ hal).1,by simp [hb]⟩,?_⟩
        ext j
        simp only [mem_erase,mem_union]
        exact ⟨fun hj => ⟨hj.1,hj.2.elim id (fun hja => (mem_erase.mp (hc
          (mem_erase.mpr ⟨hj.1,hja⟩))).2)⟩,fun hj => ⟨hj.1,Or.inl hj.2⟩⟩
  · exact ⟨none,mem_insert_self _ _,by
      change proj i T = ∅
      rw [not_nonempty_iff_eq_empty.mp he]
      simp [proj]⟩

end Bands

namespace Bands
open Finset
variable {n : ℕ}

def rebuild (i : Fin n) (P : Mask n) (v : Option (Vert n) × Option (Vert n)) :=
  band P v.1 false ∪ (band P v.2 true).image (insert i)

lemma rebuild_eq {L : Mask n} (h : closed L) (i : Fin n) :
    L ∈ ((tags (proj i L)) ×ˢ (tags (proj i L))).image (rebuild i (proj i L)) := by
  obtain ⟨a,ha,he⟩ := encode_slice h i false
  obtain ⟨b,hb,hf⟩ := encode_slice h i true
  refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
  change band (proj i L) a false ∪ (band (proj i L) b true).image (insert i) = L
  rw [← he,← hf]
  ext x
  rw [mem_union]
  constructor
  · rintro (hx|hx)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      simp [slice] at hy
      rw [erase_eq_of_notMem hy.2]; exact hy.1
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      simp [slice] at hy
      rw [insert_erase hy.2]
      exact hy.1
  · intro hx
    by_cases hi : i ∈ x
    · exact Or.inr (mem_image.mpr ⟨x.erase i,mem_image_of_mem _
        (show x ∈ slice L i true by simp [slice,hx,hi]),insert_erase hi⟩)
    · exact Or.inl (mem_image.mpr ⟨x,by simp [slice,hx,hi],erase_eq_of_notMem hi⟩)

def small (S : Vert n) (k : ℕ) :=
  (table S.powerset).filter fun L => L.card ≤ k

lemma small_iff {S : Vert n} {k : ℕ} {L : Mask n} :
    L ∈ small S k ↔ (L ⊆ S.powerset ∧ closed L) ∧ L.card ≤ k := by
  rw [small,mem_filter,mem]

lemma count_small (S : Vert n) (k : ℕ) :
    (small S k).card ≤ 2 * ((k+1)^2) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have h : small (∅ : Vert n) k ⊆ (∅ : Vert n).powerset.powerset :=
      fun _ hL => mem_powerset.mpr (small_iff.mp hL).1.1
    simpa [card_powerset] using card_le_card h
  | @insert i S hi ih =>
    have hg (L) (hL : L ∈ small (insert i S) k) : proj i L ∈ small S k := by
      obtain ⟨⟨hs,hc⟩,hl⟩ := small_iff.mp hL
      refine small_iff.mpr ⟨⟨?_,proj_closed hc i⟩,card_image_le.trans hl⟩
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      apply mem_powerset.mpr
      intro j hj
      obtain ⟨hj',hja⟩ := mem_erase.mp hj
      exact (mem_insert.mp (mem_powerset.mp (hs ha) hja)).resolve_left hj'
    have hu (P) (hP : P ∈ small S k) :
        ((small (insert i S) k).filter fun L => proj i L = P).card ≤ (k+1)^2 := by
      have hsub : ((small (insert i S) k).filter fun L => proj i L = P) ⊆
          (tags P ×ˢ tags P).image (rebuild i P) := by
        intro L hL
        obtain ⟨hL,he⟩ := mem_filter.mp hL
        rw [← he]
        exact rebuild_eq (small_iff.mp hL).1.2 _
      have hb : (tags P).card ≤ k+1 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right
          (card_image_le.trans (small_iff.mp hP).2) 1)
      apply (card_le_card hsub).trans
      apply card_image_le.trans
      rw [card_product,pow_two]
      exact Nat.mul_le_mul hb hb
    rw [card_insert_of_notMem hi,pow_succ]
    refine (card_le_mul_card_image_of_maps_to hg _ hu).trans
      ((Nat.mul_le_mul_left _ ih).trans_eq ?_)
    ring

end Bands

namespace Bands
open Finset

variable {n : ℕ}

lemma trim {L : Mask n} (hc : closed L) {k : ℕ} (hk : k ≤ L.card) :
    ∃ U ⊆ L, closed U ∧ k ≤ U.card ∧ U.card ≤ 2*k := by
  classical
  let S := (table L).filter fun U => k ≤ U.card
  have hs : S.Nonempty :=
    ⟨L,mem_filter.mpr ⟨mem.mpr ⟨Subset.rfl,hc⟩,hk⟩⟩
  obtain ⟨U,hu,hmin⟩ := exists_min_image S card hs
  obtain ⟨ht,hk'⟩ := mem_filter.mp hu
  obtain ⟨hsub,hu'⟩ := mem.mp ht
  refine ⟨U,hsub,hu',hk',?_⟩
  by_contra! h
  have hk0 : 0 < k := by
    by_contra! h0
    have hg := hmin ∅ (mem_filter.mpr ⟨mem.mpr ⟨empty_subset _,by simp [closed]⟩,
      h0.trans (Nat.zero_le _)⟩)
    simp at hg
    simp [hg] at h
  have hdiff :=
    (show ¬(∀ a ∈ U, ∀ b ∈ U, a = b) from fun hz =>
      (by have := card_le_one.mpr hz; omega))
  push Not at hdiff
  obtain ⟨a,ha,b,hb,hab⟩ := hdiff
  have hi : ∃ i, ¬(i ∈ a ↔ i ∈ b) := by
    by_contra! hh
    exact hab (Finset.ext hh)
  obtain ⟨i,hi⟩ := hi
  have hlt (v : Bool) : (slice U i v).card < k := by
    have hss : slice U i v ⊆ U := filter_subset _ _
    by_contra! hge
    have hh := hmin (slice U i v) (mem_filter.mpr
      ⟨mem.mpr ⟨hss.trans hsub,slice_closed hu' i v⟩,hge⟩)
    have he := eq_of_subset_of_card_le hss hh
    have hx (x) (hm : x ∈ U) : decide (i ∈ x) = v := (mem_filter.mp
      (show x ∈ slice U i v by rwa [he])).2
    exact hi (by simpa using (hx a ha).trans (hx b hb).symm)
  have he : (slice U i true).card + (slice U i false).card = U.card := by
    simpa [slice] using card_filter_add_card_filter_not (s:=U) (fun x => i ∈ x)
  have := hlt true
  have := hlt false
  omega

def event (U : Mask n) := Uᶜ.powerset ∪ Uᶜ.powerset.image (fun A => Aᶜ)

lemma event_mem {U A : Mask n} (h : U ⊆ A ∨ U ⊆ Aᶜ) : A ∈ event U := by
  rw [event,mem_union]
  rcases h with h|h
  · exact Or.inr (mem_image.mpr ⟨Aᶜ,mem_powerset.mpr (compl_le_compl h),compl_compl A⟩)
  · exact Or.inl (mem_powerset.mpr (by
      intro a ha
      exact mem_compl.mpr fun hu => mem_compl.mp (h hu) ha))

lemma event_le (U : Mask n) {k : ℕ} (hk : k ≤ U.card) :
    (event U).card * 2^k ≤ 2 * 2^Fintype.card (Vert n) := by
  have hh : (event U).card ≤ 2 * 2^Uᶜ.card := by
    rw [event,two_mul,← card_powerset]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  apply (Nat.mul_le_mul hh (Nat.pow_le_pow_right (by decide : 0 < 2) hk)).trans
  rw [mul_assoc,← pow_add,card_compl,Nat.sub_add_cancel (card_le_univ _)]

theorem cutoff (n k : ℕ) (h : 4 * ((2*k+1)^2)^n < 2^k) : Erdos1183.f n < k := by
  classical
  by_contra! hf
  let C := (small (univ : Vert n) (2*k)).filter fun L => k ≤ L.card
  have hall : (univ : Finset (Mask n)) ⊆ C.biUnion event := by
    intro A _
    obtain ⟨L,hL,⟨b,hb⟩,hl⟩ := max_score n fun x => decide (x ∈ A)
    obtain ⟨U,hu,hc,hk,hd⟩ := trim (sub_iff.mp hl) (hf.trans hL)
    have he : U ∈ C := mem_filter.mpr ⟨small_iff.mpr ⟨⟨fun B _ =>
      mem_powerset.mpr (subset_univ B),hc⟩,hd⟩,hk⟩
    refine mem_biUnion.mpr ⟨U,he,event_mem ?_⟩
    cases b
    · exact Or.inr fun x hx => mem_compl.mpr (by simpa using hb x (hu hx))
    · exact Or.inl fun x hx => by simpa using hb x (hu hx)
  let M := Fintype.card (Vert n)
  have h1 : 2^M ≤ ∑ U ∈ C, (event U).card := by
    simpa [M,Mask] using (card_le_card hall).trans card_biUnion_le
  have h2 : (∑ U ∈ C, (event U).card) * 2^k ≤ C.card * (2 * 2^M) := by
    rw [sum_mul]
    simpa using sum_le_card_nsmul C (fun U => (event U).card * 2^k) (2 * 2^M)
      (fun U hU => event_le U (mem_filter.mp hU).2)
  have h3 : C.card ≤ 2 * ((2*k+1)^2)^n := by
    simpa using (card_filter_le (small (univ : Vert n) (2*k)) (fun L => k ≤ L.card)).trans
      (count_small _ _)
  have hh : 2^M * 2^k ≤ 2^M * (4 * ((2*k+1)^2)^n) :=
    (Nat.mul_le_mul_right _ h1).trans (h2.trans ((Nat.mul_le_mul_right _ h3).trans_eq (by ring)))
  exact (not_lt.mpr hh) (Nat.mul_lt_mul_of_pos_left h (by positivity))

end Bands

namespace Bands

theorem explicit_upper (n : ℕ) (hn : 1 ≤ n) :
    Erdos1183.f n ≤ 2*n*(Nat.log 2 n + Nat.log 2 (Nat.log 2 n+1) + 8) + 2 := by
  let a := Nat.log 2 n + 1
  let b := Nat.log 2 a + 1
  let t := a + b + 6
  let k := 2*n*t+3
  have ha : 1 ≤ a := Nat.succ_pos _
  have hb : b ≤ a+1 := Nat.succ_le_succ (Nat.log_le_self _ _)
  have he : t = Nat.log 2 n + Nat.log 2 (Nat.log 2 n+1) + 8 := by
    unfold t b a
    omega
  have h1 : n ≤ 2^a := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have h2 : a ≤ 2^b := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).le
  have ht : 2*k+1 ≤ 2^t := by
    have hf := Nat.mul_le_mul h1 h2
    have hg := Nat.mul_le_mul_left n hb
    have hh : n ≤ n*a := Nat.le_mul_of_pos_right _ ha
    rw [show 2^t = 2^a * 2^b * 64 by unfold t; rw [pow_add,pow_add]; norm_num]
    unfold k t
    nlinarith only [hn,hf,hg,hh]
  have hd : 4 * ((2*k+1)^2)^n < 2^k := by
    calc
      _ ≤ 4 * ((2^t)^2)^n := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left ht _) _)
      _ = 2^(2+ t*2*n) := by rw [← pow_mul, ← pow_mul, pow_add 2 2 (t*2*n)]; rw [mul_assoc t 2 n]; norm_num
      _ < 2^k := by
        apply Nat.pow_lt_pow_right (by decide : 1 < 2)
        unfold k
        rw [show t*2*n = 2*n*t by ring]
        omega
  have hz := cutoff n k hd
  rw [← he]
  exact Nat.le_of_lt_succ hz

end Bands

namespace Bands
open Finset Filter Asymptotics Topology

theorem digits_add (m n : ℕ) : digits m + digits n ≤ digits (m+n) + 1 := by
  simp only [decode]
  exact mass_add _ _

lemma cost_subadditive : Subadditive (fun n => (1:ℝ) - digits n) := by
  intro m n
  have h : (digits m : ℝ) + digits n ≤ (digits (m+n) : ℝ) + 1 := by
    exact_mod_cast digits_add m n
  linarith

/-- Either a limiting capacity per dimension controls every finite block,
or the forced sublattice size grows faster than every linear function. -/
theorem dichotomy :
    (∃ C : ℝ, Tendsto (fun n : ℕ => ((digits n : ℝ)-1)/n) atTop (𝓝 C) ∧
      ∀ n : ℕ, 0 < n → (Erdos1183.f n : ℝ) ≤ C * n + 1) ∨
    Tendsto (fun n : ℕ => (Erdos1183.f n : ℝ) / n) atTop atTop := by
  let u (n : ℕ) := (1:ℝ) - digits n
  have h : Subadditive u := cost_subadditive
  by_cases hb : BddBelow (Set.range fun n : ℕ => u n / n)
  · left
    refine ⟨-h.lim,?_,?_⟩
    · simpa [u,← neg_div] using (h.tendsto_lim hb).neg
    intro n hn
    have hs := (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp (h.lim_le_div hb hn.ne')
    have hw : (Erdos1183.f n : ℝ) ≤ digits n := Nat.cast_le.mpr (by rw [decode]; exact (comparison n).1)
    unfold u at hs
    linarith
  · right
    apply tendsto_atTop.2
    intro a
    have hex : ∃ n : ℕ, u n / n < min 0 (-(2*a)) := by
      by_contra! hh
      exact hb ⟨min 0 (-(2*a)),by rintro _ ⟨n,rfl⟩; exact hh n⟩
    obtain ⟨n,hn⟩ := hex
    obtain ⟨hl,hr⟩ := lt_min_iff.mp hn
    have hne : n ≠ 0 := by rintro rfl; simp at hl
    filter_upwards [h.eventually_div_lt_of_div_lt hne hr,eventually_ge_atTop 1] with k hk hk'
    have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [div_lt_iff₀ hp] at hk
    have hw : (digits k : ℝ) ≤ 2 * Erdos1183.f k := by rw [decode]; exact_mod_cast (comparison k).2
    apply (le_div_iff₀ hp).mpr
    unfold u at hk
    linarith

end Bands

noncomputable def OMA.answer : ℕ → ℝ := fun n => Bands.digits n

open Filter Asymptotics in
theorem OMA.solution : Erdos1183.erdos_1183.parts.i.answer = OMA.answer →
    type_of% @Erdos1183.erdos_1183.parts.i := by
  intro h
  rw [h]
  constructor
  · apply isBigO_iff.mpr
    refine ⟨1,Eventually.of_forall fun n => ?_⟩
    simp only [OMA.answer,Bands.decode,Real.norm_natCast,one_mul]
    exact_mod_cast (Bands.comparison n).1
  · apply isBigO_iff.mpr
    refine ⟨2,Eventually.of_forall fun n => ?_⟩
    simp only [OMA.answer,Bands.decode,Real.norm_natCast]
    exact_mod_cast (Bands.comparison n).2
