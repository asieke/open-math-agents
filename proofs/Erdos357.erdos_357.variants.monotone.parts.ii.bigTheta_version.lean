import FormalConjectures.ErdosProblems.«357»
import Mathlib

/-!
# Binary multiplication and a tunable estimate for monotone distinct sums
Erdős problem 357. https://www.erdosproblems.com/357
Proof by @asieke with GPT-6.3 Astra.

Given an integer interval T, let B = 2^|T| + 1. For each subset S of T,
write down its partial sums in increasing element order, including zero.
Call this list L, of length q, and put M = sum(S). Form the integer

    (Σ_{s in L} 2^s) (Σ_{s in L} 2^(M-s)) − q 2^M.

If its binary population count is q(q−1), contribute B^|S|. Otherwise
contribute zero. Let R(T) be the integer logarithm to base B of the sum
of contributions. For any d ≥ 1 take w = floor(n/d)+1. Compute

    A(n,d) = Σ_{0 ≤ i < d} R((iw,(i+1)w] ∩ [1,n]).

We prove h(n) ≤ A(n,d) ≤ d h(n) with at most d 2^w masks.
All intermediates for individual masks have polynomial bit length in n.
In particular A(n,64)/8, our answer, is within a factor eight in both
directions using at most 128 · 2^(n/64) masks. A second regime gives
asymptotic equivalence. Put t = floor((n/2)^(1/4)). We prove

    (1−1/t) h(n) ≤ R((t,n]) ≤ h(n)    when t > 0,

using 2^(n−t) masks. See estimate, gain, saved and accurate below.

The key identity is the equality case of binary carry loss. Off the center
of the product we have one power of two per ordered pair of distinct
prefixes. Each carry strictly decreases the number of terms. The positive
differences between prefixes are exactly the nonempty interval sums. This
connects one bit count to all the constraints. Singletons force a monotone
word to be strictly increasing, and intersecting it with a band gives a
contiguous subword, hence preserves the condition. The second estimate uses
a run of m consecutive integers just above m² and the fact that discarding
the first t possible values costs at most t terms.

This is an arithmetic growth estimate with a time versus precision tradeoff.
It leaves the sublinearity question open. Our earlier submission for the
strict variant, PR 262583, used a different word energy argument. No result
from that submission is needed here.
-/

open Finset
namespace Binary357
variable {α : Type}

lemma different (S : Finset α) (f : α → ℕ) (hf : Set.InjOn f S) :
    (∑ i ∈ S, 2 ^ f i).bitIndices.length = S.card := by
  classical
  rw [← sum_image hf (f := fun j => (2:ℕ)^j)]
  have e := Nat.bitIndices_sum_map_two_pow (sortedLT_sort (S.image f))
  rw [← List.sum_toFinset _ (sort_nodup _ _),sort_toFinset] at e
  rw [e,length_sort,card_image_iff.mpr hf]

lemma weight (S : Finset α) (f : α → ℕ) :
    (∑ i ∈ S, 2 ^ f i).bitIndices.length ≤ S.card ∧
    ((∑ i ∈ S, 2 ^ f i).bitIndices.length = S.card ↔ Set.InjOn f S) := by
  classical
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases hi : Set.InjOn f S
    · simp [different S f hi,hi]
    unfold Set.InjOn at hi
    push Not at hi
    obtain ⟨a,ha,b,hb,he,hne⟩ := hi
    let g (x : α) := if x = a then f x + 1 else f x
    have hm : a ∈ S.erase b := mem_erase.mpr ⟨hne,ha⟩
    have eq : ∑ x ∈ S, 2^f x = ∑ x ∈ S.erase b, 2^g x := by
      rw [← add_sum_erase _ _ hb,← add_sum_erase _ _ hm, ← add_sum_erase _ (fun x => 2^g x) hm]
      have ha' : g a = f a + 1 := if_pos rfl
      have et : (∑ x ∈ (S.erase b).erase a, 2^g x) =
          ∑ x ∈ (S.erase b).erase a, 2^f x := by
        apply sum_congr rfl
        intro x hx
        rw [show g x = f x from if_neg (mem_erase.mp hx).1]
      rw [ha',pow_succ,et,he]
      ring
    have hlt := (ih _ (erase_ssubset hb) g).1.trans_lt (card_erase_lt_of_mem hb)
    rw [eq]
    exact ⟨hlt.le, iff_of_false hlt.ne (fun h => hne (h ha hb he))⟩

end Binary357

open Finset
namespace Binary357

def total (S : Finset ℕ) := ∑ i ∈ S, i

def block (S T : Finset ℕ) := T ⊆ S ∧
  ∀ a ∈ T, ∀ b ∈ T, ∀ x ∈ S, a ≤ x → x ≤ b → x ∈ T

def good (S : Finset ℕ) := Set.InjOn total {T | block S T}

def initial (S : Finset ℕ) (i : ℕ) := total (S.filter (· ≤ i))

def part (S : Finset ℕ) (i j : ℕ) := S.filter fun x => i < x ∧ x ≤ j

def cuts (S : Finset ℕ) := insert 0 S

variable {S T U : Finset ℕ} {a b i j : ℕ}

lemma restrict (h : good S) (hb : block S T) : good T := by
  have sub {U : Finset ℕ} (hu : block T U) : block S U := by
    refine ⟨hu.1.trans hb.1,?_⟩
    intro a ha b hb' x hx h₁ h₂
    exact hu.2 a ha b hb' x (hb.2 a (hu.1 ha) b (hu.1 hb') x hx h₁ h₂) h₁ h₂
  exact fun _ hu _ hv => h (sub hu) (sub hv)

lemma interval (S : Finset ℕ) (i j : ℕ) : block S (part S i j) := by
  refine ⟨filter_subset _ _,?_⟩
  intro a ha b hb x hx h₁ h₂
  exact mem_filter.mpr ⟨hx, (mem_filter.mp ha).2.1.trans_le h₁,h₂.trans (mem_filter.mp hb).2.2⟩

lemma initial_sum (S : Finset ℕ) (h : i ≤ j) :
    initial S j = initial S i + total (part S i j) := by
  have e : S.filter (· ≤ j) = S.filter (· ≤ i) ∪ part S i j := by
    ext a
    simp only [part,mem_filter,mem_union]
    grind
  have hd : Disjoint (S.filter (· ≤ i)) (part S i j) := by
    rw [disjoint_left]
    exact fun _ h₁ h₂ => (mem_filter.mp h₂).2.1.not_ge (mem_filter.mp h₁).2
  unfold initial total
  rw [e,sum_union hd]

lemma end_in (hj : j ∈ cuts S) (h : i < j) : j ∈ part S i j := by
  exact mem_filter.mpr ⟨(mem_insert.mp hj).resolve_left (by omega),h,le_rfl⟩

lemma inc (hj : j ∈ cuts S) (h : i < j) : initial S i < initial S j := by
  rw [initial_sum S h.le]
  have he : j ≤ total (part S i j) :=
    single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (end_in hj h)
  omega

lemma unique (ha : a ∈ cuts S) (hb : b ∈ cuts S) (hi : i ∈ cuts S) (hj : j ∈ cuts S)
    (hab : a < b) (hij : i < j) (he : part S a b = part S i j) : a = i ∧ b = j := by
  have hu := (mem_filter.mp (he ▸ end_in hb hab : b ∈ part S i j)).2
  have hv := (mem_filter.mp (he.symm ▸ end_in hj hij : j ∈ part S a b)).2
  have hsum := initial_sum S hab.le
  rw [he, show b = j by omega,initial_sum S hij.le] at hsum
  refine ⟨?_,by omega⟩
  rcases lt_trichotomy a i with h|h|h
  · have := inc hi h
    omega
  · exact h
  · have := inc ha h
    omega

lemma ends (hS : 0 ∉ S) (ht : block S T) (hp : T.Nonempty) :
    ∃ a ∈ cuts S, ∃ b ∈ cuts S, a < b ∧ T = part S a b := by
  let b := T.max' hp
  let m := T.min' hp
  have hm : m ∈ T := T.min'_mem hp
  have hb : b ∈ T := T.max'_mem hp
  let V := (cuts S).filter (· < m)
  have hv : V.Nonempty := ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,
    Nat.pos_of_ne_zero (fun e => hS (e ▸ ht.1 hm))⟩⟩
  let a := V.max' hv
  obtain ⟨ha,ham⟩ := mem_filter.mp (V.max'_mem hv)
  refine ⟨a,ha,b,mem_insert_of_mem (ht.1 hb),ham.trans_le (T.le_max' m hm),?_⟩
  ext x
  rw [part,mem_filter]
  constructor
  · intro hx
    exact ⟨ht.1 hx,ham.trans_le (T.min'_le _ hx),T.le_max' _ hx⟩
  · rintro ⟨hx,hl,hr⟩
    apply ht.2 m hm b hb x hx _ hr
    by_contra! he
    exact hl.not_ge (V.le_max' x (mem_filter.mpr ⟨mem_insert_of_mem hx,he⟩))

end Binary357

open Finset
namespace Binary357
variable {S T U : Finset ℕ} {a b i j : ℕ}

lemma low (S : Finset ℕ) (i : ℕ) : initial S i ≤ total S :=
  sum_le_sum_of_subset (filter_subset _ _)

def indexAt (S : Finset ℕ) (p : ℕ × ℕ) := initial S p.2 + (total S - initial S p.1)

lemma match_forward (h : good S) (ha : a ∈ cuts S) (hb : b ∈ cuts S)
    (hi : i ∈ cuts S) (hj : j ∈ cuts S)
    (hab : a < b) (hij : i < j) (he : initial S b + initial S i = initial S j + initial S a) :
    a = i ∧ b = j := by
  rw [initial_sum S hab.le,initial_sum S hij.le] at he
  exact unique ha hb hi hj hab hij (h (interval S a b) (interval S i j) (by omega))

lemma no_collisions (h : good S) : Set.InjOn (indexAt S) (cuts S).offDiag := by
  rintro ⟨a,b⟩ hab ⟨i,j⟩ hij he
  obtain ⟨ha,hb,hd⟩ := mem_offDiag.mp hab
  obtain ⟨hi,hj,hf⟩ := mem_offDiag.mp hij
  dsimp only at ha hb hi hj
  change a ≠ b at hd
  change i ≠ j at hf
  have h₁ := low S a
  have h₂ := low S i
  simp only [indexAt] at he
  rcases hd.lt_or_gt with h|h <;> rcases hf.lt_or_gt with u|u
  · have e := match_forward ‹good S› ha hb hi hj h u (by omega)
    exact Prod.ext e.1 e.2
  · have := inc hb h
    have := inc hi u
    omega
  · have := inc ha h
    have := inc hj u
    omega
  · exact Prod.ext_iff.mpr (match_forward ‹good S› hb ha hj hi h u (by omega)).symm

lemma nonempty_iff (hS : 0 ∉ S) (h : block S T) : T.Nonempty ↔ 0 < total T := by
  constructor
  · rintro ⟨i,hi⟩
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero (fun e => hS (e ▸ h.1 hi)))
      (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hi)
  · intro h
    exact nonempty_of_ne_empty (by rintro rfl; simp [total] at h)

lemma converse (hS : 0 ∉ S) (h : Set.InjOn (indexAt S) (cuts S).offDiag) : good S := by
  intro T ht U hu he
  by_cases hp : 0 < total T
  · obtain ⟨a,ha,b,hb,hab,rfl⟩ := ends hS ht ((nonempty_iff hS ht).mpr hp)
    obtain ⟨i,hi,j,hj,hij,rfl⟩ := ends hS hu ((nonempty_iff hS hu).mpr (he ▸ hp))
    have h₁ := low S a
    have h₂ := low S i
    have hdiff : indexAt S (a,b) = indexAt S (i,j) := by
      simp only [indexAt,initial_sum S hab.le,initial_sum S hij.le]
      omega
    have hx := h (mem_offDiag.mpr ⟨ha,hb,hab.ne⟩) (mem_offDiag.mpr ⟨hi,hj,hij.ne⟩) hdiff
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
    rfl
  · have t := not_nonempty_iff_eq_empty.mp (mt (nonempty_iff hS ht).mp hp)
    have u := not_nonempty_iff_eq_empty.mp (mt (nonempty_iff hS hu).mp (he ▸ hp))
    exact t.trans u.symm

def reflected (S : Finset ℕ) :=
  (∑ i ∈ cuts S, 2 ^ (total S - initial S i)) * (∑ i ∈ cuts S, 2 ^ initial S i) -
    (cuts S).card * 2 ^ total S

lemma expansion (S : Finset ℕ) :
    reflected S = ∑ p ∈ (cuts S).offDiag, 2 ^ indexAt S p := by
  let f := fun p => (2:ℕ) ^ indexAt S p
  have hd : ∑ p ∈ (cuts S).diag, f p = (cuts S).card * 2 ^ total S := by
    rw [sum_diag]
    have he (i : ℕ) : f (i,i) = 2 ^ total S := by
      simp only [f,indexAt,Nat.add_sub_of_le (low S i)]
    simp [he]
  unfold reflected
  rw [← hd]
  have he : (∑ i ∈ cuts S, 2 ^ (total S - initial S i)) * (∑ i ∈ cuts S, 2 ^ initial S i) =
      ∑ p ∈ ((cuts S) ×ˢ (cuts S)), f p := by
    rw [sum_product,sum_mul]
    simp only [mul_sum,f,indexAt,pow_add,mul_comm]
  rw [he,← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), Nat.add_sub_cancel_left]

def test (S : Finset ℕ) :=
  decide ((reflected S).bitIndices.length = (cuts S).card * ((cuts S).card - 1))

lemma test_iff (hS : 0 ∉ S) : test S = true ↔ good S := by
  rw [test,decide_eq_true_eq,expansion,Nat.mul_sub_one,← offDiag_card,(weight ..).2]
  exact ⟨converse hS,no_collisions⟩

end Binary357

open Finset
namespace Binary357
variable {n k : ℕ}

lemma image_block {a : Fin k → ℕ} (ha : StrictMono a) (J : Finset (Fin k)) :
    block (univ.image a) (J.image a) ↔ (J : Set (Fin k)).OrdConnected := by
  constructor
  · intro hb
    refine ⟨?_⟩
    intro i hi j hj x hx
    have he := hb.2 (a i) (mem_image_of_mem a hi) (a j) (mem_image_of_mem a hj)
      (a x) (mem_image_of_mem a (mem_univ _)) (ha.monotone hx.1) (ha.monotone hx.2)
    obtain ⟨y,hy,e⟩ := mem_image.mp he
    exact ha.injective e ▸ hy
  · intro h
    refine ⟨image_subset_image (subset_univ _),?_⟩
    intro x hx y hy z hz h₁ h₂
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (h.out hi hj ⟨ha.le_iff_le.mp h₁,ha.le_iff_le.mp h₂⟩)

lemma good_iff {a : Fin k → ℕ} (ha : StrictMono a) :
    good (univ.image a) ↔ Erdos357.HasDistinctSums (fun i => (a i : ℤ)) := by
  have hs (I : Finset (Fin k)) : (total (I.image a) : ℤ) = ∑ i ∈ I, (a i : ℤ) := by
    unfold total
    rw [sum_image ha.injective.injOn]
    push_cast
    rfl
  constructor
  · intro h I hi J hj he
    dsimp only at he
    rw [← hs,← hs, Nat.cast_inj] at he
    exact image_injective ha.injective (h ((image_block ha I).mpr hi)
      ((image_block ha J).mpr hj) he)
  · intro h I hi J hj he
    obtain ⟨I',_,rfl⟩ := subset_image_iff.mp (show I ⊆ univ.image a from (show block _ I from hi).1)
    obtain ⟨J',_,rfl⟩ := subset_image_iff.mp (show J ⊆ univ.image a from (show block _ J from hj).1)
    have eh : I' = J' := h ((image_block ha I').mp hi) ((image_block ha J').mp hj)
      (by dsimp only; rw [← hs,← hs,he])
    rw [eh]

def lengths (n : ℕ) := {k : ℕ | ∃ a : Fin k → ℤ, Set.range a ⊆ Set.Icc 1 n ∧
  Monotone a ∧ Erdos357.HasDistinctSums a}

lemma subset_model (k n : ℕ) : k ∈ lengths n ↔
    ∃ S : Finset ℕ, S ⊆ Icc 1 n ∧ good S ∧ S.card = k := by
  constructor
  · rintro ⟨f,hf,hm,hd⟩
    have hpos (i) := hf (Set.mem_range_self i)
    have hinj : Function.Injective f := by
      intro i j e
      have hem (u : Fin k) : (({u} : Finset (Fin k)) : Set (Fin k)).OrdConnected := by
        simpa using (Set.ordConnected_singleton (a := u))
      have eq : ({i} : Finset (Fin k)) = {j} := hd (hem i) (hem j) (by simpa using e)
      simpa using eq
    let a := fun i => (f i).toNat
    have he (i) : (a i : ℤ) = f i := Int.toNat_of_nonneg (by have := (hpos i).1; omega)
    have ha : StrictMono a := by
      intro i j hij
      have h := (hm hij.le).lt_of_ne (fun e => hij.ne (hinj e))
      have := he i
      have := he j
      omega
    refine ⟨univ.image a,?_,(good_iff ha).mpr (by simpa only [he] using hd),?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨h₁,h₂⟩ := hpos i
      rw [mem_Icc]
      have := he i
      omega
    · simp [card_image_of_injective _ ha.injective]
  · rintro ⟨S,hS,hg,rfl⟩
    let a := S.orderEmbOfFin rfl
    have eh : univ.image a = S := by simp [a]
    refine ⟨fun i => a i,?_,fun i j h => by dsimp only; exact_mod_cast a.monotone h,
      (good_iff a.strictMono).mp (by rwa [eh])⟩
    rintro _ ⟨i,rfl⟩
    have hi := mem_Icc.mp (hS (show a i ∈ S by simpa only [eh] using mem_image_of_mem a (mem_univ i)))
    dsimp only
    exact ⟨by exact_mod_cast hi.1,by exact_mod_cast hi.2⟩

end Binary357

open Finset
namespace Binary357
variable {n k : ℕ} {S T : Finset ℕ}

def base (T : Finset ℕ) := 2 ^ T.card + 1
def mass (T : Finset ℕ) := ∑ S ∈ T.powerset, if test S then base T ^ S.card else 0
def rank (T : Finset ℕ) := Nat.log (base T) (mass T)

lemma zero_out (h : T ⊆ Icc 1 n) : 0 ∉ T := fun h' => (Nat.not_succ_le_zero 0) (mem_Icc.mp (h h')).1

lemma base_lt (T : Finset ℕ) : 1 < base T := by
  unfold base
  have : 0 < 2^T.card := by positivity
  omega

lemma digit_le (hn : 0 ∉ T) (hs : S ⊆ T) (hg : good S) : S.card ≤ rank T := by
  have h : test S = true := (test_iff (fun h => hn (hs h))).mpr hg
  unfold rank mass
  apply Nat.le_log_of_pow_le (base_lt T)
  exact (if_pos h : (if test S then base T ^ S.card else 0) = _).symm.le.trans
    (single_le_sum (f := fun U => if test U then base T ^ U.card else 0)
      (fun _ _ => Nat.zero_le _) (mem_powerset.mpr hs))

lemma rank_le (hn : 0 ∉ T) (h : ∀ S ⊆ T, good S → S.card ≤ k) : rank T ≤ k := by
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero k)
  calc
    mass T ≤ ∑ _S ∈ T.powerset, base T ^ k := by
      apply sum_le_sum
      intro S hS
      have hs := mem_powerset.mp hS
      split
      · rename_i h₁
        exact Nat.pow_le_pow_right (zero_lt_one.trans (base_lt T))
          (h S hs ((test_iff (fun e => hn (hs e))).mp h₁))
      · exact Nat.zero_le _
    _ = 2^T.card * base T ^ k := by simp
    _ < base T * base T ^ k := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by
      unfold base; positivity)
    _ = _ := (pow_succ' _ _).symm

lemma upper (n k : ℕ) (h : ∀ S ⊆ Icc 1 n, good S → S.card ≤ k) : Erdos357.h n ≤ k := by
  unfold Erdos357.h
  apply csSup_le'
  intro a ha
  obtain ⟨S,hs,hg,rfl⟩ := (subset_model a n).mp ha
  exact h S hs hg

lemma give (hs : S ⊆ Icc 1 n) (hg : good S) : S.card ≤ Erdos357.h n := by
  have hb : BddAbove (lengths n) := by
    refine ⟨n,?_⟩
    intro a ha
    obtain ⟨U,hu,_,rfl⟩ := (subset_model a n).mp ha
    simpa using (card_le_card hu)
  exact le_csSup hb ((subset_model _ _).mpr ⟨S,hs,hg,rfl⟩)

lemma subsum (ht : T ⊆ Icc 1 n) : rank T ≤ Erdos357.h n :=
  rank_le (zero_out ht) fun _ hs => give (hs.trans ht)

lemma full (n : ℕ) : rank (Icc 1 n) = Erdos357.h n :=
  le_antisymm (subsum Subset.rfl) (upper n _ fun _ hs => digit_le (zero_out Subset.rfl) hs)

end Binary357

open Finset
namespace Binary357
variable {n d : ℕ}

def size (n d : ℕ) := n/d + 1
def band (n d i : ℕ) := Ioc (size n d * i) (min n (size n d * (i+1)))
def value (n d : ℕ) := ∑ i ∈ range d, rank (band n d i)

lemma masks (n d : ℕ) :
    ∑ i ∈ range d, (band n d i).powerset.card ≤ d * 2^(n/d+1) := by
  calc
    _ ≤ ∑ _i ∈ range d, 2^(n/d+1) := by
      apply sum_le_sum
      intro i _
      rw [card_powerset, band, Nat.card_Ioc, Nat.mul_succ]
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      exact (Nat.sub_le_sub_right (min_le_right _ _) _).trans_eq (Nat.add_sub_cancel_left _ _)
    _ = _ := by simp

lemma local_block (S : Finset ℕ) (i : ℕ) :
    block S (S ∩ band n d i) := by
  refine ⟨inter_subset_left,?_⟩
  intro a ha b hb x hx h₁ h₂
  obtain ⟨hl,_⟩ := mem_Ioc.mp (mem_inter.mp ha).2
  obtain ⟨_,hr⟩ := mem_Ioc.mp (mem_inter.mp hb).2
  exact mem_inter.mpr ⟨hx,mem_Ioc.mpr ⟨hl.trans_le h₁,h₂.trans hr⟩⟩

lemma inside (i : ℕ) : band n d i ⊆ Icc 1 n := by
  intro x hx
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hx
  exact mem_Icc.mpr ⟨by omega,hr.trans (min_le_left _ _)⟩

lemma cover (hd : 0 < d) (S : Finset ℕ) (hs : S ⊆ Icc 1 n) :
    S ⊆ (range d).biUnion fun i => S ∩ band n d i := by
  intro x hx
  obtain ⟨hl,hr⟩ := mem_Icc.mp (hs hx)
  have hw : 0 < size n d := Nat.succ_pos _
  have hb : n < d * size n d := by
    unfold size
    rw [Nat.mul_succ]
    have := Nat.mod_add_div n d
    have := Nat.mod_lt n hd
    omega
  let i := (x-1)/size n d
  have hi : i < d := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
  refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_inter.mpr ⟨hx,mem_Ioc.mpr ⟨?_,le_min hr ?_⟩⟩⟩
  · have he : size n d*i ≤ x-1 := Nat.mul_div_le _ _
    omega
  · rw [Nat.mul_succ]
    have ht : (x-1) % size n d + size n d*i = x-1 := Nat.mod_add_div _ _
    have := Nat.mod_lt (x-1) hw
    omega

lemma bounds (n : ℕ) (hd : 0 < d) :
    Erdos357.h n ≤ value n d ∧ value n d ≤ d * Erdos357.h n := by
  constructor
  · apply upper
    intro S hs hg
    apply ((card_le_card (cover hd S hs)).trans card_biUnion_le).trans
    exact sum_le_sum fun i _ => digit_le (zero_out (inside i)) inter_subset_right
      (restrict hg (local_block S i))
  · calc
      _ ≤ ∑ _i ∈ range d, Erdos357.h n := sum_le_sum fun i _ => subsum (inside i)
      _ = _ := by simp

end Binary357

open Finset
namespace Binary357
variable {S T U : Finset ℕ} {a b m n : ℕ}

lemma separates (ht : block S T) (hu : block S U) (ha : a ∈ T \ U) (hb : b ∈ U \ T)
    (hab : a < b) (hc : T.card = U.card) : total T < total U := by
  have h (x : ℕ) (hx : x ∈ T \ U) (y : ℕ) (hy : y ∈ U \ T) : x < y := by
    have hay : a < y := by
      by_contra! hl
      exact (mem_sdiff.mp ha).2 (hu.2 _ (mem_sdiff.mp hy).1 _ (mem_sdiff.mp hb).1 _
        (ht.1 (mem_sdiff.mp ha).1) hl hab.le)
    by_contra! he
    exact (mem_sdiff.mp hy).2 (ht.2 _ (mem_sdiff.mp ha).1 _ (mem_sdiff.mp hx).1 _
      (hu.1 (mem_sdiff.mp hy).1) hay.le he)
  let v := (U \ T).min' ⟨b,hb⟩
  have hs : (T \ U).card = (U \ T).card := by
    rw [card_sdiff,card_sdiff,inter_comm,hc]
  have hlt : total (T \ U) < total (U \ T) := by
    calc
      _ < ∑ _i ∈ T \ U, v :=
        sum_lt_sum_of_nonempty ⟨a,ha⟩ (fun i hi => h i hi v (min'_mem _ _))
      _ = ∑ _i ∈ U \ T, v := by simp only [sum_const,hs]
      _ ≤ _ := sum_le_sum fun i hi => min'_le _ _ hi
  have he : total (T \ U) + total (T ∩ U) = total T := by unfold total; rw [add_comm,sum_inter_add_sum_sdiff]
  have hf : total (U \ T) + total (U ∩ T) = total U := by unfold total; rw [add_comm,sum_inter_add_sum_sdiff]
  rw [inter_comm] at hf
  omega

lemma by_card (ht : T ⊆ Ioc (m*m) (m*m+m)) (hu : U ⊆ Ioc (m*m) (m*m+m))
    (hc : T.card < U.card) : total T < total U := by
  have he := card_le_card ht
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at he
  have hp : 0 < U.card := by omega
  calc
    _ ≤ ∑ _i ∈ T, (m*m+m) := sum_le_sum (fun i hi => (mem_Ioc.mp (ht hi)).2)
    _ = T.card * (m*m) + T.card * m := by simp [mul_add]
    _ ≤ T.card * (m*m) + m*m := Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
    _ = (T.card+1) * (m*m) := (Nat.succ_mul _ _).symm
    _ ≤ U.card * (m*m) := Nat.mul_le_mul_right _ hc
    _ = ∑ _i ∈ U, m*m := by simp
    _ < _ := sum_lt_sum_of_nonempty (card_pos.mp hp) (fun i hi => (mem_Ioc.mp (hu hi)).1)

lemma seed (m : ℕ) : good (Ioc (m*m) (m*m+m)) := by
  rintro T (ht : block _ T) U (hu : block _ U) he
  have hc : T.card = U.card := by
    rcases lt_trichotomy T.card U.card with h|h|h
    · exact ((by_card ht.1 hu.1 h).ne he).elim
    · exact h
    · exact ((by_card hu.1 ht.1 h).ne he.symm).elim
  by_contra h
  have h₁ : ¬ T ⊆ U := fun hs => h (eq_of_subset_of_card_le hs hc.ge)
  have h₂ : ¬ U ⊆ T := fun hs => h (eq_of_subset_of_card_le hs hc.le).symm
  obtain ⟨a,ha⟩ := sdiff_nonempty.mpr h₁
  obtain ⟨b,hb⟩ := sdiff_nonempty.mpr h₂
  rcases lt_trichotomy a b with e|rfl|e
  · exact (separates ht hu ha hb e hc).ne he
  · exact (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  · exact (separates hu ht hb ha e hc.symm).ne he.symm

lemma scale (h : m*m+m ≤ n) : m ≤ Erdos357.h n := by
  have hs : Ioc (m*m) (m*m+m) ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hx
    exact mem_Icc.mpr ⟨by omega,hr.trans h⟩
  simpa using give hs (seed m)

end Binary357

open Finset Filter Asymptotics
namespace Binary357

def trim (n t : ℕ) := rank (Ioc t n)

lemma estimate (n t : ℕ) : trim n t ≤ Erdos357.h n ∧ Erdos357.h n ≤ trim n t + t := by
  have hs : Ioc t n ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hx
    exact mem_Icc.mpr ⟨by omega,hr⟩
  refine ⟨subsum hs,upper n _ ?_⟩
  intro S hS hg
  let T := S ∩ Ioc t n
  have he : S ⊆ T ∪ Icc 1 t := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_Icc.mp (hS hx)
    rcases le_or_gt x t with ht|ht
    · exact mem_union_right _ (mem_Icc.mpr ⟨hl,ht⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_Ioc.mpr ⟨ht,hr⟩⟩)
  have hc : block S T := by
    refine ⟨inter_subset_left,?_⟩
    intro a ha b hb x hx h₁ h₂
    exact mem_inter.mpr ⟨hx,mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_inter.mp ha).2).1.trans_le h₁,
      (mem_Icc.mp (hS hx)).2⟩⟩
  exact ((card_le_card he).trans (card_union_le _ _)).trans
    (Nat.add_le_add (digit_le (zero_out hs) inter_subset_right (restrict hg hc)) (by simp))

def cut (n : ℕ) := Nat.sqrt (Nat.sqrt (n/2))

lemma goes : Tendsto cut atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop ((a^2)^2 * 2)] with n hn
  unfold cut
  rw [Nat.le_sqrt,Nat.le_sqrt,Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  simpa [pow_two,mul_assoc] using hn

lemma gain (n : ℕ) : cut n * cut n ≤ Erdos357.h n := by
  apply scale
  have h₁ : cut n * cut n ≤ Nat.sqrt (n/2) := Nat.sqrt_le _
  have h₂ := (Nat.mul_le_mul h₁ h₁).trans (Nat.sqrt_le _)
  have h₃ : cut n * cut n ≤ cut n * cut n * (cut n * cut n) := by
    generalize cut n * cut n = b
    nlinarith
  omega

lemma saved (n : ℕ) : (Ioc (cut n) n).powerset.card = 2^(n-cut n) := by simp

lemma accurate : Tendsto (fun n => (trim n (cut n) : ℝ) / Erdos357.h n) atTop (nhds 1) := by
  have hh := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp goes
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n => 1 - 1/(cut n : ℝ)) (h := fun _ => (1:ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hh
  · filter_upwards [goes.eventually (eventually_ge_atTop 1)] with n hn
    have ht : (0:ℝ) < cut n := by exact_mod_cast (show 0 < cut n from hn)
    have he : (cut n:ℝ) * cut n ≤ Erdos357.h n := by exact_mod_cast gain n
    have hp := (mul_pos ht ht).trans_le he
    have ha : (Erdos357.h n:ℝ) ≤ trim n (cut n) + (cut n:ℝ) := by
      exact_mod_cast (estimate n (cut n)).2
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right ha ht.le]
  · filter_upwards [goes.eventually (eventually_ge_atTop 1)] with n hn
    have ht : (0:ℝ) < cut n := by exact_mod_cast (show 0 < cut n from hn)
    have he : (cut n:ℝ) * cut n ≤ Erdos357.h n := by exact_mod_cast gain n
    rw [div_le_one ((mul_pos ht ht).trans_le he)]
    exact_mod_cast (estimate n (cut n)).1

end Binary357

open Finset Asymptotics Filter

namespace Binary357

lemma both {x y : ℕ} (h : x ≤ y ∧ y ≤ 64 * x) :
    ‖(x : ℝ)‖ ≤ 8 * ‖(y:ℝ)/8‖ ∧ ‖(y:ℝ)/8‖ ≤ 8 * ‖(x:ℝ)‖ := by
  have h₁ : (x:ℝ) ≤ y := by exact_mod_cast h.1
  have h₂ : (y:ℝ) ≤ 64*x := by exact_mod_cast h.2
  simp only [Real.norm_natCast,Real.norm_of_nonneg (show (0:ℝ) ≤ (y:ℝ)/8 by positivity)]
  constructor <;> linarith

end Binary357

noncomputable def OMA.answer (n : ℕ) : ℝ := (Binary357.value n 64 : ℝ) / 8

theorem OMA.solution : Erdos357.erdos_357.variants.monotone.parts.ii.bigTheta_version.answer =
    OMA.answer → type_of% @Erdos357.erdos_357.variants.monotone.parts.ii.bigTheta_version := by
  intro h
  rw [h]
  constructor
  · apply IsBigO.of_bound (8:ℝ)
    filter_upwards with n
    exact (Binary357.both (Binary357.bounds n (by decide : 0 < 64))).1
  · apply IsBigO.of_bound (8:ℝ)
    filter_upwards with n
    exact (Binary357.both (Binary357.bounds n (by decide : 0 < 64))).2
