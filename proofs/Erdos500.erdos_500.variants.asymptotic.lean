import FormalConjectures.ErdosProblems.«500»
import Mathlib

/-!
# Sparse arithmetic codes for the tetrahedron density

Use the linear 4-uniform constraint system whose vertices are triples
and whose blocks are the sets of faces of tetrahedra. The construction
is in the spirit of hypergraph containers (Balogh, Morris and Samotij,
and independently Saxton and Thomason). A single pass processes the
smallest active rank, keeping a marked pivot only when its current rank
is at least two. The weighted number of remaining constraints pays for
all the marks. This gives a short deterministic code for the unprocessed
part. Penalized vertex sampling then gives a short correction list for
every *exact* extremizer.

Write M = n choose 3. With s the largest power of two at most n^(1/5),
the two lists store at most 3M/s and 11M/s triples for s ≥ 16. The
number of codes is at most (2M+2)^(16M/s), hence 2^o(M). A decoded
family scores its size less the number of tetrahedra, floored at zero.
Let Z(n,q) sum 2^(q score) over the codes. The theorem recover gives
the exact finite extremal number at q = 2M+1.

For the density, put a₀ = 0. At j ≥ 1 take n = 16·2^j and divide the
integer binary logarithm of Z(n,n) by 16M, rounding down to get aⱼ.
The digits dⱼ = 1 + aⱼ₊₁ − 2aⱼ lie in {0,1,2,3}. The answer is
−1 + ∑ dⱼ/2^(j+1), with error at most 2/2^J after J terms.

For the earlier all-block inclusion-exclusion approach see the accepted
proof of problem 500 and the general series in PR 260463 by @mt211211.
The present compression remains expensive and the series leaves the
conjectural evaluation 5/9 open.
-/

open Finset

namespace SparseTetra

abbrev Family (V : Type) := Finset (Finset V)

def triples (n : ℕ) := (univ : Finset (Fin n)).powersetCard 3
def quads (n : ℕ) := (univ : Finset (Fin n)).powersetCard 4
def faces {V : Type} [DecidableEq V] (b : Finset V) := b.powersetCard 3

def bad {n : ℕ} (A : Family (Fin n)) :=
  (quads n).filter fun b ↦ faces b ⊆ A

@[simp] lemma triples_mem {n : ℕ} {a : Finset (Fin n)} : a ∈ triples n ↔ #a = 3 := by
  simp [triples]
@[simp] lemma quads_mem {n : ℕ} {a : Finset (Fin n)} : a ∈ quads n ↔ #a = 4 := by
  simp [quads]
@[simp] lemma triples_size (n : ℕ) : #(triples n) = n.choose 3 := by
  simp [triples]
@[simp] lemma bad_mem {n : ℕ} {b : Finset (Fin n)} {A : Family (Fin n)} :
    b ∈ bad A ↔ #b = 4 ∧ faces b ⊆ A := by simp [bad]
lemma faces_size {V : Type} [DecidableEq V] {b : Finset V} (h : #b = 4) :
    #(faces b) = 4 := by rw [faces,card_powersetCard,h]; decide

section Pass

variable {V : Type} [LinearOrder V]

def rank (U : Family V) (b : Finset V) := #(faces b ∩ U)
def layer (U D : Family V) (k : ℕ) := D.filter fun b ↦ rank U b = k
def star (U D : Family V) (k : ℕ) (v : Finset V) :=
  (layer U D k).filter fun b ↦ v ∈ faces b

@[simp] lemma layer_mem {U D : Family V} {k : ℕ} {b : Finset V} :
    b ∈ layer U D k ↔ b ∈ D ∧ rank U b = k := by simp [layer]
@[simp] lemma star_mem {U D : Family V} {k : ℕ} {v b : Finset V} :
    b ∈ star U D k v ↔ (b ∈ D ∧ rank U b = k) ∧ v ∈ faces b := by simp [star]

lemma linear_blocks {v w b c : Finset V} (hne : v ≠ w)
    (hb : #b=4) (hc : #c=4) (hv : v ∈ faces b) (hw : w ∈ faces b)
    (hv' : v ∈ faces c) (hw' : w ∈ faces c) : b=c := by
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hv
  obtain ⟨h₃,h₄⟩ := mem_powersetCard.mp hw
  have hn : ¬ w ⊆ v := fun h ↦ hne (eq_of_subset_of_card_le h (by omega)).symm
  have ht : 3 < #(v ∪ w) := by
    rw [← h₂]
    exact card_lt_card ⟨subset_union_left,fun h ↦ hn (subset_union_right.trans h)⟩
  have he : v ∪ w = b := eq_of_subset_of_card_le (union_subset h₁ h₃) (by omega)
  rw [← he]
  exact eq_of_subset_of_card_le
    (union_subset (mem_powersetCard.mp hv').1 (mem_powersetCard.mp hw').1) (by omega)

lemma layer_bound {U D : Family V} {k d : ℕ} (hk : 0 < k)
    (h : ∀ v ∈ U, #(star U D k v) ≤ d) : #(layer U D k) ≤ #U*d := by
  have hu : layer U D k ⊆ U.biUnion (star U D k) := by
    intro b hb
    have hr := (layer_mem.mp hb).2
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(faces b ∩ U) from hk.trans_eq hr.symm)
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    exact mem_biUnion.mpr ⟨v,hv',mem_filter.mpr ⟨hb,hv⟩⟩
  have hh := sum_le_sum h
  rw [sum_const,smul_eq_mul] at hh
  exact (card_le_card hu).trans (card_biUnion_le.trans hh)

abbrev Key (V : Type) := ℕ ×ₗ Colex (Finset V)
def encodeKey (p : ℕ × Finset V) : Key V := toLex (p.1,toColex p.2)
def decodeKey (p : Key V) : ℕ × Finset V := ((ofLex p).1, ofColex (ofLex p).2)

def options (t : ℕ) (U D : Family V) :=
  (((Icc 1 4) ×ˢ U).filter fun p ↦ t^(p.1-1) ≤ #(star U D p.1 p.2)).image encodeKey

def pick (t : ℕ) (U D : Family V) : Option (ℕ × Finset V) :=
  let Q := options t U D
  if h : Q.Nonempty then some (decodeKey (Q.min' h)) else none

structure Active (t : ℕ) (U D : Family V) (r : ℕ) (v : Finset V) : Prop where
  loc : v ∈ U
  lo : 1 ≤ r
  hi : r ≤ 4
  mass : t^(r-1) ≤ #(star U D r v)
  prior : ∀ k, 1 ≤ k → k < r → ∀ w ∈ U, #(star U D k w) < t^(k-1)

lemma picked {t r : ℕ} {U D : Family V} {v : Finset V}
    (h : pick t U D = some (r,v)) : Active t U D r v := by
  unfold pick at h
  dsimp only at h
  split at h
  next hn =>
    have he := Option.some.inj h
    obtain ⟨⟨k,w⟩,hw,hkey⟩ := mem_image.mp (min'_mem _ hn)
    rw [← hkey] at he
    change (k,w)=(r,v) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hw,hm⟩ := mem_filter.mp hw
    obtain ⟨hk,hw⟩ := mem_product.mp hw
    obtain ⟨hl,hr⟩ := mem_Icc.mp hk
    refine ⟨hw,hl,hr,hm,?_⟩
    intro i hi hi' u hu
    by_contra! ge
    have hi'' : encodeKey (i,u) ∈ options t U D :=
      mem_image.mpr ⟨(i,u),mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨hi,by omega⟩,hu⟩,ge⟩,rfl⟩
    have hh := min'_le _ _ hi''
    rw [← hkey] at hh
    exact hi'.not_ge (Prod.Lex.monotone_fst _ _ hh)
  next => contradiction

lemma stopped {t : ℕ} {U D : Family V} (h : pick t U D = none) :
    #(layer U D 4) ≤ #U*t^3 := by
  apply layer_bound (by decide)
  intro v hv
  by_contra! ht
  have hm : encodeKey (4,v) ∈ options t U D :=
    mem_image.mpr ⟨(4,v),mem_filter.mpr ⟨mem_product.mpr ⟨by simp,hv⟩,ht.le⟩,rfl⟩
  have hn : (options t U D).Nonempty := ⟨_,hm⟩
  simp [pick,hn] at h

/-- On a miss (j=0) forget every incident block. On a hit (j=r) retain
only the incident blocks at the selected rank, now with one fewer entry. -/
def step (U D : Family V) (v : Finset V) (j : ℕ) :=
  D.filter fun b ↦ v ∉ faces b ∨ rank U b = j

lemma rank_off {U : Family V} {b v : Finset V} (h : v ∉ faces b) :
    rank (U.erase v) b = rank U b := by
  rw [rank,inter_erase,erase_eq_of_notMem (fun hv ↦ h (mem_inter.mp hv).1)]
  rfl

lemma rank_on {U : Family V} {b v : Finset V} (hv : v ∈ U) (h : v ∈ faces b) :
    rank (U.erase v) b + 1 = rank U b := by
  have hm : v ∈ faces b ∩ U := mem_inter.mpr ⟨h,hv⟩
  have := card_pos.mpr (show (faces b ∩ U).Nonempty from ⟨v,hm⟩)
  rw [rank,inter_erase,card_erase_of_mem hm,rank]
  omega

lemma transport {U D : Family V} {v : Finset V} (hv : v ∈ U) (j k : ℕ) :
    #(layer (U.erase v) (step U D v j) k) + #(star U D k v) =
      #(layer U D k) + (if j=k+1 then #(star U D j v) else 0) := by
  let R := if j=k+1 then star U D j v else ∅
  have he : layer (U.erase v) (step U D v j) k =
      (layer U D k \ star U D k v) ∪ R := by
    ext b
    by_cases h : v ∈ faces b
    · have hr := rank_on hv h
      by_cases hg : j=k+1
      · simp only [layer_mem,mem_sdiff,mem_union,R,if_pos hg,star_mem,step,mem_filter,h]
        grind
      · simp only [layer_mem,mem_sdiff,mem_union,R,if_neg hg,notMem_empty,star_mem,step,mem_filter,h]
        grind
    · simp [step,h,rank_off h,R]
      split_ifs <;> simp [h]
  have hd : Disjoint (layer U D k \ star U D k v) R := by
    rw [disjoint_left]
    intro b hb hb'
    have hk := (layer_mem.mp (mem_sdiff.mp hb).1).2
    dsimp [R] at hb'
    split at hb'
    · have := (star_mem.mp hb').1.2
      omega
    · exact notMem_empty _ hb'
  have hR : #R = if j=k+1 then #(star U D j v) else 0 := by
    unfold R
    split <;> simp
  have hs : star U D k v ⊆ layer U D k := filter_subset _ _
  rw [he,card_union_of_disjoint hd,hR,add_right_comm,card_sdiff_add_card_eq_card hs]

def Caps (t : ℕ) (U D : Family V) :=
  ∀ k, 1 ≤ k → k ≤ 3 → ∀ v ∈ U, #(star U D k v) ≤ t^(k-1)

/-- There can be only one new incidence of a given lower rank at
an unprocessed vertex, by linearity. This lower rank was not active. -/
lemma preserve {t r j : ℕ} {U D : Family V} {v : Finset V}
    (ha : Active t U D r v) (hj : j=0 ∨ j=r)
    (hD : ∀ b ∈ D, #b=4) (hc : Caps t U D) :
    Caps t (U.erase v) (step U D v j) := by
  intro k hk hk' w hw
  obtain ⟨hne,hw⟩ := mem_erase.mp hw
  let A := star (U.erase v) (step U D v j) k w
  let B := star U D k w
  have hm (b : Finset V) (hb : b ∈ A \ B) :
      b ∈ D ∧ v ∈ faces b ∧ w ∈ faces b ∧ j=k+1 := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hb
    obtain ⟨⟨hs,hr⟩,hw'⟩ := star_mem.mp h₁
    obtain ⟨hd,hs⟩ := mem_filter.mp hs
    have hv : v ∈ faces b := by
      by_contra hv
      rw [rank_off hv] at hr
      exact h₂ (star_mem.mpr ⟨⟨hd,hr⟩,hw'⟩)
    have h := rank_on ha.loc hv
    exact ⟨hd,hv,hw',by rw [← hs.resolve_left (by tauto),← h,hr]⟩
  have hd : #A ≤ #B + #(A \ B) := by
    have h : A ⊆ B ∪ (A \ B) := by
      intro b hb
      exact mem_union.mpr ((em (b ∈ B)).imp_right (fun h ↦ mem_sdiff.mpr ⟨hb,h⟩))
    exact (card_le_card h).trans (card_union_le ..)
  change #A ≤ _
  rcases eq_empty_or_nonempty (A \ B) with he | ⟨b,hb⟩
  · rw [he,card_empty,add_zero] at hd
    exact hd.trans (hc k hk hk' w hw)
  obtain ⟨_,_,_,he⟩ := hm b hb
  have hlt := ha.prior k hk (by omega) w hw
  change #B < _ at hlt
  have hl : #(A \ B) ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,hav,haw,_⟩ := hm a ha
    obtain ⟨hb,hbv,hbw,_⟩ := hm b hb
    exact linear_blocks hne (hD _ ha) (hD _ hb) haw hav hbw hbv
  omega

def potential (t : ℕ) (U D : Family V) :=
  t^2 * #(layer U D 1) + t * #(layer U D 2) + #(layer U D 3)

lemma capacity {t : ℕ} {U D : Family V} (hc : Caps t U D) :
    potential t U D ≤ #U * (3*t^2) := by
  have h₁ := layer_bound (k:=1) (by decide) (hc 1 (by decide) (by decide))
  have h₂ := layer_bound (k:=2) (by decide) (hc 2 (by decide) (by decide))
  have h₃ := layer_bound (k:=3) (by decide) (hc 3 (by decide) (by decide))
  unfold potential
  norm_num at h₁ h₂ h₃
  linarith only [Nat.mul_le_mul_left (t^2) h₁,Nat.mul_le_mul_left t h₂,h₃]

lemma charge {t r j : ℕ} {U D : Family V} {v : Finset V}
    (ha : Active t U D r v) (hj : j=0 ∨ (j=r ∧ 2 ≤ r)) (hc : Caps t U D) :
    potential t U D + (if j=0 then 0 else t^3) ≤
      potential t (U.erase v) (step U D v j) + 3*t^2 := by
  have h₁ := congrArg (fun m ↦ t^2*m) (transport (D:=D) ha.loc j 1)
  have h₂ := congrArg (fun m ↦ t*m) (transport (D:=D) ha.loc j 2)
  have h₃ := transport (D:=D) ha.loc j 3
  have h₄ := Nat.mul_le_mul_left (t^2) (hc 1 (by decide) (by decide) v ha.loc)
  have h₅ := Nat.mul_le_mul_left t (hc 2 (by decide) (by decide) v ha.loc)
  have h₆ := hc 3 (by decide) (by decide) v ha.loc
  have h₇ : (if j=0 then 0 else t^3) ≤
      t^2*(if j=1+1 then #(star U D j v) else 0) +
      t*(if j=2+1 then #(star U D j v) else 0) +
      (if j=3+1 then #(star U D j v) else 0) := by
    rcases hj with rfl | ⟨rfl,hlo⟩
    · simp
    have hm := ha.mass
    have hhi := ha.hi
    interval_cases j
    · norm_num at hm ⊢
      exact (show t^3=t^2*t from pow_succ ..).le.trans (Nat.mul_le_mul_left _ hm)
    · norm_num at hm ⊢
      exact (show t^3=t*t^2 from pow_succ' ..).le.trans (Nat.mul_le_mul_left _ hm)
    · simpa using hm
  unfold potential
  norm_num at h₄ h₅ h₆
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

def Safe (I U D : Family V) := ∀ b ∈ D, ¬ faces b ∩ U ⊆ I

lemma no_unit {t r : ℕ} {I U D : Family V} {v : Finset V}
    (ha : Active t U D r v) (hi : Safe I U D) (h : v ∈ I) : 2 ≤ r := by
  have h₁ := ha.lo
  by_contra! h₂
  have he : r=1 := by omega
  subst r
  have hm : 0 < #(star U D 1 v) := by simpa using ha.mass
  obtain ⟨b,hb⟩ := card_pos.mp hm
  obtain ⟨⟨hd,hr⟩,hv⟩ := star_mem.mp hb
  have hx : v ∈ faces b ∩ U := mem_inter.mpr ⟨hv,ha.loc⟩
  have he : faces b ∩ U = {v} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
      (by rw [card_singleton]; exact hr.le)).symm
  exact hi b hd (by rw [he]; exact singleton_subset_iff.mpr h)

lemma safe_step {I U D : Family V} {v : Finset V} {j : ℕ}
    (hs : Safe I U D) (hv : v ∈ U) (hj : v ∈ I ∨ j=0) :
    Safe I (U.erase v) (step U D v j) := by
  intro b hb h
  obtain ⟨hd,hv'⟩ := mem_filter.mp hb
  apply hs b hd
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_inter.mp hz
  rcases eq_or_ne z v with rfl|hne
  · rcases hj with hh|hh
    · exact hh
    have h₁ := hv'.resolve_left (by tauto)
    have h₂ := rank_on hv hz
    omega
  exact h (mem_inter.mpr ⟨hz,mem_erase.mpr ⟨hne,hz'⟩⟩)

def run (t : ℕ) (I : Family V) : ℕ → Family V → Family V → Family V × Family V
  | 0, U, _ => (∅,U)
  | m+1, U, D =>
    match pick t U D with
    | none => (∅,U)
    | some (r,v) =>
      if v ∈ I then
        let Q := run t I m (U.erase v) (step U D v r)
        (insert v Q.1,Q.2)
      else run t I m (U.erase v) (step U D v 0)

structure Report (t m : ℕ) (I U D : Family V) (S R : Family V) : Prop where
  marks : S ⊆ I
  rem : R ⊆ U
  cover : I ∩ U ⊆ S ∪ R
  cost : potential t U D + #S*t^3 ≤ #U * (3*t^2)
  sparse : #(D.filter fun b ↦ faces b ⊆ R) ≤ #R*t^3
  replay : ∀ J, S ⊆ J → J ⊆ I → run t J m U D = (S,R)

lemma complete_at_rest {t m : ℕ} {I U D : Family V}
    (hD : ∀ b ∈ D, #b=4) (hc : Caps t U D) (hp : pick t U D = none) :
    Report t m I U D ∅ U := by
  refine ⟨empty_subset _,Subset.refl _,by simp,by simpa using capacity hc,?_,?_⟩
  · apply le_trans _ (stopped hp)
    apply card_le_card
    intro b hb
    obtain ⟨hd,hs⟩ := mem_filter.mp hb
    exact layer_mem.mpr ⟨hd,by rw [rank,inter_eq_left.mpr hs,faces_size (hD _ hd)]⟩
  · intro J _ _
    cases m <;> simp [run,hp]

lemma sparse_back {U D R : Family V} {v : Finset V} {j : ℕ}
    (hr : R ⊆ U.erase v) :
    D.filter (fun b ↦ faces b ⊆ R) ⊆ (step U D v j).filter (fun b ↦ faces b ⊆ R) := by
  intro b hb
  obtain ⟨hd,hs⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hd,Or.inl
    (fun h ↦ notMem_erase _ _ (hr (hs h)))⟩,hs⟩

set_option maxHeartbeats 800000 in
theorem certified {t m : ℕ} {I U D : Family V} (hm : #U ≤ m)
    (hD : ∀ b ∈ D, #b=4) (hc : Caps t U D) (hs : Safe I U D) :
    Report t m I U D (run t I m U D).1 (run t I m U D).2 := by
  induction m generalizing U D with
  | zero =>
    have hp : pick t U D = none := by
      cases h : pick t U D with
      | none => rfl
      | some p =>
        obtain ⟨r,v⟩ := p
        have := card_pos.mpr (show U.Nonempty from ⟨v,(picked h).loc⟩)
        omega
    exact complete_at_rest hD hc hp
  | succ m ih =>
    rw [run]
    cases hp : pick t U D with
    | none => exact complete_at_rest hD hc hp
    | some p =>
      obtain ⟨r,v⟩ := p
      have ha := picked hp
      have hu := card_erase_add_one ha.loc
      have hm' : #(U.erase v) ≤ m := by omega
      have hn (j : ℕ) : ∀ b ∈ step U D v j, #b=4 := fun b hb ↦ hD b (mem_filter.mp hb).1
      by_cases h : v ∈ I
      · simp only [if_pos h]
        have q := ih hm' (hn r) (preserve ha (Or.inr rfl) hD hc)
          (safe_step hs ha.loc (Or.inl h))
        let Q := run t I m (U.erase v) (step U D v r)
        change Report t m I (U.erase v) (step U D v r) Q.1 Q.2 at q
        refine ⟨insert_subset h q.marks,q.rem.trans (erase_subset ..),?_,?_,
          (card_le_card (sparse_back q.rem)).trans q.sparse,?_⟩
        · intro x hx
          obtain ⟨hx,hu⟩ := mem_inter.mp hx
          rcases eq_or_ne x v with rfl|hne
          · exact mem_union_left _ (mem_insert_self ..)
          exact union_subset_union (subset_insert ..) (Subset.refl _) (q.cover
            (mem_inter.mpr ⟨hx,mem_erase.mpr ⟨hne,hu⟩⟩))
        · have h2 := no_unit ha hs h
          have e := charge (j:=r) ha (Or.inr ⟨rfl,h2⟩) hc
          rw [if_neg (by omega : r ≠ 0)] at e
          have hc' := Nat.mul_le_mul_right (t^3) (card_insert_le v Q.1)
          change potential t U D + #(insert v Q.1)*t^3 ≤ _
          rw [← hu,add_mul,one_mul]
          linarith only [q.cost,e,hc']
        · intro J hj hji
          obtain ⟨hv,hj⟩ := insert_subset_iff.mp hj
          rw [run,hp]
          simp only [if_pos hv,q.replay J hj hji]
          rfl
      · simp only [if_neg h]
        have q := ih hm' (hn 0) (preserve ha (Or.inl rfl) hD hc)
          (safe_step hs ha.loc (Or.inr rfl))
        refine ⟨q.marks,q.rem.trans (erase_subset ..),?_,?_,
          (card_le_card (sparse_back q.rem)).trans q.sparse,?_⟩
        · intro x hx
          obtain ⟨hx,hu⟩ := mem_inter.mp hx
          exact q.cover (mem_inter.mpr ⟨hx,mem_erase.mpr ⟨fun he ↦ h (he ▸ hx),hu⟩⟩)
        · have e := charge (j:=0) ha (Or.inl rfl) hc
          rw [if_pos rfl] at e
          rw [← hu,add_mul,one_mul]
          linarith only [q.cost,e]
        · intro J hj hji
          rw [run,hp]
          simp only [if_neg (mt (@hji v) h),q.replay J hj hji]

end Pass

def remainder (n t : ℕ) (S : Family (Fin n)) :=
  (run t S (n.choose 3) (triples n) (quads n)).2

/-- The mark set determines the remainder with no need for a record of
the misses. -/
theorem container {n t : ℕ} (ht : 0 < t) {I : Family (Fin n)}
    (hi : I ⊆ triples n) (hf : ¬ I.ContainsCompleteHypergraph 3 4) :
    ∃ S ⊆ I, #S*t ≤ 3*(n.choose 3) ∧
      remainder n t S ⊆ triples n ∧ I ⊆ S ∪ remainder n t S ∧
      #(bad (remainder n t S)) ≤ n.choose 3 * t^3 := by
  have full (b : Finset (Fin n)) : faces b ⊆ triples n :=
    fun _ ha ↦ triples_mem.mpr (mem_powersetCard.mp ha).2
  have hs : Safe I (triples n) (quads n) := by
    intro b hb hm
    rw [inter_eq_left.mpr (full b)] at hm
    exact hf ⟨b,quads_mem.mp hb,hm⟩
  have hc : Caps t (triples n) (quads n) := by
    intro k _ hk v _
    have he : star (triples n) (quads n) k v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨⟨hd,hr⟩,_⟩ := star_mem.mp hb
      rw [rank,inter_eq_left.mpr (full b),faces_size (quads_mem.mp hd)] at hr
      omega
    simp [he]
  have q := certified (triples_size n).le (fun _ hb ↦ quads_mem.mp hb) hc hs
  let P := run t I (n.choose 3) (triples n) (quads n)
  change Report t _ I _ _ P.1 P.2 at q
  have hr : remainder n t P.1 = P.2 := congrArg Prod.snd (q.replay _ (Subset.refl _) q.marks)
  refine ⟨P.1,q.marks,?_,hr ▸ q.rem,?_,?_⟩
  · have hp := (Nat.le_add_left _ _).trans q.cost
    rw [triples_size] at hp
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < t^2)
    linarith only [hp]
  · rw [hr]
    exact (inter_eq_left.mpr hi) ▸ q.cover
  · rw [hr]
    exact q.sparse.trans (Nat.mul_le_mul_right _ ((card_le_card q.rem).trans_eq (triples_size n)))

end SparseTetra

/- Sampling and duplication. -/

open Finset

namespace SparseTetra

noncomputable abbrev ex (n : ℕ) := Hypergraph.cliqueExtremalNumber n 3 4
noncomputable def density (n : ℕ) : ℝ := (ex n : ℝ) / (n.choose 3 : ℝ)

lemma upper {n : ℕ} {A : Family (Fin n)} (ha : A ⊆ triples n)
    (hf : ¬ A.ContainsCompleteHypergraph 3 4) : #A ≤ ex n := by
  classical
  have h : ex n ≤ ex n := le_rfl
  conv_lhs at h => unfold ex Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  rw [Finset.sup_le_iff] at h
  simp only [mem_filter,mem_powerset] at h
  exact h A ⟨ha,hf⟩

lemma extremizer (n : ℕ) :
    ∃ A ⊆ triples n, ¬ A.ContainsCompleteHypergraph 3 4 ∧ #A = ex n := by
  classical
  let H := (triples n).powerset.filter fun A ↦ ¬ A.ContainsCompleteHypergraph 3 4
  have hn : H.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    rintro ⟨b,hb,h⟩
    have h' := card_le_card h
    change #(faces b) ≤ _ at h'
    rw [faces_size hb,card_empty] at h'
    omega
  obtain ⟨A,ha,he⟩ := exists_max_image H card hn
  have hu := mem_powerset.mp (mem_filter.mp ha).1
  have hf := (mem_filter.mp ha).2
  refine ⟨A,hu,hf,le_antisymm (upper hu hf) ?_⟩
  unfold ex Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  rw [Finset.sup_le_iff]
  intro G hg
  simp only [mem_filter] at hg
  exact he G (mem_filter.mpr hg)

lemma ex_le (n : ℕ) : ex n ≤ n.choose 3 := by
  obtain ⟨A,ha,_,he⟩ := extremizer n
  exact he ▸ (card_le_card ha).trans_eq (triples_size n)

lemma no_bad {n : ℕ} {A : Family (Fin n)} :
    #(bad A) = 0 ↔ ¬ A.ContainsCompleteHypergraph 3 4 := by
  simp [card_eq_zero,eq_empty_iff_forall_notMem,ContainsCompleteHypergraph,faces]

/-- One deletion per tetrahedron always suffices. -/
lemma penalty {n : ℕ} {A : Family (Fin n)} (ha : A ⊆ triples n) :
    #A ≤ ex n + #(bad A) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hf : ¬ A.ContainsCompleteHypergraph 3 4
    · exact (upper ha hf).trans (Nat.le_add_right ..)
    obtain ⟨b,hb,hs⟩ := not_not.mp hf
    have hh : #(faces b) = 4 := faces_size hb
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < #(faces b) by omega)
    have hm := hs he
    have hle := ih _ (erase_ssubset hm) ((erase_subset ..).trans ha)
    have hs' : bad (A.erase e) ⊆ (bad A).erase b := by
      intro c hc
      obtain ⟨hc,ht⟩ := bad_mem.mp hc
      exact mem_erase.mpr ⟨fun h ↦ notMem_erase _ _ (ht (h.symm ▸ he)),
        bad_mem.mpr ⟨hc,ht.trans (erase_subset ..)⟩⟩
    have h₁ := card_le_card hs'
    have h₂ := card_erase_add_one hm
    have h₃ := card_erase_add_one (bad_mem.mpr ⟨hb,hs⟩ : b ∈ bad A)
    omega

def pull {m n : ℕ} (f : Fin m → Fin n) (A : Family (Fin n)) :=
  (triples m).filter fun e ↦ e.image f ∈ A

lemma pull_free {m n : ℕ} {A : Family (Fin n)} (ha : A ⊆ triples n)
    (hf : ¬ A.ContainsCompleteHypergraph 3 4) (f : Fin m → Fin n) :
    ¬ (pull f A).ContainsCompleteHypergraph 3 4 := by
  rintro ⟨b,hb,hs⟩
  have hi : Set.InjOn f ↑b := by
    intro x hx y hy he
    have hxy : ({x,y} : Finset (Fin m)) ⊆ b := insert_subset hx (singleton_subset_iff.mpr hy)
    have hk : #({x,y} : Finset (Fin m)) ≤ 3 := by
      have := card_insert_le x ({y} : Finset (Fin m))
      rw [card_singleton] at this
      omega
    obtain ⟨e,he',hes,hec⟩ := exists_subsuperset_card_eq hxy hk (by omega : 3 ≤ #b)
    have h₁ := (mem_filter.mp (hs (mem_powersetCard.mpr ⟨hes,hec⟩))).2
    have h₂ : #(e.image f) = #e := (triples_mem.mp (ha h₁)).trans hec.symm
    exact card_image_iff.mp h₂ (he' (by simp)) (he' (by simp)) he
  apply hf
  refine ⟨b.image f,(card_image_iff.mpr hi).trans hb,?_⟩
  intro e he
  obtain ⟨hes,hec⟩ := mem_powersetCard.mp he
  obtain ⟨a,ha',rfl⟩ := subset_image_iff.mp hes
  rw [card_image_iff.mpr (hi.mono (show (a : Set (Fin m)) ⊆ b from ha'))] at hec
  exact (mem_filter.mp (hs (mem_powersetCard.mpr ⟨ha',hec⟩))).2

lemma lift_section {m n : ℕ} {f : Fin m → Fin n} {g : Fin n → Fin m}
    (hg : Function.LeftInverse f g) {A : Family (Fin n)} (ha : A ⊆ triples n)
    {B : Family (Fin n)} (hb : B ⊆ A) :
    B.image (Finset.image g) ⊆ pull f A ∧ #(B.image (Finset.image g)) = #B := by
  have h (e : Finset (Fin n)) : (e.image g).image f = e := by
    rw [image_image]
    simp only [show f ∘ g = id from funext hg,image_id]
  constructor
  · intro e he
    obtain ⟨a,ha',rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨triples_mem.mpr ((card_image_of_injective _ hg.injective).trans
      (triples_mem.mp (ha (hb ha')))),by rw [h]; exact hb ha'⟩
  · exact card_image_of_injective _ (show Function.LeftInverse (Finset.image f)
      (Finset.image g) from h).injective

lemma clone {n : ℕ} {A : Family (Fin n)} (ha : A ⊆ triples n)
    (hf : ¬ A.ContainsCompleteHypergraph 3 4) (v : Fin n) :
    #A + #({e ∈ A | v ∈ e}) ≤ ex (n+1) := by
  let f : Fin (n+1) → Fin n := Fin.lastCases (motive:=fun _ ↦ Fin n) v id
  let g (x : Fin n) := if x=v then Fin.last n else x.castSucc
  have hi : Function.LeftInverse f Fin.castSucc := fun x ↦ Fin.lastCases_castSucc _
  have hj : Function.LeftInverse f g := by
    intro x
    dsimp only [g]
    split
    · subst x; exact Fin.lastCases_last
    · exact hi _
  let B := A.filter (v ∈ ·)
  obtain ⟨h₁,h₂⟩ := lift_section hi ha (Subset.refl A)
  obtain ⟨h₃,h₄⟩ := lift_section hj ha (show B ⊆ A from filter_subset _ _)
  have hd : Disjoint (A.image (Finset.image Fin.castSucc)) (B.image (Finset.image g)) := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨a,ha',rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,hbe⟩ := mem_image.mp he'
    have hm : Fin.last n ∈ a.image Fin.castSucc := by
      rw [← hbe]
      exact mem_image.mpr ⟨v,(mem_filter.mp hb).2,by simp [g]⟩
    obtain ⟨x,_,hx⟩ := mem_image.mp hm
    exact Fin.castSucc_ne_last _ hx
  have hu := card_le_card (union_subset h₁ h₃)
  rw [card_union_of_disjoint hd,h₂,h₄] at hu
  exact hu.trans (upper (filter_subset ..) (pull_free ha hf f))

lemma multiply_clone (n : ℕ) : ex n * (n+3) ≤ ex (n+1) * n := by
  obtain ⟨A,ha,hf,h⟩ := extremizer n
  have hs : ∑ v : Fin n, #({e ∈ A | v ∈ e}) = #A*3 := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro e he
    rw [← card_filter,show univ.filter (· ∈ e) = e by ext; simp]
    exact triples_mem.mp (ha he)
  have hm := sum_le_sum (s:=(univ : Finset (Fin n))) (fun v _ ↦ clone ha hf v)
  rw [sum_add_distrib,hs,sum_const,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    smul_eq_mul,h] at hm
  linarith only [hm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos712.erdos_712.variants.limit_exists.lean#L17-L43 (via LTS Wiki)
-- Extend the vertex-deletion comparison to arbitrary families, retaining
-- a second count for the tetrahedra that survive the deletion.
def omitPoint {n : ℕ} (A : Family (Fin (n+1))) (v : Fin (n+1)) :=
  (triples n).filter fun e ↦ e.map v.succAboveEmb ∈ A

lemma omit_compare {n : ℕ} {A : Family (Fin (n+1))} (ha : A ⊆ triples (n+1))
    (v : Fin (n+1)) :
    #({e ∈ A | v ∉ e}) ≤ #(omitPoint A v) ∧
    #(bad (omitPoint A v)) ≤ #({b ∈ bad A | v ∉ b}) := by
  let f := v.succAboveEmb
  constructor
  · have hs : A.filter (v ∉ ·) ⊆ (omitPoint A v).image (·.map f) := by
      intro e he
      obtain ⟨he,hv⟩ := mem_filter.mp he
      have hs : e ⊆ (univ : Finset (Fin n)).map f := by
        intro x hx
        obtain ⟨z,hz⟩ := Fin.exists_succAbove_eq (fun h : x=v ↦ hv (h ▸ hx))
        exact mem_map.mpr ⟨z,mem_univ _,hz⟩
      obtain ⟨a,_,rfl⟩ := subset_map_iff.mp hs
      have h3 := triples_mem.mp (ha he)
      rw [card_map] at h3
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨triples_mem.mpr h3,he⟩,rfl⟩
    exact (card_le_card hs).trans card_image_le
  · refine card_le_card_of_injOn (Finset.map f) ?_ (map_injective f).injOn
    intro b hb
    obtain ⟨hb,hs⟩ := bad_mem.mp hb
    refine mem_filter.mpr ⟨bad_mem.mpr ⟨by rw [card_map,hb],?_⟩,?_⟩
    · intro e he
      obtain ⟨he,hk⟩ := mem_powersetCard.mp he
      obtain ⟨a,ha',rfl⟩ := subset_map_iff.mp he
      rw [card_map] at hk
      exact (mem_filter.mp (hs (mem_powersetCard.mpr ⟨ha',hk⟩))).2
    · intro hv
      obtain ⟨z,_,h⟩ := mem_map.mp hv
      exact Fin.succAbove_ne v z h

lemma avoid_sum {n k : ℕ} {A : Family (Fin n)} (h : ∀ e ∈ A, #e=k) :
    ∑ v : Fin n, #({e ∈ A | v ∉ e}) = #A*(n-k) := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro e he
  rw [← card_filter,show univ.filter (· ∉ e) = eᶜ by ext; simp,card_compl,
    Fintype.card_fin,h e he]

/-- For arbitrary H, sampling s vertices and paying for each surviving
tetrahedron gives a density inequality. The deficit is linear in the
sample size after normalizing. -/
theorem sample {s n : ℕ} (hs : 4 ≤ s) (hn : s ≤ n) {A : Family (Fin n)}
    (ha : A ⊆ triples n) :
    #A * (n-3) * s.choose 3 ≤ ex s * n.choose 3 * (n-3) +
      #(bad A) * (s-3) * s.choose 3 := by
  induction n,hn using Nat.le_induction with
  | base =>
    have h := Nat.mul_le_mul_right ((s-3)*s.choose 3) (penalty ha)
    linarith only [h]
  | succ n hn ih =>
    have h (v : Fin (n+1)) : #({e ∈ A | v ∉ e}) * (n-3) * s.choose 3 ≤
        ex s*n.choose 3*(n-3) + #({b ∈ bad A | v ∉ b}) * (s-3) * s.choose 3 := by
      obtain ⟨h₁,h₂⟩ := omit_compare ha v
      have hi := ih (A:=omitPoint A v) (filter_subset ..)
      exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁))
        (hi.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₂)) _))
    have H := sum_le_sum (s:=(univ : Finset (Fin (n+1)))) (fun v _ ↦ h v)
    rw [← sum_mul,← sum_mul,avoid_sum (fun e he ↦ triples_mem.mp (ha he)),
      sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      ← sum_mul,← sum_mul,avoid_sum (fun _ hb ↦ (bad_mem.mp hb).1),
      show n+1-4=n-3 by omega] at H
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n-3 by omega)
    have hc := congrArg (fun m ↦ ex s*m*(n-3)) (Nat.choose_mul_succ_eq n 3)
    linarith only [H,hc]

lemma pos_volume {n : ℕ} (hn : 3 ≤ n) : 0 < (n.choose 3 : ℝ) := by
  exact_mod_cast Nat.choose_pos hn

lemma density_eq {n : ℕ} (hn : 3 ≤ n) :
    density n * (n.choose 3 : ℝ) = ex n :=
  div_mul_cancel₀ _ (pos_volume hn).ne'

lemma density_bounds {n : ℕ} (hn : 3 ≤ n) : 0 ≤ density n ∧ density n ≤ 1 := by
  unfold density
  exact ⟨by positivity,(div_le_one (pos_volume hn)).mpr (by exact_mod_cast ex_le n)⟩

lemma decreasing {s n : ℕ} (hs : 4 ≤ s) (hn : s ≤ n) :
    density n ≤ density s := by
  obtain ⟨A,ha,hf,he⟩ := extremizer n
  have hx := sample hs hn ha
  rw [he,no_bad.mpr hf,zero_mul,zero_mul,add_zero,mul_right_comm] at hx
  have hu := Nat.le_of_mul_le_mul_right hx (by omega)
  exact (div_le_div_iff₀ (pos_volume (by omega)) (pos_volume (by omega))).mpr
    (by exact_mod_cast hu)

lemma corrected_step {n : ℕ} (hn : 4 ≤ n) :
    density n - 6/n ≤ density (n+1) - 6/(↑(n+1:ℕ):ℝ) := by
  have hc : (ex n : ℝ) * (n+3) ≤ ex (n+1) * (n:ℝ) := by exact_mod_cast multiply_clone n
  rw [← density_eq (by omega : 3 ≤ n),← density_eq (by omega : 3 ≤ n+1)] at hc
  have he : (n.choose 3 : ℝ) * (n+1) = ((n+1).choose 3 : ℝ) * ((n:ℝ)-2) := by
    have h := Nat.choose_mul_succ_eq n 3
    rw [show n+1-3=n-2 by omega] at h
    have h' := congrArg (fun x : ℕ ↦ (x:ℝ)) h
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at h'
    exact h'
  have hx : density n * (n+3) * (n-2:ℝ) ≤ density (n+1) * n * (n+1:ℝ) := by
    apply le_of_mul_le_mul_left _ (pos_volume (by omega : 3 ≤ n+1))
    have h0 : (0:ℝ) ≤ n+1 := by positivity
    linear_combination ((n:ℝ)+1)*hc - (density n*((n:ℝ)+3))*he
  have h1 := (density_bounds (by omega : 3 ≤ n)).2
  have h0 : 0 < (n:ℝ) := by positivity
  push_cast
  field_simp
  linarith only [hx,h1]

lemma corrected {s n : ℕ} (hs : 4 ≤ s) (hn : s ≤ n) :
    density s - 6/s ≤ density n - 6/n := by
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (corrected_step (by omega))

lemma sample_real {s n : ℕ} (hs : 4 ≤ s) (hn : s ≤ n) {A : Family (Fin n)}
    (ha : A ⊆ triples n) :
    (#A:ℝ) ≤ density s * (n.choose 3 : ℝ) + (#(bad A):ℝ) * (s-3:ℝ) / (n-3:ℝ) := by
  have ht : (#A:ℝ) * (n-3:ℝ) * s.choose 3 ≤
      (ex s:ℝ) * n.choose 3 * (n-3:ℝ) + #(bad A) * (s-3:ℝ) * s.choose 3 := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr (sample hs hn ha)
    push_cast [Nat.cast_sub (show 3 ≤ s by omega),Nat.cast_sub (show 3 ≤ n by omega)] at h
    exact h
  rw [← density_eq (by omega : 3 ≤ s)] at ht
  have hpos : 0 < (n-3:ℝ) := by
    have : (3:ℝ)<n := by exact_mod_cast (by omega : 3<n)
    linarith
  apply le_of_mul_le_mul_right _ (pos_volume (by omega : 3 ≤ s))
  apply le_of_mul_le_mul_right _ hpos
  rw [add_mul,add_mul]
  rw [mul_right_comm (_ / _) (s.choose 3 : ℝ),div_mul_cancel₀ _ hpos.ne']
  linarith only [ht]

/-- If s⁵ ≤ n and the remainder has at most M s³ tetrahedra, its
excess above the exact optimum is at most 8 M/s. -/
theorem near {s n : ℕ} (hs : 4 ≤ s) (hn : s^5 ≤ n) {A : Family (Fin n)}
    (ha : A ⊆ triples n) (hb : #(bad A) ≤ n.choose 3 * s^3) :
    s * #A ≤ s * ex n + 8 * n.choose 3 := by
  have hk : s ≤ n := (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans hn
  have hbig : 6 ≤ n := by have := Nat.pow_le_pow_left hs 5; omega
  have hp : 0 < (s:ℝ) := by positivity
  have hpn : (6:ℝ) ≤ n := by exact_mod_cast hbig
  have hpn' : 0 < (n-3:ℝ) := by linarith
  have hB : (#(bad A):ℝ) ≤ (n.choose 3:ℝ)*(s:ℝ)^3 := by exact_mod_cast hb
  have hN : (s:ℝ)^5 ≤ n := by exact_mod_cast hn
  have herror : (s:ℝ) * ((#(bad A):ℝ) * (s-3:ℝ) / (n-3:ℝ)) ≤ 2 * n.choose 3 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hpn').mpr
    calc
      _ ≤ (s:ℝ) * ((#(bad A):ℝ) * s) := by gcongr; linarith
      _ ≤ (s:ℝ) * ((n.choose 3:ℝ)*(s:ℝ)^3*s) := by gcongr
      _ = (n.choose 3:ℝ)*s^5 := by ring
      _ ≤ (n.choose 3:ℝ) * (2*(n-3:ℝ)) := by gcongr; linarith
      _ = _ := by ring
  have hbound : density s ≤ density n + 6/(s:ℝ) := by
    have : (0:ℝ) ≤ 6/n := by positivity
    linarith only [corrected hs hk,this]
  have h₁ := mul_le_mul_of_nonneg_left (sample_real hs hk ha) hp.le
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hp.le)
    (pos_volume (by omega : 3 ≤ n)).le
  rw [mul_add,mul_div_cancel₀ _ hp.ne'] at h₂
  have hfinal : (s:ℝ) * #A ≤ s*(ex n:ℝ) + 8*n.choose 3 := by
    rw [← density_eq (by omega : 3 ≤ n)]
    linarith only [h₁,h₂,herror]
  exact_mod_cast hfinal

end SparseTetra

/- Arithmetic coefficients. -/

open Finset

namespace SparseTetra

/-- Choose s with s⁵ ≤ n < (2s)⁵ at positive n. -/
def block (n : ℕ) := 2^(Nat.log 2 n / 5)

lemma block_pos (n : ℕ) : 0 < block n := by unfold block; positivity

lemma block_pow {n : ℕ} (hn : 0 < n) : block n ^ 5 ≤ n := by
  unfold block
  rw [← pow_mul]
  exact Nat.pow_le_of_le_log hn.ne' (Nat.div_mul_le_self _ _)

def short (n w : ℕ) := (range (w+1)).biUnion fun k ↦ (triples n).powersetCard k

lemma short_mem {n w : ℕ} {S : Family (Fin n)} :
    S ∈ short n w ↔ S ⊆ triples n ∧ #S ≤ w := by
  simp [short,and_left_comm,and_comm]

def marksBudget (n : ℕ) :=
  if block n < 16 then 0 else 3*n.choose 3 / block n

def editsBudget (n : ℕ) :=
  if block n < 16 then n.choose 3 else 11*n.choose 3 / block n

abbrev Code (n : ℕ) := Family (Fin n) × Family (Fin n)

def codes (n : ℕ) := short n (marksBudget n) ×ˢ short n (editsBudget n)

def decode {n : ℕ} (p : Code n) :=
  if block n < 16 then p.2
  else (p.1 ∪ remainder n (block n) p.1) \ p.2

/-- The two fields record at most 3 M/s marks and 11 M/s corrections
once s ≥ 16. Here M is the number of triples. At smaller scales one
field already permits all triples, so omit the pass. -/
theorem compress {n : ℕ} (hn : 0 < n) {A : Family (Fin n)}
    (ha : A ⊆ triples n) (hf : ¬ A.ContainsCompleteHypergraph 3 4) (he : #A = ex n) :
    ∃ p ∈ codes n, decode p = A := by
  let s := block n
  let M := n.choose 3
  have hp : 0 < s := block_pos n
  by_cases h : block n < 16
  · refine ⟨(∅,A),mem_product.mpr ⟨short_mem.mpr ⟨empty_subset _,by simp⟩,
      short_mem.mpr ⟨ha,?_⟩⟩,by simp [decode,h]⟩
    rw [editsBudget,if_pos h]
    exact (card_le_card ha).trans_eq (triples_size n)
  have hs : 4 ≤ s := by unfold s; omega
  obtain ⟨S,hS,h₁,h₂,h₃,h₄⟩ := container (t:=s) hp ha hf
  let R := remainder n s S
  have h₅ : s * #R ≤ s * ex n + 8 * M := near hs (block_pow hn) h₂ h₄
  let W := (S ∪ R) \ A
  have hw : #W * s ≤ 11 * M := by
    have h₆ : #W + #A ≤ #S + #R :=
      (card_sdiff_add_card_eq_card h₃).le.trans (card_union_le ..)
    have h₇ : #S * s ≤ 3*M := h₁
    rw [he] at h₆
    linarith only [Nat.mul_le_mul_left s h₆,h₅,h₇]
  refine ⟨(S,W),mem_product.mpr ⟨short_mem.mpr ⟨hS.trans ha,?_⟩,
    short_mem.mpr ⟨sdiff_subset.trans (union_subset (hS.trans ha) h₂),?_⟩⟩,?_⟩
  · rw [marksBudget,if_neg h]
    exact (Nat.le_div_iff_mul_le hp).mpr h₁
  · rw [editsBudget,if_neg h]
    exact (Nat.le_div_iff_mul_le hp).mpr hw
  · rw [decode,if_neg h]
    exact Finset.sdiff_sdiff_eq_self h₃

lemma remainder_sub {V : Type} [LinearOrder V] (t : ℕ) (I : Family V)
    (m : ℕ) (U D : Family V) : (run t I m U D).2 ⊆ U := by
  induction m generalizing U D with
  | zero => exact Subset.refl _
  | succ m ih =>
    rw [run]
    cases pick t U D with
    | none => exact Subset.refl _
    | some p =>
      obtain ⟨r,v⟩ := p
      by_cases h : v ∈ I
      · simp only [if_pos h]
        exact (ih ..).trans (erase_subset ..)
      · simp only [if_neg h]
        exact (ih ..).trans (erase_subset ..)

lemma decode_sub {n : ℕ} {p : Code n} (hp : p ∈ codes n) :
    decode p ⊆ triples n := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  rw [decode]
  split
  · exact (short_mem.mp h₂).1
  · exact sdiff_subset.trans (union_subset (short_mem.mp h₁).1 (remainder_sub ..))

def score {n : ℕ} (p : Code n) :=
  let H := decode p
  H.card - (bad H).card

def moment (n q : ℕ) := ∑ p ∈ codes n, 2^(q*score p)

lemma short_bound (n k : ℕ) :
    #(short n k) ≤ 2^(n.choose 3) ∧
    #(short n k) ≤ (2*(n.choose 3 + 1))^k := by
  constructor
  · have h : short n k ⊆ (triples n).powerset :=
      fun _ hp ↦ mem_powerset.mpr (short_mem.mp hp).1
    simpa using card_le_card h
  · have hu (i : ℕ) (hi : i ∈ range (k+1)) :
        #((triples n).powersetCard i) ≤ (n.choose 3 + 1)^k := by
      rw [card_powersetCard,triples_size]
      exact (Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hi))))
    have h := sum_le_sum hu
    rw [sum_const,card_range,smul_eq_mul] at h
    rw [mul_pow]
    exact card_biUnion_le.trans (h.trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=k))))

lemma codes_bound (n : ℕ) :
    #(codes n) ≤ 2^(2*n.choose 3) ∧
    #(codes n) ≤ (2*(n.choose 3+1))^(16*n.choose 3 / block n) := by
  have hm := short_bound n (marksBudget n)
  have hw := short_bound n (editsBudget n)
  rw [codes,card_product]
  constructor
  · rw [two_mul,pow_add]
    exact Nat.mul_le_mul hm.1 hw.1
  · have hh : marksBudget n + editsBudget n ≤ 16*n.choose 3 / block n := by
      apply (Nat.le_div_iff_mul_le (block_pos n)).mpr
      rw [marksBudget,editsBudget]
      split
      · rename_i h
        rw [zero_add,mul_comm]
        exact Nat.mul_le_mul_right _ h.le
      · have h₁ := Nat.div_mul_le_self (3*n.choose 3) (block n)
        have h₂ := Nat.div_mul_le_self (11*n.choose 3) (block n)
        rw [add_mul]
        omega
    exact (Nat.mul_le_mul hm.2 hw.2).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by positivity) hh)

lemma moment_bounds {n : ℕ} (hn : 0 < n) (q : ℕ) :
    q*ex n ≤ Nat.log 2 (moment n q) ∧
    Nat.log 2 (moment n q) ≤ q*ex n + 2*n.choose 3 := by
  obtain ⟨A,ha,hf,he⟩ := extremizer n
  obtain ⟨p,hp,h⟩ := compress hn ha hf he
  have hp' : score p = ex n := by simp [score,h,no_bad.mpr hf,he]
  have hl : 2^(q*ex n) ≤ moment n q := by
    rw [← hp']
    exact single_le_sum (f:=fun p ↦ 2^(q*score p)) (fun _ _ ↦ Nat.zero_le _) hp
  have hu : moment n q ≤ 2^(q*ex n + 2*n.choose 3) := by
    have hh (p : Code n) (hp : p ∈ codes n) : 2^(q*score p) ≤ 2^(q*ex n) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
        (Nat.sub_le_iff_le_add.mpr (penalty (decode_sub hp))))
    have hs := sum_le_sum hh
    rw [sum_const,smul_eq_mul] at hs
    rw [pow_add,mul_comm]
    exact hs.trans (Nat.mul_le_mul_right _ (codes_bound n).1)
  refine ⟨Nat.le_log_of_pow_le (by decide) hl,?_⟩
  simpa only [Nat.log_pow (by decide : 1<2)] using (Nat.log_monotone (b:=2) hu)

/-- Optional exact integer recovery at a larger weight. -/
theorem recover {n : ℕ} (hn : 0 < n) :
    Nat.log 2 (moment n (2*n.choose 3+1)) / (2*n.choose 3+1) = ex n := by
  have hp : 0 < (2*n.choose 3+1) := by omega
  obtain ⟨hl,hu⟩ := moment_bounds hn (2*n.choose 3+1)
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr
    (by rw [Nat.succ_mul (ex n),mul_comm (ex n)]; omega)))
    ((Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact hl))

/-- A direct bound on code length, including the two lists. -/
theorem bit_length (n : ℕ) :
    Nat.log 2 #(codes n) * block n ≤ 16 * n.choose 3 * (3*Nat.log 2 n + 4) := by
  let d := Nat.log 2 n
  let k := 16 * n.choose 3 / block n
  have h₁ : n.choose 3 + 1 ≤ 2^((d+1)*3) := by
    rw [pow_mul]
    exact Nat.lt_of_le_of_lt (Nat.choose_le_pow _ _)
      (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) n) (by decide))
  have h₂ : 2 * (n.choose 3 + 1) ≤ 2^(3*d + 4) := by
    rw [show 3*d+4=(d+1)*3+1 by omega,pow_succ']
    exact Nat.mul_le_mul_left _ h₁
  have h₃ : #(codes n) ≤ 2^((3*d+4)*k) := by
    rw [pow_mul]
    exact (codes_bound n).2.trans (Nat.pow_le_pow_left h₂ k)
  have h₄ := Nat.log_mono_right (b:=2) h₃
  rw [Nat.log_pow (by decide)] at h₄
  have h₅ : k * block n ≤ 16 * n.choose 3 := Nat.div_mul_le_self _ _
  change _ ≤ 16 * n.choose 3 * (3*d+4)
  exact (Nat.mul_le_mul_right (block n) h₄).trans (by
    rw [mul_assoc,mul_comm (3*d+4)]
    exact Nat.mul_le_mul_right _ h₅)

lemma square_le_binary {k : ℕ} (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ (2:ℕ)]
    nlinarith

/-- The number of evaluations is subexponential in the number of
triples. For every fixed L it eventually fits into a 1/L fraction
of the bit budget of the raw incidence vector. -/
theorem subcubic (L : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, L * Nat.log 2 #(codes n) ≤ n.choose 3 := by
  filter_upwards [Filter.eventually_ge_atTop (2^(5*(800*L+4)))] with n hn
  let d := Nat.log 2 n
  let a := d/5
  have ha : 800*L+4 ≤ a := by
    have h : 5*(800*L+4) ≤ d := Nat.le_log_of_pow_le (by decide) hn
    unfold a
    omega
  have hd : 3*d+4 ≤ 50*a := by unfold a at *; omega
  have hb : 16*L*(3*d+4) ≤ block n := by
    calc
      _ ≤ 16*L*(50*a) := Nat.mul_le_mul_left _ hd
      _ = 800*L*a := by ring
      _ ≤ a^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2^a := square_le_binary (by omega)
  apply Nat.le_of_mul_le_mul_right _ (block_pos n)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (bit_length n)).trans (by
    change L * (16 * n.choose 3 * (3*d + 4)) ≤ _
    linarith only [Nat.mul_le_mul_left (n.choose 3) hb])

end SparseTetra

/- A redundant binary expansion. -/

open Finset Filter Topology

namespace SparseTetra

lemma convergence : ∃ p : ℝ, Tendsto density atTop (𝓝 p) := by
  let f (i : ℕ) := density (i+4)
  have hm : Antitone f := fun _ _ h ↦ decreasing (by omega) (by omega)
  have hb : BddBelow (Set.range f) := ⟨0,Set.forall_mem_range.mpr
    fun i ↦ (density_bounds (by omega : 3 ≤ i+4)).1⟩
  exact ⟨_,(tendsto_add_atTop_iff_nat 4).mp (tendsto_atTop_ciInf hm hb)⟩

lemma brackets {p : ℝ} (hp : Tendsto density atTop (𝓝 p)) {n : ℕ} (hn : 4 ≤ n) :
    density n - 6/n ≤ p ∧ p ≤ density n := by
  have hz : Tendsto (fun k : ℕ ↦ (6:ℝ)/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := hp.sub hz
  rw [sub_zero] at ht
  exact ⟨ge_of_tendsto ht ((eventually_ge_atTop n).mono fun _ h ↦ corrected hn h),
    le_of_tendsto hp ((eventually_ge_atTop n).mono fun _ h ↦ decreasing hn h)⟩

lemma strict_unit {p : ℝ} (hp : Tendsto density atTop (𝓝 p)) : 0 ≤ p ∧ p < 1 := by
  refine ⟨ge_of_tendsto hp ((eventually_ge_atTop 3).mono fun n h ↦
    (density_bounds h).1), (brackets hp (n:=4) (by decide)).2.trans_lt ?_⟩
  apply (div_lt_one (pos_volume (by decide : 3 ≤ 4))).mpr
  obtain ⟨A,ha,hf,he⟩ := extremizer 4
  have hn : ¬ triples 4 ⊆ A := fun h ↦ hf ⟨univ,by simp,h⟩
  have hA := card_lt_card (show A ⊂ triples 4 from ⟨ha,hn⟩)
  rw [he,triples_size] at hA
  exact_mod_cast hA

/-- Only integer operations enter the coefficients. The relative weight
of a unit score change is 2ⁿ. -/
def reading (j : ℕ) :=
  let n := 16*2^j
  Nat.log 2 (moment n n) / (16*n.choose 3)

def approx (j : ℕ) := if j=0 then 0 else reading j

def digit (j : ℕ) := approx (j+1) + 1 - 2 * approx j

noncomputable def term (j : ℕ) : ℝ := (digit j:ℝ) / 2^(j+1)

noncomputable def value : ℝ := (∑' j, term j) - 1

lemma precision {p : ℝ} (hp : Tendsto density atTop (𝓝 p)) (j : ℕ) :
    2^j*p < (approx j:ℝ) + 1 ∧ (approx j:ℝ) ≤ 2^j*p + 1/2 := by
  by_cases hj : j=0
  · subst j
    obtain ⟨h₀,h₁⟩ := strict_unit hp
    simp only [approx,if_true,Nat.cast_zero,pow_zero,one_mul,zero_add]
    exact ⟨h₁,by linarith⟩
  let n := 16*2^j
  let z := Nat.log 2 (moment n n)
  let a := z / (16*n.choose 3)
  have he : approx j = a := if_neg hj
  rw [he]
  have hn : 4 ≤ n := by
    have : 0 < 2^j := by positivity
    dsimp only [n]
    omega
  have hne : (n:ℝ) = 16*2^j := by simp [n]
  have hv := pos_volume (by omega : 3 ≤ n)
  have hM : 0 < 16*n.choose 3 := by
    have := Nat.choose_pos (by omega : 3 ≤ n)
    positivity
  obtain ⟨hl,hu⟩ := moment_bounds (n:=n) (by omega) n
  have h₁ : n * ex n < (a+1)*(16*n.choose 3) :=
    hl.trans_lt ((Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self a))
  have h₂ : a * (16*n.choose 3) ≤ n * ex n + 2*n.choose 3 :=
    (Nat.div_mul_le_self _ _).trans hu
  have h₁' : (n:ℝ) * ex n < (a+1:ℝ)*(16*n.choose 3) := by exact_mod_cast h₁
  have h₂' : (a:ℝ) * (16*n.choose 3) ≤ (n:ℝ) * ex n + 2*n.choose 3 :=
    by exact_mod_cast h₂
  rw [← density_eq (by omega : 3 ≤ n)] at h₁' h₂'
  obtain ⟨h₃,h₄⟩ := brackets hp hn
  have h₅ : (n:ℝ)*density n ≤ n*p+6 := by
    have hn' : 0 < (n:ℝ) := by positivity
    have ht := mul_le_mul_of_nonneg_left h₃ hn'.le
    rw [mul_sub,mul_div_cancel₀ _ hn'.ne'] at ht
    linarith
  have h₆ : (n:ℝ)*p ≤ n*density n :=
    mul_le_mul_of_nonneg_left h₄ (by positivity)
  rw [hne] at h₁' h₂' h₅ h₆
  constructor
  · apply lt_of_mul_lt_mul_right _ hv.le
    linarith only [h₁',mul_le_mul_of_nonneg_right h₆ hv.le]
  · apply le_of_mul_le_mul_right _ hv
    linarith only [h₂',mul_le_mul_of_nonneg_right h₅ hv.le]

lemma digit_bounds (j : ℕ) :
    digit j ≤ 3 ∧ digit j + 2 * approx j = approx (j+1) + 1 := by
  obtain ⟨p,hp⟩ := convergence
  obtain ⟨h₁,h₂⟩ := precision hp j
  obtain ⟨h₃,h₄⟩ := precision hp (j+1)
  rw [pow_succ] at h₃ h₄
  have h₅ : 2 * approx j < approx (j+1) + 2 := by
    have : (2:ℝ)*approx j < approx (j+1)+2 := by linarith
    exact_mod_cast this
  have h₆ : approx (j+1) < 2 * approx j + 3 := by
    have : (approx (j+1):ℝ) < 2 * approx j + 3 := by linarith
    exact_mod_cast this
  unfold digit
  omega

lemma total (J : ℕ) :
    ∑ j ∈ range J, term j = 1 + ((approx J:ℝ)-1)/2^J := by
  induction J with
  | zero => simp [approx]
  | succ J ih =>
    rw [sum_range_succ,ih,term,pow_succ]
    have he : (digit J:ℝ) + 2 * approx J = approx (J+1) + 1 :=
      by exact_mod_cast (digit_bounds J).2
    field_simp
    linarith only [he]

lemma precision_sum {p : ℝ} (hp : Tendsto density atTop (𝓝 p)) (J : ℕ) :
    p+1-2/2^J ≤ ∑ j ∈ range J, term j ∧
    ∑ j ∈ range J, term j ≤ p+1 := by
  rw [total]
  obtain ⟨hl,hu⟩ := precision hp J
  have h : (0:ℝ) < 2^J := by positivity
  constructor
  · field_simp
    linarith only [hl]
  · field_simp
    linarith only [hu]

lemma evaluate {p : ℝ} (hp : Tendsto density atTop (𝓝 p)) :
    HasSum term (p+1) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ by unfold term; positivity)]
  have hz : Tendsto (fun j : ℕ ↦ (2:ℝ)/2^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hl := (tendsto_const_nhds (x:=p+1)).sub hz
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun i ↦ (precision_sum hp i).1) (fun i ↦ (precision_sum hp i).2)

theorem limit : Tendsto density atTop (𝓝 value) := by
  obtain ⟨p,hp⟩ := convergence
  rw [value,(evaluate hp).tsum_eq,add_sub_cancel_right]
  exact hp

/-- The first J base-two places, with digits in {0,1,2,3}, give a
lower estimate with certified error at most 2^(1-J). -/
theorem error (J : ℕ) :
    0 ≤ value - ((∑ j ∈ range J, term j) - 1) ∧
    value - ((∑ j ∈ range J, term j) - 1) ≤ 2/2^J := by
  obtain ⟨hl,hu⟩ := precision_sum limit J
  constructor <;> linarith only [hl,hu]

end SparseTetra

noncomputable def OMA.answer : ℝ := SparseTetra.value

theorem OMA.solution :
    Erdos500.erdos_500.variants.asymptotic.answer = OMA.answer →
    type_of% @Erdos500.erdos_500.variants.asymptotic := by
  intro h
  rw [h]
  exact SparseTetra.limit
