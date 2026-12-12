import FormalConjectures.ErdosProblems.«611»
import Mathlib

/-!
# A compressed integer transform for clique transversal thresholds

Take t = ceil((1-c)n). If the transversal number is at least t and the
least size of a maximal clique is at least k, we can pack ceil(t/b)
vertex-disjoint b-cliques, b = max(2,k). Relabel these to prescribed
blocks. This removes at least t(b-1)/2 Boolean coordinates.

The remaining calculation is a signed shift recurrence. A state D consists
of required pairs. Shift by union with all pairs of a vertex set to require
its completeness. Subtract the shifted table to forbid that completeness.
One such shift and at most n differences impose maximality. Sums give
multiplicities of witnesses for missed transversals. The initial table is
a power of two, and every update looks only at supersets of its argument.

The state bound is per table for bottom-up tabulation. It does not bound
the cost of reducing the recursive expression without memoization. This
exact formula does not settle the sublinear question in part i.
-/

open Finset SimpleGraph Filter

namespace CliqueShift

variable {n d b : ℕ}

abbrev Face (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) S

def hard (G : SimpleGraph (Fin n)) (k t : ℕ) : Prop :=
  (∀ S, Face G S → k ≤ S.card) ∧
  (∀ T : Finset (Fin n), T.card < t → ∃ S, Face G S ∧ 2 ≤ S.card ∧ Disjoint S T)

-- Maximal clique criterion by Oceanswave.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos611.erdos_611.parts.i.R1.H1.lean#L9-L34 (via LTS Wiki)
private lemma maximal_clique_iff {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) S ↔
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∧
      (∀ w : Fin n, w ∉ S → ∃ u ∈ S, ¬ G.Adj w u) := by
  constructor
  · intro hmax
    refine ⟨fun u hu v hv hne => hmax.1 hu hv hne, fun w hw => ?_⟩
    by_contra hall
    push Not at hall
    have hclq : G.IsClique ((insert w S : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxS <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyS
      · exact (hxy rfl).elim
      · exact hall y hyS
      · exact (hall x hxS).symm
      · exact hmax.1 hxS hyS hxy
    have hsub : insert w S ⊆ S := hmax.2 hclq (Finset.subset_insert w S)
    exact hw (hsub (Finset.mem_insert_self w S))
  · rintro ⟨hclq, hmax⟩
    refine ⟨fun u hu v hv hne => hclq u hu v hv hne, fun T hTclq hST => ?_⟩
    intro w hwT
    by_contra hwS
    obtain ⟨u, huS, hnadj⟩ := hmax w hwS
    have hwu : w ≠ u := fun h => hwS (h ▸ huS)
    exact hnadj (hTclq hwT (hST huS) hwu)

lemma hard_iff (G : SimpleGraph (Fin n)) (k t : ℕ) :
    hard G k t ↔ Erdos611.AllMaximalCliquesAtLeast G k ∧ t ≤ G.cliqueTransversalNumber := by
  constructor
  · rintro ⟨hk, ht⟩
    constructor
    · rintro s ⟨S, hS, rfl⟩
      exact_mod_cast hk S hS
    · have hne : {j | ∃ T : Finset (Fin n), G.IsCliqueTransversal T ∧ T.card = j}.Nonempty := by
        refine ⟨_, univ, ?_, rfl⟩
        intro S hS
        obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hS.2)
        exact ⟨x, hx, mem_univ _⟩
      obtain ⟨T, hT, hcard⟩ := Nat.sInf_mem hne
      by_contra! h
      obtain ⟨S, hs, h2, hd⟩ := ht T (hcard.trans_lt h)
      obtain ⟨x, hx, hx'⟩ := hT S ⟨hs, h2⟩
      exact disjoint_left.mp hd hx hx'
  · rintro ⟨hk, ht⟩
    constructor
    · intro S hS
      exact_mod_cast hk S.card ⟨S, hS, rfl⟩
    · intro T hT
      by_contra! h
      have hc : G.IsCliqueTransversal T := by
        intro S hs
        obtain ⟨x, hx, hxt⟩ := not_disjoint_iff.mp (h S hs.1 hs.2)
        exact ⟨x, hx, hxt⟩
      exact (hT.trans_le ht).not_ge
        (Nat.sInf_le (s := {j | ∃ T : Finset (Fin n), G.IsCliqueTransversal T ∧ T.card = j})
          ⟨T, hc, rfl⟩)

lemma comap_face (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Face (G.comap e) S ↔ Face G (S.image e) := by
  rw [Face, Face, maximal_clique_iff, maximal_clique_iff]
  constructor
  · rintro ⟨h, hm⟩
    constructor
    · intro x hx y hy ne
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      exact h u hu v hv (ne ∘ congrArg e)
    · intro w hw
      have hw' : e.symm w ∉ S := fun h => hw (mem_image.mpr ⟨_, h, e.apply_symm_apply _⟩)
      obtain ⟨u, hu, hne⟩ := hm (e.symm w) hw'
      exact ⟨e u, mem_image_of_mem _ hu, by simpa only [comap_adj, e.apply_symm_apply] using hne⟩
  · rintro ⟨h, hm⟩
    constructor
    · intro u hu v hv ne
      exact h _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv) (e.injective.ne ne)
    · intro w hw
      obtain ⟨u, hu, hne⟩ := hm (e w) (by simpa)
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      exact ⟨x, hx, hne⟩

lemma hard_comap (G : SimpleGraph (Fin n)) (k t : ℕ) (h : hard G k t)
    (e : Equiv.Perm (Fin n)) : hard (G.comap e) k t := by
  constructor
  · intro S hS
    simpa [card_image_of_injective _ e.injective] using
      h.1 _ ((comap_face G e S).mp hS)
  · intro T ht
    obtain ⟨S, hs, h2, hd⟩ := h.2 (T.image e) (by rwa [card_image_of_injective _ e.injective])
    refine ⟨S.image e.symm, (comap_face _ _ _).mpr ?_,
      by rwa [card_image_of_injective _ e.symm.injective], ?_⟩
    · simpa [image_image, Function.comp_def] using hs
    · rw [Finset.disjoint_left]
      intro x hx ht'
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      exact disjoint_left.mp hd hu (mem_image.mpr ⟨_, ht', e.apply_symm_apply _⟩)

def blocks (t b : ℕ) := if t = 0 then 0 else (t - 1) / b + 1

lemma blocks_spec {t : ℕ} (hb : 0 < b) :
    t ≤ blocks t b * b ∧ ∀ j < blocks t b, j * b < t := by
  unfold blocks
  split
  next ht => simp [ht]
  next ht =>
    have hi := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self ((t - 1) / b))
    rw [Nat.succ_eq_add_one] at hi
    constructor
    · omega
    · intro j hj
      have := (Nat.le_div_iff_mul_le hb).mp (Nat.le_of_lt_succ hj)
      omega

/-- Repeatedly take an unhit maximal clique, retaining just b of its vertices. -/
lemma pack (G : SimpleGraph (Fin n)) (k t : ℕ) (h : hard G k t)
    (hb : b = max 2 k) (d : ℕ) (hd : ∀ j < d, j * b < t) :
    ∃ f : Fin d × Fin b ↪ Fin n, ∀ i a a', a ≠ a' → G.Adj (f (i,a)) (f (i,a')) := by
  induction d with
  | zero =>
    exact ⟨⟨fun x => Fin.elim0 x.1, fun x => Fin.elim0 x.1⟩, fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨f, hf⟩ := ih fun j hj => hd j (by omega)
    let T := univ.map f
    have hT : T.card = d * b := by simp [T]
    obtain ⟨S, hs, h2, hdis⟩ := h.2 T (hT.trans_lt (hd d (by omega)))
    have hcard : b ≤ S.card := by rw [hb]; exact max_le h2 (h.1 S hs)
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin b) (β := S)
      (by simpa using hcard)
    let a : Fin (d + 1) → Fin b → Fin n :=
      Fin.cons (fun j => (g j).val) (fun i j => f (i,j))
    have sep (i : Fin d) (u v : Fin b) : (g u).val ≠ f (i,v) := by
      intro he
      exact disjoint_left.mp hdis (g u).property (mem_map.mpr ⟨_, mem_univ _, he.symm⟩)
    have inj : Function.Injective (fun x : Fin (d + 1) × Fin b => a x.1 x.2) := by
      rintro ⟨i,u⟩ ⟨j,v⟩
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [a, Fin.cons_zero,
        Fin.cons_succ, Prod.mk.injEq]
      · intro he
        exact ⟨trivial, g.injective (Subtype.ext he)⟩
      · intro he
        exact (sep _ _ _ he).elim
      · intro he
        exact (sep _ _ _ he.symm).elim
      · intro he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (f.injective he)
        exact ⟨rfl, rfl⟩
    refine ⟨⟨_, inj⟩, fun i u v huv => ?_⟩
    change G.Adj (a i u) (a i v)
    cases i using Fin.cases with
    | zero =>
      simp only [a, Fin.cons_zero]
      exact hs.1 (g u).property (g v).property (fun he => huv (g.injective (Subtype.ext he)))
    | succ i =>
      simp only [a, Fin.cons_succ]
      exact hf i u v huv

abbrev Pairs (n : ℕ) := Finset (Sym2 (Fin n))

def full (n : ℕ) : Pairs n := (⊤ : SimpleGraph (Fin n)).edgeFinset

lemma full_iff {x y : Fin n} : s(x, y) ∈ full n ↔ x ≠ y := by
  simp [full]

lemma full_card (n : ℕ) : (full n).card = n.choose 2 := by
  rw [full, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

def canonical (h : d * b ≤ n) : Fin d × Fin b ↪ Fin n :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)

def within (h : d * b ≤ n) (i : Fin d) : Pairs n :=
  (full b).image (Sym2.map fun u => canonical h (i,u))

def forced (h : d * b ≤ n) : Pairs n := univ.biUnion (within h)

lemma within_spec (h : d * b ≤ n) (i : Fin d) (e : Sym2 (Fin n)) :
    e ∈ within h i ↔ ∃ u v : Fin b, u ≠ v ∧ s(canonical h (i,u), canonical h (i,v)) = e := by
  constructor
  · intro he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    induction p using Sym2.ind with
    | h u v => exact ⟨u, v, full_iff.mp hp, rfl⟩
  · rintro ⟨u, v, hne, rfl⟩
    exact mem_image.mpr ⟨s(u,v), full_iff.mpr hne, rfl⟩

lemma forced_sub (h : d * b ≤ n) : forced h ⊆ full n := by
  intro e he
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
  obtain ⟨u, v, hne, rfl⟩ := (within_spec h i e).mp hi
  exact full_iff.mpr fun e => hne (Prod.mk.inj ((canonical h).injective e)).2

lemma forced_card (h : d * b ≤ n) : (forced h).card = d * b.choose 2 := by
  have hdis : (↑(univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint (within h) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e hei hej
    obtain ⟨u, v, _, rfl⟩ := (within_spec h i e).mp hei
    obtain ⟨a, c, _, he⟩ := (within_spec h j _).mp hej
    rcases Sym2.eq_iff.mp he with h1 | h1 <;>
      exact hij (Prod.mk.inj ((canonical h).injective h1.1)).1.symm
  have hi (i : Fin d) : (within h i).card = b.choose 2 := by
    rw [within, card_image_of_injective _ (Sym2.map.injective _), full_card]
    exact fun _ _ e => (Prod.mk.inj ((canonical h).injective e)).2
  simp [forced, card_biUnion hdis, hi]

lemma normalize {G : SimpleGraph (Fin n)} {k t : ℕ} (hg : hard G k t) (hb : b = max 2 k)
    (hd : d = blocks t b) :
    ∃ (h : d * b ≤ n) (H : SimpleGraph (Fin n)), hard H k t ∧
      ∀ e ∈ forced h, e ∈ H.edgeSet := by
  have hb' : 0 < b := by omega
  obtain ⟨f, hf⟩ := pack G k t hg hb d (by rw [hd]; exact (blocks_spec hb').2)
  have h : d * b ≤ n := by simpa using Fintype.card_le_of_embedding f
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair _ _ (canonical h).injective f.injective
  refine ⟨h, G.comap e, hard_comap G k t hg e, fun p hp => ?_⟩
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨u, v, hne, rfl⟩ := (within_spec h i p).mp hi
  rw [mem_edgeSet, comap_adj, he, he]
  exact hf _ _ _ hne

/-- A single table has exactly this many positions after fixing the blocks. -/
lemma state_count (h : d * b ≤ n) :
    (Icc (forced h) (full n)).card = 2 ^ (n.choose 2 - d * b.choose 2) := by
  rw [card_Icc_finset (forced_sub h), forced_card, full_card]

lemma saving {t : ℕ} (hb : 0 < b) : t * (b - 1) ≤ 2 * (blocks t b * b.choose 2) := by
  have hc : 2 * b.choose 2 = b * (b - 1) := by
    rw [Nat.choose_two_right]
    have he : Even (b * (b - 1)) := by
      rcases Nat.even_or_odd b with h | ⟨a, ha⟩
      · exact h.mul_right _
      · exact (show Even (b - 1) by exact ⟨a, by omega⟩).mul_left _
    exact Nat.mul_div_cancel' he.two_dvd
  rw [mul_left_comm, hc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (blocks_spec hb).1

/- Arithmetic on tables of required pairs. -/

abbrev Table (n : ℕ) := Pairs n → ℤ

def base (n : ℕ) : Table n := fun D =>
  if D ⊆ full n then 2 ^ ((full n).card - D.card) else 0

def inside (S : Finset (Fin n)) : Pairs n :=
  ((S ×ˢ S).filter fun p => p.1 ≠ p.2).image fun p => s(p.1,p.2)

def starAt (S : Finset (Fin n)) (x : Fin n) : Pairs n := S.image fun y => s(x,y)

def diff (A : Pairs n) (g : Table n) : Table n := fun D => g D - g (D ∪ A)

def outside (S : Finset (Fin n)) (L : List (Fin n)) (g : Table n) : Table n :=
  L.foldr (fun x f => if x ∈ S then f else diff (starAt S x) f) g

def impose (S : Finset (Fin n)) (g : Table n) : Table n :=
  fun D => outside S (List.finRange n) g (D ∪ inside S)

def reject (S : Finset (Fin n)) (g : Table n) : Table n :=
  fun D => g D - impose S g D

def options (T : Finset (Fin n)) :=
  (univ : Finset (Finset (Fin n))).filter fun S => 2 ≤ S.card ∧ Disjoint S T

def miss (T : Finset (Fin n)) (g : Table n) : Table n :=
  fun D => ∑ S ∈ options T, impose S g D

def subsets (n : ℕ) : List (Finset (Fin n)) :=
  (List.finRange n).sublists.map List.toFinset

def process (k t : ℕ) (S : Finset (Fin n)) (g : Table n) : Table n :=
  let g' := if S.card < k then reject S g else g
  if S.card < t then miss S g' else g'

def table (n k t : ℕ) : Table n := (subsets n).foldr (process k t) (base n)

/- Correctness. A table entry is the total weight of completions of D. -/

def total (w : Table n) : Table n :=
  fun D => ∑ E ∈ (full n).powerset, if D ⊆ E then w E else 0

lemma base_eq (n : ℕ) : base n = total (fun _ => 1) := by
  ext D
  unfold base total
  rw [sum_boole]
  have h : ((full n).powerset.filter fun E => D ⊆ E) = Icc D (full n) := by
    ext E
    simp [and_comm]
  rw [h]
  split
  next hd => rw [card_Icc_finset hd]; norm_cast
  next hd =>
    have he : Icc D (full n) = ∅ := eq_empty_iff_forall_notMem.mpr fun E hm =>
      hd ((mem_Icc.mp hm).1.trans (mem_Icc.mp hm).2)
    simp [he]

lemma diff_eq (A : Pairs n) (w : Table n) :
    diff A (total w) = total (fun E => if A ⊆ E then 0 else w E) := by
  ext D
  unfold diff total
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun E _ => ?_
  by_cases hd : D ⊆ E <;> by_cases ha : A ⊆ E <;> simp [union_subset_iff, hd, ha]

lemma shift_eq (A : Pairs n) (w : Table n) :
    (fun D => total w (D ∪ A)) = total (fun E => if A ⊆ E then w E else 0) := by
  funext D
  unfold total
  refine sum_congr rfl fun E _ => ?_
  by_cases hd : D ⊆ E <;> simp [union_subset_iff, hd]

lemma outside_eq (S : Finset (Fin n)) (L : List (Fin n)) (w : Table n) :
    outside S L (total w) =
      total (fun E => if ∀ x ∈ L, x ∉ S → ¬starAt S x ⊆ E then w E else 0) := by
  induction L with
  | nil => simp [outside]
  | cons x L ih =>
    change (if x ∈ S then outside S L (total w) else diff (starAt S x) (outside S L (total w))) = _
    rw [ih]
    split
    next hx => simp [hx]
    next hx =>
      rw [diff_eq]
      congr 1
      funext E
      by_cases h : starAt S x ⊆ E <;> simp [hx, h]

def graph (E : Pairs n) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))

lemma face_iff (E : Pairs n) (S : Finset (Fin n)) :
    Face (graph E) S ↔ inside S ⊆ E ∧ ∀ x ∉ S, ¬starAt S x ⊆ E := by
  rw [Face, maximal_clique_iff]
  constructor
  · rintro ⟨ha, hm⟩
    constructor
    · intro e he
      obtain ⟨⟨x,y⟩, hp, rfl⟩ := mem_image.mp he
      obtain ⟨hxy, hn⟩ := mem_filter.mp hp
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      exact ((fromEdgeSet_adj _).mp (ha x hx y hy hn)).1
    · intro x hx hh
      obtain ⟨y, hy, hne⟩ := hm x hx
      exact hne ((fromEdgeSet_adj _).mpr
        ⟨hh (mem_image.mpr ⟨y, hy, rfl⟩), fun h => hx (h ▸ hy)⟩)
  · rintro ⟨ha, hm⟩
    constructor
    · intro u hu v hv hne
      exact (fromEdgeSet_adj _).mpr
        ⟨ha (mem_image.mpr ⟨(u,v), mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩, hne⟩, rfl⟩), hne⟩
    · intro x hx
      by_contra! hall
      apply hm x hx
      intro e he
      obtain ⟨y, hy, rfl⟩ := mem_image.mp he
      exact ((fromEdgeSet_adj _).mp (hall y hy)).1

open scoped Classical in
lemma impose_eq (S : Finset (Fin n)) (w : Table n) :
    impose S (total w) = total (fun E => if Face (graph E) S then w E else 0) := by
  unfold impose
  rw [outside_eq, shift_eq]
  congr 1
  funext E
  simp [face_iff, ite_and]

open scoped Classical in
lemma reject_eq (S : Finset (Fin n)) (w : Table n) :
    reject S (total w) = total (fun E => if Face (graph E) S then 0 else w E) := by
  unfold reject
  rw [impose_eq]
  ext D
  unfold total
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun E _ => ?_
  by_cases h : Face (graph E) S <;> by_cases hd : D ⊆ E <;> simp [h, hd]

open scoped Classical in
lemma miss_eq (T : Finset (Fin n)) (w : Table n) :
    miss T (total w) =
      total (fun E => ∑ S ∈ options T, if Face (graph E) S then w E else 0) := by
  unfold miss
  simp_rw [impose_eq]
  ext D
  unfold total
  rw [sum_comm]
  refine sum_congr rfl fun E _ => ?_
  by_cases h : D ⊆ E <;> simp [h]

def condition (k t : ℕ) (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) : Prop :=
  (Face G S → k ≤ S.card) ∧
  (S.card < t → ∃ U, Face G U ∧ 2 ≤ U.card ∧ Disjoint U S)

lemma step (k t : ℕ) (S : Finset (Fin n)) (w : Table n) (hw : ∀ E, 0 ≤ w E) :
    ∃ v : Table n, process k t S (total w) = total v ∧
      (∀ E, 0 ≤ v E) ∧ (∀ E, 0 < v E ↔ 0 < w E ∧ condition k t S (graph E)) := by
  classical
  let u := fun E => if S.card < k then (if Face (graph E) S then 0 else w E) else w E
  have hu : (if S.card < k then reject S (total w) else total w) = total u := by
    by_cases h : S.card < k <;> simp [u, h, reject_eq]
  have hu0 : ∀ E, 0 ≤ u E := by
    intro E
    unfold u
    split_ifs <;> first | exact le_rfl | exact hw E
  have hu1 (E) : 0 < u E ↔ 0 < w E ∧ (Face (graph E) S → k ≤ S.card) := by
    by_cases hs : S.card < k
    · by_cases hf : Face (graph E) S <;> simp [u, hs, hf, hs.not_ge]
    · simp [u, hs, le_of_not_gt hs]
  unfold process
  rw [hu]
  by_cases ht : S.card < t
  · rw [if_pos ht, miss_eq]
    let v := fun E => ∑ U ∈ options S, if Face (graph E) U then u E else 0
    have h0 (E) (U : Finset (Fin n)) :
        0 ≤ (if Face (graph E) U then u E else 0) := by split <;> simp [hu0]
    refine ⟨v, rfl, fun E => sum_nonneg fun U _ => h0 E U, fun E => ?_⟩
    unfold v
    rw [sum_pos_iff_of_nonneg (fun U _ => h0 E U)]
    constructor
    · rintro ⟨U, hU, h⟩
      obtain ⟨h2, hd⟩ := (mem_filter.mp hU).2
      split at h
      next hf =>
        obtain ⟨hw', hk⟩ := (hu1 E).mp h
        exact ⟨hw', hk, fun _ => ⟨U, hf, h2, hd⟩⟩
      · exact (lt_irrefl _ h).elim
    · rintro ⟨hw', hk, hh⟩
      obtain ⟨U, hf, h2, hd⟩ := hh ht
      refine ⟨U, mem_filter.mpr ⟨mem_univ _, h2, hd⟩, ?_⟩
      rw [if_pos hf]
      exact (hu1 E).mpr ⟨hw', hk⟩
  · rw [if_neg ht]
    exact ⟨u, rfl, hu0, fun E => by simp [condition, ht, hu1]⟩

lemma run (n k t : ℕ) (L : List (Finset (Fin n))) :
    ∃ w : Table n, L.foldr (process k t) (base n) = total w ∧
      (∀ E, 0 ≤ w E) ∧ (∀ E, 0 < w E ↔ ∀ S ∈ L, condition k t S (graph E)) := by
  induction L with
  | nil => exact ⟨fun _ => 1, base_eq n, fun _ => by simp, fun _ => by simp⟩
  | cons S L ih =>
    obtain ⟨w, hw, hn, hh⟩ := ih
    obtain ⟨v, hv, hp, hs⟩ := step k t S w hn
    rw [List.foldr_cons, hw]
    exact ⟨v, hv, hp, fun E => by rw [hs, hh]; simp only [List.forall_mem_cons, and_comm]⟩

lemma subset_complete (S : Finset (Fin n)) : S ∈ subsets n := by
  unfold subsets
  refine List.mem_map.mpr ⟨(List.finRange n).filter fun x => decide (x ∈ S),
    List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext x
  simp

lemma table_pos (n k t : ℕ) (D : Pairs n) :
    0 < table n k t D ↔ ∃ G : SimpleGraph (Fin n), hard G k t ∧
      ∀ e ∈ D, e ∈ G.edgeSet := by
  classical
  obtain ⟨w, hw, hn, hp⟩ := run n k t (subsets n)
  have wh (E : Pairs n) : 0 < w E ↔ hard (graph E) k t := by
    rw [hp]
    exact ⟨fun h => ⟨fun S => (h S (subset_complete S)).1, fun S => (h S (subset_complete S)).2⟩,
      fun h S _ => ⟨h.1 S, h.2 S⟩⟩
  unfold table
  rw [hw]
  unfold total
  rw [sum_pos_iff_of_nonneg]
  · constructor
    · rintro ⟨E, hE, h⟩
      split at h
      next hs =>
        refine ⟨graph E, (wh E).mp h, fun e he => ?_⟩
        induction e using Sym2.ind with
        | h x y =>
          exact (fromEdgeSet_adj _).mpr ⟨hs he, full_iff.mp (mem_powerset.mp hE (hs he))⟩
      · exact (lt_irrefl _ h).elim
    · rintro ⟨G, hg, hd⟩
      have hsub : D ⊆ G.edgeFinset := fun e he => mem_edgeFinset.mpr (hd e he)
      refine ⟨G.edgeFinset, mem_powerset.mpr (edgeFinset_subset_edgeFinset.mpr le_top), ?_⟩
      rw [if_pos hsub, wh]
      have eq : graph G.edgeFinset = G := by
        ext x y
        rw [graph, fromEdgeSet_adj, mem_coe, mem_edgeFinset, mem_edgeSet]
        exact and_iff_left_of_imp (fun h => h.ne)
      rwa [eq]
  · intro E _
    split
    · exact hn E
    · exact le_rfl

def coefficient (n k t : ℕ) : ℤ :=
  let b := max 2 k
  if h : blocks t b * b ≤ n then table n k t (forced h) else 0

theorem coefficient_pos (n k t : ℕ) :
    0 < coefficient n k t ↔ ∃ G : SimpleGraph (Fin n), hard G k t := by
  unfold coefficient
  dsimp only
  constructor
  · split
    next h =>
      intro hp
      obtain ⟨G, hg, _⟩ := (table_pos _ _ _ _).mp hp
      exact ⟨G, hg⟩
    · exact fun h => (lt_irrefl _ h).elim
  · rintro ⟨G, hg⟩
    obtain ⟨h, H, hh⟩ := normalize hg rfl rfl
    rw [dif_pos h]
    exact (table_pos _ _ _ _).mpr ⟨H, hh⟩

lemma has_face (G : SimpleGraph (Fin n)) : ∃ S, Face G S := by
  classical
  let F := univ.filter (fun S : Finset (Fin n) => G.IsClique (S : Set (Fin n)))
  have hne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  obtain ⟨S, hs, hm⟩ := exists_max_image F Finset.card hne
  refine ⟨S, (mem_filter.mp hs).2, fun T ht hst => ?_⟩
  exact (eq_of_subset_of_card_le hst (hm T (mem_filter.mpr ⟨mem_univ _, ht⟩))).symm.subset

def valid (c : ℝ) (n : ℕ) : Set ℕ :=
  {k | ∀ G : SimpleGraph (Fin n), Erdos611.AllMaximalCliquesAtLeast G k →
    (G.cliqueTransversalNumber : ℝ) < (1 - c) * n}

lemma cap_valid (c : ℝ) (n : ℕ) : n + 1 ∈ valid c n := by
  intro G hk
  obtain ⟨S, hs⟩ := has_face G
  have hc : n + 1 ≤ S.card := by exact_mod_cast hk S.card ⟨S, hs, rfl⟩
  have := S.card_le_univ
  rw [Fintype.card_fin] at this
  omega

lemma below (c : ℝ) (n k : ℕ) :
    0 < coefficient n k ⌈(1 - c) * n⌉₊ ↔ k < Erdos611.cliqueThreshold c n := by
  rw [coefficient_pos]
  constructor
  · rintro ⟨G, hg⟩
    obtain ⟨ha, ht⟩ := (hard_iff _ _ _).mp hg
    have hm : Erdos611.cliqueThreshold c n ∈ valid c n :=
      Nat.sInf_mem ⟨n + 1, cap_valid c n⟩
    by_contra! h
    apply (Nat.ceil_le.mp ht).not_gt
    exact hm G (fun s hs => (Nat.cast_le.mpr h).trans (ha s hs))
  · intro h
    have hn : k ∉ valid c n := fun hk => h.not_ge (Nat.sInf_le hk)
    simp only [valid, Set.mem_ofPred_eq, not_forall, not_lt] at hn
    obtain ⟨G, hg, ht⟩ := hn
    exact ⟨G, (hard_iff _ _ _).mpr ⟨hg, Nat.ceil_le.mpr ht⟩⟩

/-- Descend from large cliques, so a level with many fixed coordinates
can settle the calculation before reaching any of the denser tables. -/
def descend (n t : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if 0 < coefficient n k t then k + 1 else descend n t k

theorem descend_eq (c : ℝ) (n j : ℕ) :
    descend n ⌈(1 - c) * n⌉₊ j = min j (Erdos611.cliqueThreshold c n) := by
  induction j with
  | zero => simp [descend]
  | succ j ih =>
    rw [descend, ih]
    split
    next h =>
      have := (below c n j).mp h
      omega
    next h =>
      have := mt (below c n j).mpr h
      omega

theorem exact_value (c : ℝ) (n : ℕ) :
    descend n ⌈(1 - c) * n⌉₊ (n + 1) = Erdos611.cliqueThreshold c n := by
  rw [descend_eq]
  exact min_eq_right (Nat.sInf_le (s := valid c n) (cap_valid c n))

/- State restriction for the recurrence. The values in each prescribed
interval depend only on values from that same interval at earlier steps. -/

def agree (D : Pairs n) (g g' : Table n) : Prop :=
  ∀ E ∈ Icc D (full n), g E = g' E

lemma shift_mem {D E A : Pairs n} (he : E ∈ Icc D (full n)) (ha : A ⊆ full n) :
    E ∪ A ∈ Icc D (full n) :=
  mem_Icc.mpr ⟨(mem_Icc.mp he).1.trans subset_union_left,
    union_subset (mem_Icc.mp he).2 ha⟩

lemma outside_agree {D : Pairs n} {g g' : Table n} (ha : agree D g g')
    (S : Finset (Fin n)) (L : List (Fin n)) :
    agree D (outside S L g) (outside S L g') := by
  induction L with
  | nil => exact ha
  | cons x L ih =>
    intro E he
    change (if x ∈ S then outside S L g else diff (starAt S x) (outside S L g)) E =
      (if x ∈ S then outside S L g' else diff (starAt S x) (outside S L g')) E
    by_cases hx : x ∈ S
    · rw [if_pos hx, if_pos hx, ih E he]
    · have hs : starAt S x ⊆ full n := by
        intro e hep
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hep
        exact full_iff.mpr fun h => hx (h ▸ hy)
      rw [if_neg hx, if_neg hx, diff, diff, ih E he, ih _ (shift_mem he hs)]

lemma impose_agree {D : Pairs n} {g g' : Table n} (ha : agree D g g')
    (S : Finset (Fin n)) : agree D (impose S g) (impose S g') := by
  have hs : inside S ⊆ full n := by
    intro e he
    obtain ⟨⟨x,y⟩, hp, rfl⟩ := mem_image.mp he
    exact full_iff.mpr (mem_filter.mp hp).2
  exact fun E he => outside_agree ha S _ _ (shift_mem he hs)

lemma process_agree {D : Pairs n} {g g' : Table n} (ha : agree D g g')
    (k t : ℕ) (S : Finset (Fin n)) :
    agree D (process k t S g) (process k t S g') := by
  have hr : agree D (if S.card < k then reject S g else g)
      (if S.card < k then reject S g' else g') := by
    split
    · intro E he
      unfold reject
      rw [ha E he, impose_agree ha S E he]
    · exact ha
  unfold process
  dsimp only
  split
  · exact fun E he => sum_congr rfl fun U _ => impose_agree hr U E he
  · exact hr

/-- At each active level k (all higher coefficients were zero) the saving
is at least t · (threshold - 2) / 2 pair coordinates. -/
theorem active_saving (c : ℝ) (n k : ℕ)
    (hz : ∀ j, k < j → j ≤ n → ¬0 < coefficient n j ⌈(1-c)*n⌉₊) :
    let t := ⌈(1-c)*n⌉₊
    let b := max 2 k
    t * (Erdos611.cliqueThreshold c n - 2) ≤ 2 * (blocks t b * b.choose 2) := by
  have hc : Erdos611.cliqueThreshold c n ≤ n + 1 :=
    Nat.sInf_le (s := valid c n) (cap_valid c n)
  have h : Erdos611.cliqueThreshold c n ≤ k + 1 := by
    by_contra! h
    exact hz (k + 1) (by omega) (by omega) ((below c n (k + 1)).mpr h)
  dsimp only
  exact le_trans (Nat.mul_le_mul_left _ (by omega : Erdos611.cliqueThreshold c n - 2 ≤
    max 2 k - 1)) (saving (by omega))

end CliqueShift

noncomputable def OMA.answer (c : ℝ) (n : ℕ) : ℝ :=
  CliqueShift.descend n ⌈(1 - c) * n⌉₊ (n + 1)

theorem OMA.solution : Erdos611.erdos_611.parts.ii.answer = OMA.answer →
    type_of% @Erdos611.erdos_611.parts.ii := by
  intro h
  rw [h]
  intro c _ _
  apply EventuallyEq.isTheta
  exact Eventually.of_forall fun n => by rw [OMA.answer, CliqueShift.exact_value]
