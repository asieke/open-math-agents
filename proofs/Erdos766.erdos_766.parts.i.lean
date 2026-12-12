import FormalConjectures.ErdosProblems.«766»
import Mathlib

/-!
# Splitting rows and a sparse finite-difference estimate
Erdős problem 766(i), the f₁ of Erdős (1964). https://www.erdosproblems.com/766
Proof by @asieke with GPT-6.3 Astra.

Write m = floor(n/2), a = floor(k/2). For n ≥ max(k,2) and k < l ≤ k²/4 we get

    m W < f₁(n;k,l) ≤ 36 m W.

Here W is computed as follows, using just integers. For each d = 1,...,m
first test m binom(d,a) ≤ (k-a) binom(m,a). If this fails, skip d.
Use a table indexed by subsets p of [m]×[m] of size at most md. Read
other entries as zero. Write c_i for the number of pairs in p beginning
with i. Initialize entry p with

    ∏ᵢ binom(m-c_i,d-c_i),

using zero for c_i > d. For each l-set b of cells with the sum of the sizes
of its two projections at most k, simultaneously replace every entry by

    T(p) − T(p ∪ b).

W is the number of d for which the final empty entry is nonzero.
No optimization over graphs occurs in the formula.

Why this scale? Any graph avoiding the specified density gives a family of
nine square blocks, by injecting the n vertices into three classes of m
slots and orienting each edge once. Any small rectangle in any block
pulls back to a vertex window. A block with 2md ones can be repacked into
m rows of size d by *splitting* rows into groups of d and discarding
leftovers. Taking several groups from a single row cannot create a dense
rectangle, since groups from the same row have disjoint columns. Conversely
a good uniform array yields a bipartite example on 2m vertices. The width
test comes from the common-neighbor count of Kővári, Sós and Turán. The
proof of the table recurrence counts completions avoiding an increasing
list of forbidden patterns.

For fixed k,l the number of updates per width is at most binom(m²,l).
The table has at most (m²+1)^(md) keys, even including the raw words used
to generate its indices. By width_bound each tested d is less than k or
satisfies d^a ≤ C(k) m^(a-1). Thus the logarithm of the table size is
O_k(m^(2-1/a) log m), subquadratic. Even so the calculation is very large.
This gives a uniform constant-factor arithmetic estimate. It leaves the
problem of finding simple growth exponents open. The argument concerns
forcing any qualifying subgraph. Splitting need not preserve avoidance of
a particular fixed subgraph.
-/

open SimpleGraph Finset
namespace Split766

variable {n k l : ℕ}

def target (G : SimpleGraph (Fin n)) (k l : ℕ) : Prop :=
  ∃ H : SimpleGraph (Fin k), H.edgeSet.ncard = l ∧ H ⊑ G

open scoped Classical in
noncomputable def window (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  G.edgeFinset ∩ S.sym2

lemma window_iff {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {a b : Fin n} :
    s(a,b) ∈ window G S ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S := by
  classical
  simp [window,mem_edgeFinset,mem_sym2_iff,Sym2.mem_iff,or_imp,forall_and]

lemma shrink (G : SimpleGraph (Fin n)) (h : l ≤ G.edgeSet.ncard) :
    ∃ H ≤ G, H.edgeSet.ncard = l := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset] at h
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq h
  have hs : (U : Set (Sym2 (Fin n))) ⊆ G.edgeSet := fun _ he => mem_edgeFinset.mp (hU he)
  refine ⟨fromEdgeSet U,(fromEdgeSet_mono hs).trans_eq (fromEdgeSet_edgeSet G),?_⟩
  have hd : (U : Set (Sym2 (Fin n))) \ Sym2.diagSet = U := by
    ext e
    exact ⟨fun h => h.1,fun h => ⟨h,G.edgeSet_subset_compl_diagSet (hs h)⟩⟩
  rw [edgeSet_fromEdgeSet,hd,Set.ncard_coe_finset,hc]

lemma hits_window {G : SimpleGraph (Fin n)} (h : target G k l) :
    ∃ S : Finset (Fin n), S.card ≤ k ∧ l ≤ (window G S).card := by
  classical
  obtain ⟨H,he,⟨f⟩⟩ := h
  let S := univ.image (f : Fin k → Fin n)
  refine ⟨S,card_image_le.trans_eq (by simp),?_⟩
  rw [← coe_edgeFinset,Set.ncard_coe_finset] at he
  rw [← he]
  apply card_le_card_of_injOn (Sym2.map f) _ (Sym2.map.injective f.injective').injOn
  rintro e
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro h
    have ha : H.Adj a b := mem_edgeFinset.mp h
    exact window_iff.mpr ⟨f.toHom.map_rel' ha,mem_image_of_mem _ (mem_univ _),
      mem_image_of_mem _ (mem_univ _)⟩

lemma window_hits {G : SimpleGraph (Fin n)} (hk : k ≤ n) {S : Finset (Fin n)}
    (hs : S.card ≤ k) (hc : l ≤ (window G S).card) : target G k l := by
  classical
  obtain ⟨U,hU,_,hu⟩ := exists_subsuperset_card_eq (subset_univ S) hs (by simpa)
  let e := (equivFinOfCardEq hu).symm
  let f : Fin k → Fin n := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hm (a) (ha : a ∈ S) : ∃ i, f i = a := by
    obtain ⟨i,hi⟩ := e.surjective ⟨a,hU ha⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  let B := G.comap f
  have hh : l ≤ B.edgeSet.ncard := by
    rw [← coe_edgeFinset,Set.ncard_coe_finset]
    apply hc.trans
    apply card_le_card_of_surjOn (Sym2.map f)
    intro p
    induction p using Sym2.inductionOn with
    | _ a b =>
      intro hp
      obtain ⟨hab,ha,hb⟩ := window_iff.mp hp
      obtain ⟨i,rfl⟩ := hm a ha
      obtain ⟨j,rfl⟩ := hm b hb
      exact ⟨s(i,j),mem_edgeFinset.mpr hab,rfl⟩
  obtain ⟨H,hH,he⟩ := shrink B hh
  exact ⟨H,he,⟨⟨⟨f,fun h => hH h⟩,hf⟩⟩⟩

lemma obstruction {G : SimpleGraph (Fin n)} (h : ¬target G k l) :
    G.edgeSet.ncard < Erdos766.forcingNumber n k l := by
  classical
  let W := {d : ℕ | ∀ F : SimpleGraph (Fin n), F.edgeSet.ncard = d → target F k l}
  have hn : W.Nonempty := by
    refine ⟨Fintype.card (Sym2 (Fin n))+1,?_⟩
    intro F hf
    have ht := card_le_univ F.edgeFinset
    rw [← coe_edgeFinset,Set.ncard_coe_finset] at hf
    omega
  by_contra! hle
  obtain ⟨F,hf,he⟩ := shrink G hle
  obtain ⟨H,hH,⟨g⟩⟩ := (Nat.sInf_mem hn : sInf W ∈ W) F he
  exact h ⟨H,hH,⟨⟨⟨g,fun h => hf (g.toHom.map_rel' h)⟩,g.injective'⟩⟩⟩

end Split766

open SimpleGraph Finset
namespace Split766

abbrev Board (m : ℕ) := Fin m → Finset (Fin m)
variable {m n k l d : ℕ}

def area (A : Board m) (S T : Finset (Fin m)) :=
  (S ×ˢ T).filter fun p => p.2 ∈ A p.1

lemma in_area {A : Board m} {S T : Finset (Fin m)} {p : Fin m × Fin m} :
    p ∈ area A S T ↔ (p.1 ∈ S ∧ p.2 ∈ T) ∧ p.2 ∈ A p.1 := by
  simp only [area,mem_filter,mem_product]

def cap (k l : ℕ) (A : Board m) : Prop :=
  ∀ S T : Finset (Fin m), S.card + T.card ≤ k → (area A S T).card < l

def uniform (d : ℕ) (A : Board m) := ∀ i, (A i).card = d

def possible (m k l d : ℕ) : Prop := ∃ A : Board m, uniform d A ∧ cap k l A

lemma area_sum (A : Board m) (S T : Finset (Fin m)) :
    (area A S T).card = ∑ i ∈ S, (T ∩ A i).card := by
  unfold area
  rw [← Nat.cast_id ((S ×ˢ T).filter fun p => p.2 ∈ A p.1).card,← sum_boole, sum_product]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_boole,Nat.cast_id]
  congr 1

lemma uniform_size {A : Board m} (h : uniform d A) :
    (area A univ univ).card = m*d := by unfold uniform at h; simp [area_sum,h]

lemma starter (m : ℕ) (hkl : k < l) : possible m k l 1 := by
  refine ⟨fun i => {i},fun _ => card_singleton _,?_⟩
  intro S T h
  rw [area_sum]
  have hu : ∑ i ∈ S, (T ∩ {i}).card ≤ ∑ _i ∈ S, 1 :=
    sum_le_sum fun i _ => (card_le_card inter_subset_right).trans_eq (card_singleton i)
  simp only [sum_const,smul_eq_mul,mul_one] at hu
  omega

lemma truncate {e : ℕ} (hde : d ≤ e) (he : possible m k l e) : possible m k l d := by
  obtain ⟨A,ha,hc⟩ := he
  choose B hb heq using fun i => exists_subset_card_eq (hde.trans_eq (ha i).symm)
  refine ⟨B,heq,?_⟩
  intro S T h
  apply lt_of_le_of_lt _ (hc S T h)
  apply card_le_card
  intro p hp
  exact in_area.mpr ⟨(in_area.mp hp).1,hb _ (in_area.mp hp).2⟩

lemma in_edges {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {z : Sym2 (Fin n)}
    (hz : z ∈ window G S) : z ∈ G.edgeSet := by
  classical
  exact mem_edgeFinset.mp (mem_inter.mp hz).1

lemma realize (hm : m+m ≤ n) (h : possible m k l d) :
    m*d < Erdos766.forcingNumber n k l := by
  classical
  obtain ⟨A,ha,hc⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin m ⊕ Fin m) (β := Fin n) (by simpa)
  let a (i) := e (.inl i)
  let b (i) := e (.inr i)
  let f : Fin m × Fin m → Sym2 (Fin n) := fun p => s(a p.1,b p.2)
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨u,v⟩ h
    simp [f,a,b] at h
    exact Prod.ext h.1 h.2
  let E := (area A univ univ).image f
  let G := fromEdgeSet (E : Set (Sym2 (Fin n)))
  have hg : G.edgeSet = E := by
    rw [show G = fromEdgeSet _ from rfl,edgeSet_fromEdgeSet]
    ext z
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp h
    simp [f,a,b,Sym2.mem_diagSet]
  have he : G.edgeSet.ncard = m*d := by
    rw [hg,Set.ncard_coe_finset,show E = _ from rfl,card_image_of_injective _ inj,uniform_size ha]
  rw [← he]
  apply obstruction
  intro h
  obtain ⟨S,hs,hl⟩ := hits_window h
  let U := univ.filter (fun i => a i ∈ S)
  let V := univ.filter (fun i => b i ∈ S)
  have hu : U.card + V.card ≤ k := by
    have h₁ : U.image a ∪ V.image b ⊆ S := by
      intro z hz
      rcases mem_union.mp hz with h|h <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp h <;>
        exact (mem_filter.mp hi).2
    have h₂ : Disjoint (U.image a) (V.image b) := by
      rw [Finset.disjoint_left]
      rintro z hz hz'
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      obtain ⟨j,_,hf⟩ := mem_image.mp hz'
      simp [a,b] at hf
    have h₃ := (card_le_card h₁).trans hs
    have ia : Function.Injective a := fun _ _ he => Sum.inl.inj (e.injective he)
    have ib : Function.Injective b := fun _ _ he => Sum.inr.inj (e.injective he)
    rwa [card_union_of_disjoint h₂,card_image_of_injective _ ia,card_image_of_injective _ ib] at h₃
  apply (hc U V hu).not_ge
  apply hl.trans
  apply card_le_card_of_surjOn f
  intro z hz
  have he' : z ∈ G.edgeSet := in_edges hz
  rw [hg] at he'
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp he'
  obtain ⟨_,hi,hj⟩ := window_iff.mp hz
  exact ⟨(i,j),in_area.mpr ⟨⟨mem_filter.mpr ⟨mem_univ _,hi⟩,
    mem_filter.mpr ⟨mem_univ _,hj⟩⟩,(in_area.mp hij).2⟩,rfl⟩

end Split766

open Finset
namespace Split766
variable {m k l d : ℕ}

lemma pieces (A : Board m) (hd : 0 < d) (r : ℕ)
    (hh : m*d + r*d ≤ (area A univ univ).card) (_hm : m > 0) :
    ∃ (f : Fin r → Fin m) (B : Fin r → Finset (Fin m)),
      (∀ i, (B i).card = d) ∧ (∀ i, B i ⊆ A (f i)) ∧
      ∀ i j, f i = f j → ∀ y ∈ B i, y ∈ B j → i = j := by
  rw [area_sum] at hh
  simp only [univ_inter] at hh
  induction r generalizing A with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨x,hx⟩ : ∃ x, d ≤ (A x).card := by
      by_contra! h
      have hle : (∑ i, (A i).card) ≤ ∑ _i : Fin m, d := sum_le_sum fun i _ => (h i).le
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hle
      rw [Nat.succ_mul] at hh
      omega
    obtain ⟨U,hu,he⟩ := exists_subset_card_eq hx
    let C : Board m := fun i => if i = x then A i \ U else A i
    have hc (i) : (A i).card = (C i).card + if i = x then d else 0 := by
      by_cases hi : i = x
      · subst i
        simp only [C,if_true,card_sdiff_of_subset hu,he]
        omega
      · simp [C,hi]
    have hsum : ∑ i, (A i).card = (∑ i, (C i).card) + d := by
      simp_rw [hc]
      rw [sum_add_distrib]
      simp
    have hnext : m*d + r*d ≤ ∑ i, (C i).card := by
      rw [hsum,Nat.succ_mul] at hh
      omega
    obtain ⟨f,B,h₁,h₂,h₃⟩ := ih C hnext
    have hca (i) : C i ⊆ A i := by unfold C; split; exact sdiff_subset; exact Subset.rfl
    have havoid (i) (hi : f i = x) (y) (hy : y ∈ B i) : y ∉ U := by
      have h' := h₂ i hy
      unfold C at h'; rw [if_pos hi] at h'
      exact (mem_sdiff.mp h').2
    refine ⟨Fin.cons x f, Fin.cons U B,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases <;> simp [he,h₁]
    · intro i
      cases i using Fin.cases with
      | zero => exact hu
      | succ j => simpa using (h₂ j).trans (hca _)
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
      · intros; trivial
      · intro he y hy hy'
        exact (havoid _ he.symm y hy' hy).elim
      · intro he y hy hy'
        exact (havoid _ he y hy hy').elim
      · intro he y hy hy'
        exact congrArg Fin.succ (h₃ _ _ he _ hy hy')

lemma split_cap {A : Board m} (h : cap k l A) (hm : 0 < m) (hd : 0 < d)
    (hA : m*d+m*d ≤ (area A univ univ).card) : possible m k l d := by
  obtain ⟨f,B,hb,hc,hi⟩ := pieces A hd m hA hm
  refine ⟨B,hb,?_⟩
  intro S T hst
  have h' := h (S.image f) T (by have := card_image_le (s := S) (f := f); omega)
  apply lt_of_le_of_lt _ h'
  apply card_le_card_of_injOn (fun p => (f p.1,p.2))
  · intro p hp
    obtain ⟨⟨ha,ht⟩,hy⟩ := in_area.mp hp
    exact in_area.mpr ⟨⟨mem_image_of_mem _ ha,ht⟩,hc _ hy⟩
  · rintro ⟨i,a⟩ h₁ ⟨j,b⟩ h₂ he
    obtain ⟨he,rfl⟩ := Prod.mk.inj he
    exact Prod.ext (hi i j he _ (in_area.mp h₁).2 (in_area.mp h₂).2) rfl

end Split766

open Finset SimpleGraph
namespace Split766
variable {m n k l d : ℕ}

abbrev Label := Fin 3 × Fin 3

variable (G : SimpleGraph (Fin n)) (g : Fin n ↪ Fin 3 × Fin m)
  (f : Fin 3 × Fin m → Fin n)

open scoped Classical in
noncomputable def block (p : Label) : Board m := fun a =>
  univ.filter fun b => g (f (p.1,a)) = (p.1,a) ∧ g (f (p.2,b)) = (p.2,b) ∧
    f (p.1,a) < f (p.2,b) ∧ G.Adj (f (p.1,a)) (f (p.2,b))

def key (p : Label) (u : Fin m × Fin m) := s(f (p.1,u.1), f (p.2,u.2))

lemma slice (p : Label) (hk : k ≤ n) (h : ¬target G k l) :
    cap k l (block G g f p) := by
  classical
  intro S T hst
  let W := S.image (fun a => f (p.1,a)) ∪ T.image (fun b => f (p.2,b))
  have hw : W.card ≤ k :=
    (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans hst)
  have hw' : (window G W).card < l := lt_of_not_ge (fun h' => h (window_hits hk hw h'))
  apply lt_of_le_of_lt _ hw'
  apply card_le_card_of_injOn (key f p)
  · rintro ⟨a,b⟩ hu
    obtain ⟨⟨ha,hb⟩,hc⟩ := in_area.mp hu
    exact window_iff.mpr ⟨(mem_filter.mp hc).2.2.2.2,
      mem_union_left _ (mem_image_of_mem _ ha),mem_union_right _ (mem_image_of_mem _ hb)⟩
  · rintro ⟨a,b⟩ hab ⟨c,e⟩ hce he
    obtain ⟨h₁,h₂,h₃,_⟩ := (mem_filter.mp (in_area.mp hab).2).2
    obtain ⟨h₄,h₅,h₆,_⟩ := (mem_filter.mp (in_area.mp hce).2).2
    simp only [key,Sym2.eq_iff] at he
    rcases he with ⟨hs,ht⟩|⟨hs,ht⟩
    · exact Prod.ext (Prod.mk.inj (h₁.symm.trans ((congrArg g hs).trans h₄))).2
        (Prod.mk.inj (h₂.symm.trans ((congrArg g ht).trans h₅))).2
    · change f (p.1,a) < f (p.2,b) at h₃
      rw [hs,ht] at h₃
      exact (h₃.not_ge h₆.le).elim

lemma across (hf : Function.LeftInverse f g) : G.edgeSet.ncard ≤
    ∑ p : Label, (area (block G g f p) univ univ).card := by
  classical
  let E (p : Label) := (area (block G g f p) univ univ).image (key f p)
  have one {x y} (hxy : x < y) (h : G.Adj x y) : s(x,y) ∈ univ.biUnion E := by
    refine mem_biUnion.mpr ⟨((g x).1,(g y).1),mem_univ _,
      mem_image.mpr ⟨((g x).2,(g y).2),?_,?_⟩⟩
    · refine in_area.mpr ⟨⟨mem_univ _,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      simpa only [Prod.mk.eta,hf _,true_and] using And.intro hxy h
    · simp [key,hf _]
  have hall : G.edgeFinset ⊆ univ.biUnion E := by
    intro z
    induction z using Sym2.inductionOn with
    | _ a b =>
      intro hz
      have h : G.Adj a b := mem_edgeFinset.mp hz
      rcases h.ne.lt_or_gt with h'|h'
      · exact one h' h
      · rw [Sym2.eq_swap]
        exact one h' h.symm
  rw [← coe_edgeFinset,Set.ncard_coe_finset]
  exact (card_le_card hall).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

lemma extract (hm : 0 < m) (hn : n ≤ 3*m) (hn' : 0 < n) (hk : k ≤ n)
    (hd : 0 < d) (h : ¬target G k l) (he : 18*m*d ≤ G.edgeSet.ncard) : possible m k l d := by
  classical
  let : NeZero n := ⟨hn'.ne'⟩
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n)
    (β := Fin 3 × Fin m) (by simpa)
  let f := Function.invFun g
  have ht := he.trans (across G g f (Function.leftInverse_invFun g.injective))
  have heq : (∑ _p : Label, (m*d+m*d)) = 18*m*d := by
    simp [Label]
    ring
  rw [← heq] at ht
  obtain ⟨p,_,hp⟩ := exists_le_of_sum_le univ_nonempty ht
  exact split_cap (slice G g f p hk h) hm hd hp

end Split766

open Finset
namespace Split766

variable {m k l d : ℕ}

def keep (m k d : ℕ) :=
  decide (m * d.choose (k/2) ≤ (k-k/2)*m.choose (k/2))

lemma full {A : Board m} {S T : Finset (Fin m)} (h : ∀ i ∈ S, T ⊆ A i) :
    (area A S T).card = S.card * T.card := by
  have he : area A S T = S ×ˢ T := by
    ext p
    rw [in_area, mem_product]
    exact and_iff_left_of_imp (fun hp => h _ hp.1 hp.2)
  rw [he, card_product]

lemma pass_cut (hl : l ≤ k^2/4) (h : possible m k l d) : keep m k d = true := by
  obtain ⟨A,ha,hc⟩ := h
  let a := k/2
  let b := k-a
  have hb : l ≤ b*a := by
    have hh : k = a+a ∨ k = a+a+1 := by unfold a; omega
    unfold b
    rcases hh with hh|hh
    · rw [hh] at hl ⊢
      rw [Nat.add_sub_cancel]
      rw [Nat.le_div_iff_mul_le (by decide)] at hl
      nlinarith
    · have he : k-a = a+1 := by omega
      rw [he]
      rw [Nat.le_div_iff_mul_le (by decide)] at hl
      nlinarith
  let C := (univ : Finset (Fin m)).powersetCard a
  have common (T) (ht : T ∈ C) : (univ.filter fun i => T ⊆ A i).card ≤ b := by
    by_contra! hn
    obtain ⟨S,hs,he⟩ := exists_subset_card_eq hn.le
    have ht' := (mem_powersetCard.mp ht).2
    have hf := hc S T (by rw [he,ht']; unfold b a; omega)
    rw [full (fun i hi => (mem_filter.mp (hs hi)).2),he,ht'] at hf
    omega
  have hrow (i : Fin m) : (∑ T ∈ C, if T ⊆ A i then 1 else 0 : ℕ) = d.choose a := by
    have he : C.filter (· ⊆ A i) = (A i).powersetCard a := by
      ext z
      simp [C,and_comm]
    rw [sum_boole,he,card_powersetCard,ha,Nat.cast_id]
  unfold keep
  rw [decide_eq_true_eq]
  change m * d.choose a ≤ b * m.choose a
  calc
    _ = ∑ i : Fin m, ∑ T ∈ C, (if T ⊆ A i then 1 else 0 : ℕ) := by
      simp_rw [hrow]; simp
    _ = ∑ T ∈ C, (univ.filter fun i => T ⊆ A i).card := by
      rw [sum_comm]
      simp only [sum_boole,Nat.cast_id]
    _ ≤ ∑ _T ∈ C, b := sum_le_sum common
    _ = _ := by simp [C,mul_comm]

lemma width_bound (hk : 2 ≤ k) (hm : 0 < m) (h : keep m k d = true) :
    d < k ∨ d^(k/2) ≤ 2^(k/2) * ((k/2).factorial * (k-k/2)) * m^(k/2-1) := by
  by_cases hdk : d < k
  · exact .inl hdk
  right
  let a := k/2
  have ha : 1 ≤ a := by unfold a; omega
  have hd : a ≤ d := by unfold a; omega
  have hl : d^a ≤ 2^a * (a.factorial * d.choose a) := by
    have hlo := Nat.pow_succ_le_ascFactorial (d-a+1) a
    rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.sub_add_cancel hd] at hlo
    calc
      _ ≤ (2*(d-a+1))^a := Nat.pow_le_pow_left (by unfold a; omega) _
      _ = _ := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hlo
  unfold keep at h
  rw [decide_eq_true_eq] at h
  have hc := h.trans (Nat.mul_le_mul_left _ (Nat.choose_le_pow m a))
  apply Nat.le_of_mul_le_mul_left _ hm
  change m*d^a ≤ m*(2^a * (a.factorial * (k-a)) * m^(a-1))
  calc
    _ ≤ m*(2^a*(a.factorial*d.choose a)) := Nat.mul_le_mul_left _ hl
    _ = 2^a*a.factorial*(m*d.choose a) := by ring
    _ ≤ 2^a*a.factorial*((k-a)*m^a) := Nat.mul_le_mul_left _ hc
    _ = _ := by
      have he : m^a = m^(a-1)*m := by rw [← pow_succ,Nat.sub_add_cancel ha]
      rw [he]; ring

end Split766

open Finset
namespace Split766

abbrev Demand (m : ℕ) := Finset (Fin m × Fin m)
variable {m k l d : ℕ}

def atoms (m k l : ℕ) :=
  (univ.powersetCard l : Finset (Demand m)).filter fun p =>
    (p.image Prod.fst).card + (p.image Prod.snd).card ≤ k

def covered (A : Board m) (p : Demand m) := p ⊆ area A univ univ

instance (A : Board m) (p : Demand m) : Decidable (covered A p) := by
  unfold covered; infer_instance

lemma atom_cap (A : Board m) (k l : ℕ) :
    cap k l A ↔ ∀ p ∈ atoms m k l, ¬covered A p := by
  constructor
  · intro h p hp hc
    have ht := h _ _ (mem_filter.mp hp).2
    have hsub : p ⊆ area A (p.image Prod.fst) (p.image Prod.snd) := by
      intro ij hij
      exact in_area.mpr ⟨⟨mem_image_of_mem _ hij,mem_image_of_mem _ hij⟩,
        (in_area.mp (hc hij)).2⟩
    exact ht.not_ge (((mem_powersetCard.mp (mem_filter.mp hp).1).2).symm.le.trans
      (card_le_card hsub))
  · intro h S T hst
    by_contra! he
    obtain ⟨p,hp,hc⟩ := exists_subset_card_eq he
    have hs : p.image Prod.fst ⊆ S := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact (in_area.mp (hp hu)).1.1
    have ht : p.image Prod.snd ⊆ T := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact (in_area.mp (hp hu)).1.2
    apply h p (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,
      (Nat.add_le_add (card_le_card hs) (card_le_card ht)).trans hst⟩)
    intro ij hij
    exact in_area.mpr ⟨⟨mem_univ _,mem_univ _⟩,(in_area.mp (hp hij)).2⟩

def wanted (p : Demand m) (i : Fin m) := univ.filter fun j => (i,j) ∈ p

lemma row_iff (A : Board m) (p : Demand m) :
    covered A p ↔ ∀ i, wanted p i ⊆ A i := by
  constructor
  · intro h i j hj
    exact (in_area.mp (h (mem_filter.mp hj).2)).2
  · rintro h ⟨i,j⟩ hij
    exact in_area.mpr ⟨⟨mem_univ _,mem_univ _⟩,h i (mem_filter.mpr ⟨mem_univ _,hij⟩)⟩

def ways (m d c : ℕ) : ℤ := if c ≤ d then (m-c).choose (d-c) else 0

lemma complete_row (d : ℕ) (U : Finset (Fin m)) :
    (∑ S : Finset (Fin m), if S.card = d ∧ U ⊆ S then (1:ℤ) else 0) = ways m d U.card := by
  rw [sum_boole,ways]
  split
  · rename_i h
    let V := (univ \ U).powersetCard (d - U.card)
    have e : (univ.filter (fun S : Finset (Fin m) => S.card = d ∧ U ⊆ S)).card = V.card := by
      apply card_bij' (fun S _ => S \ U) (fun T _ => T ∪ U)
      · intro S hS
        obtain ⟨he,hs⟩ := (mem_filter.mp hS).2
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (by rfl),
          by rw [card_sdiff_of_subset hs,he]⟩
      · intro T hT
        obtain ⟨ht,he⟩ := mem_powersetCard.mp hT
        have hd : Disjoint T U := Finset.disjoint_left.mpr
          (fun _ h' h'' => (mem_sdiff.mp (ht h')).2 h'')
        exact mem_filter.mpr ⟨mem_univ _,by rw [card_union_of_disjoint hd,he]; omega,
          subset_union_right⟩
      · intro S hS
        exact sdiff_union_of_subset (mem_filter.mp hS).2.2
      · intro T hT
        have ht := (mem_powersetCard.mp hT).1
        ext x
        simp only [mem_sdiff,mem_union]
        exact ⟨fun h => h.1.resolve_right h.2,fun hx => ⟨Or.inl hx,(mem_sdiff.mp (ht hx)).2⟩⟩
    rw [e]
    unfold V
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  · rename_i h
    have e : univ.filter (fun S : Finset (Fin m) => S.card = d ∧ U ⊆ S) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hs
      obtain ⟨e,h'⟩ := (mem_filter.mp hs).2
      exact h ((card_le_card h').trans_eq e)
    simp [e]

def initial (d : ℕ) (p : Demand m) := ∏ i, ways m d (wanted p i).card

instance (A : Board m) (d : ℕ) : Decidable (uniform d A) := by unfold uniform; infer_instance

lemma start (d : ℕ) (p : Demand m) :
    initial d p =
    ∑ A : Board m, if uniform d A ∧ covered A p then (1:ℤ) else 0 := by
  unfold initial
  simp_rw [← complete_row]
  rw [Fintype.prod_sum]
  refine sum_congr rfl ?_
  intro A _
  split
  · rename_i h
    exact prod_eq_one fun i _ => if_pos ⟨h.1 i,(row_iff A p).mp h.2 i⟩
  · rename_i h
    have he : ∃ i, ¬ ((A i).card = d ∧ wanted p i ⊆ A i) := by
      by_contra! ht
      exact h ⟨fun i => (ht i).1,(row_iff A p).mpr (fun i => (ht i).2)⟩
    obtain ⟨i,hi⟩ := he
    apply Finset.prod_eq_zero (mem_univ i)
    exact if_neg hi

end Split766

open Finset
namespace Split766
variable {m d t : ℕ}

def decode (w : Fin t → Option (Fin m × Fin m)) : Demand m :=
  univ.biUnion fun i => match w i with
    | none => ∅
    | some p => {p}

def pool (m t : ℕ) := (univ : Finset (Fin t → Option (Fin m × Fin m))).image decode

lemma pool_bound (m t : ℕ) : (pool m t).card ≤ (m*m+1)^t := by
  unfold pool
  refine card_image_le.trans_eq ?_
  simp

lemma decoded {p : Demand m} (hp : p.card ≤ t) : p ∈ pool m t := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥p) (β := Fin t) (by simpa)
  let w : Fin t → Option (Fin m × Fin m) := fun i =>
    if h : ∃ a, f a = i then some h.choose.val else none
  have hw (a : ↥p) : w (f a) = some a.val := by
    have h : ∃ b, f b = f a := ⟨_,rfl⟩
    simp only [w,dif_pos h, f.injective h.choose_spec]
  apply mem_image.mpr
  refine ⟨w,mem_univ _,?_⟩
  ext a
  simp only [decode, mem_biUnion]
  constructor
  · rintro ⟨i,_,hi⟩
    by_cases h : ∃ b, f b = i
    · obtain ⟨b,rfl⟩ := h
      rw [hw] at hi
      simp only [mem_singleton] at hi
      exact hi.symm ▸ b.property
    · simp only [w,dif_neg h] at hi
      exact (notMem_empty a hi).elim
  · intro ha
    exact ⟨f ⟨a,ha⟩,mem_univ _,by simp [hw]⟩

abbrev Table (m : ℕ) := Finset (Demand m × ℤ)

def storeValues (m t : ℕ) (w : Demand m → ℤ) : Table m :=
  (pool m t).image fun p => (p,w p)

def atKey (T : Table m) (p : Demand m) :=
  ∑ x ∈ T, if x.1 = p then x.2 else 0

lemma unpack (t : ℕ) (w : Demand m → ℤ) (p : Demand m) (h : p.card ≤ t) :
    atKey (storeValues m t w) p = w p := by
  unfold atKey storeValues
  rw [sum_image]
  · simp [decoded h]
  intro a _ b _ he
  exact (Prod.mk.inj he).1

lemma limited (t : ℕ) (w : Demand m → ℤ) (p : Demand m)
    (h : t < p.card) : atKey (storeValues m t w) p = 0 := by
  apply sum_eq_zero
  intro x hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  apply if_neg
  change q ≠ p
  rintro rfl
  obtain ⟨g,_,rfl⟩ := mem_image.mp hq
  apply h.not_ge
  unfold decode
  refine card_biUnion_le.trans ?_
  have hh (i : Fin t) : (match g i with
    | none => (∅ : Demand m)
    | some p => {p}).card ≤ 1 := by cases g i <;> simp
  exact (sum_le_sum (s := univ) fun i _ => hh i).trans_eq (by simp)

def updates (d : ℕ) : List (Demand m) → Table m
  | [] => storeValues m (m*d) (initial d)
  | a :: L =>
    let T := updates d L
    storeValues m (m*d) (fun p => atKey T p - atKey T (p ∪ a))

lemma entries (d : ℕ) (L : List (Demand m)) :
    (updates d L).card ≤ (m*m+1)^(m*d) := by
  cases L <;> rw [updates] <;> exact card_image_le.trans (pool_bound ..)

end Split766

open Finset
namespace Split766
variable {m k l d : ℕ}

def ok (A : Board m) (L : List (Demand m)) (d : ℕ) (p : Demand m) :=
  uniform d A ∧ covered A p ∧ ∀ a ∈ L, ¬covered A a

instance (A : Board m) (L : List (Demand m)) (d : ℕ) (p : Demand m) :
    Decidable (ok A L d p) := by unfold ok; infer_instance

def count (d : ℕ) (L : List (Demand m)) (p : Demand m) :=
  ∑ A : Board m, if ok A L d p then (1:ℤ) else 0

lemma count_cons (d : ℕ) (L : List (Demand m)) (p a : Demand m) :
    count d (a :: L) p = count d L p - count d L (p ∪ a) := by
  unfold count
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro A _
  have e : covered A (p ∪ a) ↔ covered A p ∧ covered A a := union_subset_iff
  by_cases h : covered A a <;> simp [ok,e,h]

lemma too_many (d : ℕ) (L : List (Demand m)) (p : Demand m) (h : m*d < p.card) :
    count d L p = 0 := by
  apply sum_eq_zero
  intro A _
  apply if_neg
  intro H
  exact h.not_ge ((card_le_card H.2.1).trans_eq (uniform_size H.1))

lemma computes (d : ℕ) (L : List (Demand m)) (p : Demand m) :
    atKey (updates d L) p = count d L p := by
  induction L generalizing p with
  | nil =>
    rw [updates]
    rcases le_or_gt p.card (m*d) with h|h
    · rw [unpack _ _ _ h,start]
      simp [count,ok]
    · rw [limited _ _ _ h, too_many _ _ _ h]
  | cons a L ih =>
    rw [updates]
    rcases le_or_gt p.card (m*d) with h|h
    · rw [unpack _ _ _ h]
      simp only [ih,count_cons]
    · rw [limited _ _ _ h, too_many _ _ _ h]

def orderKey (p : Demand m) : Colex (Finset (Fin m ×ₗ Fin m)) := toColex (p.image toLex)
def fromKey (q : Colex (Finset (Fin m ×ₗ Fin m))) : Demand m := (ofColex q).image ofLex

lemma roundtrip (p : Demand m) : fromKey (orderKey p) = p := by
  simp [fromKey,orderKey,image_image,Function.comp_def]

def script (m k l : ℕ) := (((atoms m k l).image orderKey).sort (· ≤ ·)).map fromKey

lemma in_script (p : Demand m) : p ∈ script m k l ↔ p ∈ atoms m k l := by
  simp only [script,List.mem_map,mem_sort]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    rwa [roundtrip]
  · intro hp
    exact ⟨_,mem_image_of_mem _ hp,roundtrip _⟩

lemma script_length (m k l : ℕ) : (script m k l).length ≤ (m*m).choose l := by
  rw [script,List.length_map,length_sort]
  refine card_image_le.trans ((card_filter_le _ _).trans_eq ?_)
  simp

def score (m k l d : ℕ) := atKey (updates d (script m k l)) ∅

lemma nonzero (m k l d : ℕ) : score m k l d ≠ 0 ↔ possible m k l d := by
  rw [score,computes,count,sum_boole]
  rw [Ne,Int.natCast_eq_zero,← ne_eq,← Nat.pos_iff_ne_zero,card_pos]
  simp [Finset.Nonempty,ok,possible,atom_cap,in_script, show ∀ A : Board m, covered A ∅ from
    fun _ => empty_subset _]

end Split766

open Finset Filter Asymptotics
namespace Split766
variable {m n k l d : ℕ}

def validWidths (m k l : ℕ) := (range m).filter fun j =>
  if keep m k (j+1) then score m k l (j+1) ≠ 0 else False

lemma in_widths (hl : l ≤ k^2/4) (j : ℕ) :
    j ∈ validWidths m k l ↔ j < m ∧ possible m k l (j+1) := by
  rw [validWidths,mem_filter,mem_range]
  refine and_congr_right fun _ => ?_
  split
  · exact nonzero ..
  · rename_i h
    exact iff_of_false id (fun hp => h (pass_cut hl hp))

def width (m k l : ℕ) := (validWidths m k l).card

lemma bound_width (hm : 0 < m) (hl : l ≤ k^2/4) (hd : possible m k l d) :
    d ≤ width m k l := by
  have he : d ≤ m := by
    obtain ⟨A,hA,_⟩ := hd
    rw [← hA ⟨0,hm⟩]
    simpa using card_le_univ (A ⟨0,hm⟩)
  rw [← card_range d]
  apply card_le_card
  intro j hj
  rw [mem_range] at hj
  exact (in_widths hl j).mpr ⟨hj.trans_le he,truncate hj hd⟩

lemma found (hk : k < l) (hl : l ≤ k^2/4) : possible m k l (width m k l) := by
  by_cases h : width m k l = 0
  · rw [h]
    exact truncate (Nat.zero_le _) (starter m hk)
  by_contra hn
  have hs : validWidths m k l ⊆ range (width m k l - 1) := by
    intro j hj
    have hp := ((in_widths hl j).mp hj).2
    rw [mem_range]
    by_contra! he
    exact hn (truncate (by omega) hp)
  have hle : width m k l ≤ width m k l - 1 := (card_le_card hs).trans_eq (card_range _)
  omega

def estimate (k l n : ℕ) := (n/2) * width (n/2) k l

lemma comparison (hk : k < l) (hl : l ≤ k^2/4) (hn : max k 2 ≤ n) :
    estimate k l n < Erdos766.forcingNumber n k l ∧
    Erdos766.forcingNumber n k l ≤ 36 * estimate k l n := by
  let m := n/2
  have hm : 0 < m := by unfold m; omega
  let w := width m k l
  have hw : 1 ≤ w := bound_width hm hl (starter _ hk)
  refine ⟨realize (show m+m ≤ n by unfold m; omega) (found hk hl),?_⟩
  calc
    _ ≤ 18*m*(w+1) := by
      apply Erdos766.forcingNumber_le
      intro G hG
      change target G k l
      by_contra h
      have hp := extract G hm (by unfold m; omega) (by omega) (by omega) (Nat.succ_pos w) h hG.ge
      exact (Nat.lt_irrefl w) (bound_width hm hl hp)
    _ ≤ 18*m*(2*w) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by change _ = 36*(m*w); ring

lemma accuracy (hk : k < l) (hl : l ≤ k^2/4) :
    (fun n ↦ (Erdos766.forcingNumber n k l : ℝ)) =Θ[atTop] (fun n ↦ (estimate k l n : ℝ)) := by
  constructor
  · apply IsBigO.of_bound (36:ℝ)
    filter_upwards [eventually_ge_atTop (max k 2)] with n hn
    simp only [Real.norm_natCast]
    exact_mod_cast (comparison hk hl hn).2
  · apply IsBigO.of_bound (1:ℝ)
    filter_upwards [eventually_ge_atTop (max k 2)] with n hn
    simp only [Real.norm_natCast,one_mul]
    exact_mod_cast (comparison hk hl hn).1.le

end Split766

noncomputable def OMA.answer (k l n : ℕ) : ℝ := Split766.estimate k l n

theorem OMA.solution :
    Erdos766.erdos_766.parts.i.answer = OMA.answer → type_of% @Erdos766.erdos_766.parts.i := by
  intro h
  rw [h]
  exact fun _ _ hk hl => Split766.accuracy hk hl
