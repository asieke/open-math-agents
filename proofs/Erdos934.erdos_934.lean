import FormalConjectures.ErdosProblems.«934»

/-!
# An edge enumerator for the degree and line-diameter problem

A rooted unfolding gives the bound 1 + 2 ∑_{i=1}^t (d-1)^i on the number of
edges in a nonempty obstruction. This bounds the size of a universal matrix.
Let A be a symmetric matrix of indeterminates, and let W = I + A + ... + A^(t−1).
Form a polynomial P with three kinds of factors.
* Factors 1 − A_ii kill loops.
* For each row sum r and each integer j from d+1 to the matrix size, use j − r.
* For each ordered quadruple a,b,x,y use
  1 − A_ab A_xy + W_ax + W_ay + W_bx + W_by.

In the expansion of P² replace a monomial involving k distinct variables by
X^k (1 + X)^(M−k), where M is the number of variables. The answer is one
plus the degree of the resulting polynomial. It counts feasible edge layers
with positive weights. This exact formula uses only integer polynomials and
can be very large. For d = 2 it simplifies to 2t + 2 by considering odd cycles.
-/

open Finset SimpleGraph
open scoped Classical

namespace EdgeSeries

variable {V : Type} [Fintype V] {G : SimpleGraph V} {a b x y z : V} {d k t : ℕ}

def Bounded (G : SimpleGraph V) (d : ℕ) := ∀ v, (G.neighborSet v).ncard ≤ d

def Close (G : SimpleGraph V) (t : ℕ) :=
  ∀ a b x y, G.Adj a b → G.Adj x y →
    ∃ u ∈ ({a,b} : Set V), ∃ v ∈ ({x,y} : Set V), G.edist u v < (t : ℕ∞)

omit [Fintype V] in
lemma close_iff : Close G t ↔ ¬ Erdos934.HasFarEdges G t := by
  unfold Close Erdos934.HasFarEdges
  push Not
  rfl

/-- Count descendants on one side of a directed edge. -/
def budget (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (d-1) * (1 + budget d k)

noncomputable def branch (G : SimpleGraph V) : ℕ → V → V → Finset (Sym2 V)
  | 0, _, _ => ∅
  | k+1, a, b => ((G.neighborFinset b).erase a).biUnion fun c =>
      insert s(b,c) (branch G k b c)

noncomputable def tree (G : SimpleGraph V) (k : ℕ) (a b : V) :=
  insert s(a,b) (branch G k a b ∪ branch G k b a)

lemma card_branch (hd : Bounded G d) (hab : G.Adj a b) (k : ℕ) :
    #(branch G k a b) ≤ budget d k := by
  induction k generalizing a b with
  | zero => simp [branch, budget]
  | succ k ih =>
    have hn : #((G.neighborFinset b).erase a) ≤ d-1 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset b a).mpr hab.symm)]
      have hh : #(G.neighborFinset b) = (G.neighborSet b).ncard := by
        rw [Set.ncard_eq_toFinset_card]
        congr 1
        ext
        simp
      rw [hh]
      exact Nat.sub_le_sub_right (hd b) 1
    rw [branch, budget]
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _c ∈ ((G.neighborFinset b).erase a), (1 + budget d k) := by
        refine sum_le_sum fun c hc => ?_
        have h := ih ((G.mem_neighborFinset b c).mp (mem_erase.mp hc).2)
        have hi := card_insert_le s(b,c) (branch G k b c)
        omega
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hn

lemma branch_step (h : G.Adj b z) (k : ℕ) :
    s(b,z) ∈ insert s(a,b) (branch G (k+1) a b) := by
  by_cases hz : z = a
  · rw [hz, Sym2.eq_swap]
    exact mem_insert_self _ _
  · rw [branch]
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨z,
      mem_erase.mpr ⟨hz, (G.mem_neighborFinset b z).mpr h⟩, mem_insert_self _ _⟩)

lemma extend_branch (he : s(x,y) ∈ branch G k a b) (hx : G.Adj x z) :
    s(x,z) ∈ insert s(a,b) (branch G (k+1) a b) := by
  induction k generalizing a b with
  | zero => simp [branch] at he
  | succ k ih =>
    rw [branch] at he
    obtain ⟨c,hc,hm⟩ := mem_biUnion.mp he
    have lift : s(x,z) ∈ insert s(b,c) (branch G (k+1) b c) →
        s(x,z) ∈ insert s(a,b) (branch G (k+1+1) a b) := by
      intro t
      rw [branch]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨c,hc,t⟩)
    rcases mem_insert.mp hm with e|hp
    · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
      · exact branch_step hx _
      · exact lift (branch_step hx _)
    · exact lift (ih hp)

lemma tree_step (h : G.Adj b z) (k : ℕ) :
    s(b,z) ∈ tree G (k+1) a b := by
  rcases mem_insert.mp (branch_step (a:=a) h k) with e|e
  · exact mem_insert.mpr (.inl e)
  · exact mem_insert_of_mem (mem_union_left _ e)

lemma tree_swap (G : SimpleGraph V) (k : ℕ) (a b : V) : tree G k a b = tree G k b a := by
  unfold tree
  rw [Sym2.eq_swap, union_comm]

lemma extend_tree (he : s(x,y) ∈ tree G k a b) (hx : G.Adj x z) :
    s(x,z) ∈ tree G (k+1) a b := by
  rcases mem_insert.mp he with e|e
  · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [tree_swap]
      exact tree_step hx k
    · exact tree_step hx k
  rcases mem_union.mp e with h|h
  · exact insert_subset_insert _ (subset_union_left) (extend_branch h hx)
  · rw [tree_swap]
    exact insert_subset_insert _ (subset_union_left) (extend_branch h hx)

lemma trace_walk (p : G.Walk x b) (hp : p.length < k) (hx : G.Adj x z) :
    s(x,z) ∈ tree G k a b := by
  induction k generalizing x z with
  | zero => omega
  | succ k ih =>
    cases p with
    | nil => exact tree_step hx k
    | cons h p =>
      rw [Walk.length_cons] at hp
      exact extend_tree (Sym2.eq_swap ▸ ih p (by omega) h.symm) hx

lemma cover (hc : Close G t) (hab : G.Adj a b) : G.edgeFinset ⊆ tree G t a b := by
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    have hxy : G.Adj x y := mem_edgeFinset.mp he
    obtain ⟨u,hu,v,hv,h⟩ := hc a b x y hab hxy
    rw [edist_comm] at h
    obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top (ne_of_lt (h.trans_le le_top))
    have hl : p.length < t := ENat.natCast_lt_natCast.mp (hp.trans_lt h)
    rcases hu with rfl|hu
    · rw [tree_swap]
      rcases hv with rfl|hv
      · exact trace_walk p hl hxy
      · change v = y at hv
        subst v
        rw [Sym2.eq_swap]
        exact trace_walk p hl hxy.symm
    · change u = b at hu
      subst u
      rcases hv with rfl|hv
      · exact trace_walk p hl hxy
      · change v = y at hv
        subst v
        rw [Sym2.eq_swap]
        exact trace_walk p hl hxy.symm

lemma rooted_bound (hd : Bounded G d) (hc : Close G t) :
    G.edgeSet.ncard ≤ 1 + 2 * budget d t := by
  have he : G.edgeSet.ncard = #G.edgeFinset := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext
    simp
  rw [he]
  by_cases h : G.edgeFinset.Nonempty
  · obtain ⟨e,he⟩ := h
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ha : G.Adj a b := mem_edgeFinset.mp he
      apply (card_le_card (cover hc ha)).trans
      unfold tree
      have hu := card_union_le (branch G t a b) (branch G t b a)
      have hi := card_insert_le s(a,b) (branch G t a b ∪ branch G t b a)
      have hb := card_branch hd ha t
      have hb' := card_branch hd ha.symm t
      omega
  · simp [not_nonempty_iff_eq_empty.mp h]

def order (t d : ℕ) := 2 * (1 + 2 * budget d t)

lemma support_bound (G : SimpleGraph V) : Fintype.card G.support ≤ 2 * G.edgeSet.ncard := by
  have hs : G.support.toFinset ⊆ G.edgeFinset.biUnion Sym2.toFinset := by
    intro a ha
    obtain ⟨b,hab⟩ := (G.mem_support.mp (Set.mem_toFinset.mp ha))
    exact mem_biUnion.mpr ⟨s(a,b), mem_edgeFinset.mpr hab, by simp⟩
  rw [← Set.toFinset_card]
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _e ∈ G.edgeFinset, 2 := by
      exact sum_le_sum (fun e _ => by rw [Sym2.card_toFinset]; split <;> decide)
    _ = _ := by
      rw [sum_const, smul_eq_mul, edgeFinset_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, mul_comm]

omit [Fintype V] in
lemma edge_inj {W : Type} {f : V → W} (hi : Set.InjOn f G.support) :
    Set.InjOn (Sym2.map f) G.edgeSet := by
  intro e he e' he' eq
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction e' using Sym2.inductionOn with
    | _ x y =>
      have hab : G.Adj a b := he
      have hxy : G.Adj x y := he'
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at eq
      rw [Sym2.eq_iff]
      rcases eq with ⟨h,h'⟩|⟨h,h'⟩
      · exact .inl ⟨hi hab.mem_support_left hxy.mem_support_left h,
          hi hab.mem_support_right hxy.mem_support_right h'⟩
      · exact .inr ⟨hi hab.mem_support_left hxy.mem_support_right h,
          hi hab.mem_support_right hxy.mem_support_left h'⟩

/-- Relabel the support in a fixed matrix. Isolated vertices may collapse. -/
lemma compress (hd : Bounded G d) (hc : Close G t) :
    ∃ H : SimpleGraph (Fin (order t d)), Bounded H d ∧ Close H t ∧
      G.edgeSet.ncard ≤ H.edgeSet.ncard := by
  let W := Fin (order t d)
  have hW : Fintype.card G.support ≤ Fintype.card W := by
    rw [show Fintype.card W = order t d from Fintype.card_fin _]
    exact (support_bound G).trans (Nat.mul_le_mul_left 2 (rooted_bound hd hc))
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hW
  let f : V → W := fun v => if h : v ∈ G.support then g ⟨v,h⟩ else ⟨0,by unfold order; omega⟩
  have hi : Set.InjOn f G.support := by
    intro x hx y hy e
    simp only [f, dif_pos hx, dif_pos hy] at e
    exact congrArg Subtype.val (g.injective e)
  let H : SimpleGraph W := {
    Adj u v := ∃ a b, G.Adj a b ∧ f a = u ∧ f b = v
    symm := by
      constructor
      rintro u v ⟨a,b,h,rfl,rfl⟩
      exact ⟨b,a,h.symm,rfl,rfl⟩
    loopless := by
      constructor
      rintro u ⟨a,b,h,e,e'⟩
      exact h.ne (hi h.mem_support_left h.mem_support_right (e.trans e'.symm)) }
  let p : G →g H := ⟨f, fun {a b} h => ⟨a,b,h,rfl,rfl⟩⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro u
    by_cases h : (H.neighborSet u).Nonempty
    · obtain ⟨v, a, b, hab, rfl, rfl⟩ := h
      have hs : H.neighborSet (f a) ⊆ f '' G.neighborSet a := by
        rintro w ⟨x,y,hxy,e,rfl⟩
        have ex := hi hxy.mem_support_left hab.mem_support_left e
        exact ⟨y,ex ▸ hxy,rfl⟩
      exact (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le (f := f)).trans (hd a))
    · simp [Set.not_nonempty_iff_eq_empty.mp h]
  · rintro _ _ _ _ ⟨a,b,hab,rfl,rfl⟩ ⟨x,y,hxy,rfl,rfl⟩
    obtain ⟨u,hu,v,hv,h⟩ := hc a b x y hab hxy
    obtain ⟨w,hw⟩ := exists_walk_of_edist_ne_top (ne_of_lt (h.trans_le le_top))
    refine ⟨f u, ?_, f v, ?_, (edist_le (w.map p)).trans_lt ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
      exact hu.imp (congrArg f) (congrArg f)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
      exact hv.imp (congrArg f) (congrArg f)
    · rwa [Walk.length_map, hw]
  · rw [← (edge_inj hi).ncard_image]
    exact Set.ncard_le_ncard p.image_edgeSet_subset

/- Support transform. The coefficient of X^k in the transform of a square
is a sum of squares over the k-th layer of a Boolean cube. -/

noncomputable section
section Transform

open Polynomial

variable {I : Type} [Fintype I]

def bit (S : Finset I) (i : I) : ℤ := if i ∈ S then 1 else 0

def transform (P : MvPolynomial I ℤ) : ℤ[X] :=
  ∑ u ∈ P.support, C (MvPolynomial.coeff u P) *
    (X ^ #u.support * (1 + X) ^ (Fintype.card I - #u.support))

lemma upper_cube (K : Finset I) :
    (X : ℤ[X])^#K * (1 + X)^(Fintype.card I - #K) =
      ∑ S : Finset I, if K ⊆ S then (X : ℤ[X])^#S else 0 := by
  have hprod := prod_one_add (f := fun _ : I => (X : ℤ[X])) (univ \ K)
  simp only [prod_const, card_sdiff_of_subset (subset_univ K), card_univ] at hprod
  rw [hprod, Finset.mul_sum, ← sum_filter]
  refine sum_bij' (fun T _ => K ∪ T) (fun S _ => S \ K) ?_ ?_ ?_ ?_ ?_
  · intro T _
    exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
  · intro S _
    exact mem_powerset.mpr (sdiff_subset_sdiff (subset_univ _) Subset.rfl)
  · intro T hT
    have h := mem_powerset.mp hT
    ext i
    simp only [mem_sdiff, mem_union]
    have hn : i ∈ T → i ∉ K := fun hi => (mem_sdiff.mp (h hi)).2
    tauto
  · intro S hS
    exact union_sdiff_of_subset (mem_filter.mp hS).2
  · intro T hT
    have hd : Disjoint K T := disjoint_left.mpr fun _ hi hj =>
      (mem_sdiff.mp (mem_powerset.mp hT hj)).2 hi
    rw [card_union_of_disjoint hd, pow_add]

omit [Fintype I] in
lemma value_monomial (S : Finset I) (u : I →₀ ℕ) :
    ∏ i ∈ u.support, bit S i ^ u i = if u.support ⊆ S then 1 else 0 := by
  split
  next h => exact prod_eq_one (fun i hi => by simp [bit,h hi])
  next h =>
    obtain ⟨i,hi,hn⟩ := not_subset.mp h
    exact prod_eq_zero hi (by simp [bit, hn, zero_pow (Finsupp.mem_support_iff.mp hi)])

lemma expand_transform (P : MvPolynomial I ℤ) :
    transform P = ∑ S : Finset I, C (MvPolynomial.eval (bit S) P) * X^#S := by
  simp_rw [MvPolynomial.eval_eq, map_sum, Finset.sum_mul]
  rw [sum_comm]
  unfold transform
  refine sum_congr rfl fun u _ => ?_
  rw [upper_cube, Finset.mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [value_monomial]
  split <;> simp

lemma coeff_criterion (P : MvPolynomial I ℤ) (k : ℕ) :
    (transform (P^2)).coeff k ≠ 0 ↔
      ∃ S : Finset I, #S = k ∧ MvPolynomial.eval (bit S) P ≠ 0 := by
  rw [expand_transform, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  simp only [map_pow, mul_ite, mul_one, mul_zero]
  have h (S : Finset I) (_ : S ∈ (univ : Finset (Finset I))) :
      (0 : ℤ) ≤ if k = #S then MvPolynomial.eval (bit S) P ^ 2 else 0 := by
    split <;> positivity
  rw [Ne, sum_eq_zero_iff_of_nonneg h]
  simp only [not_forall, mem_univ, true_implies, ite_eq_right_iff, exists_prop, sq_eq_zero_iff]
  exact exists_congr fun S => and_congr_left fun _ => eq_comm

end Transform

open MvPolynomial

abbrev Form (V : Type) := MvPolynomial (Sym2 V) ℤ

def entry (a b : V) : Form V := X s(a,b)

/-- Entry of I + A + ... + A^(t−1) for a generic symmetric matrix. -/
def paths : ℕ → V → V → Form V
  | 0, _, _ => 0
  | k+1, x, y => (if x = y then 1 else 0) + ∑ z : V, entry x z * paths k z y

def diagonal (V : Type) [Fintype V] : Form V := ∏ a : V, (1 - entry a a)

def degrees (V : Type) [Fintype V] (d : ℕ) : Form V :=
  ∏ a : V, ∏ j ∈ Ioc d (Fintype.card V), (C (j : ℤ) - ∑ b : V, entry a b)

def pairTest (t : ℕ) (a b x y : V) : Form V :=
  1 - entry a b * entry x y +
    (paths t a x + paths t a y + paths t b x + paths t b y)

def form (V : Type) [Fintype V] (t d : ℕ) : Form V :=
  diagonal V * degrees V d * ∏ a : V, ∏ b : V, ∏ x : V, ∏ y : V, pairTest t a b x y

def edges (G : SimpleGraph V) := G.edgeFinset

lemma edge_mem (G : SimpleGraph V) (e : Sym2 V) : e ∈ edges G ↔ e ∈ G.edgeSet := mem_edgeFinset

def atGraph (G : SimpleGraph V) := eval (bit (edges G))

lemma at_entry (G : SimpleGraph V) (a b : V) :
    atGraph G (entry a b) = if G.Adj a b then 1 else 0 := by
  simp [atGraph, entry, bit, edges]

lemma paths_nonneg (G : SimpleGraph V) (t : ℕ) (a b : V) :
    0 ≤ atGraph G (paths t a b) := by
  induction t generalizing a with
  | zero => simp [paths]
  | succ k ih =>
    rw [paths, map_add, map_sum]
    apply add_nonneg
    · split <;> simp
    · refine sum_nonneg fun z _ => ?_
      rw [map_mul, at_entry]
      exact mul_nonneg (by split <;> simp) (ih z)

omit [Fintype V] in
lemma one_more : G.edist a b < ((k+1 : ℕ) : ℕ∞) ↔
    a = b ∨ ∃ z, G.Adj a z ∧ G.edist z b < (k : ℕ∞) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_of_lt (h.trans_le le_top))
    have hl : p.length < k+1 := ENat.natCast_lt_natCast.mp (hp.trans_lt h)
    cases p with
    | nil => exact .inl rfl
    | cons ha p =>
      rw [Walk.length_cons] at hl
      exact .inr ⟨_,ha,(edist_le p).trans_lt (by exact_mod_cast Nat.lt_of_succ_lt_succ hl)⟩
  · rintro (rfl|⟨z,haz,hz⟩)
    · simp
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_of_lt (hz.trans_le le_top))
    have hl : p.length < k := ENat.natCast_lt_natCast.mp (hp.trans_lt hz)
    exact (edist_le (p.cons haz)).trans_lt (by rw [Walk.length_cons]; exact_mod_cast (Nat.succ_lt_succ hl))

lemma paths_pos (G : SimpleGraph V) (t : ℕ) (a b : V) :
    0 < atGraph G (paths t a b) ↔ G.edist a b < (t : ℕ∞) := by
  induction t generalizing a with
  | zero => simp [paths]
  | succ k ih =>
    rw [one_more, paths, map_add, map_sum]
    have hp (z : V) (_ : z ∈ (univ : Finset V)) :
        0 ≤ atGraph G (entry a z * paths k z b) := by
      rw [map_mul, at_entry]
      exact mul_nonneg (by split <;> simp) (paths_nonneg _ _ _ _)
    by_cases he : a = b
    · rw [if_pos he, map_one]
      have h := sum_nonneg hp
      exact iff_of_true (by omega) (.inl he)
    · rw [if_neg he, map_zero, zero_add, sum_pos_iff_of_nonneg hp, or_iff_right he]
      simp only [mem_univ, true_and]
      apply exists_congr
      intro z
      rw [map_mul, at_entry]
      by_cases h : G.Adj a z <;> simp [h, ih]

lemma at_diagonal (G : SimpleGraph V) : atGraph G (diagonal V) = 1 := by
  simp [diagonal, map_prod, at_entry]

lemma row_sum (G : SimpleGraph V) (a : V) :
    atGraph G (∑ b : V, entry a b) = ((G.neighborSet a).ncard : ℤ) := by
  rw [map_sum]
  simp_rw [at_entry]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card]
  congr 2
  ext b
  simp

lemma degrees_ok (G : SimpleGraph V) (d : ℕ) :
    atGraph G (degrees V d) ≠ 0 ↔ Bounded G d := by
  have hC (j : ℕ) : atGraph G (C (j : ℤ)) = j := eval_C _
  simp only [degrees, map_prod, map_sub, row_sum, hC, prod_ne_zero_iff, mem_univ,
    true_implies, mem_Ioc, sub_ne_zero, Ne, Nat.cast_inj]
  constructor
  · intro h a
    by_contra! he
    have hb : (G.neighborSet a).ncard ≤ Fintype.card V := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective _ (Subtype.val_injective)
    exact h a _ ⟨he,hb⟩ rfl
  · rintro h a j ⟨hj,-⟩
    exact ne_of_gt ((h a).trans_lt hj)

lemma pair_ok (G : SimpleGraph V) (t : ℕ) (a b x y : V) :
    atGraph G (pairTest t a b x y) ≠ 0 ↔
      (G.Adj a b → G.Adj x y → ∃ u ∈ ({a,b} : Set V), ∃ v ∈ ({x,y} : Set V),
        G.edist u v < (t : ℕ∞)) := by
  simp only [pairTest, map_add, map_sub, map_one, map_mul, at_entry, Set.mem_insert_iff,
    Set.mem_singleton_iff, or_and_right, exists_or, exists_eq_left]
  have hax := paths_nonneg G t a x
  have hay := paths_nonneg G t a y
  have hbx := paths_nonneg G t b x
  have hby := paths_nonneg G t b y
  by_cases ha : G.Adj a b <;> by_cases hx : G.Adj x y <;>
    simp [ha, hx, ← paths_pos] <;> omega

lemma good_eval (G : SimpleGraph V) (t d : ℕ) :
    atGraph G (form V t d) ≠ 0 ↔ Bounded G d ∧ Close G t := by
  simp only [form, map_mul, at_diagonal, one_mul, mul_ne_zero_iff,
    degrees_ok, map_prod, prod_ne_zero_iff, mem_univ, true_implies, pair_ok, Close]

lemma off_diagonal (S : Finset (Sym2 V)) (h : eval (bit S) (form V t d) ≠ 0) :
    edges (fromEdgeSet (S : Set (Sym2 V))) = S := by
  have he (a : V) : s(a,a) ∉ S := by
    intro ha
    apply h
    have hh : eval (bit S) (diagonal V) = 0 := by
      rw [diagonal, map_prod]
      exact prod_eq_zero (mem_univ a) (by simp [entry, bit, ha])
    simp only [form, map_mul, hh, zero_mul]
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [edge_mem, mem_edgeSet, fromEdgeSet_adj]
    exact and_iff_left_of_imp (fun h heq => he a (heq ▸ h))

def series (t d : ℕ) : Polynomial ℤ :=
  transform (form (Fin (order t d)) t d ^ 2)

lemma ncard_edges (G : SimpleGraph V) : G.edgeSet.ncard = #(edges G) := by
  rw [edges, edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

lemma layer (t d k : ℕ) :
    (series t d).coeff k ≠ 0 ↔ ∃ G : SimpleGraph (Fin (order t d)),
      Bounded G d ∧ Close G t ∧ G.edgeSet.ncard = k := by
  rw [series, coeff_criterion]
  constructor
  · rintro ⟨S, hS, he⟩
    let G := fromEdgeSet (S : Set (Sym2 (Fin (order t d))))
    have hG : edges G = S := off_diagonal S he
    have hn : atGraph G (form _ t d) ≠ 0 := by rwa [atGraph, hG]
    have hg := (good_eval G t d).mp hn
    exact ⟨G, hg.1, hg.2, by rw [ncard_edges, hG, hS]⟩
  · rintro ⟨G, hd, hc, hk⟩
    exact ⟨edges G, (ncard_edges G).symm.trans hk, (good_eval G t d).mpr ⟨hd,hc⟩⟩

lemma sharp_threshold {m t d : ℕ}
    (upper : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Bounded G d → Close G t → G.edgeSet.ncard ≤ m)
    (lower : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Bounded G d ∧ Close G t ∧ G.edgeSet.ncard = m) :
    Erdos934.h t d = m + 1 := by
  let U := {r : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Bounded G d →
    r ≤ G.edgeSet.ncard → Erdos934.HasFarEdges G t}
  have hu : m+1 ∈ U := by
    intro n G hd he
    by_contra h
    exact (Nat.not_succ_le_self m) (he.trans (upper n G hd (close_iff.mpr h)))
  change sInf U = m + 1
  refine le_antisymm (Nat.sInf_le hu) ?_
  obtain ⟨n,G,hd,hc,he⟩ := lower
  have hm := Nat.sInf_mem (show U.Nonempty from ⟨m+1,hu⟩)
  exact Nat.succ_le_of_lt (lt_of_not_ge fun h => close_iff.mp hc (hm n G hd (he.symm ▸ h)))

theorem exact_series (t d : ℕ) : Erdos934.h t d = (series t d).natDegree + 1 := by
  apply sharp_threshold
  · intro n G hd hc
    obtain ⟨H,hb,he,hl⟩ := compress hd hc
    exact hl.trans (Polynomial.le_natDegree_of_ne_zero
      ((layer t d _).mpr ⟨H,hb,he,rfl⟩))
  · have hn : series t d ≠ 0 := by
      let G : SimpleGraph (Fin (order t d)) := ⊥
      have h : (series t d).coeff G.edgeSet.ncard ≠ 0 :=
        (layer t d _).mpr ⟨G, by simp [Bounded,G], by simp [Close,G], rfl⟩
      intro e
      simp [e] at h
    exact ⟨order t d, (layer t d _).mp (by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hn)⟩

/- Evaluation in the degree-two case by odd cycles. -/

lemma budget_two (k : ℕ) : budget 2 k = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [budget, ih]; omega

open scoped Fin.CommRing

lemma along_cycle {n : ℕ} (a : Fin (n+2)) (k : ℕ) :
    (cycleGraph (n+2)).edist a (a+(Nat.cast k : Fin (n+2))) ≤ (k : ℕ∞) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Nat.cast_succ]
    refine SimpleGraph.edist_triangle.trans (add_le_add ih ?_)
    have he : (cycleGraph (n+2)).Adj (a+(Nat.cast k : Fin (n+2))) (a+(Nat.cast k : Fin (n+2))+1) :=
      cycleGraph_adj.mpr (.inr (by abel))
    exact (edist_eq_one_iff_adj.mpr he).le

lemma cycle_dir {n : ℕ} (ht : 1 ≤ t) (a x : Fin (n+2)) (h : (x-a).val ≤ t) :
    ∃ u ∈ ({a,a+1} : Set (Fin (n+2))), ∃ v ∈ ({x,x+1} : Set (Fin (n+2))),
      (cycleGraph (n+2)).edist u v < (t : ℕ∞) := by
  have hx : a + (Nat.cast (x-a).val : Fin (n+2)) = x := by rw [Fin.cast_val_eq_self]; abel
  cases he : (x-a).val with
  | zero =>
    rw [he, Nat.cast_zero, add_zero] at hx
    subst x
    exact ⟨a, by simp, a, by simp, by simp; omega⟩
  | succ k =>
    rw [he, Nat.cast_succ, add_comm (Nat.cast k : Fin (n+2)) 1, ← add_assoc] at hx
    refine ⟨a+1, by simp, x, by simp, ?_⟩
    have ha := along_cycle (a+1) k
    rw [hx] at ha
    exact ha.trans_lt (ENat.natCast_lt_natCast.mpr (by omega))

lemma oriented {n : ℕ} {a b : Fin (n+2)} (ha : (cycleGraph (n+2)).Adj a b) :
    ∃ u, ({a,b} : Set (Fin (n+2))) = {u,u+1} := by
  rcases cycleGraph_adj.mp ha with h|h
  · exact ⟨b, by rw [Set.pair_comm, sub_eq_iff_eq_add'.mp h]⟩
  · exact ⟨a, by rw [sub_eq_iff_eq_add'.mp h]⟩

lemma cycle_close {n : ℕ} (ht : 1 ≤ t) (he : n+2 = 2*t+1) :
    Close (cycleGraph (n+2)) t := by
  intro a b x y hab hxy
  obtain ⟨u,hu⟩ := oriented hab
  obtain ⟨v,hv⟩ := oriented hxy
  rw [hu, hv]
  by_cases h : (v-u).val ≤ t
  · exact cycle_dir ht _ _ h
  have hr : (u-v).val ≤ t := by
    rw [← neg_sub, Fin.val_neg]
    split <;> omega
  obtain ⟨i,hi,j,hj,hij⟩ := cycle_dir ht _ _ hr
  exact ⟨j,hj,i,hi,by rwa [edist_comm]⟩

lemma cycle_size (n : ℕ) : (cycleGraph (n+3)).edgeSet.ncard = n+3 := by
  have he := (cycleGraph (n+3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at he
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [edgeFinset_card] at he
  omega

lemma cycle_bounded (n : ℕ) : Bounded (cycleGraph (n+3)) 2 := by
  intro v
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h := cycleGraph_degree_three_le (n:=n) (v:=v)
  rw [← card_neighborFinset_eq_degree, neighborFinset, Set.toFinset_card] at h
  exact h.le

theorem exact_two (t : ℕ) (ht : 1 ≤ t) : Erdos934.h t 2 = 2*t+2 := by
  apply sharp_threshold (m := 2*t+1)
  · intro n G hd hc
    have he := rooted_bound hd hc
    rw [budget_two] at he
    omega
  · let n := 2*t-2
    exact ⟨n+3, cycleGraph (n+3), cycle_bounded n,
      cycle_close (n:=n+1) ht (by unfold n; omega), by rw [cycle_size]; unfold n; omega⟩

end

end EdgeSeries

/-- An exact degree formula, with its linear simplification for degree two. -/
noncomputable def OMA.answer : ℕ → ℕ → ℕ := fun t d =>
  if d = 2 then 2*t+2 else (EdgeSeries.series t d).natDegree + 1

theorem OMA.solution :
    Erdos934.erdos_934.answer = OMA.answer → type_of% @Erdos934.erdos_934 := by
  intro e t d ht
  rw [e]
  unfold OMA.answer
  split
  next hd => subst d; exact EdgeSeries.exact_two t ht
  next => exact EdgeSeries.exact_series t d
