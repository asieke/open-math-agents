import OMAStatements.S_mo_186126

namespace OMAProof186126

open OMA.S_mo_186126 CorridorCount CorridorGrid CorridorSampling

open scoped Classical

section Abstract

variable {E : Type*} [DecidableEq E]

lemma fits_cons_req (T : Finset E) (e : E) (req del : List E) :
    fits T (e :: req) del ↔ e ∈ T ∧ fits T req del := by
  simp only [fits, List.mem_cons, forall_eq_or_imp]; tauto

lemma fits_cons_del (T : Finset E) (e : E) (req del : List E) :
    fits T req (e :: del) ↔ e ∉ T ∧ fits T req del := by
  simp only [fits, List.mem_cons, forall_eq_or_imp]; tauto

lemma fits_append (T : Finset E) (r1 d1 r2 d2 : List E) :
    fits T (r1 ++ r2) (d1 ++ d2) ↔ fits T r1 d1 ∧ fits T r2 d2 := by
  simp only [fits, List.mem_append, or_imp, forall_and]; tauto

lemma card_split (S : Finset (Finset E)) (P Q : Finset E → Prop) [DecidablePred P]
    [DecidablePred Q] :
    (S.filter P).card = (S.filter (fun T => P T ∧ ¬ Q T)).card +
      (S.filter (fun T => P T ∧ Q T)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext T; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  · rw [Finset.disjoint_filter]; intro T _ h1 h2; exact h1.2 h2.2

lemma force_eq (S : Finset (Finset E)) (oracle : List E → ℤ)
    (h : ∀ d, oracle d = ((S.filter fun T => fits T [] d).card : ℤ)) :
    ∀ req del, force oracle req del = ((S.filter fun T => fits T req del).card : ℤ) := by
  intro req
  induction req with
  | nil => intro del; rw [force, h]
  | cons e req ih =>
    intro del
    rw [force, ih, ih]
    have hs := card_split S (fun T => fits T req del) (fun T => e ∈ T)
    have h1 : S.filter (fun T => fits T req (e :: del)) =
        S.filter (fun T => fits T req del ∧ ¬ e ∈ T) := by
      apply Finset.filter_congr; intro T _; rw [fits_cons_del]; tauto
    have h2 : S.filter (fun T => fits T (e :: req) del) =
        S.filter (fun T => fits T req del ∧ e ∈ T) := by
      apply Finset.filter_congr; intro T _; rw [fits_cons_req]; tauto
    rw [h1, h2, hs]; push_cast; omega

lemma avoid_eq (S : Finset (Finset E)) (oracle : List E → ℤ)
    (h : ∀ d, oracle d = ((S.filter fun T => fits T [] d).card : ℤ)) :
    ∀ bs req del, avoid oracle bs req del =
      ((S.filter fun T => fits T req del ∧ ∀ b ∈ bs, ¬ fits T b.1 b.2).card : ℤ) := by
  intro bs
  induction bs with
  | nil =>
    intro req del
    rw [avoid, force_eq S oracle h]
    congr 2
    apply Finset.filter_congr
    intro T _
    simp
  | cons b rest ih =>
    intro req del
    rw [avoid, ih, ih]
    have hs := card_split S (fun T => fits T req del ∧ ∀ b ∈ rest, ¬ fits T b.1 b.2)
      (fun T => fits T b.1 b.2)
    have h1 : S.filter (fun T => fits T req del ∧ ∀ b' ∈ b :: rest, ¬ fits T b'.1 b'.2) =
        S.filter (fun T => (fits T req del ∧ ∀ b ∈ rest, ¬ fits T b.1 b.2) ∧
          ¬ fits T b.1 b.2) := by
      apply Finset.filter_congr; intro T _; simp only [List.mem_cons, forall_eq_or_imp]; tauto
    have h2 : S.filter (fun T => fits T (b.1 ++ req) (b.2 ++ del) ∧
          ∀ b ∈ rest, ¬ fits T b.1 b.2) =
        S.filter (fun T => (fits T req del ∧ ∀ b ∈ rest, ¬ fits T b.1 b.2) ∧
          fits T b.1 b.2) := by
      apply Finset.filter_congr; intro T _; rw [fits_append]; tauto
    rw [h1, h2, hs]; push_cast; omega

noncomputable def F (S : Finset (Finset E)) (r d : List E) : Finset (Finset E) :=
  S.filter fun T => fits T r d

lemma F_card_split (S : Finset (Finset E)) (e : E) (r d : List E) :
    (F S r d).card = (F S r (e :: d)).card + (F S (e :: r) d).card := by
  have hs := card_split S (fun T => fits T r d) (fun T => e ∈ T)
  have h1 : F S r (e :: d) = S.filter (fun T => fits T r d ∧ ¬ e ∈ T) := by
    apply Finset.filter_congr; intro T _; rw [fits_cons_del]; tauto
  have h2 : F S (e :: r) d = S.filter (fun T => fits T r d ∧ e ∈ T) := by
    apply Finset.filter_congr; intro T _; rw [fits_cons_req]; tauto
  rw [h1, h2]; exact hs

lemma F_base (S : Finset (Finset E)) (U : Finset E) (hS : ∀ T ∈ S, T ⊆ U)
    (r d : List E) (hcov : ∀ u ∈ U, u ∈ r ∨ u ∈ d) :
    ∀ T ∈ F S r d, T = r.toFinset := by
  intro T hT
  simp only [F, Finset.mem_filter] at hT
  simp only [fits] at hT
  ext x
  simp only [List.mem_toFinset]
  constructor
  · intro hx
    rcases hcov x (hS T hT.1 hx) with h | h
    · exact h
    · exact absurd hx (hT.2.2 x h)
  · intro hx; exact hT.2.1 x hx

lemma decode_mem (S : Finset (Finset E)) (U : Finset E) (hS : ∀ T ∈ S, T ⊆ U) :
    ∀ (L r d : List E) (i : ℕ), (∀ u ∈ U, u ∈ L ∨ u ∈ r ∨ u ∈ d) →
      i < (F S r d).card →
      decode (fun r d => (F S r d).card) L r d i ∈ F S r d := by
  intro L
  induction L with
  | nil =>
    intro r d i hcov hi
    obtain ⟨T, hT⟩ := Finset.card_pos.mp (by omega : 0 < (F S r d).card)
    have := F_base S U hS r d (by intro u hu; simpa using hcov u hu) T hT
    rw [decode, ← this]; exact hT
  | cons e es ih =>
    intro r d i hcov hi
    have hsplit := F_card_split S e r d
    rw [decode]
    split_ifs with h
    · have := ih r (e :: d) i (by
        intro u hu
        rcases hcov u hu with h | h | h
        · rcases List.mem_cons.mp h with rfl | h
          · simp
          · simp [h]
        · simp [h]
        · simp [h]) h
      simp only [F, Finset.mem_filter] at this ⊢
      exact ⟨this.1, (fits_cons_del _ _ _ _).mp this.2 |>.2⟩
    · have := ih (e :: r) d (i - (F S r (e :: d)).card) (by
        intro u hu
        rcases hcov u hu with h | h | h
        · rcases List.mem_cons.mp h with rfl | h
          · simp
          · simp [h]
        · simp [h]
        · simp [h]) (by omega)
      simp only [F, Finset.mem_filter] at this ⊢
      exact ⟨this.1, (fits_cons_req _ _ _ _).mp this.2 |>.2⟩

lemma decode_inj (S : Finset (Finset E)) (U : Finset E) (hS : ∀ T ∈ S, T ⊆ U) :
    ∀ (L r d : List E) (i j : ℕ), (∀ u ∈ U, u ∈ L ∨ u ∈ r ∨ u ∈ d) →
      i < (F S r d).card → j < (F S r d).card →
      decode (fun r d => (F S r d).card) L r d i =
        decode (fun r d => (F S r d).card) L r d j → i = j := by
  intro L
  induction L with
  | nil =>
    intro r d i j hcov hi hj _
    have h1 : (F S r d).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have hc : ∀ u ∈ U, u ∈ r ∨ u ∈ d := by intro u hu; simpa using hcov u hu
      rw [F_base S U hS r d hc a ha, F_base S U hS r d hc b hb]
    omega
  | cons e es ih =>
    intro r d i j hcov hi hj heq
    have hsplit := F_card_split S e r d
    have hc1 : ∀ u ∈ U, u ∈ es ∨ u ∈ r ∨ u ∈ e :: d := by
      intro u hu
      rcases hcov u hu with h | h | h
      · rcases List.mem_cons.mp h with rfl | h
        · simp
        · simp [h]
      · simp [h]
      · simp [h]
    have hc2 : ∀ u ∈ U, u ∈ es ∨ u ∈ e :: r ∨ u ∈ d := by
      intro u hu
      rcases hcov u hu with h | h | h
      · rcases List.mem_cons.mp h with rfl | h
        · simp
        · simp [h]
      · simp [h]
      · simp [h]
    rw [decode, decode] at heq
    split_ifs at heq with h1 h2 h2
    · exact ih r (e :: d) i j hc1 h1 h2 heq
    · exfalso
      have m1 := decode_mem S U hS es r (e :: d) i hc1 h1
      have m2 := decode_mem S U hS es (e :: r) d (j - (F S r (e :: d)).card) hc2 (by omega)
      rw [heq] at m1
      simp only [F, Finset.mem_filter] at m1 m2
      exact ((fits_cons_del _ _ _ _).mp m1.2).1 ((fits_cons_req _ _ _ _).mp m2.2).1
    · exfalso
      have m1 := decode_mem S U hS es r (e :: d) j hc1 h2
      have m2 := decode_mem S U hS es (e :: r) d (i - (F S r (e :: d)).card) hc2 (by omega)
      rw [← heq] at m1
      simp only [F, Finset.mem_filter] at m1 m2
      exact ((fits_cons_del _ _ _ _).mp m1.2).1 ((fits_cons_req _ _ _ _).mp m2.2).1
    · have := ih (e :: r) d _ _ hc2 (by omega) (by omega) heq
      omega

end Abstract

section Grid

variable {r c : ℕ}

lemma trees_sub {T : Finset (Edge r c)} (hT : T ∈ trees r c) : T ⊆ gridEdges r c := by
  simp only [trees, Finset.mem_filter, Finset.mem_powerset] at hT
  exact hT.1

lemma cf_sub {T : Finset (Edge r c)} (hT : T ∈ corridorFreeTrees r c) : T ⊆ gridEdges r c := by
  simp only [corridorFreeTrees, Finset.mem_filter] at hT
  exact trees_sub hT.1

lemma ordinary_eq (r c : ℕ) (d : List (Edge r c)) :
    ordinaryTreeCount r c d = (((trees r c).filter fun T => fits T [] d).card : ℤ) := by
  unfold ordinaryTreeCount trees
  congr 2
  ext T
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff, fits,
    List.not_mem_nil, false_imp_iff, implies_true, true_and, Finset.disjoint_left,
    List.mem_toFinset]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, fun e he hT => h2 hT he⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, fun e hT he => h2 e he hT⟩, h3⟩

lemma edgeGraph_adj (T : Finset (Edge r c)) (v w : Cell r c) :
    (edgeGraph T).Adj v w ↔ s(v, w) ∈ T ∧ v ≠ w := by
  simp [edgeGraph, SimpleGraph.fromEdgeSet_adj]

lemma mem_grid {T : Finset (Edge r c)} (hT : T ⊆ gridEdges r c) (v w : Cell r c)
    (h : s(v, w) ∈ T) : (grid r c).Adj v w := by
  have := hT h
  simpa [gridEdges] using this

lemma fits_pattern (T : Finset (Edge r c)) (v a b : Cell r c) :
    fits T (pattern v a b).1 (pattern v a b).2 ↔
      s(v, a) ∈ T ∧ s(v, b) ∈ T ∧
        ∀ w, (grid r c).Adj v w → w ≠ a → w ≠ b → s(v, w) ∉ T := by
  simp [fits, pattern]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun x y hw ha hb => h3 _ x y hw ha hb rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    intro e x y hw ha hb he
    subst he
    exact h3 x y hw ha hb

lemma hasCorridor_iff (T : Finset (Edge r c)) (hT : T ⊆ gridEdges r c) :
    hasCorridor T ↔ ∃ p ∈ patterns r c, fits T p.1 p.2 := by
  constructor
  · rintro ⟨v, a, b, hop, hadj⟩
    refine ⟨pattern v a b, ?_, ?_⟩
    · simp only [patterns, List.mem_map, Finset.mem_toList, Finset.mem_filter]
      exact ⟨(v, a, b), ⟨Finset.mem_univ _, hop⟩, rfl⟩
    · rw [fits_pattern]
      refine ⟨((edgeGraph_adj T v a).mp ((hadj a).mpr (Or.inl rfl))).1,
        ((edgeGraph_adj T v b).mp ((hadj b).mpr (Or.inr rfl))).1, ?_⟩
      intro w hw hwa hwb hm
      have := (hadj w).mp ((edgeGraph_adj T v w).mpr ⟨hm, (grid r c).ne_of_adj hw⟩)
      tauto
  · rintro ⟨p, hp, hf⟩
    simp only [patterns, List.mem_map, Finset.mem_toList, Finset.mem_filter] at hp
    obtain ⟨⟨v, a, b⟩, ⟨_, hop⟩, rfl⟩ := hp
    rw [fits_pattern] at hf
    refine ⟨v, a, b, hop, ?_⟩
    intro w
    rw [edgeGraph_adj]
    constructor
    · rintro ⟨hm, hne⟩
      by_contra hc
      push Not at hc
      exact hf.2.2 w (mem_grid hT v w hm) hc.1 hc.2 hm
    · rintro (rfl | rfl)
      · exact ⟨hf.1, (grid r c).ne_of_adj hop.1⟩
      · exact ⟨hf.2.1, (grid r c).ne_of_adj hop.2.1⟩

end Grid

end OMAProof186126

open scoped Classical

open OMAProof186126 OMA.S_mo_186126 CorridorCount CorridorGrid CorridorSampling

theorem OMA.solution : type_of% @OMA.S_mo_186126.main := by
  intro r c
  have hcount : ∀ req del, corridorCount r c req del =
      (((corridorFreeTrees r c).filter fun T => fits T req del).card : ℤ) := by
    intro req del
    unfold corridorCount
    rw [avoid_eq (trees r c) _ (ordinary_eq r c)]
    congr 2
    unfold corridorFreeTrees
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro T hT
    rw [hasCorridor_iff T (trees_sub hT)]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun ⟨p, hp, hf⟩ => h2 p hp hf, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun p hp hf => h1 ⟨p, hp, hf⟩⟩
  refine ⟨hcount, ?_⟩
  have hways : (fun req del => (corridorCount r c req del).toNat) =
      fun req del => (F (corridorFreeTrees r c) req del).card := by
    funext req del; rw [hcount]; simp [F]
  rw [hways]
  have hcard : (F (corridorFreeTrees r c) [] []).card = (corridorFreeTrees r c).card := by
    congr 1
    unfold F
    apply Finset.filter_true_of_mem
    intro T _
    simp [fits]
  have hcov : ∀ u ∈ gridEdges r c, u ∈ (gridEdges r c).toList ∨ u ∈ ([] : List (Edge r c)) ∨
      u ∈ ([] : List (Edge r c)) := by
    intro u hu; left; simpa using hu
  have hS : ∀ T ∈ corridorFreeTrees r c, T ⊆ gridEdges r c := fun T hT => cf_sub hT
  let f : Fin (corridorFreeTrees r c).card → ↥(corridorFreeTrees r c) := fun i =>
    ⟨decode (fun req del => (F (corridorFreeTrees r c) req del).card)
      (gridEdges r c).toList [] [] i.val, by
      have := decode_mem _ _ hS (gridEdges r c).toList [] [] i.val hcov (by omega)
      simp only [F, Finset.mem_filter] at this
      exact this.1⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hij' := congrArg Subtype.val hij
    exact Fin.ext (decode_inj _ _ hS _ _ _ _ _ hcov (by omega) (by omega) hij')
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simp⟩), fun i => rfl⟩
