import OMAStatements.S_mo_448115

namespace OMA.S_mo_448115

/-- From a partner map on the double subdivision: the far endpoint of the dart matched to `u`. -/
def fwd {V : Type} {G : SimpleGraph V} (m : V ⊕ G.Dart → V ⊕ G.Dart) (u : V) : V :=
  match m (Sum.inl u) with
  | Sum.inr d => d.snd
  | Sum.inl v => v

/-- From a partner map on `G`: match `u` with the dart `(u, m u)`; a dart on an unused edge is
matched with its reverse. -/
def bwd {V : Type} [DecidableEq V] {G : SimpleGraph V} (m : V → V) (hm : ∀ u, G.Adj u (m u)) :
    V ⊕ G.Dart → V ⊕ G.Dart :=
  fun w =>
    match w with
    | Sum.inl u => Sum.inr ⟨(u, m u), hm u⟩
    | Sum.inr d => if m d.fst = d.snd then Sum.inl d.fst else Sum.inr d.symm

/-- An original vertex is matched to a dart starting at it. -/
lemma inl_case {V : Type} {G : SimpleGraph V} (m : V ⊕ G.Dart → V ⊕ G.Dart)
    (hm : ∀ w, (doubleSubdivision G).Adj w (m w) ∧ m (m w) = w) (u : V) :
    ∃ d : G.Dart, m (Sum.inl u) = Sum.inr d ∧ d.fst = u := by
  have h := (hm (Sum.inl u)).1
  rcases hx : m (Sum.inl u) with v | d
  · rw [hx] at h; exact h.elim
  · rw [hx] at h; exact ⟨d, rfl, h⟩

/-- A dart is matched either to its start vertex or to its reverse. -/
lemma inr_case {V : Type} {G : SimpleGraph V} (m : V ⊕ G.Dart → V ⊕ G.Dart)
    (hm : ∀ w, (doubleSubdivision G).Adj w (m w) ∧ m (m w) = w) (d : G.Dart) :
    m (Sum.inr d) = Sum.inl d.fst ∨ m (Sum.inr d) = Sum.inr d.symm := by
  have h := (hm (Sum.inr d)).1
  rcases hx : m (Sum.inr d) with v | e
  · rw [hx] at h
    have h' : d.fst = v := h
    left; rw [h']
  · rw [hx] at h
    have h' : e = d.symm := h
    right; rw [h']

lemma fwd_eq {V : Type} {G : SimpleGraph V} (m : V ⊕ G.Dart → V ⊕ G.Dart)
    (u : V) (d : G.Dart) (h : m (Sum.inl u) = Sum.inr d) : fwd m u = d.snd := by
  unfold fwd; rw [h]

/-- `fwd m` is a partner map on `G`. -/
lemma fwd_spec {V : Type} {G : SimpleGraph V} (m : V ⊕ G.Dart → V ⊕ G.Dart)
    (hm : ∀ w, (doubleSubdivision G).Adj w (m w) ∧ m (m w) = w) (u : V) :
    G.Adj u (fwd m u) ∧ fwd m (fwd m u) = u := by
  obtain ⟨d, hd, hdu⟩ := inl_case m hm u
  rw [fwd_eq m u d hd]
  refine ⟨hdu ▸ d.adj, ?_⟩
  have h1 : m (Sum.inr d) = Sum.inl u := by
    have := (hm (Sum.inl u)).2
    rw [hd] at this; exact this
  rcases inr_case m hm d.symm with h2 | h2
  · have h3 : m (Sum.inl d.snd) = Sum.inr d.symm := by
      have := (hm (Sum.inr d.symm)).2
      rw [h2] at this; exact this
    rw [fwd_eq m d.snd d.symm h3]
    exact hdu
  · exfalso
    have h3 := (hm (Sum.inr d.symm)).2
    rw [h2, SimpleGraph.Dart.symm_symm, h1] at h3
    cases h3

/-- `bwd m` is a partner map on the double subdivision. -/
lemma bwd_spec {V : Type} [DecidableEq V] {G : SimpleGraph V} (m : V → V)
    (hm : ∀ u, G.Adj u (m u) ∧ m (m u) = u) (w : V ⊕ G.Dart) :
    (doubleSubdivision G).Adj w (bwd m (fun u => (hm u).1) w) ∧
      bwd m (fun u => (hm u).1) (bwd m (fun u => (hm u).1) w) = w := by
  rcases w with u | d
  · refine ⟨rfl, ?_⟩
    simp [bwd]
  · by_cases h : m d.fst = d.snd
    · have e1 : bwd m (fun u => (hm u).1) (Sum.inr d) = Sum.inl d.fst := by
        simp [bwd, h]
      rw [e1]
      refine ⟨rfl, ?_⟩
      simp only [bwd]
      congr 1
      apply SimpleGraph.Dart.ext
      exact Prod.ext rfl h
    · have e1 : bwd m (fun u => (hm u).1) (Sum.inr d) = Sum.inr d.symm := by
        simp [bwd, h]
      rw [e1]
      refine ⟨rfl, ?_⟩
      have h' : ¬ m d.snd = d.fst := by
        intro h3
        apply h
        rw [← h3, (hm d.snd).2]
      simp [bwd, h']

end OMA.S_mo_448115

open OMA.S_mo_448115

theorem OMA.solution : type_of% @OMA.S_mo_448115.main := by
  intro V _ G
  classical
  apply Nat.card_congr
  refine
    { toFun := fun M => ⟨fwd M.1, fwd_spec M.1 M.2⟩
      invFun := fun M => ⟨bwd M.1 (fun u => (M.2 u).1), bwd_spec M.1 M.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨m, hm⟩
    apply Subtype.ext
    funext w
    rcases w with u | d
    · obtain ⟨e, he, heu⟩ := inl_case m hm u
      show Sum.inr _ = m (Sum.inl u)
      rw [he]
      congr 1
      apply SimpleGraph.Dart.ext
      exact Prod.ext heu.symm (fwd_eq m u e he)
    · show (if fwd m d.fst = d.snd then Sum.inl d.fst else Sum.inr d.symm) = m (Sum.inr d)
      rcases inr_case m hm d with h | h
      · have h3 : m (Sum.inl d.fst) = Sum.inr d := by
          have := (hm (Sum.inr d)).2
          rw [h] at this; exact this
        rw [fwd_eq m d.fst d h3, if_pos rfl, h]
      · have hne : ¬ fwd m d.fst = d.snd := by
          intro hc
          obtain ⟨e, he, heu⟩ := inl_case m hm d.fst
          rw [fwd_eq m d.fst e he] at hc
          have hed : e = d := SimpleGraph.Dart.ext _ _ (Prod.ext heu hc)
          rw [hed] at he
          have := (hm (Sum.inl d.fst)).2
          rw [he, h] at this
          cases this
        rw [if_neg hne, h]
  · rintro ⟨m, hm⟩
    apply Subtype.ext
    funext u
    rfl
