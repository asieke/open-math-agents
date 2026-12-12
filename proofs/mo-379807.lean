import OMAStatements.S_mo_379807

namespace Bamboo379
open Finset OMA.S_mo_379807 Hue
open scoped Classical
noncomputable section

variable {s : Bool} {c d : Hue} {g h x y : ℕ}

lemma earlier {g x : ℕ} {s : Bool} (h : x ∈ opts g s) : x < g := (mask g s).property x h

lemma options_make (f : Bool → Finset ℕ) (s : Bool) : opts (make f) s = f s := by
  cases s <;> simp [opts,mask,make]

lemma code_ext (e : ∀ s, opts g s = opts h s) : g = h := by
  have l := equivBitIndices.injective (e false)
  have r := equivBitIndices.injective (e true)
  have p : Nat.unpair g = Nat.unpair h := Prod.ext l r
  exact Nat.pairEquiv.symm.injective p

lemma empty_options (s : Bool) : opts 0 s = ∅ := by simp [opts,mask,equivBitIndices_apply,Nat.unpair_zero]

lemma option_stem : x ∈ opts (stem c g) s ↔
    (x=0 ∧ permits c s) ∨ ∃ u ∈ opts g s, stem c u = x := by
  rw [stem,options_make, mem_union]
  by_cases t : permits c s <;> simp [t]

lemma cuts (c : Hue) : ∃ s, permits c s := by
  cases c
  · exact ⟨true,by simp [permits]⟩
  · exact ⟨true,by simp [permits]⟩
  · exact ⟨false,by simp [permits]⟩

lemma stem_ne : stem c g ≠ 0 := by
  intro e
  obtain ⟨s,hs⟩ := cuts c
  have h : 0 ∈ opts (stem c g) s := option_stem.mpr (.inl ⟨rfl,hs⟩)
  simp [e,empty_options] at h

lemma root_cut (c : Hue) (g : ℕ) (s : Bool) :
    0 ∈ opts (stem c g) s ↔ permits c s := by
  simp [option_stem,stem_ne]

lemma option_strip : x ∈ opts (strip g) s ↔
    ∃ u ∈ opts g s, u ≠ 0 ∧ strip u = x := by
  rw [strip,options_make]
  simp only [mem_image,mem_attach,true_and,Subtype.exists,mem_erase]
  grind

lemma strip_stem (c : Hue) (g : ℕ) : strip (stem c g) = g := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    apply code_ext
    intro s
    ext x
    rw [option_strip]
    constructor
    · rintro ⟨u,hu,hn,rfl⟩
      rcases option_stem.mp hu with ⟨rfl,_⟩ | ⟨t,ht,rfl⟩
      · contradiction
      rw [ih _ (earlier ht)]
      exact ht
    · intro hx
      exact ⟨_, option_stem.mpr (.inr ⟨x,hx,rfl⟩), stem_ne, ih _ (earlier hx)⟩

lemma rooted_pattern (c : Hue) (g : ℕ) : RootPattern c (stem c g) := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    rw [RootPattern]
    refine ⟨root_cut c g,?_⟩
    intro s u hu hn
    rcases option_stem.mp hu with ⟨rfl,_⟩ | ⟨t,ht,rfl⟩
    · contradiction
    exact ih _ (earlier ht)

lemma restore (h : RootPattern c g) : stem c (strip g) = g := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    rw [RootPattern] at h
    apply code_ext
    intro s
    ext x
    rw [option_stem]
    constructor
    · rintro (⟨rfl,t⟩ | ⟨u,hu,rfl⟩)
      · exact (h.1 s).mpr t
      obtain ⟨t,ht,hn,rfl⟩ := option_strip.mp hu
      rw [ih _ (earlier ht) (h.2 s t ht hn)]
      exact ht
    · intro hx
      by_cases hn : x=0
      · subst x
        exact .inl ⟨rfl,(h.1 s).mp hx⟩
      · exact .inr ⟨_,option_strip.mpr ⟨x,hx,hn,rfl⟩, ih _ (earlier hx) (h.2 s x hx hn)⟩

lemma birthday_gt (h : x ∈ opts g s) : birth x < birth g := by
  rw [birth.eq_1 g]
  apply Nat.succ_le_iff.mp
  exact le_trans (le_sup (f:=fun t : {u // u ∈ opts g s} => birth t.val + 1)
    (mem_attach _ ⟨x,h⟩)) (Finset.le_sup (f:=fun s : Bool => (opts g s).attach.sup fun x => birth x.val + 1) (mem_univ s))

lemma birthday_le {m : ℕ} (h : ∀ s, ∀ x ∈ opts g s, birth x < m) : birth g ≤ m := by
  rw [birth]
  apply Finset.sup_le_iff.mpr
  intro s _
  apply Finset.sup_le_iff.mpr
  intro x _
  exact h s x.val x.property

end
end Bamboo379


namespace Bamboo379
open Finset OMA.S_mo_379807 Hue
open scoped Classical
noncomputable section

variable {s : Bool} {c d : Hue} {g h x y : ℕ}

lemma self_le (g : ℕ) : Below g g := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    rw [Below]
    constructor
    · intro x hx e
      rw [Below] at e
      exact e.1 x (by assumption) (ih _ (earlier hx))
    · intro x hx e
      rw [Below] at e
      exact e.2 x (by assumption) (ih _ (earlier hx))

lemma trans_le {g h x : ℕ} (a : Below g h) (b : Below h x) : Below g x := by
  rw [Below]
  constructor
  · intro u hu k
    have j := trans_le b k
    rw [Below] at a
    exact a.1 u hu j
  · intro v hv k
    have j := trans_le k a
    rw [Below] at b
    exact b.2 v hv j
termination_by g+h+x
decreasing_by
  · have := earlier hu
    omega
  · have := earlier hv
    omega

lemma nonpositive : Below (stem c g) 0 ↔ c=red := by
  rw [Below]
  constructor
  · intro h
    by_contra hn
    exact h.1 _ ((root_cut c g false).mpr hn) (self_le _)
  · rintro rfl
    constructor
    · intro u hu e
      rcases option_stem.mp hu with ⟨_,t⟩ | ⟨v,_,rfl⟩
      · exact t rfl
      rw [Below] at e
      exact e.2 0 ((root_cut red v true).mpr (by simp [permits])) (self_le 0)
    · simp [empty_options]

lemma nonnegative : Below 0 (stem c g) ↔ c=blue := by
  rw [Below]
  constructor
  · intro h
    by_contra hn
    exact h.2 _ ((root_cut c g true).mpr hn) (self_le _)
  · rintro rfl
    constructor
    · simp [empty_options]
    · intro u hu e
      rcases option_stem.mp hu with ⟨_,t⟩ | ⟨v,_,rfl⟩
      · exact t rfl
      rw [Below] at e
      exact e.1 0 ((root_cut blue v false).mpr (by simp [permits])) (self_le 0)

lemma ordered_out (hn : level d < level c) : ¬ Below (stem c g) (stem d h) := by
  intro hle
  rw [Below] at hle
  by_cases e : d=red
  · have q : c ≠ red := fun t => by simp [t,e] at hn
    exact hle.1 0 ((root_cut _ _ false).mpr q) (nonpositive.mpr e)
  · have q : d ≠ blue := by cases d <;> cases c <;> simp_all [level]
    have b : c=blue := by cases c <;> cases d <;> simp_all [level]
    exact hle.2 0 ((root_cut _ _ true).mpr q) (nonnegative.mpr b)

lemma ordered_in (hn : level c < level d) : Below (stem c g) (stem d h) := by
  rw [Below]
  constructor
  · intro u hu e
    rcases option_stem.mp hu with ⟨rfl,t⟩ | ⟨v,_,rfl⟩
    · obtain rfl := nonpositive.mp e
      cases c <;> simp [level] at hn
    · exact ordered_out hn e
  · intro u hu e
    rcases option_stem.mp hu with ⟨rfl,t⟩ | ⟨v,_,rfl⟩
    · obtain rfl := nonnegative.mp e
      cases d <;> simp [level] at hn
    · exact ordered_out hn e

lemma same_stem (c : Hue) (g h : ℕ) : Below (stem c g) (stem c h) ↔ Below g h := by
  rw [Below, Below.eq_1 g h]
  constructor
  · intro k
    constructor
    · intro u hu e
      exact k.1 _ (option_stem.mpr (.inr ⟨u,hu,rfl⟩)) ((same_stem c h u).mpr e)
    · intro v hv e
      exact k.2 _ (option_stem.mpr (.inr ⟨v,hv,rfl⟩)) ((same_stem c v g).mpr e)
  · intro k
    constructor
    · intro x hx e
      rcases option_stem.mp hx with ⟨rfl,t⟩ | ⟨u,hu,rfl⟩
      · exact t (nonpositive.mp e)
      exact k.1 u hu ((same_stem c h u).mp e)
    · intro x hx e
      rcases option_stem.mp hx with ⟨rfl,t⟩ | ⟨v,hv,rfl⟩
      · exact t (nonnegative.mp e)
      exact k.2 v hv ((same_stem c v g).mp e)
termination_by g+h
decreasing_by all_goals first | (have := earlier hu; omega) | (have := earlier hv; omega)

lemma stem_order (c d : Hue) (g h : ℕ) : Below (stem c g) (stem d h) ↔
    if c=d then Below g h else level c < level d := by
  by_cases e : c=d
  · subst d
    simpa using same_stem c g h
  rw [if_neg e]
  have ne : level c ≠ level d := by cases c <;> cases d <;> simp_all [level]
  exact ⟨fun q => lt_of_not_ge fun k => ordered_out (lt_of_le_of_ne k (Ne.symm ne)) q,
    fun q => ordered_in q⟩

lemma lex_rule (w v : List Hue) : Below (stalk w) (stalk v) ↔ lex w v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact iff_of_true (self_le _) trivial
    | cons d v => exact nonnegative
  | cons c w ih =>
    cases v with
    | nil => exact nonpositive
    | cons d v => simp only [stalk,lex,stem_order,ih]

lemma same_word (w v : List Hue) : EqualValue (stalk w) (stalk v) ↔ w=v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact iff_of_true ⟨self_le _,self_le _⟩ rfl
    | cons d v => cases d <;> simp [EqualValue,lex_rule,lex]
  | cons c w ih =>
    cases v with
    | nil => cases c <;> simp [EqualValue,lex_rule,lex]
    | cons d v =>
      by_cases h : c=d
      · subst d
        simpa [EqualValue,stalk,same_stem] using ih v
      · simp [EqualValue,lex_rule,lex,h,Ne.symm h]
        omega

end
end Bamboo379


namespace Bamboo379
open Finset OMA.S_mo_379807 Hue
open scoped Classical
noncomputable section

variable {s : Bool} {c d : Hue} {g h x y : ℕ}

/-- The last edge changes precisely the indicated move sets by one new form. -/
lemma add_top (w : List Hue) (c : Hue) (s : Bool) (x : ℕ) :
    x ∈ opts (stalk (w++[c])) s ↔
      (x=stalk w ∧ permits c s) ∨ x ∈ opts (stalk w) s := by
  induction w generalizing x with
  | nil =>
    simp [stalk,empty_options,option_stem]
  | cons a w ih =>
    rw [List.cons_append,stalk,stalk,option_stem,option_stem]
    constructor
    · rintro (h | ⟨u,hu,rfl⟩)
      · exact .inr (.inl h)
      rcases (ih _).mp hu with ⟨rfl,t⟩ | t
      · exact .inl ⟨rfl,t⟩
      · exact .inr (.inr ⟨_,t,rfl⟩)
    · rintro (⟨rfl,t⟩ | h | ⟨u,hu,rfl⟩)
      · exact .inr ⟨_,(ih _).mpr (.inl ⟨rfl,t⟩),rfl⟩
      · exact .inl h
      · exact .inr ⟨_,(ih _).mpr (.inr hu),rfl⟩

lemma exact_stalk (w : List Hue) : ChainForm (stalk w) := by
  induction w using List.reverseRecOn with
  | nil => rw [ChainForm]; exact .inl rfl
  | append_singleton w c ih =>
    obtain ⟨s,hs⟩ := cuts c
    have it := (add_top w c s (stalk w)).mpr (.inl ⟨rfl,hs⟩)
    rw [ChainForm]
    refine .inr ⟨⟨_,earlier it⟩,⟨s,it⟩,?_,ih⟩
    intro r
    ext j
    simp only [mem_erase,add_top]
    constructor
    · rintro ⟨hn,⟨t,_⟩ | h⟩
      · contradiction
      · exact h
    · exact fun h => ⟨ne_of_lt (earlier h),.inr h⟩

lemma identify_hue {p : Bool → Prop} (h : ∃ s, p s) :
    ∃ c, ∀ s, p s ↔ permits c s := by
  by_cases a : p false <;> by_cases b : p true
  · exact ⟨green, by intro s; cases s <;> simp [permits,a,b]⟩
  · exact ⟨blue, by intro s; cases s <;> simp [permits,a,b]⟩
  · exact ⟨red, by intro s; cases s <;> simp [permits,a,b]⟩
  · obtain ⟨s,hs⟩ := h
    cases s <;> contradiction

lemma exact_inverse (g : ℕ) : (∃ w, stalk w = g) ↔ ChainForm g := by
  constructor
  · rintro ⟨w,rfl⟩
    exact exact_stalk w
  · induction g using Nat.strong_induction_on with
    | h g ih =>
      rw [ChainForm]
      rintro (rfl | ⟨u,has,shape,tail⟩)
      · exact ⟨[], rfl⟩
      obtain ⟨w,hw⟩ := ih u u.isLt tail
      obtain ⟨c,hc⟩ := identify_hue has
      refine ⟨w++[c],code_ext ?_⟩
      intro s
      ext x
      rw [add_top,hw, ← hc, ← shape, mem_erase]
      by_cases e : x = u.val <;> simp [e]

end
end Bamboo379


namespace Bamboo379
open Finset OMA.S_mo_379807 Hue
open scoped Classical
noncomputable section

variable {s : Bool} {c : Hue} {g h x y : ℕ}

def faces (s : Bool) (g h : ℕ) : Prop := if s then Below h g else Below g h

lemma challenge (s : Bool) (g h : ℕ) :
    faces s g h ↔ (∀ u ∈ opts g s, ¬ faces s h u) ∧
                   (∀ v ∈ opts h (!s), ¬ faces s v g) := by
  cases s
  · exact Below.eq_1 g h |>.to_iff
  · change Below h g ↔ (∀ u ∈ opts g true, ¬ Below u h) ∧ (∀ v ∈ opts h false, ¬ Below g v)
    rw [Below]
    exact and_comm

lemma refl_f (s : Bool) (g : ℕ) : faces s g g := by
  cases s <;> exact self_le g

lemma comp_f (a : faces s g h) (b : faces s h x) : faces s g x := by
  cases s
  · exact trans_le a b
  · exact trans_le b a

lemma mate (a : faces s g h) (b : faces s h g) : EqualValue g h := by
  cases s
  · exact ⟨a,b⟩
  · exact ⟨b,a⟩

lemma witness (k : ¬ faces s g h) :
    (∃ u ∈ opts g s, faces s h u) ∨ (∃ v ∈ opts h (!s), faces s v g) := by
  by_contra neg
  apply k
  exact (challenge s g h).mpr ⟨fun u hu t => neg (.inl ⟨u,hu,t⟩),
    fun v hv t => neg (.inr ⟨v,hv,t⟩)⟩

/-- A move to U added on top of X's other options is forced in value.
Following a reversible reply reduces the birthday, and ultimately a
representative of U has to occur strictly below the comparison game. -/
lemma forced (s : Bool) (X U : ℕ)
    (same : ∀ x ∈ opts X s, x = U ∨ x ∈ opts U s)
    (back : ∀ x ∈ opts U (!s), x ∈ opts X (!s))
    (g : ℕ) (low : faces s g X) (bound : ¬ faces s g U) :
    ∃ y, EqualValue y U ∧ birth y < birth g := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    have a := (challenge s g X).mp low
    rcases witness bound with ⟨u,hu,t⟩ | ⟨v,hv,t⟩
    · rcases witness (a.1 u hu) with ⟨x,hx,k⟩ | ⟨x,hx,k⟩
      · rcases same x hx with rfl | m
        · exact ⟨u,mate k t,birthday_gt hu⟩
        exact False.elim (((challenge s U u).mp t).1 x m k)
      · have e : ¬ faces s x U := fun e =>
          ((challenge s U u).mp t).2 x hx e
        obtain ⟨y,hy,d⟩ := ih x ((earlier hx).trans (earlier hu)) k e
        exact ⟨y,hy,d.trans ((birthday_gt hx).trans (birthday_gt hu))⟩
    · exact False.elim (a.2 v (back v hv) t)

lemma birth_bound (w : List Hue) (g : ℕ) (h : EqualValue g (stalk w)) :
    w.length ≤ birth g := by
  induction w using List.reverseRecOn generalizing g with
  | nil => simp
  | append_singleton w c ih =>
    obtain ⟨s,t⟩ := cuts c
    let X := stalk (w++[c])
    let U := stalk w
    have low : faces s g X := by cases s; exact h.1; exact h.2
    have high : faces s X g := by cases s; exact h.2; exact h.1
    have bound : ¬ faces s g U := by
      intro e
      have mul := comp_f high e
      have m : U ∈ opts X s := (add_top w c s U).mpr (.inl ⟨rfl,t⟩)
      exact ((challenge s X U).mp mul).1 _ m (refl_f _ _)
    obtain ⟨y,hy,d⟩ := forced s X U
      (fun x hx => ((add_top w c s x).mp hx).imp And.left id)
      (fun x hx => (add_top w c _ x).mpr (.inr hx)) g low bound
    have j := ih y hy
    simpa using Nat.succ_le_of_lt (j.trans_lt d)

end
end Bamboo379


namespace Bamboo379
open Finset OMA.S_mo_379807 Hue
open scoped Classical
noncomputable section

variable {n : ℕ} {u v : Fin n → Vertex n} {A : Finset (Fin n)}

def unitVec : Vertex n → Vec n
  | none => 0
  | some j => Pi.single j 1

lemma unit_range (x : Vertex n) : channel (unitVec x) := by
  cases x with
  | none => exact .inl rfl
  | some j => exact .inr ⟨j,rfl⟩

lemma unit_lift {a : Vec n} (h : channel a) : ∃ y, unitVec (n:=n) y = a := by
  rcases h with t | ⟨i,t⟩
  · exact ⟨none, t.symm⟩
  · exact ⟨some i, t.symm⟩

def outside (u v : Fin n → Vertex n) (A : Finset (Fin n)) :=
  univ.filter (fun i => ¬ connected u v A (some i))

lemma indicator (u v : Fin n → Vertex n) (A : Finset (Fin n)) (z : Vertex n) :
    ∑ i ∈ outside u v A, unitVec z i = if connected u v A z then 0 else 1 := by
  cases z with
  | none =>
    have t : connected u v A none := fun _ h _ => h
    simp [unitVec,t]
  | some j =>
    by_cases h : connected u v A (some j) <;>
      simp [unitVec,Pi.single_apply,outside,h]

lemma along {j : Fin n} (hj : j ∈ A) :
    connected u v A (u j) ↔ connected u v A (v j) :=
  ⟨fun t P h e => (e j hj).mp (t P h e), fun t P h e => (e j hj).mpr (t P h e)⟩

lemma column_test (u v : Fin n → Vertex n) (A : Finset (Fin n)) (z : Vertex n) :
    connected u v A z ↔
    unitVec z ∈ Submodule.span ℚ ((fun j => unitVec (u j) - unitVec (v j)) '' (↑A : Set (Fin n))) := by
  let S := (fun j => unitVec (u j) - unitVec (v j)) '' (↑A : Set (Fin n))
  let W := Submodule.span ℚ S
  constructor
  · intro h
    apply h (fun x => unitVec x ∈ W) (Submodule.zero_mem W)
    intro i hi
    have m : unitVec (u i) - unitVec (v i) ∈ W := Submodule.subset_span ⟨i,hi,rfl⟩
    constructor
    · intro t
      simpa using W.sub_mem t m
    · intro t
      simpa using W.add_mem m t
  · intro h
    by_contra hn
    have zero (x : Vec n) (hx : x ∈ W) : ∑ i ∈ outside u v A, x i = 0 := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j,hj,rfl⟩ := hx
        simp only [Pi.sub_apply, sum_sub_distrib, indicator, along (u:=u) (v:=v) (A:=A) hj, sub_self]
      | zero => simp
      | add x y _ _ hx hy => simp [sum_add_distrib,hx,hy]
      | smul a x _ hx => simp [← mul_sum,hx]
    have t := zero (unitVec z) h
    simp only [indicator, if_neg hn] at t
    exact one_ne_zero t

lemma live_columns (u v : Fin n → Vertex n) :
    active u v = enabled (unitVec ∘ u) (unitVec ∘ v) := by
  funext A i
  exact propext (column_test u v A (u i))

end
end Bamboo379


namespace Bamboo379
open Finset OMA.S_mo_379807 Hue
open scoped Classical
noncomputable section

variable {n : ℕ} {u v : Fin n → Vertex n} {A B : Finset (Fin n)}
  {c : Fin n → Hue} {live : Finset (Fin n) → Fin n → Prop}

def full (u v : Fin n → Vertex n) (A : Finset (Fin n)) :=
  ∀ i ∈ A, active u v A i

lemma forwards (x : Vertex n) (h : B ⊆ A) (t : connected u v B x) :
    connected u v A x := fun P root edge => t P root (fun i hi => edge i (h hi))

lemma outside_index (h : A.card > B.card) : ∃ i ∈ A, i ∉ B := by
  by_contra! t
  exact (not_le_of_gt h) (card_le_card (show A ⊆ B from fun i hi => t i hi))

/-- A partial rooted network grows by one retained edge, including
when the omitted edges are all parallel or loops. -/
lemma grow_one (a : full u v A) (b : full u v B) (lt : B.card < A.card) :
    ∃ i ∈ A, i ∉ B ∧ full u v (insert i B) := by
  have next : ∃ i ∈ A, i ∉ B ∧ (connected u v B (u i) ∨ connected u v B (v i)) := by
    by_contra! neg
    obtain ⟨i,hi,no⟩ := outside_index lt
    have k : connected u v B (u i) := by
      apply a i hi (connected u v B) (fun _ h _ => h)
      intro j hj
      by_cases t : j ∈ B
      · exact along t
      · exact iff_of_false (neg j hj t).1 (neg j hj t).2
    exact (neg i hi no).1 k
  obtain ⟨i,hi,hb,t⟩ := next
  refine ⟨i,hi,hb,?_⟩
  intro j hj
  have sub := subset_insert i B
  rcases mem_insert.mp hj with rfl|o
  · rcases t with h|h
    · exact forwards _ sub h
    · exact (along (u:=u) (v:=v) (mem_insert_self _ _)).mpr (forwards _ sub h)
  · exact forwards _ sub (b _ o)

lemma grow (h : full u v A) (m : ℕ) (le : m ≤ A.card) :
    ∃ B ⊆ A, B.card = m ∧ full u v B := by
  induction m with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp [full]⟩
  | succ m ih =>
    obtain ⟨B,sub,k,b⟩ := ih (by omega)
    obtain ⟨i,hi,hb,t⟩ := grow_one h b (by omega)
    exact ⟨insert i B,insert_subset hi sub,by rw [card_insert_of_notMem hb,k],t⟩

lemma shave (h : full u v A) (p : 0 < A.card) :
    ∃ i ∈ A, full u v (A.erase i) := by
  obtain ⟨B,sub,k,b⟩ := grow h (A.card-1) (by omega)
  obtain ⟨i,hi,hb⟩ := outside_index (B:=B) (A:=A) (by omega)
  have same : B = A.erase i := eq_of_subset_of_card_le (subset_erase.mpr ⟨sub,hb⟩)
    (by rw [card_erase_of_mem hi, k])
  exact ⟨i,hi,same ▸ b⟩

lemma option_play {s : Bool} {x : ℕ} :
    x ∈ opts (play c live A) s ↔
      ∃ i ∈ A, live A i ∧ permits (c i) s ∧ play c live (A.erase i) = x := by
  rw [play, options_make]
  simp only [mem_image, mem_attach, true_and, Subtype.exists, mem_filter]
  grind

lemma age_le (c : Fin n → Hue) (live : Finset (Fin n) → Fin n → Prop) (A : Finset (Fin n)) :
    birth (play c live A) ≤ A.card := by
  apply birthday_le
  intro s x hx
  obtain ⟨i,hi,_,_,rfl⟩ := option_play.mp hx
  exact (age_le c live (A.erase i)).trans_lt (card_erase_lt_of_mem hi)
termination_by A.card
decreasing_by exact card_erase_lt_of_mem hi

lemma age_full (c : Fin n → Hue) (A : Finset (Fin n)) (h : full u v A) :
    birth (play c (active u v) A) = A.card := by
  apply le_antisymm (age_le _ _ _)
  by_cases p : 0 < A.card
  · obtain ⟨i,hi,k⟩ := shave h p
    obtain ⟨s,hs⟩ := cuts (c i)
    have t : play c (active u v) (A.erase i) ∈ opts (play c (active u v) A) s :=
      option_play.mpr ⟨i,hi,h i hi,hs,rfl⟩
    have b := birthday_gt t
    rw [age_full c _ k, card_erase_of_mem hi] at b
    omega
  · omega
termination_by A.card
decreasing_by exact card_erase_lt_of_mem hi

end
end Bamboo379


namespace Bamboo379
open Finset OMA.S_mo_379807 Hue
open scoped Classical
noncomputable section

variable {s : Bool} {g h t x y u : ℕ}

def Small (g : ℕ) := ∀ y, EqualValue y g → g ≤ y

lemma value_self (g : ℕ) : EqualValue g g := ⟨self_le _,self_le _⟩

lemma converse (p : EqualValue g h) : EqualValue h g := ⟨p.2,p.1⟩

lemma transit (p : EqualValue g h) (q : EqualValue h t) : EqualValue g t :=
  ⟨trans_le p.1 q.1, trans_le q.2 p.2⟩

lemma face_of_same (s : Bool) (p : EqualValue g h) : faces s g h := by
  cases s; exact p.1; exact p.2

lemma least_same (g : ℕ) : EqualValue (least g) g := by
  unfold least
  rcases Nat.find_spec (show ∃ x, x = g ∨ EqualValue x g from ⟨g, Or.inl rfl⟩) with e|e
  · rw [e]; exact value_self _
  · exact e

lemma least_small (g : ℕ) : Small (least g) := by
  intro y e
  exact Nat.find_min' _ (Or.inr (transit e (least_same g)))

lemma beyond (p : u ∈ opts g s) : ¬ faces s g u :=
  ((challenge s g g).mp (refl_f _ _)).1 _ p

lemma opposite (p : u ∈ opts g (!s)) : ¬ faces s u g :=
  ((challenge s g g).mp (refl_f _ _)).2 _ p

def edit (g : ℕ) (s : Bool) (u : ℕ) (A : Finset ℕ) :=
  make fun b => if b=s then (opts g s).erase u ∪ A else opts g b

lemma changed (g u : ℕ) (s : Bool) (A : Finset ℕ) :
    opts (edit g s u A) s = (opts g s).erase u ∪ A := by simp [edit, options_make]

lemma unchanged (g u : ℕ) (s : Bool) (A : Finset ℕ) :
    opts (edit g s u A) (!s) = opts g (!s) := by cases s <;> simp [edit, options_make]

lemma mask_decrease {A B : Finset ℕ} (p : u ∈ B) (q : ∀ y ∈ A, y < u) :
    equivBitIndices.symm (B.erase u ∪ A) < equivBitIndices.symm B := by
  rw [equivBitIndices_symm_apply, equivBitIndices_symm_apply,
    geomSum_lt_geomSum_iff_toColex_lt_toColex le_rfl, Colex.toColex_lt_toColex_iff_exists_forall_lt]
  refine ⟨u,p,?_,?_⟩
  · intro m
    rcases mem_union.mp m with k|k
    · exact (mem_erase.mp k).1 rfl
    · exact (lt_irrefl _) (q _ k)
  · intro y hy h
    rcases mem_union.mp hy with k|k
    · exact False.elim (h (mem_of_mem_erase k))
    · exact q y k

lemma strictly_smaller {A : Finset ℕ} (p : u ∈ opts g s) (q : ∀ y ∈ A, y < u) :
    edit g s u A < g := by
  have code : make (opts g) = g := code_ext (options_make _)
  have lt := mask_decrease p q
  calc
    _ < make (opts g) := by
      unfold edit make
      cases s
      · simpa only [Bool.true_eq_false,↓reduceIte] using
          Nat.pair_lt_pair_left (equivBitIndices.symm (opts g true)) lt
      · simpa only [Bool.false_eq_true,↓reduceIte] using
          Nat.pair_lt_pair_right (equivBitIndices.symm (opts g false)) lt
    _ = _ := code

lemma protect (t : opts g (!s) = opts h (!s)) (e : ∀ x ∈ opts g s, ¬ faces s h x) :
    faces s g h := by
  refine (challenge _ _ _).mpr ⟨e,?_⟩
  intro x hx
  rw [← t] at hx
  exact opposite hx

lemma replacement {A : Finset ℕ} (_old : u ∈ opts g s)
    (dom : ∀ y ∈ A, ∃ z ∈ opts g s, faces s y z)
    (save : ∃ y ∈ (opts g s).erase u ∪ A, faces s u y) :
    EqualValue (edit g s u A) g := by
  apply mate (s:=s)
  · apply protect (unchanged _ _ _ _)
    rw [changed]
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact beyond (mem_of_mem_erase h)
    · obtain ⟨z,hz,k⟩ := dom x h
      exact fun i => beyond hz (comp_f i k)
  · apply protect (unchanged _ _ _ _).symm
    intro x hx
    by_cases t : x=u
    · subst x
      obtain ⟨z,hz,k⟩ := save
      rw [← changed] at hz
      exact fun i => beyond hz (comp_f i k)
    · apply beyond
      rw [changed]
      exact mem_union_left _ (mem_erase.mpr ⟨t,hx⟩)

lemma small_child (a : Small g) (p : u ∈ opts g s) : Small u := by
  intro y h
  by_contra! lt
  have m : EqualValue (edit g s u {y}) g := by
    refine replacement p ?_ ⟨y,mem_union_right _ (mem_singleton_self _),face_of_same _ (converse h)⟩
    intro z hz
    obtain rfl := mem_singleton.mp hz
    exact ⟨u,p,face_of_same _ h⟩
  exact (not_le_of_gt (strictly_smaller p (by simpa using lt))) (a _ m)

lemma antichain (a : Small g) (p : u ∈ opts g s) (q : y ∈ opts g s)
    (lt : faces s u y) : u=y := by
  by_contra ne
  have k := replacement (A:=∅) p (by simp)
    ⟨y,mem_union_left _ (mem_erase.mpr ⟨Ne.symm ne,q⟩),lt⟩
  exact (not_le_of_gt (strictly_smaller (A:=∅) p (by simp))) (a _ k)

end
end Bamboo379


namespace Bamboo379
open Finset OMA.S_mo_379807 Hue
open scoped Classical
noncomputable section

variable {s : Bool} {g h t x y u : ℕ} {c : Hue}

/-- Bypass a reversible option by the options of its reply.
All inserted codes are smaller than the removed one. -/
lemma irreversible (a : Small g) (p : u ∈ opts g s) (q : y ∈ opts u (!s)) :
    ¬ faces s y g := by
  intro h
  let v := edit g s u (opts y s)
  have e : opts v (!s) = opts g (!s) := unchanged _ _ _ _
  have b : opts v s = (opts g s).erase u ∪ opts y s := changed _ _ _ _
  have l : faces s v g := by
    apply protect e
    intro z hz
    rw [b] at hz
    rcases mem_union.mp hz with m|m
    · exact beyond (mem_of_mem_erase m)
    · exact fun k => beyond m (comp_f h k)
  have t : faces s y v := by
    apply (challenge s y v).mpr
    constructor
    · intro z hz
      apply beyond
      rw [b]
      exact mem_union_right _ hz
    · intro z hz
      rw [e] at hz
      exact ((challenge s y g).mp h).2 _ hz
  have r : faces s g v := by
    apply protect e.symm
    intro z hz
    by_cases m : z=u
    · subst z
      exact fun k => ((challenge s v u).mp k).2 _ q t
    apply beyond
    rw [b]
    exact mem_union_left _ (mem_erase.mpr ⟨m,hz⟩)
  have tlt : v < g := strictly_smaller p (fun _ hz => (earlier hz).trans (earlier q))
  exact (not_le_of_gt tlt) (a _ (mate l r))

def family (c : Hue) (x : ℕ) := x=0 ∨ ∃ h, x = stem c h

lemma heredity (a : family c x) (p : y ∈ opts x s) : family c y := by
  rcases a with rfl | ⟨h,rfl⟩
  · simp [empty_options] at p
  rcases option_stem.mp p with ⟨rfl,_⟩ | ⟨u,_,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨u,rfl⟩

/-- Every option of a least form matches a follower on the other side.
The extra two hypotheses are maintained when following reversible replies. -/
lemma match_option (a : Small g) (p : u ∈ opts g s) (t : ℕ)
    (k : family c t) (l : faces s t g) (r : ¬ faces s t u) :
    ∃ z, family c z ∧ EqualValue u z := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases witness r with ⟨y,hy,low⟩ | ⟨y,hy,low⟩
    · have e := ((challenge s t g).mp l).1 _ hy
      rcases witness e with ⟨x,hx,up⟩ | ⟨x,hx,up⟩
      · have z := antichain a p hx (comp_f low up)
        subst x
        exact ⟨y,heredity k hy,mate low up⟩
      · have un : ¬ faces s x u := ((challenge s u y).mp low).2 x hx
        exact ih x ((earlier hx).trans (earlier hy)) (heredity (heredity k hy) hx) up un
    · exact False.elim (irreversible a p hy (comp_f low l))

lemma least_profile (a : Small g) (eq : EqualValue g (stem c h)) : Profile c g := by
  induction g using Nat.strong_induction_on generalizing h with
  | h g ih =>
    rw [Profile]
    refine ⟨?_,?_,?_⟩
    · exact ⟨fun t => nonpositive.mp (trans_le eq.2 t),
        fun t => trans_le eq.1 (nonpositive.mpr t)⟩
    · exact ⟨fun t => nonnegative.mp (trans_le t eq.1),
        fun t => trans_le (nonnegative.mpr t) eq.2⟩
    intro s u hu hn
    have k := face_of_same s (converse eq)
    have l := face_of_same s eq
    obtain ⟨z,hz,j⟩ := match_option a hu (stem c h)
      (show family c _ from .inr ⟨h,rfl⟩) k ((challenge _ _ _).mp l |>.1 _ hu)
    have b := small_child a hu
    rcases hz with rfl | ⟨y,rfl⟩
    · exact False.elim (hn (Nat.eq_zero_of_le_zero (b 0 (converse j))))
    exact ih u (earlier hu) b j

end
end Bamboo379


namespace Bamboo379
open Finset OMA.S_mo_379807 Hue
open scoped Classical
noncomputable section

variable {g t : ℕ} {c : Hue}

/-- Once all nonzero followers have the root's sign profile, restoring
the missing zero cuts changes no comparison, even if some were dominated. -/
lemma unfold_profile (a : Profile c g) : EqualValue g (stem c (strip g)) := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    rw [Profile] at a
    let h := stem c (strip g)
    have sign₁ (s : Bool) : faces s h 0 ↔ faces s g 0 := by
      cases s
      · exact nonpositive.trans a.1.symm
      · exact nonnegative.trans a.2.1.symm
    have sign₂ (s : Bool) : faces s 0 g ↔ faces s 0 h := by
      cases s
      · exact a.2.1.trans nonnegative.symm
      · exact a.1.trans nonpositive.symm
    have both (s : Bool) : faces s g h := by
      apply (challenge s g h).mpr
      constructor
      · intro u hu k
        by_cases e : u=0
        · subst u
          exact beyond hu ((sign₁ s).mp k)
        have j := ih u (earlier hu) (a.2.2 s u hu e)
        have p : stem c (strip u) ∈ opts h s :=
          option_stem.mpr (.inr ⟨_,option_strip.mpr ⟨u,hu,e,rfl⟩,rfl⟩)
        exact beyond p (comp_f k (face_of_same s j))
      · intro v hv k
        rcases option_stem.mp hv with ⟨rfl,m⟩ | ⟨z,hz,rfl⟩
        · exact opposite hv ((sign₂ s).mp k)
        obtain ⟨u,hu,e,rfl⟩ := option_strip.mp hz
        have j := ih u (earlier hu) (a.2.2 _ u hu e)
        exact opposite hu (comp_f (face_of_same s j) k)
    exact ⟨both false,both true⟩

lemma profile_test (g : ℕ) (c : Hue) :
    (∃ h, EqualValue g (stem c h)) ↔ Profile c (least g) := by
  constructor
  · rintro ⟨h,e⟩
    exact least_profile (least_small g) (transit (least_same g) e)
  · intro h
    exact ⟨_,transit (converse (least_same g)) (unfold_profile h)⟩

lemma body_test (e : EqualValue g (stem c t)) :
    EqualValue (strip (least g)) t := by
  have a := unfold_profile ((profile_test g c).mp ⟨t,e⟩)
  have b := transit (converse a) (transit (least_same g) e)
  exact ⟨(same_stem c _ _).mp b.1,(same_stem c _ _).mp b.2⟩

end
end Bamboo379


namespace Bamboo379
open Finset OMA.S_mo_379807 Hue
open scoped Classical
noncomputable section

lemma represent {n t : ℕ} (e : Spectrum n t) :
    ∃ (c : Fin n → Hue) (u v : Fin n → Vertex n),
      full u v univ ∧ play c (active u v) univ = t := by
  obtain ⟨c,a,b,h,l,g⟩ := e
  choose u hu using fun i => unit_lift (h i).1
  choose v hv using fun i => unit_lift (h i).2
  have j : active u v = enabled a b := by
    rw [live_columns,show unitVec ∘ u = a from funext hu,
      show unitVec ∘ v = b from funext hv]
  exact ⟨c,u,v,fun i _ => j.symm ▸ l i,by rw [j,g]⟩

lemma age_spectrum (n t : ℕ) (e : Spectrum n t) : birth t = n := by
  obtain ⟨c,u,v,h,rfl⟩ := represent e
  rw [age_full _ _ h, card_univ,Fintype.card_fin]

lemma rooted_matrix (g : ℕ) : Rooted g ↔
    ∃ (a : Hue) (n t : ℕ), Spectrum n t ∧ g=stem a t := by
  constructor
  · rintro ⟨n,c,u,v,a,h,rfl⟩
    rw [live_columns] at *
    exact ⟨a,n,_,⟨c,unitVec ∘ u,unitVec ∘ v,
      fun _ => ⟨unit_range _,unit_range _⟩, h, rfl⟩,rfl⟩
  · rintro ⟨a,n,t,h,rfl⟩
    obtain ⟨c,u,v,p,rfl⟩ := represent h
    exact ⟨n,c,u,v,a,fun i => p i (mem_univ _),rfl⟩

lemma raw_test (g : ℕ) :
    Rooted g ↔ (∃ a, RootPattern a g) ∧ Spectrum (birth (strip g)) (strip g) := by
  rw [rooted_matrix]
  constructor
  · rintro ⟨a,n,t,h,rfl⟩
    rw [strip_stem,age_spectrum n t h]
    exact ⟨⟨_,rooted_pattern _ _⟩,h⟩
  · rintro ⟨⟨a,h⟩,p⟩
    exact ⟨a,_,_,p,(restore h).symm⟩

lemma value_test (g : ℕ) : (∃ x, Rooted x ∧ EqualValue g x) ↔
    (∃ a, Profile a (least g)) ∧
      ∃ n t, Spectrum n t ∧ EqualValue (strip (least g)) t := by
  constructor
  · rintro ⟨x,h,e⟩
    obtain ⟨a,n,t,p,rfl⟩ := (rooted_matrix _).mp h
    exact ⟨⟨a,(profile_test _ _).mp ⟨_,e⟩⟩,n,t,p,body_test e⟩
  · rintro ⟨⟨a,h⟩,n,t,p,j⟩
    refine ⟨stem a t, (rooted_matrix _).mpr ⟨a,n,t,p,rfl⟩, ?_⟩
    exact transit (transit (converse (least_same g)) (unfold_profile h))
      ⟨(same_stem a _ _).mpr j.1,(same_stem a _ _).mpr j.2⟩

end
end Bamboo379

open OMA.S_mo_379807 Bamboo379

theorem OMA.solution : type_of% @OMA.S_mo_379807.main := by
  refine ⟨stem_order,fun u v => ⟨lex_rule u v,same_word u v⟩,exact_inverse,
    birth_bound,?_,age_spectrum,raw_test,profile_test,value_test⟩
  intro g
  exact ⟨fun ⟨w,h⟩ => ⟨w,birth_bound w g h,h⟩,
    fun ⟨w,_,h⟩ => ⟨w,h⟩⟩
