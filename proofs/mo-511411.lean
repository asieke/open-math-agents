import OMAStatements.S_mo_511411

namespace OMA.Mo511411

open SimpleGraph

abbrev Point := Fin 6
abbrev Pair := {s : Finset Point // s.card = 2}
abbrev V := ℤ × Pair

def pair (a b : Point) (h : a ≠ b) : Pair :=
  ⟨{a, b}, by simp [h]⟩

def base : Pair := pair 0 1 (by decide)

def other : Pair := pair 0 2 (by decide)

theorem base_ne_other : base ≠ other := by decide

def inside (a b : Pair) : Prop :=
  a ≠ b ∧ (a.val ∩ b.val).Nonempty

instance (a b : Pair) : Decidable (inside a b) := by
  unfold inside
  infer_instance

theorem inside_comm (a b : Pair) : inside a b ↔ inside b a := by
  simp only [inside, ne_comm, Finset.inter_comm]

theorem pair_card : Fintype.card Pair = 15 := by decide +kernel

theorem inside_card : ∀ a : Pair, (Finset.univ.filter (inside a)).card ≤ 8 := by
  decide +kernel

theorem inside_exists : ∀ a : Pair, ∃ b : Pair, inside a b := by decide +kernel

theorem pair_third : ∀ a b : Pair, ∃ c : Pair, a ≠ c ∧ b ≠ c := by decide +kernel

-- Each layer is the line graph of the complete graph on six points. Consecutive
-- layers have all cross edges except those joining identical labels.
def G : SimpleGraph V where
  Adj x y := (x.1 = y.1 ∧ inside x.2 y.2) ∨
    ((y.1 = x.1 + 1 ∨ x.1 = y.1 + 1) ∧ x.2 ≠ y.2)
  symm := ⟨by
    intro x y
    simp only [inside_comm x.2 y.2, eq_comm (a := x.1) (b := y.1),
      or_comm (a := y.1 = x.1 + 1), ne_comm (a := x.2)]
    exact id⟩
  loopless := ⟨by
    intro x
    simp [inside]⟩

instance (x y : V) : Decidable (G.Adj x y) := by
  change Decidable ((_ ∧ inside _ _) ∨ ((_ ∨ _) ∧ _))
  infer_instance

theorem adj_levels {x y : V} (h : G.Adj x y) :
    x.1 = y.1 ∨ y.1 = x.1 + 1 ∨ x.1 = y.1 + 1 :=
  h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

theorem cross_adj {i j : ℤ} {a b : Pair}
    (h : j = i + 1 ∨ i = j + 1) (hab : a ≠ b) : G.Adj (i,a) (j,b) :=
  Or.inr ⟨h, hab⟩

def nearFin (x : V) : Finset V :=
  ({x.1 - 1, x.1, x.1 + 1} : Finset ℤ) ×ˢ Finset.univ

theorem adj_mem_near {x z : V} (h : G.Adj x z) : z ∈ nearFin x := by
  have h' := adj_levels h
  simp only [nearFin, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_univ, and_true]
  omega

theorem locallyFinite (x : V) : (G.neighborSet x).Finite :=
  (nearFin x).finite_toSet.subset (fun _ h => adj_mem_near h)

def common (x y : V) : Finset V :=
  (nearFin x).filter (fun z => G.Adj x z ∧ G.Adj y z)

@[simp] theorem mem_common {x y z : V} :
    z ∈ common x y ↔ G.Adj x z ∧ G.Adj y z := by
  simp only [common, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨adj_mem_near h.1, h⟩⟩

def within (x : V) : Finset V :=
  ({x.1} : Finset ℤ) ×ˢ (Finset.univ.filter (inside x.2))

theorem card_within (x : V) : (within x).card ≤ 8 := by
  simpa [within, Finset.card_product] using inside_card x.2

theorem mem_within {x z : V} (h : G.Adj x z) (he : z.1 = x.1) : z ∈ within x := by
  simp only [within, Finset.mem_product, Finset.mem_singleton, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨he, ?_⟩
  rcases h with h | h
  · exact h.2
  · have := h.1
    omega

-- The common-neighbor count recovers the layers from the abstract graph.
theorem layer_common (x y : V) : x.1 = y.1 ↔ 17 ≤ (common x y).card := by
  constructor
  · intro h
    let layers : Finset ℤ := {x.1 - 1, x.1 + 1}
    let labels : Finset Pair := Finset.univ \ {x.2, y.2}
    have hc : labels.card + ({x.2, y.2} : Finset Pair).card = 15 := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
      exact pair_card
    have hc' : ({x.2, y.2} : Finset Pair).card ≤ 2 := Finset.card_le_two
    have hl : layers.card = 2 := by
      simp [layers, show x.1 - 1 ≠ x.1 + 1 by omega]
    have hs : layers ×ˢ labels ⊆ common x y := by
      intro z hz
      simp only [Finset.mem_product, layers, labels, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or,
        mem_common] at hz ⊢
      refine ⟨Or.inr ⟨?_, Ne.symm hz.2.1⟩, Or.inr ⟨?_, Ne.symm hz.2.2⟩⟩ <;> omega
    have hs' := Finset.card_le_card hs
    rw [Finset.card_product, hl] at hs'
    omega
  · intro h
    by_contra hn
    by_cases ha : y.1 = x.1 + 1 ∨ x.1 = y.1 + 1
    · have hs : common x y ⊆ within x ∪ within y := by
        intro z hz
        obtain ⟨hx, hy⟩ := mem_common.mp hz
        have hx' := adj_levels hx
        have hy' := adj_levels hy
        have he : z.1 = x.1 ∨ z.1 = y.1 := by omega
        exact Finset.mem_union.mpr (he.imp (mem_within hx) (mem_within hy))
      have hc := Finset.card_le_card hs
      have hu := Finset.card_union_le (within x) (within y)
      have hcx := card_within x
      have hcy := card_within y
      omega
    · have hnon : (common x y).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hnon
      obtain ⟨hwx, hwy⟩ := mem_common.mp hw
      have hwx' := adj_levels hwx
      have hwy' := adj_levels hwy
      have hs : common x y ⊆ ({w.1} : Finset ℤ) ×ˢ (Finset.univ : Finset Pair) := by
        intro z hz
        obtain ⟨hx, hy⟩ := mem_common.mp hz
        have hx' := adj_levels hx
        have hy' := adj_levels hy
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]
        omega
      have hc := Finset.card_le_card hs
      rw [Finset.card_product, Finset.card_singleton, Finset.card_univ, pair_card, one_mul] at hc
      omega

abbrev Aut := G ≃g G

theorem common_map (f : Aut) (x y : V) :
    (common x y).map f.toEquiv.toEmbedding = common (f x) (f y) := by
  ext z
  obtain ⟨w, rfl⟩ := f.surjective z
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_common]
  constructor
  · rintro ⟨v, ⟨hx, hy⟩, hv⟩
    obtain rfl := f.injective hv
    exact ⟨f.map_adj_iff.mpr hx, f.map_adj_iff.mpr hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨w, ⟨f.map_adj_iff.mp hx, f.map_adj_iff.mp hy⟩, rfl⟩

theorem same_layer (f : Aut) (x y : V) : (f x).1 = (f y).1 ↔ x.1 = y.1 := by
  rw [layer_common, layer_common, ← common_map f x y, Finset.card_map]

theorem near_walk {x y : V} (h : x.1 = y.1 ∨ y.1 = x.1 + 1 ∨ x.1 = y.1 + 1) :
    ∃ w : G.Walk x y, w.length ≤ 2 := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  rcases h with (h | h)
  · change i = j at h
    subst j
    obtain ⟨c, hac, hbc⟩ := pair_third a b
    have ha : G.Adj (i,a) (i+1,c) := cross_adj (Or.inl rfl) hac
    have hb : G.Adj (i,b) (i+1,c) := cross_adj (Or.inl rfl) hbc
    exact ⟨.cons ha (.cons hb.symm .nil), by simp⟩
  · by_cases hab : a = b
    · subst b
      obtain ⟨c, hc⟩ := inside_exists a
      have ha : G.Adj (i,a) (i,c) := Or.inl ⟨rfl, hc⟩
      have hb : G.Adj (i,c) (j,a) := cross_adj h (Ne.symm hc.1)
      exact ⟨.cons ha (.cons hb .nil), by simp⟩
    · exact ⟨.cons (cross_adj h hab) .nil, by simp⟩

theorem near_reachable {x y : V} (h : x.1 = y.1 ∨ y.1 = x.1 + 1 ∨ x.1 = y.1 + 1) :
    G.Reachable x y := (near_walk h).elim (fun w _ => ⟨w⟩)

theorem connected : G.Connected := by
  apply (connected_iff_exists_forall_reachable G).mpr
  refine ⟨(0, base), ?_⟩
  rintro ⟨i,a⟩
  have hi : G.Reachable (0,base) (i,base) := by
    induction i using Int.induction_on with
    | zero => exact .rfl
    | succ i ih => exact ih.trans (near_reachable (Or.inr (Or.inl rfl)))
    | pred i ih =>
      exact ih.trans (near_reachable (Or.inr (Or.inr (by change -(i : ℤ) = -(i : ℤ) - 1 + 1; omega))))
  exact hi.trans (near_reachable (Or.inl rfl))

theorem walk_bounds {x y : V} (w : G.Walk x y) :
    y.1 - x.1 ≤ (w.length : ℤ) ∧ x.1 - y.1 ≤ (w.length : ℤ) := by
  induction w with
  | nil => simp
  | cons ha w ih =>
    have h := adj_levels ha
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

def level (g : Aut) (i : ℤ) : ℤ := (g (i,base)).1

theorem fst_apply (g : Aut) (x : V) : (g x).1 = level g x.1 :=
  (same_layer g x (x.1,base)).mpr rfl

theorem level_inj (g : Aut) : Function.Injective (level g) := by
  intro i j hij
  exact (same_layer g (i,base) (j,base)).mp hij

theorem level_step (g : Aut) (i : ℤ) :
    level g (i+1) = level g i + 1 ∨ level g i = level g (i+1) + 1 := by
  have ha : G.Adj (i,base) (i+1,other) := cross_adj (Or.inl rfl) base_ne_other
  have hh := adj_levels (g.map_adj_iff.mpr ha)
  rw [fst_apply, fst_apply] at hh
  exact hh.resolve_left (fun h => by have := level_inj g h; omega)

theorem int_constant {α : Type} (f : ℤ → α) (hf : ∀ i, f (i+1) = f i) (i : ℤ) :
    f i = f 0 := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (hf n).trans ih
  | pred n ih =>
    have he : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by omega
    rw [← hf (-(n : ℤ) - 1), he]
    exact ih

theorem level_form (g : Aut) (h0 : level g 0 = 0) :
    (∀ i : ℤ, level g i = i) ∨ (∀ i : ℤ, level g i = -i) := by
  let d (i : ℤ) : ℤ := level g (i+1) - level g i
  have hd (i : ℤ) : d (i+1) = d i := by
    have h := level_step g i
    have h' := level_step g (i+1)
    have hn : level g (i+1+1) ≠ level g i :=
      fun he => by have := level_inj g he; omega
    dsimp [d]
    omega
  have hc := int_constant d hd
  have hsign : d 0 = 1 ∨ d 0 = -1 := by
    have hh := level_step g 0
    dsimp only [d]
    simp only [zero_add, h0] at hh ⊢
    omega
  rcases hsign with hs | hs
  · left
    have h (i : ℤ) : level g (i+1) - (i+1) = level g i - i := by
      have hh := (hc i).trans hs
      dsimp [d] at hh
      omega
    intro i
    have hi := int_constant (fun i => level g i - i) h i
    change _ = level g 0 - 0 at hi
    omega
  · right
    have h (i : ℤ) : level g (i+1) + (i+1) = level g i + i := by
      have hh := (hc i).trans hs
      dsimp [d] at hh
      omega
    intro i
    have hi := int_constant (fun i => level g i + i) h i
    change _ = level g 0 + 0 at hi
    omega

theorem level_mul (g h : Aut) (i : ℤ) : level (g*h) i = level g (level h i) := by
  change (g (h (i,base))).1 = _
  rw [fst_apply, fst_apply]

theorem level_inv_at (g : Aut) (i : ℤ) : level g⁻¹ (level g i) = i := by
  rw [← level_mul, inv_mul_cancel]
  rfl

theorem level_inv_fix {g : Aut} (h : ∀ i, level g i = i) (i : ℤ) :
    level g⁻¹ i = i := by
  simpa only [h] using level_inv_at g i

theorem level_inv_neg {g : Aut} (h : ∀ i : ℤ, level g i = -i) (i : ℤ) :
    level g⁻¹ i = -i := by
  simpa only [h, neg_neg] using level_inv_at g (-i)

def label (g : Aut) (a : Pair) : Pair := (g (0,a)).2

-- The missing cross edges identify equal labels in consecutive layers.
theorem snd_apply (g : Aut) (i : ℤ) (a : Pair) : (g (i,a)).2 = label g a := by
  refine int_constant (fun j : ℤ => (g (j,a)).2) ?_ i
  intro j
  by_contra hn
  have he : ¬ G.Adj (j+1,a) (j,a) := by
    change ¬ (((j+1 = j) ∧ inside a a) ∨ ((_ ∨ _) ∧ a ≠ a))
    simp [inside]
  apply he
  apply g.map_adj_iff.mp
  apply Or.inr
  exact ⟨by simpa only [fst_apply] using (level_step g j).elim Or.inr Or.inl, hn⟩

theorem apply_coord (g : Aut) (i : ℤ) (a : Pair) :
    g (i,a) = (level g i, label g a) :=
  Prod.ext (fst_apply g (i,a)) (snd_apply g i a)

theorem label_mul (g h : Aut) (a : Pair) :
    label (g*h) a = label g (label h a) := by
  show (g (h (0,a))).2 = _
  rw [apply_coord h, snd_apply]

theorem label_inv_at (g : Aut) (a : Pair) : label g⁻¹ (label g a) = a := by
  rw [← label_mul, inv_mul_cancel]
  rfl

def labelPerm (g : Aut) : Equiv.Perm Pair where
  toFun := label g
  invFun := label g⁻¹
  left_inv := label_inv_at g
  right_inv := by
    intro a
    simpa only [inv_inv] using label_inv_at g⁻¹ a

theorem label_inside (g : Aut) (a b : Pair) :
    inside (labelPerm g a) (labelPerm g b) ↔ inside a b := by
  have hi := g.map_adj_iff (v := (0,a)) (w := (0,b))
  rw [apply_coord g 0 a, apply_coord g 0 b] at hi
  have hs (i : ℤ) (x y : Pair) : G.Adj (i,x) (i,y) ↔ inside x y := by
    change (i = i ∧ inside x y) ∨ ((i = i+1 ∨ i = i+1) ∧ x ≠ y) ↔ _
    simp [show i ≠ i+1 by omega]
  change inside (label g a) (label g b) ↔ inside a b
  simpa only [hs] using hi

def pairMap (p : Equiv.Perm Point) (a : Pair) : Pair :=
  ⟨a.val.map p.toEmbedding, by rw [Finset.card_map, a.2]⟩

@[simp] theorem pairMap_one (a : Pair) : pairMap 1 a = a := by
  apply Subtype.ext
  change a.val.map (Function.Embedding.refl Point) = a.val
  simp

theorem pairMap_mul (p q : Equiv.Perm Point) (a : Pair) :
    pairMap (p*q) a = pairMap p (pairMap q a) := by
  apply Subtype.ext
  change a.val.map (p*q).toEmbedding = (a.val.map q.toEmbedding).map p.toEmbedding
  rw [Finset.map_map]
  rfl

theorem mem_pairMap (p : Equiv.Perm Point) (a : Pair) (i : Point) :
    p i ∈ (pairMap p a).val ↔ i ∈ a.val := by
  change p i ∈ a.val.map p.toEmbedding ↔ _
  simp

theorem pairMap_inside (p : Equiv.Perm Point) (a b : Pair) :
    inside (pairMap p a) (pairMap p b) ↔ inside a b := by
  have he : pairMap p a = pairMap p b ↔ a = b := by
    simp only [pairMap, Subtype.ext_iff, Finset.map_inj]
  simp only [inside, ne_eq, he, Finset.Nonempty, Finset.mem_inter]
  constructor
  · rintro ⟨hne, z, ha, hb⟩
    obtain ⟨i, rfl⟩ := p.surjective z
    exact ⟨hne, i, (mem_pairMap p a i).mp ha, (mem_pairMap p b i).mp hb⟩
  · rintro ⟨hne, i, ha, hb⟩
    exact ⟨hne, p i, (mem_pairMap p a i).mpr ha, (mem_pairMap p b i).mpr hb⟩

theorem pairMap_trans (a b : Pair) : ∃ p : Equiv.Perm Point, pairMap p a = b := by
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_map_finset_eq a.val b.val (a.2.trans b.2.symm)
  exact ⟨p, Subtype.ext hp⟩

def translate (n : ℤ) (p : Equiv.Perm Point) : Aut where
  toFun x := (x.1+n, pairMap p x.2)
  invFun x := (x.1-n, pairMap p⁻¹ x.2)
  left_inv x := by
    apply Prod.ext
    · simp
    · change pairMap p⁻¹ (pairMap p x.2) = x.2
      rw [← pairMap_mul, inv_mul_cancel, pairMap_one]
  right_inv x := by
    apply Prod.ext
    · simp
    · change pairMap p (pairMap p⁻¹ x.2) = x.2
      rw [← pairMap_mul, mul_inv_cancel, pairMap_one]
  map_rel_iff' := by
    intro x y
    have he : pairMap p x.2 = pairMap p y.2 ↔ x.2 = y.2 := by
      simp only [pairMap, Subtype.ext_iff, Finset.map_inj]
    change ((x.1+n = y.1+n ∧ inside (pairMap p x.2) (pairMap p y.2)) ∨
      ((y.1+n = x.1+n+1 ∨ x.1+n = y.1+n+1) ∧ pairMap p x.2 ≠ pairMap p y.2)) ↔
      ((x.1 = y.1 ∧ inside x.2 y.2) ∨ ((y.1 = x.1+1 ∨ x.1 = y.1+1) ∧ x.2 ≠ y.2))
    have h₁ : x.1+n = y.1+n ↔ x.1 = y.1 := by omega
    have h₂ : y.1+n = x.1+n+1 ↔ y.1 = x.1+1 := by omega
    have h₃ : x.1+n = y.1+n+1 ↔ x.1 = y.1+1 := by omega
    rw [pairMap_inside, ne_eq, he, h₁, h₂, h₃]

theorem transitive (x y : V) : ∃ g : Aut, g x = y := by
  obtain ⟨p,hp⟩ := pairMap_trans x.2 y.2
  exact ⟨translate (y.1-x.1) p, Prod.ext (by change x.1+(y.1-x.1) = y.1; omega) hp⟩

theorem eq_pair_of_mem {a : Pair} {i j : Point}
    (hi : i ∈ a.val) (hj : j ∈ a.val) (hne : i ≠ j) : a = pair i j hne := by
  apply Subtype.ext
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    change k ∈ ({i,j} : Finset Point) at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    exact hk.elim (fun h => h ▸ hi) (fun h => h ▸ hj)
  · rw [a.2, (pair i j hne).2]

theorem pair_with {a : Pair} {i : Point} (hi : i ∈ a.val) :
    ∃ j : Point, ∃ h : i ≠ j, a = pair i j h := by
  obtain ⟨j,k,hjk,hjk'⟩ := Finset.card_eq_two.mp a.2
  rw [hjk'] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ⟨k, hjk, eq_pair_of_mem (by simp [hjk']) (by simp [hjk']) hjk⟩
  · exact ⟨j, hjk.symm, eq_pair_of_mem (by simp [hjk']) (by simp [hjk']) hjk.symm⟩

-- If three pairwise intersecting pairs have no common point, they form a triangle.
-- Any pair intersecting all three then belongs to the triangle.
theorem clique_star {s : Finset Pair} (hs : s.card = 5)
    (hc : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → inside a b) :
    ∃ i : Point, ∀ a ∈ s, i ∈ a.val := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  obtain ⟨i, hi⟩ := (hc a ha b hb hab).2
  obtain ⟨hia, hib⟩ := Finset.mem_inter.mp hi
  obtain ⟨j, hij, ha'⟩ := pair_with hia
  obtain ⟨k, hik, hb'⟩ := pair_with hib
  have hjk : j ≠ k := by
    rintro rfl
    exact hab (ha'.trans hb'.symm)
  by_contra! hn
  obtain ⟨c, hcs, hci⟩ := hn i
  have getOther (e : Pair) (he : e ∈ s) (hei : i ∈ e.val) (v : Point)
      (hiv : i ≠ v) (hev : e = pair i v hiv) (d : Pair) (hd : d ∈ s) (hdi : i ∉ d.val) :
      v ∈ d.val := by
    have hne : e ≠ d := fun h => hdi (h ▸ hei)
    obtain ⟨u, hu⟩ := (hc e he d hd hne).2
    obtain ⟨hue, hud⟩ := Finset.mem_inter.mp hu
    rw [hev] at hue
    change u ∈ ({i,v} : Finset Point) at hue
    simp only [Finset.mem_insert, Finset.mem_singleton] at hue
    rcases hue with rfl | rfl
    · exact (hdi hud).elim
    · exact hud
  have getJ := getOther a ha hia j hij ha'
  have getK := getOther b hb hib k hik hb'
  have hc' := eq_pair_of_mem (getJ c hcs hci) (getK c hcs hci) hjk
  have hsub : s ⊆ {a,b,c} := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hdi : i ∈ d.val
    · have hne : c ≠ d := fun h => hci (h.symm ▸ hdi)
      obtain ⟨v, hv⟩ := (hc c hcs d hd hne).2
      obtain ⟨hvc, hvd⟩ := Finset.mem_inter.mp hv
      rw [hc'] at hvc
      change v ∈ ({j,k} : Finset Point) at hvc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvc
      rcases hvc with rfl | rfl
      · exact Or.inl ((eq_pair_of_mem hdi hvd hij).trans ha'.symm)
      · exact Or.inr (Or.inl ((eq_pair_of_mem hdi hvd hik).trans hb'.symm))
    · exact Or.inr (Or.inr ((eq_pair_of_mem (getJ d hd hdi) (getK d hd hdi) hjk).trans hc'.symm))
  exact (by have hh := (Finset.card_le_card hsub).trans Finset.card_le_three; omega : False)

def star (i : Point) : Finset Pair := Finset.univ.filter (fun a => i ∈ a.val)

@[simp] theorem mem_star {i : Point} {a : Pair} : a ∈ star i ↔ i ∈ a.val := by
  simp [star]

theorem star_card : ∀ i : Point, (star i).card = 5 := by decide +kernel

theorem star_inj : ∀ i j : Point, star i = star j → i = j := by decide +kernel

theorem perm_of_inside (f : Equiv.Perm Pair)
    (hf : ∀ a b, inside (f a) (f b) ↔ inside a b) :
    ∃ p : Equiv.Perm Point, ∀ a, f a = pairMap p a := by
  have ht (i : Point) : ∃ j : Point, (star i).map f.toEmbedding = star j := by
    have hcard : ((star i).map f.toEmbedding).card = 5 := by simp [star_card]
    obtain ⟨j,hj⟩ := clique_star hcard (by
      intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
      apply (hf u v).mpr
      exact ⟨fun h => hab (congrArg f h),
        ⟨i, Finset.mem_inter.mpr ⟨mem_star.mp hu, mem_star.mp hv⟩⟩⟩)
    refine ⟨j, Finset.eq_of_subset_of_card_le (fun a ha => mem_star.mpr (hj a ha)) ?_⟩
    rw [star_card, hcard]
  choose q hq using ht
  have hqi : Function.Injective q := by
    intro i j hij
    apply star_inj i j
    apply Finset.map_injective f.toEmbedding
    rw [hq, hq, hij]
  let p : Equiv.Perm Point := Equiv.ofBijective q ⟨hqi, Finite.surjective_of_injective hqi⟩
  refine ⟨p, fun a => Subtype.ext ?_⟩
  symm
  change a.val.map p.toEmbedding = (f a).val
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
    apply (mem_star (i := p i) (a := f a)).mp
    change f a ∈ star (q i)
    rw [← hq i]
    exact Finset.mem_map.mpr ⟨a, mem_star.mpr hi, rfl⟩
  · rw [Finset.card_map, a.2, (f a).2]

-- There are fifteen labels. If the layer-fixing orbit were proper, a reflection
-- would map it bijectively onto its complement.
theorem preserves_layers_transitive (Γ : Subgroup Aut)
    (hΓ : ∀ x y : V, ∃ g ∈ Γ, g x = y) (a b : Pair) :
    ∃ g ∈ Γ, (∀ i : ℤ, level g i = i) ∧ label g a = b := by
  let S : Set Pair := {d | ∃ g ∈ Γ, (∀ i : ℤ, level g i = i) ∧ label g a = d}
  by_contra hn
  change b ∉ S at hn
  have get (c : Pair) (hc : c ∉ S) :
      ∃ g ∈ Γ, (∀ i : ℤ, level g i = -i) ∧ label g a = c := by
    obtain ⟨g,hg,hgc⟩ := hΓ (0,a) (0,c)
    rw [apply_coord] at hgc
    have hg0 := congrArg Prod.fst hgc
    have hgl := congrArg Prod.snd hgc
    refine ⟨g,hg,(level_form g hg0).resolve_left ?_, hgl⟩
    exact fun hgpos => hc ⟨g,hg,hgpos,hgl⟩
  obtain ⟨f,hf,hfneg,hfb⟩ := get b hn
  have hcompl : labelPerm f '' S = Sᶜ := by
    ext c
    constructor
    · rintro ⟨d, hd, hdc⟩ hc
      obtain ⟨g,hg,hgpos,hgd⟩ := hd
      obtain ⟨k,hk,hkpos,hkc⟩ := hc
      have hfg (i : ℤ) : level (f*g) i = -i := by rw [level_mul, hgpos, hfneg]
      have hlabel : label (f*g) a = c := by
        rw [label_mul, hgd]
        exact hdc
      apply hn
      refine ⟨f * (f*g)⁻¹ * k, Γ.mul_mem (Γ.mul_mem hf (Γ.inv_mem (Γ.mul_mem hf hg))) hk,
        ?_, ?_⟩
      · intro i
        rw [level_mul, level_mul, hkpos, level_inv_neg hfg, hfneg, neg_neg]
      · rw [label_mul, label_mul, hkc, ← hlabel, label_inv_at, hfb]
    · intro hc
      obtain ⟨k,hk,hkneg,hkc⟩ := get c hc
      refine ⟨label (f⁻¹*k) a, ⟨f⁻¹*k, Γ.mul_mem (Γ.inv_mem hf) hk, ?_, rfl⟩, ?_⟩
      · intro i
        rw [level_mul, hkneg, level_inv_neg hfneg, neg_neg]
      · change label f (label (f⁻¹*k) a) = c
        rw [← label_mul, ← mul_assoc, mul_inv_cancel, one_mul, hkc]
  have hc := Set.ncard_image_of_injective S (labelPerm f).injective
  rw [hcompl] at hc
  have hs := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card, pair_card] at hs
  omega

def liftGroup (Γ : Subgroup Aut) : Subgroup (Equiv.Perm Point) where
  carrier := {p | ∃ g ∈ Γ, (∀ i : ℤ, level g i = i) ∧ ∀ a, label g a = pairMap p a}
  one_mem' := by
    refine ⟨1, Γ.one_mem, fun _ => rfl, fun a => ?_⟩
    exact (pairMap_one a).symm
  mul_mem' := by
    rintro p q ⟨g,hg,hgp,hgq⟩ ⟨h,hh,hhp,hhq⟩
    refine ⟨g*h, Γ.mul_mem hg hh, fun i => ?_, fun a => ?_⟩
    · rw [level_mul, hhp, hgp]
    · rw [label_mul, hhq, hgq, pairMap_mul]
  inv_mem' := by
    rintro p ⟨g,hg,hgp,hgq⟩
    refine ⟨g⁻¹, Γ.inv_mem hg, level_inv_fix hgp, fun a => ?_⟩
    have he : label g (pairMap p⁻¹ a) = a := by
      rw [hgq, ← pairMap_mul, mul_inv_cancel, pairMap_one]
    calc
      label g⁻¹ a = label g⁻¹ (label g (pairMap p⁻¹ a)) := congrArg (label g⁻¹) he.symm
      _ = pairMap p⁻¹ a := label_inv_at g _

theorem lift_pair_trans (Γ : Subgroup Aut)
    (hΓ : ∀ x y : V, ∃ g ∈ Γ, g x = y) (a b : Pair) :
    ∃ p ∈ liftGroup Γ, pairMap p a = b := by
  obtain ⟨g,hg,hgp,hga⟩ := preserves_layers_transitive Γ hΓ a b
  obtain ⟨p,hp⟩ := perm_of_inside (labelPerm g) (label_inside g)
  exact ⟨p, ⟨g,hg,hgp,hp⟩, (hp a).symm.trans hga⟩

theorem point_third : ∀ i j : Point, ∃ k : Point, i ≠ k ∧ j ≠ k := by decide +kernel

-- A proper point orbit would distinguish pairs by the number of their points in it.
theorem subgroup_point_trans {K : Subgroup (Equiv.Perm Point)}
    (hK : ∀ a b : Pair, ∃ p ∈ K, pairMap p a = b) (i j : Point) :
    ∃ p ∈ K, p i = j := by
  let R : Set Point := {x | ∃ p ∈ K, p i = x}
  have hir : i ∈ R := ⟨1, K.one_mem, rfl⟩
  by_contra hjr
  change j ∉ R at hjr
  have hij : i ≠ j := fun he => hjr (he ▸ hir)
  obtain ⟨k,hik,hjk⟩ := point_third i j
  have invR (p : Equiv.Perm Point) (hp : p ∈ K) (x : Point) : p x ∈ R ↔ x ∈ R := by
    constructor
    · rintro ⟨q,hq,hqx⟩
      refine ⟨p⁻¹*q, K.mul_mem (K.inv_mem hp) hq, ?_⟩
      rw [Equiv.Perm.mul_apply, hqx]
      exact p.symm_apply_apply x
    · rintro ⟨q,hq,hqx⟩
      exact ⟨p*q, K.mul_mem hp hq, by rw [Equiv.Perm.mul_apply, hqx]⟩
  let mixed := pair i j hij
  by_cases hkr : k ∈ R
  · let full := pair i k hik
    obtain ⟨p,hp,hpm⟩ := hK full mixed
    have hmem : j ∈ (pairMap p full).val := by rw [hpm]; simp [mixed,pair]
    obtain ⟨x,hx,hxj⟩ := Finset.mem_map.mp hmem
    have hxr : x ∈ R := by
      change x ∈ ({i,k} : Finset Point) at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hir
      · exact hkr
    exact hjr (hxj ▸ (invR p hp x).mpr hxr)
  · let empty := pair j k hjk
    obtain ⟨p,hp,hpm⟩ := hK empty mixed
    have hmem : i ∈ (pairMap p empty).val := by rw [hpm]; simp [mixed,pair]
    obtain ⟨x,hx,hxi⟩ := Finset.mem_map.mp hmem
    have hxr : x ∈ R := (invR p hp x).mp (hxi.symm ▸ hir)
    change x ∈ ({j,k} : Finset Point) at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hjr hxr
    · exact hkr hxr

theorem subgroup_involution {K : Subgroup (Equiv.Perm Point)}
    (hK : ∀ i j : Point, ∃ p ∈ K, p i = j) :
    ∃ p ∈ K, p ≠ 1 ∧ p * p = 1 := by
  let : MulAction K Point :=
    { smul := fun p i => (p : Equiv.Perm Point) i
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have horb : MulAction.orbit K (0 : Point) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro j
    obtain ⟨p,hp,hpj⟩ := hK 0 j
    exact MulAction.mem_orbit_iff.mpr ⟨⟨p,hp⟩,hpj⟩
  have hcard : Nat.card ↑(MulAction.orbit K (0 : Point)) = 6 := by
    rw [horb, Nat.card_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hmul := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup K (0 : Point))
  rw [Nat.card_prod, hcard] at hmul
  have heven : 2 ∣ Nat.card K := by omega
  obtain ⟨p,hp⟩ := exists_prime_orderOf_dvd_card' 2 heven
  have hpne : p ≠ 1 := by
    intro he
    simp [he] at hp
  have hp2 := pow_orderOf_eq_one p
  rw [hp, pow_two] at hp2
  exact ⟨p.val, p.property, fun he => hpne (Subtype.ext he), congrArg Subtype.val hp2⟩

theorem exists_moved_point {p : Equiv.Perm Point} (h : p ≠ 1) : ∃ i, p i ≠ i := by
  by_contra! hn
  exact h (Equiv.ext hn)

theorem pairMap_faithful {p : Equiv.Perm Point} (h : ∀ a, pairMap p a = a) : p = 1 := by
  by_contra hn
  obtain ⟨i,hi⟩ := exists_moved_point hn
  obtain ⟨j,hij,hpj⟩ := point_third i (p i)
  let a := pair i j hij
  have hm := (mem_pairMap p a i).mpr (by simp [a, pair])
  rw [h a] at hm
  simp [a, pair, hi, hpj] at hm

theorem involution_fixed_pair {p : Equiv.Perm Point} (hne : p ≠ 1) (h2 : p*p = 1) :
    ∃ a, pairMap p a = a := by
  obtain ⟨i,hi⟩ := exists_moved_point hne
  have hpi : p (p i) = i := congrArg (fun q : Equiv.Perm Point => q i) h2
  let a := pair i (p i) hi.symm
  refine ⟨a, Subtype.ext ?_⟩
  change ({i, p i} : Finset Point).map p.toEmbedding = {i,p i}
  rw [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply,
    Equiv.toEmbedding_apply, hpi]
  exact Finset.pair_comm _ _

theorem whole_column_fixed (Γ : Subgroup Aut) (hΓ : ∀ x y : V, ∃ g ∈ Γ, g x = y) :
    ∃ g ∈ Γ, g ≠ 1 ∧ ∃ a : Pair, ∀ i : ℤ, g (i,a) = (i,a) := by
  obtain ⟨p,hp,hpne,hp2⟩ := subgroup_involution (subgroup_point_trans (lift_pair_trans Γ hΓ))
  obtain ⟨a,ha⟩ := involution_fixed_pair hpne hp2
  obtain ⟨g,hg,hlevel,hlabel⟩ := hp
  refine ⟨g,hg,?_,a,fun i => ?_⟩
  · rintro rfl
    exact hpne (pairMap_faithful (fun a => (hlabel a).symm))
  · rw [apply_coord, hlevel, hlabel, ha]

-- The chosen vertices are three layers apart and each vertex is within distance two
-- of a chosen vertex.
def markers (a : Pair) : Set V := Set.range (fun k : ℤ => (3*k,a))

theorem markers_separated (a : Pair) : OMA.S_mo_511411.Separated G 3 (markers a) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
  change 3 ≤ G.dist (3*i,a) (3*j,a)
  obtain ⟨w,hw⟩ := connected.exists_walk_length_eq_dist (3*i,a) (3*j,a)
  obtain ⟨h1,h2⟩ := walk_bounds w
  have hij : i ≠ j := fun h => hne (by rw [h])
  change 3*j - 3*i ≤ (w.length : ℤ) at h1
  change 3*i - 3*j ≤ (w.length : ℤ) at h2
  omega

theorem markers_maximal (a : Pair) (Y : Set V) (hY : markers a ⊆ Y)
    (hs : OMA.S_mo_511411.Separated G 3 Y) : Y ⊆ markers a := by
  rintro ⟨i,b⟩ hi
  let k := (i+1)/3
  have hk : i = 3*k ∨ 3*k = i + 1 ∨ i = 3*k + 1 := by
    dsimp [k]
    omega
  have hz : (3*k,a) ∈ markers a := ⟨k,rfl⟩
  by_contra hn
  have hne : (i,b) ≠ (3*k,a) := fun h => hn (h.symm ▸ hz)
  obtain ⟨w, hw⟩ := near_walk (x := (i,b)) (y := (3*k,a)) hk
  have hdist := G.dist_le w
  have hsep := hs hi (hY hz) hne
  omega

theorem counterexample :
    ∃ (W : Type) (H : SimpleGraph W), Infinite W ∧ H.Connected ∧
      (∀ x, (H.neighborSet x).Finite) ∧
      (∀ x y, ∃ g : H ≃g H, g x = y) ∧
      ∀ Γ : Subgroup (H ≃g H), (∀ x y, ∃ g ∈ Γ, g x = y) →
        ∃ (g : H ≃g H) (Z : Set W), g ∈ Γ ∧ g ≠ 1 ∧
          OMA.S_mo_511411.Separated H 3 Z ∧
          (∀ Y : Set W, Z ⊆ Y → OMA.S_mo_511411.Separated H 3 Y → Y ⊆ Z) ∧
          ∀ z ∈ Z, g z = z := by
  refine ⟨V, G, ?_, connected, locallyFinite, transitive, ?_⟩
  · exact Infinite.of_injective (fun i : ℤ => (i,base)) (fun _ _ h => congrArg Prod.fst h)
  · intro Γ hΓ
    obtain ⟨g,hg,hne,a,ha⟩ := whole_column_fixed Γ hΓ
    refine ⟨g, markers a, hg, hne, markers_separated a, markers_maximal a, ?_⟩
    rintro _ ⟨k,rfl⟩
    exact ha (3*k)

end OMA.Mo511411

theorem OMA.solution : type_of% @OMA.S_mo_511411.main := by
  exact OMA.Mo511411.counterexample
