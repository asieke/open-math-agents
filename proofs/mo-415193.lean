import OMAStatements.S_mo_415193

namespace OMA.P415193

open SimpleGraph

section tools
variable {V : Type*} {T : SimpleGraph V}

lemma lev_adj (hc : T.Connected) (ha : T.IsAcyclic) {a b : V} (h : T.Adj a b) (r : V) :
    T.dist r b = T.dist r a + 1 ∨ T.dist r a = T.dist r b + 1 := by
  classical
  obtain ⟨q, hq, hql⟩ := hc.exists_path_of_dist r a
  by_cases hb : b ∈ q.support
  · right
    have h1 := q.take_spec hb
    have hlen : (q.takeUntil b hb).length + (q.dropUntil b hb).length = q.length := by
      rw [← Walk.length_append, h1]
    have hd : (q.dropUntil b hb).length ≠ 0 := by
      intro h0; exact h.ne (Walk.eq_of_length_eq_zero h0).symm
    have h2 : T.dist r b ≤ (q.takeUntil b hb).length := dist_le _
    have h3 : T.dist r a ≤ T.dist r b + T.dist b a := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr h.symm] at h3
    omega
  · left
    have hp : (q.concat h).IsPath := hq.concat hb h
    obtain ⟨q', hq', hq'l⟩ := hc.exists_path_of_dist r b
    have := (ha.subsingleton_path _ _).elim ⟨_, hp⟩ ⟨_, hq'⟩
    have := congrArg (fun p : T.Path r b => p.1.length) this
    simp only [Walk.length_concat] at this
    omega

lemma lev_par (hc : T.Connected) (ha : T.IsAcyclic) {r a b c : V} (hb : T.Adj b a)
    (hc' : T.Adj c a) (hbl : T.dist r b + 1 = T.dist r a) (hcl : T.dist r c + 1 = T.dist r a) :
    b = c := by
  classical
  obtain ⟨pb, hpb, hpbl⟩ := hc.exists_path_of_dist r b
  obtain ⟨pc, hpc, hpcl⟩ := hc.exists_path_of_dist r c
  have nb : a ∉ pb.support := by
    intro h
    have := pb.length_takeUntil_le_length h
    have := dist_le (pb.takeUntil a h)
    omega
  have nc : a ∉ pc.support := by
    intro h
    have := pc.length_takeUntil_le_length h
    have := dist_le (pc.takeUntil a h)
    omega
  have := (ha.subsingleton_path _ _).elim ⟨_, hpb.concat nb hb⟩ ⟨_, hpc.concat nc hc'⟩
  have h2 := congrArg (fun p : T.Path r a => p.1) this
  obtain ⟨hv, _⟩ := Walk.concat_inj h2
  exact hv

lemma lev_exists (hc : T.Connected) {r x : V} {k : ℕ} (h : T.dist r x = k + 1) :
    ∃ y, T.Adj y x ∧ T.dist r y = k := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x r
  rw [dist_comm, h] at hp
  cases p with
  | nil => simp at hp
  | cons hxy q =>
    rename_i y
    refine ⟨y, hxy.symm, ?_⟩
    simp only [Walk.length_cons] at hp
    have h1 : T.dist y r ≤ q.length := dist_le q
    have h3 : T.dist r x ≤ T.dist r y + T.dist y x := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hxy.symm] at h3
    rw [dist_comm] at h1
    omega

lemma lev_desc (hc : T.Connected) {r : V} (j : ℕ) :
    ∀ m x, T.dist r x = j + m → ∃ y, T.dist r y = j := by
  intro m
  induction m with
  | zero => intro x hx; exact ⟨x, hx⟩
  | succ m ih =>
    intro x hx
    obtain ⟨y, -, hy⟩ := lev_exists hc (k := j + m) (by rw [hx]; ring)
    exact ih y hy

lemma lev_zero (hc : T.Connected) {r x : V} (h : T.dist r x = 0) : r = x :=
  hc.dist_eq_zero_iff.mp h

lemma emb_of_inj {W : Type*} {S : SimpleGraph W} (hS : S.Preconnected) (hT : T.IsAcyclic)
    (f : S →g T) (hf : Function.Injective f) (a b : W) (hab : T.Adj (f a) (f b)) : S.Adj a b := by
  by_contra hn
  obtain ⟨p, hp, -⟩ := (hS a b).exists_path_of_dist
  have hpm : (p.map f).IsPath := hp.map hf
  have h1 : (Walk.cons hab Walk.nil).IsPath := by simp [Walk.cons_isPath_iff, hab.ne]
  have := (hT.subsingleton_path _ _).elim ⟨_, hpm⟩ ⟨_, h1⟩
  have h2 := congrArg (fun p : T.Path (f a) (f b) => p.1.length) this
  simp only [Walk.length_map, Walk.length_cons, Walk.length_nil] at h2
  cases p with
  | nil => exact hab.ne rfl
  | cons h q =>
    simp only [Walk.length_cons] at h2
    have hq : q.length = 0 := by omega
    have := Walk.eq_of_length_eq_zero hq
    subst this
    exact hn h

lemma no_tri (hc : T.Connected) (ha : T.IsAcyclic) {x y z : V} (h1 : T.Adj x y)
    (h2 : T.Adj y z) (h3 : T.Adj z x) : False := by
  have := lev_adj hc ha h2 x
  rw [dist_eq_one_iff_adj.mpr h1, dist_eq_one_iff_adj.mpr h3.symm] at this
  omega

lemma lev_two (hc : T.Connected) (ha : T.IsAcyclic) {a b c : V} (h1 : T.Adj a b)
    (h2 : T.Adj b c) (hac : a ≠ c) : T.dist a c = 2 := by
  rcases lev_adj hc ha h2 a with h | h
  · rw [h, dist_eq_one_iff_adj.mpr h1]
  · rw [dist_eq_one_iff_adj.mpr h1] at h
    exact absurd (lev_zero hc (by omega)) hac

lemma no_sq (hc : T.Connected) (ha : T.IsAcyclic) {a b c d : V} (h1 : T.Adj a b)
    (h2 : T.Adj b c) (h3 : T.Adj c d) (h4 : T.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have hc2 := lev_two hc ha h1 h2 hac
  exact hbd (lev_par hc ha (r := a) h2 h3.symm (by rw [dist_eq_one_iff_adj.mpr h1, hc2])
    (by rw [dist_eq_one_iff_adj.mpr h4.symm, hc2]))

lemma no_pent (hc : T.Connected) (ha : T.IsAcyclic) {a b c d e : V} (h1 : T.Adj a b)
    (h2 : T.Adj b c) (h3 : T.Adj c d) (h4 : T.Adj d e) (h5 : T.Adj e a) (hac : a ≠ c)
    (had : a ≠ d) : False := by
  have hc2 := lev_two hc ha h1 h2 hac
  have hd2 := lev_two hc ha h5.symm h4.symm had
  have := lev_adj hc ha h3 a
  omega

lemma two_k2_aux (hc : T.Connected) (ha : T.IsAcyclic) {a b d e : V} (hab : T.Adj a b)
    (hde : T.Adj d e) (n1 : ¬T.Adj a d) (n2 : ¬T.Adj a e) (n3 : ¬T.Adj b d)
    (hd : a ≠ d) (hbd : b ≠ d) (hlev : T.dist a e = T.dist a d + 1) :
    4 ≤ T.dist a e ∨ 4 ≤ T.dist b e := by
  by_contra hcon
  push_neg at hcon
  have hd0 : T.dist a d ≠ 0 := fun h => hd (lev_zero hc h)
  have hd1 : T.dist a d ≠ 1 := fun h => n1 (dist_eq_one_iff_adj.mp h)
  obtain ⟨p, hpd, hpl⟩ := lev_exists hc (k := 1) (r := a) (x := d) (by omega)
  have hap : T.Adj a p := dist_eq_one_iff_adj.mp hpl
  have hpb : p ≠ b := by rintro rfl; exact n3 hpd
  have hbp : T.dist b p = 2 := lev_two hc ha hab.symm hap hpb.symm
  have hbd3 : T.dist b d = 3 := by
    rcases lev_adj hc ha hpd b with h | h
    · omega
    · exact absurd (dist_eq_one_iff_adj.mp (by omega)) n3
  rcases lev_adj hc ha hde b with h | h
  · omega
  · have := lev_par hc ha (r := b) hde.symm hpd (by omega) (by omega)
    subst this
    exact n2 hap

lemma two_k2 (hc : T.Connected) (ha : T.IsAcyclic) {a b d e : V} (hab : T.Adj a b)
    (hde : T.Adj d e) (n1 : ¬T.Adj a d) (n2 : ¬T.Adj a e) (n3 : ¬T.Adj b d) (n4 : ¬T.Adj b e)
    (h1 : a ≠ d) (h2 : a ≠ e) (h3 : b ≠ d) (h4 : b ≠ e) :
    4 ≤ T.dist a e ∨ 4 ≤ T.dist b e ∨ 4 ≤ T.dist a d ∨ 4 ≤ T.dist b d := by
  rcases lev_adj hc ha hde a with h | h
  · rcases two_k2_aux hc ha hab hde n1 n2 n3 h1 h3 h with h' | h' <;> simp [h']
  · rcases two_k2_aux hc ha hab hde.symm n2 n1 n4 h2 h4 h with h' | h' <;> simp [h']

end tools

open OMA.S_mo_415193

lemma spider_pre (k : ℕ) : (spider k).Preconnected := by
  have key : ∀ (n : ℕ) (i : Fin 3) (hn : n < k),
      (spider k).Reachable none (some (i, ⟨n, hn⟩)) := by
    intro n
    induction n with
    | zero =>
      intro i hn
      apply Adj.reachable
      simp [spider, spiderAdj]
    | succ n ih =>
      intro i hn
      refine (ih i (by omega)).trans (Adj.reachable ?_)
      simp [spider, spiderAdj]
  have h2 : ∀ x, (spider k).Reachable none x := by
    rintro (_ | ⟨i, j⟩)
    · rfl
    · exact key j.val i j.isLt
  intro x y
  exact (h2 x).symm.trans (h2 y)

section tools2
variable {V : Type*} {T : SimpleGraph V}

lemma spider_emb (ha : T.IsAcyclic) {k : ℕ} (c : V) (P : Fin 3 → Fin k → V)
    (hadj0 : ∀ i (j : Fin k), j.val = 0 → T.Adj c (P i j))
    (hadj : ∀ i (j j' : Fin k), j.val + 1 = j'.val → T.Adj (P i j) (P i j'))
    (hlev : ∀ i j, T.dist c (P i j) = j.val + 1)
    (hinj : ∀ i i' j, P i j = P i' j → i = i') : Nonempty (spider k ↪g T) := by
  let f : Option (Fin 3 × Fin k) → V := fun o => Option.elim o c (fun x => P x.1 x.2)
  have hom : ∀ a b, (spider k).Adj a b → T.Adj (f a) (f b) := by
    rintro (_ | ⟨i, j⟩) (_ | ⟨i', j'⟩) h <;> simp [spider, spiderAdj] at h
    · exact hadj0 i' j' h
    · exact (hadj0 i j h).symm
    · obtain ⟨rfl, h | h⟩ := h
      · exact hadj i j j' h
      · exact (hadj i j' j h).symm
  have inj : Function.Injective f := by
    rintro (_ | ⟨i, j⟩) (_ | ⟨i', j'⟩) h <;> simp [f] at h
    · rfl
    · have := hlev i' j'; rw [← h, dist_self] at this; omega
    · have := hlev i j; rw [h, dist_self] at this; omega
    · have hj : j = j' := Fin.ext (by have := hlev i j; have := hlev i' j'; rw [h] at *; omega)
      subst hj
      rw [hinj i i' j h]
  let F : spider k →g T := ⟨f, fun {a b} h => hom a b h⟩
  exact ⟨⟨⟨f, inj⟩, fun {a b} => ⟨fun h => emb_of_inj (spider_pre k) ha F inj a b h,
    fun h => hom a b h⟩⟩⟩

lemma spider2 (hc : T.Connected) (ha : T.IsAcyclic) (c : V) (U W : Fin 3 → V)
    (hU : ∀ i, T.Adj c (U i)) (hUi : Function.Injective U) (hW : ∀ i, T.Adj (U i) (W i))
    (hWc : ∀ i, W i ≠ c) : Nonempty (spider 2 ↪g T) := by
  have lU : ∀ i, T.dist c (U i) = 1 := fun i => dist_eq_one_iff_adj.mpr (hU i)
  have lW : ∀ i, T.dist c (W i) = 2 := fun i => lev_two hc ha (hU i) (hW i) (hWc i).symm
  apply spider_emb ha c (fun i j => if j.val = 0 then U i else W i)
  · intro i j hj; simp [hj, hU]
  · intro i j j' h
    have := j'.isLt
    have h0 : j.val = 0 := by omega
    have h1 : j'.val ≠ 0 := by omega
    simp [h0, h1, hW]
  · intro i j
    have := j.isLt
    by_cases h : j.val = 0
    · simp [h, lU]
    · simp [h, lW]; omega
  · intro i i' j h
    by_cases hj : j.val = 0
    · simp [hj] at h; exact hUi h
    · simp [hj] at h
      have h' : T.Adj (U i') (W i) := by rw [h]; exact hW i'
      exact hUi (lev_par hc ha (r := c) (hW i) h' (by rw [lU, lW]) (by rw [lU, lW]))

lemma spider3 (hc : T.Connected) (ha : T.IsAcyclic) (c : V) (U W X : Fin 3 → V)
    (hU : ∀ i, T.Adj c (U i)) (hUi : Function.Injective U) (hW : ∀ i, T.Adj (U i) (W i))
    (hWc : ∀ i, W i ≠ c) (hX : ∀ i, T.Adj (W i) (X i)) (hXU : ∀ i, X i ≠ U i) :
    Nonempty (spider 3 ↪g T) := by
  have lU : ∀ i, T.dist c (U i) = 1 := fun i => dist_eq_one_iff_adj.mpr (hU i)
  have lW : ∀ i, T.dist c (W i) = 2 := fun i => lev_two hc ha (hU i) (hW i) (hWc i).symm
  have lX : ∀ i, T.dist c (X i) = 3 := by
    intro i
    rcases lev_adj hc ha (hX i) c with h | h
    · rw [h, lW]
    · rw [lW] at h
      exact absurd (lev_par hc ha (r := c) (hX i).symm (hW i) (by rw [lW]; omega)
        (by rw [lU, lW])) (hXU i)
  have pW : ∀ i i', W i = W i' → i = i' := by
    intro i i' h
    have h' : T.Adj (U i') (W i) := by rw [h]; exact hW i'
    exact hUi (lev_par hc ha (r := c) (hW i) h' (by rw [lU, lW]) (by rw [lU, lW]))
  apply spider_emb ha c (fun i j => if j.val = 0 then U i else if j.val = 1 then W i else X i)
  · intro i j hj; simp [hj, hU]
  · intro i j j' h
    have := j'.isLt
    rcases (by omega : j.val = 0 ∧ j'.val = 1 ∨ j.val = 1 ∧ j'.val = 2) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [h0, h1, hW]
    · simp [h0, h1, hX]
  · intro i j
    have := j.isLt
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with h | h | h
    · simp [h, lU]
    · simp [h, lW]
    · simp [h, lX]
  · intro i i' j h
    have := j.isLt
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with hj | hj | hj
    · simp [hj] at h; exact hUi h
    · simp [hj] at h; exact pW i i' h
    · simp [hj] at h
      have h' : T.Adj (W i') (X i) := by rw [h]; exact hX i'
      exact pW i i' (lev_par hc ha (r := c) (hX i) h' (by rw [lW, lX]) (by rw [lW, lX]))

end tools2

section deg
variable {W : Type*}

lemma deg_le2_iff [Finite W] (S : SimpleGraph W) (v : W) : Nat.card (S.neighborSet v) ≤ 2 ↔
    ¬ ∃ a b c, S.Adj v a ∧ S.Adj v b ∧ S.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rw [Nat.card_coe_set_eq, ← not_lt, Set.two_lt_ncard_iff]
  simp [mem_neighborSet]

lemma ne_one_of_two [Finite W] (K : SimpleGraph W) {z a b : W} (h1 : K.Adj z a) (h2 : K.Adj z b)
    (hab : a ≠ b) : Nat.card (K.neighborSet z) ≠ 1 := by
  have : 1 < Nat.card (K.neighborSet z) := by
    rw [Nat.card_coe_set_eq, Set.one_lt_ncard_iff]; exact ⟨a, b, h1, h2, hab⟩
  omega

lemma exists_other (K : SimpleGraph W) {x v : W} (hadj : K.Adj x v)
    (hd : Nat.card (K.neighborSet x) ≠ 1) : ∃ w, K.Adj x w ∧ w ≠ v := by
  by_contra hn
  push_neg at hn
  apply hd
  have : K.neighborSet x = {v} := Set.ext fun w => ⟨fun hw => hn w hw, fun hw => hw ▸ hadj⟩
  rw [this]; simp

lemma path_deg [Finite W] (S : SimpleGraph W) (h : PathShape S) (v : W) :
    Nat.card (S.neighborSet v) ≤ 2 := by
  obtain ⟨m, ⟨e⟩⟩ := h
  rw [deg_le2_iff]
  rintro ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  have ha' := e.symm.map_adj_iff.mpr ha
  have hb' := e.symm.map_adj_iff.mpr hb
  have hc' := e.symm.map_adj_iff.mpr hc
  rw [pathGraph_adj] at ha' hb' hc'
  have h1 := Fin.val_injective.ne (e.symm.injective.ne hab)
  have h2 := Fin.val_injective.ne (e.symm.injective.ne hac)
  have h3 := Fin.val_injective.ne (e.symm.injective.ne hbc)
  omega

lemma tree_path [Finite W] (S : SimpleGraph W) (ha : S.IsAcyclic) (hp : S.Preconnected)
    (hd : ∀ v, Nat.card (S.neighborSet v) ≤ 2) : PathShape S := by
  rcases isEmpty_or_nonempty W with hW | hW
  · exact ⟨0, ⟨⟨Equiv.equivOfIsEmpty _ _, fun {a} => a.elim0⟩⟩⟩
  · have hc : S.Connected := ⟨hp⟩
    have r : W := hW.some
    obtain ⟨u, hu⟩ := Finite.exists_max (fun x => S.dist r x)
    have leaf : ∀ x y, S.Adj u x → S.Adj u y → x = y := by
      intro x y hx hy
      have hx' : S.dist r x + 1 = S.dist r u := by
        rcases lev_adj hc ha hx r with h | h
        · have := hu x; omega
        · omega
      have hy' : S.dist r y + 1 = S.dist r u := by
        rcases lev_adj hc ha hy r with h | h
        · have := hu y; omega
        · omega
      exact lev_par hc ha hx.symm hy.symm hx' hy'
    have levinj : ∀ i x y, S.dist u x = i → S.dist u y = i → x = y := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro x y hx hy
        match i, ih, hx, hy with
        | 0, _, hx, hy => exact (lev_zero hc hx).symm.trans (lev_zero hc hy)
        | 1, _, hx, hy => exact leaf x y (dist_eq_one_iff_adj.mp hx) (dist_eq_one_iff_adj.mp hy)
        | i + 2, ih, hx, hy =>
          obtain ⟨px, hpx, hpxl⟩ := lev_exists hc (k := i + 1) hx
          obtain ⟨py, hpy, hpyl⟩ := lev_exists hc (k := i + 1) hy
          have := ih (i + 1) (by omega) px py hpxl hpyl
          subst this
          obtain ⟨q, hq, hql⟩ := lev_exists hc (k := i) hpxl
          by_contra hxy
          have := hd px
          rw [deg_le2_iff] at this
          apply this
          refine ⟨x, y, q, hpx, hpy, hq.symm, hxy, ?_, ?_⟩
          · rintro rfl; omega
          · rintro rfl; omega
    obtain ⟨w, hw⟩ := Finite.exists_max (fun x => S.dist u x)
    let φ : W → Fin (S.dist u w + 1) := fun x => ⟨S.dist u x, Nat.lt_succ_of_le (hw x)⟩
    have hinj : Function.Injective φ := fun x y h =>
      levinj _ x y rfl (by simp only [φ, Fin.ext_iff] at h; exact h.symm)
    have hsurj : Function.Surjective φ := by
      intro i
      have := i.isLt
      obtain ⟨y, hy⟩ := lev_desc hc (r := u) i.val (S.dist u w - i.val) w (by omega)
      exact ⟨y, Fin.ext hy⟩
    refine ⟨S.dist u w + 1, ⟨(RelIso.mk (Equiv.ofBijective φ ⟨hinj, hsurj⟩) ?_ :
      S ≃g pathGraph _).symm⟩⟩
    intro a b
    rw [pathGraph_adj]
    show S.dist u a + 1 = S.dist u b ∨ S.dist u b + 1 = S.dist u a ↔ S.Adj a b
    constructor
    · rintro (h | h)
      · obtain ⟨p, hp, hpl⟩ := lev_exists hc h.symm
        have := levinj _ p a hpl rfl
        subst this; exact hp
      · obtain ⟨p, hp, hpl⟩ := lev_exists hc h.symm
        have := levinj _ p b hpl rfl
        subst this; exact hp.symm
    · intro h
      rcases lev_adj hc ha h u with h' | h'
      · left; omega
      · right; omega

lemma del_adj (H : SimpleGraph W) (x y : {v // codegree H v ≠ 1}) :
    (deleteCodegreeOne H)ᶜ.Adj x y ↔ Hᶜ.Adj x.1 y.1 := by
  simp [deleteCodegreeOne, compl_adj, Subtype.ext_iff]

lemma interior [Finite W] (K : SimpleGraph W) {a b : W} (p : K.Walk a b) (hp : p.IsPath) :
    ∀ z ∈ p.support, z = a ∨ z = b ∨ 1 < Nat.card (K.neighborSet z) := by
  induction p with
  | nil => intro z hz; simp at hz; left; exact hz
  | cons h q ih =>
    rename_i a c b
    intro z hz
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · left; rfl
    rcases ih hp.1 z hz with rfl | rfl | hdeg
    · by_cases hcb : z = b
      · right; left; exact hcb
      · right; right
        cases q with
        | nil => exact absurd rfl hcb
        | cons h' r =>
          rename_i d
          rw [Nat.card_coe_set_eq, Set.one_lt_ncard_iff]
          refine ⟨a, d, h.symm, h', ?_⟩
          rintro rfl
          exact hp.2 (by simp)
    · right; left; rfl
    · right; right; exact hdeg

lemma lift (H : SimpleGraph W) {a b : W} (p : Hᶜ.Walk a b) :
    (∀ z ∈ p.support, codegree H z ≠ 1) → ∀ ha' hb',
      (deleteCodegreeOne H)ᶜ.Reachable ⟨a, ha'⟩ ⟨b, hb'⟩ := by
  induction p with
  | nil => intro _ _ _; rfl
  | cons h q ih =>
    intro hs ha' hb'
    have hc : codegree H _ ≠ 1 := hs _ (List.mem_cons_of_mem _ q.start_mem_support)
    exact Reachable.trans (Adj.reachable ((del_adj H ⟨_, ha'⟩ ⟨_, hc⟩).mpr h))
      (ih (fun z hz => hs z (by simp [hz])) hc hb')

lemma prune [Finite W] (H : SimpleGraph W) (ha : Hᶜ.IsAcyclic) (hp : Hᶜ.Preconnected) :
    (deleteCodegreeOne H)ᶜ.IsAcyclic ∧ (deleteCodegreeOne H)ᶜ.Preconnected := by
  refine ⟨IsAcyclic.comap ⟨Subtype.val, fun h => (del_adj H _ _).mp h⟩ Subtype.val_injective ha, ?_⟩
  intro x y
  obtain ⟨p, hpp, -⟩ := (hp x.1 y.1).exists_path_of_dist
  apply lift H p _ x.2 y.2
  intro z hz
  rcases interior _ p hpp z hz with rfl | rfl | h
  · exact x.2
  · exact y.2
  · unfold codegree; omega

end deg

section main
variable {V : Type*}

lemma nsb_iff [Nonempty V] (G : SimpleGraph V) : NoSpanningBiclique G ↔ Gᶜ.Connected := by
  constructor
  · intro h
    have : ∀ u v, Gᶜ.Reachable u v := by
      intro u v
      by_contra hv
      obtain ⟨x, hx, y, hy, hxy⟩ := h {x | Gᶜ.Reachable u x} ⟨u, Reachable.refl u⟩ ⟨v, hv⟩
      have hne : x ≠ y := by rintro rfl; exact hy hx
      exact hy (Reachable.trans hx (Adj.reachable ((compl_adj G x y).mpr ⟨hne, hxy⟩)))
    exact ⟨this⟩
  · intro hc S ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨p⟩ := hc.preconnected u v
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart S hu hv
    exact ⟨d.fst, hd1, d.snd, hd2, ((compl_adj G _ _).mp d.adj).2⟩

lemma part1 [Nonempty V] (G : SimpleGraph V) : Gᶜ.IsTree ↔ NoSpanningBiclique G ∧
    ∀ H : SimpleGraph V, G ≤ H → NoSpanningBiclique H → G = H := by
  constructor
  · intro hT
    refine ⟨(nsb_iff G).mpr hT.connected, fun H hGH hH => ?_⟩
    by_contra hne
    have : ∃ u v, H.Adj u v ∧ ¬G.Adj u v := by
      by_contra hc
      push_neg at hc
      exact hne (le_antisymm hGH (fun u v h => hc u v h))
    obtain ⟨u, v, huv, hg⟩ := this
    have hTuv : Gᶜ.Adj u v := (compl_adj G u v).mpr ⟨huv.ne, hg⟩
    have hb := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hTuv
    rw [isBridge_iff_forall_walk_mem_edges] at hb
    obtain ⟨q⟩ := ((nsb_iff H).mp hH).preconnected u v
    have h1 := hb (q.mapLe (compl_le_compl hGH))
    rw [Walk.edges_mapLe_eq_edges] at h1
    have h2 := q.edges_subset_edgeSet h1
    rw [mem_edgeSet, compl_adj] at h2
    exact h2.2 huv
  · rintro ⟨h1, h2⟩
    have hc := (nsb_iff G).mp h1
    refine ⟨hc, ?_⟩
    rw [isAcyclic_iff_forall_adj_isBridge]
    intro u v huv
    by_contra hb
    have hconn := hc.connected_delete_edge_of_not_isBridge hb
    have hHn : NoSpanningBiclique (Gᶜ.deleteEdges {s(u, v)})ᶜ :=
      (nsb_iff _).mpr (by rw [compl_compl]; exact hconn)
    have hGH : G ≤ (Gᶜ.deleteEdges {s(u, v)})ᶜ := le_compl_comm.mp (deleteEdges_le _)
    have := h2 _ hGH hHn
    have hHuv : (Gᶜ.deleteEdges {s(u, v)})ᶜ.Adj u v := by
      rw [compl_adj]; simp [huv.ne]
    rw [← this] at hHuv
    exact ((compl_adj G u v).mp huv).2 hHuv

lemma emb_compl {U : Type*} {S : SimpleGraph U} {H : SimpleGraph V} (f : S ↪g H) :
    Nonempty (Sᶜ ↪g Hᶜ) :=
  ⟨⟨f.toEmbedding, fun {a b} => by simp [compl_adj, f.injective.ne_iff]⟩⟩

lemma emb_compl_iff {U : Type*} (S : SimpleGraph U) (G : SimpleGraph V) :
    Nonempty (Sᶜ ↪g G) ↔ Nonempty (S ↪g Gᶜ) := by
  constructor
  · rintro ⟨f⟩
    have := emb_compl f
    rwa [compl_compl] at this
  · rintro ⟨f⟩
    have := emb_compl f
    rwa [compl_compl] at this

lemma p_color (G : SimpleGraph V) (hT : Gᶜ.IsTree) :
    ∃ c : V → Bool, ∀ u v, u ≠ v → c u = c v → G.Adj u v := by
  have hc := hT.connected
  have ha := hT.isAcyclic
  have r : V := hc.nonempty.some
  refine ⟨fun x => decide (Even (Gᶜ.dist r x)), fun u v huv h => ?_⟩
  by_contra hg
  have hadj : Gᶜ.Adj u v := (compl_adj G u v).mpr ⟨huv, hg⟩
  rcases lev_adj hc ha hadj r with h' | h' <;>
    simp [h', Nat.even_add_one, ← Nat.not_even_iff_odd] at h

lemma p_disc (G : SimpleGraph V) (hT : Gᶜ.IsTree) (hex : ∀ v : V, ∃ x, x ≠ v) :
    (¬ G.Connected ↔ ∃ v, (∀ w, ¬ G.Adj v w) ∧
        ∀ u w, u ≠ v → w ≠ v → u ≠ w → G.Adj u w) := by
  have hc := hT.connected
  have ha := hT.isAcyclic
  constructor
  · intro hnc
    have : ∃ u w, ¬G.Reachable u w := by
      by_contra h
      push_neg at h
      have := hc.nonempty
      exact hnc ⟨h⟩
    obtain ⟨u, w, huw⟩ := this
    have cross : ∀ x y, G.Reachable u x → ¬G.Reachable u y → Gᶜ.Adj x y := by
      intro x y hx hy
      have hne : x ≠ y := by rintro rfl; exact hy hx
      exact (compl_adj G x y).mpr ⟨hne, fun h => hy (hx.trans h.reachable)⟩
    by_cases hA : ∀ x, G.Reachable u x → x = u
    · refine ⟨u, fun y hy => ?_, fun x y hx hy hxy => ?_⟩
      · have := hA y hy.reachable
        subst this
        exact hy.ne rfl
      · by_contra hg
        have hxu : ¬G.Reachable u x := fun h => hx (hA x h)
        have hyu : ¬G.Reachable u y := fun h => hy (hA y h)
        exact no_tri hc ha (cross u x (Reachable.refl _) hxu) ((compl_adj G x y).mpr ⟨hxy, hg⟩)
          (cross u y (Reachable.refl _) hyu).symm
    · push_neg at hA
      obtain ⟨u', hu', hu'ne⟩ := hA
      have hB : ∀ y, ¬G.Reachable u y → y = w := by
        intro y hy
        by_contra hyw
        exact no_sq hc ha (cross u w (Reachable.refl _) huw) (cross u' w hu' huw).symm
          (cross u' y hu' hy) (cross u y (Reachable.refl _) hy).symm hu'ne.symm
          (fun h => hyw h.symm)
      refine ⟨w, fun z hz => ?_, fun x y hx hy hxy => ?_⟩
      · by_cases hzr : G.Reachable u z
        · exact huw (hzr.trans hz.symm.reachable)
        · have := hB z hzr
          subst this
          exact hz.ne rfl
      · by_contra hg
        have hxr : G.Reachable u x := by by_contra h; exact hx (hB x h)
        have hyr : G.Reachable u y := by by_contra h; exact hy (hB y h)
        exact no_tri hc ha (cross x w hxr huw) (cross y w hyr huw).symm
          ((compl_adj G y x).mpr ⟨hxy.symm, fun h => hg h.symm⟩)
  · rintro ⟨v, hv, -⟩ hconn
    obtain ⟨x, hx⟩ := hex v
    obtain ⟨p⟩ := hconn.preconnected v x
    cases p with
    | nil => exact hx rfl
    | cons h _ => exact hv _ h

lemma cyc_adj (k a b : ℕ) (ha : a < k + 4) (hb : b < k + 4) :
    (cycleGraph (k + 4)).Adj ⟨a, ha⟩ ⟨b, hb⟩ ↔
      (a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b = k + 3) ∨ (b = 0 ∧ a = k + 3)) := by
  have key : ∀ x y : ℕ, x < k + 4 → y < k + 4 →
      ((k + 4 - y + x) % (k + 4) = 1 ↔ x = y + 1 ∨ (x = 0 ∧ y = k + 3)) := by
    intro x y hx hy
    rcases le_or_gt y x with h | h
    · rw [show k + 4 - y + x = (x - y) + (k + 4) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
  simp only
  rw [key a b ha hb, key b a hb ha]
  omega

lemma p_chordal [Finite V] (G : SimpleGraph V) (hT : Gᶜ.IsTree) :
    Chordal G ↔ Gᶜ.diam ≤ 3 := by
  have hc := hT.connected
  have ha := hT.isAcyclic
  have hne := hc.nonempty
  constructor
  · intro hch
    by_contra hd
    push_neg at hd
    obtain ⟨u, w, huw⟩ := Gᶜ.exists_dist_eq_diam
    obtain ⟨e, he⟩ := lev_desc hc (r := u) 4 (Gᶜ.dist u w - 4) w (by omega)
    obtain ⟨d, hde, hd3⟩ := lev_exists hc (k := 3) he
    obtain ⟨c, hcd, hc2⟩ := lev_exists hc (k := 2) hd3
    obtain ⟨b, hbc, hb1⟩ := lev_exists hc (k := 1) hc2
    have hub : Gᶜ.Adj u b := dist_eq_one_iff_adj.mp hb1
    have l0 : Gᶜ.dist u u = 0 := dist_self
    have gadj : ∀ x y, Gᶜ.dist u x + 2 ≤ Gᶜ.dist u y → G.Adj x y := by
      intro x y h
      have hne : x ≠ y := by rintro rfl; omega
      by_contra hg
      have := lev_adj hc ha ((compl_adj G x y).mpr ⟨hne, hg⟩) u
      omega
    have nadj : ∀ x y, Gᶜ.Adj x y → ¬G.Adj x y := fun x y h => ((compl_adj G x y).mp h).2
    have a1 : G.Adj u d := gadj _ _ (by omega)
    have a2 : G.Adj d b := (gadj _ _ (by omega)).symm
    have a3 : G.Adj b e := gadj _ _ (by omega)
    have a4 : G.Adj e u := (gadj _ _ (by omega)).symm
    have n1 : ¬G.Adj u b := nadj _ _ hub
    have n2 : ¬G.Adj d e := nadj _ _ hde
    have n1' : ¬G.Adj b u := fun h => n1 h.symm
    have n2' : ¬G.Adj e d := fun h => n2 h.symm
    let f : Fin (0 + 4) → V := fun i =>
      if i.val = 0 then u else if i.val = 1 then d else if i.val = 2 then b else e
    have hl : ∀ i : Fin (0 + 4), Gᶜ.dist u (f i) =
        if i.val = 0 then 0 else if i.val = 1 then 3 else if i.val = 2 then 1 else 4 := by
      intro i; simp only [f]; split_ifs <;> assumption
    apply hch 0
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · intro i j hij
      have hx := congrArg (Gᶜ.dist u) hij
      rw [hl, hl] at hx
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      split_ifs at hx <;> omega
    · intro i j
      obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      show G.Adj (f ⟨i, hi⟩) (f ⟨j, hj⟩) ↔ _
      rw [cyc_adj 0 i j hi hj]
      simp only [f]
      interval_cases i <;> interval_cases j <;>
        simp [a1, a2, a3, a4, a1.symm, a2.symm, a3.symm, a4.symm, n1, n2, n1', n2']
  · rintro hd k ⟨f⟩
    have hed : Gᶜ.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hc
    have hle : ∀ x y, ¬ 4 ≤ Gᶜ.dist x y := fun x y h => by
      have := (dist_le_diam hed (u := x) (v := y)).trans hd
      omega
    have TA : ∀ a b (ha' : a < k + 4) (hb' : b < k + 4), a ≠ b →
        ¬(a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b = k + 3) ∨ (b = 0 ∧ a = k + 3)) →
        Gᶜ.Adj (f ⟨a, ha'⟩) (f ⟨b, hb'⟩) := by
      intro a b ha' hb' hab hn
      rw [compl_adj]
      exact ⟨f.injective.ne (by simp [Fin.ext_iff, hab]),
        fun h => hn ((cyc_adj k a b ha' hb').mp (f.map_adj_iff.mp h))⟩
    have NA : ∀ a b (ha' : a < k + 4) (hb' : b < k + 4),
        (a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b = k + 3) ∨ (b = 0 ∧ a = k + 3)) →
        ¬Gᶜ.Adj (f ⟨a, ha'⟩) (f ⟨b, hb'⟩) := by
      intro a b ha' hb' h ht
      exact ((compl_adj G _ _).mp ht).2 (f.map_adj_iff.mpr ((cyc_adj k a b ha' hb').mpr h))
    have NE : ∀ a b (ha' : a < k + 4) (hb' : b < k + 4), a ≠ b → f ⟨a, ha'⟩ ≠ f ⟨b, hb'⟩ :=
      fun a b ha' hb' hab => f.injective.ne (by simp [Fin.ext_iff, hab])
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with hk | hk | hk
    · subst hk
      rcases two_k2 hc ha (TA 0 2 (by omega) (by omega) (by omega) (by omega))
        (TA 1 3 (by omega) (by omega) (by omega) (by omega))
        (NA 0 1 (by omega) (by omega) (by omega)) (NA 0 3 (by omega) (by omega) (by omega))
        (NA 2 1 (by omega) (by omega) (by omega)) (NA 2 3 (by omega) (by omega) (by omega))
        (NE 0 1 (by omega) (by omega) (by omega)) (NE 0 3 (by omega) (by omega) (by omega))
        (NE 2 1 (by omega) (by omega) (by omega)) (NE 2 3 (by omega) (by omega) (by omega))
        with h | h | h | h <;> exact hle _ _ h
    · subst hk
      exact no_pent hc ha (TA 0 2 (by omega) (by omega) (by omega) (by omega))
        (TA 2 4 (by omega) (by omega) (by omega) (by omega))
        (TA 4 1 (by omega) (by omega) (by omega) (by omega))
        (TA 1 3 (by omega) (by omega) (by omega) (by omega))
        (TA 3 0 (by omega) (by omega) (by omega) (by omega))
        (NE 0 4 (by omega) (by omega) (by omega)) (NE 0 1 (by omega) (by omega) (by omega))
    · exact no_tri hc ha (TA 0 2 (by omega) (by omega) (by omega) (by omega))
        (TA 2 4 (by omega) (by omega) (by omega) (by omega))
        (TA 4 0 (by omega) (by omega) (by omega) (by omega))

lemma p_path [Finite V] (G : SimpleGraph V) (hT : Gᶜ.IsTree) :
    PathShape Gᶜ ↔ ∀ v, codegree G v ≤ 2 :=
  ⟨fun h v => path_deg _ h v, fun h => tree_path _ hT.isAcyclic hT.connected.preconnected h⟩

lemma p_cat [Finite V] (G : SimpleGraph V) (hT : Gᶜ.IsTree) :
    PathShape (deleteCodegreeOne G)ᶜ ↔ ¬ Nonempty ((spider 2)ᶜ ↪g G) := by
  have hc := hT.connected
  have ha := hT.isAcyclic
  obtain ⟨ha', hp'⟩ := prune G ha hc.preconnected
  rw [emb_compl_iff]
  constructor
  · rintro hP ⟨f⟩
    have e0 : ∀ i : Fin 3, Gᶜ.Adj (f none) (f (some (i, 0))) :=
      fun i => f.map_adj_iff.mpr (by simp [spider, spiderAdj])
    have e1 : ∀ i : Fin 3, Gᶜ.Adj (f (some (i, 0))) (f (some (i, 1))) :=
      fun i => f.map_adj_iff.mpr (by simp [spider, spiderAdj])
    have mc : codegree G (f none) ≠ 1 := ne_one_of_two _ (e0 0) (e0 1) (f.injective.ne (by simp))
    have mA : ∀ i, codegree G (f (some (i, 0))) ≠ 1 :=
      fun i => ne_one_of_two _ (e0 i).symm (e1 i) (f.injective.ne (by simp))
    have := path_deg _ hP ⟨f none, mc⟩
    rw [deg_le2_iff] at this
    apply this
    refine ⟨⟨_, mA 0⟩, ⟨_, mA 1⟩, ⟨_, mA 2⟩, (del_adj G _ _).mpr (e0 0),
      (del_adj G _ _).mpr (e0 1), (del_adj G _ _).mpr (e0 2), ?_, ?_, ?_⟩ <;> simp
  · intro hn
    apply tree_path _ ha' hp'
    intro v
    rw [deg_le2_iff]
    rintro ⟨a, b, c, hva, hvb, hvc, hab, hac, hbc⟩
    apply hn
    rw [del_adj] at hva hvb hvc
    have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have hac' : a.1 ≠ c.1 := fun h => hac (Subtype.ext h)
    have hbc' : b.1 ≠ c.1 := fun h => hbc (Subtype.ext h)
    let U : Fin 3 → V := ![a.1, b.1, c.1]
    have hU : ∀ i, Gᶜ.Adj v.1 (U i) := by
      intro i; fin_cases i
      exacts [hva, hvb, hvc]
    have hUm : ∀ i, codegree G (U i) ≠ 1 := by
      intro i; fin_cases i
      exacts [a.2, b.2, c.2]
    have hUi : Function.Injective U := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [U] at h ⊢
      exacts [hab' h, hac' h, hab' h.symm, hbc' h, hac' h.symm, hbc' h.symm]
    have hother : ∀ i, ∃ w, Gᶜ.Adj (U i) w ∧ w ≠ v.1 :=
      fun i => exists_other _ (hU i).symm (hUm i)
    choose Wf hWf hWv using hother
    exact spider2 hc ha v.1 U Wf hU hUi hWf hWv

lemma p_lob [Finite V] (G : SimpleGraph V) (hT : Gᶜ.IsTree) :
    PathShape (deleteCodegreeOne (deleteCodegreeOne G))ᶜ ↔
      ¬ Nonempty ((spider 3)ᶜ ↪g G) := by
  have hc := hT.connected
  have ha := hT.isAcyclic
  obtain ⟨ha', hp'⟩ := prune G ha hc.preconnected
  obtain ⟨ha'', hp''⟩ := prune (deleteCodegreeOne G) ha' hp'
  rw [emb_compl_iff]
  constructor
  · rintro hP ⟨f⟩
    have e0 : ∀ i : Fin 3, Gᶜ.Adj (f none) (f (some (i, 0))) :=
      fun i => f.map_adj_iff.mpr (by simp [spider, spiderAdj])
    have e1 : ∀ i : Fin 3, Gᶜ.Adj (f (some (i, 0))) (f (some (i, 1))) :=
      fun i => f.map_adj_iff.mpr (by simp [spider, spiderAdj])
    have e2 : ∀ i : Fin 3, Gᶜ.Adj (f (some (i, 1))) (f (some (i, 2))) :=
      fun i => f.map_adj_iff.mpr (by simp [spider, spiderAdj])
    have mc : codegree G (f none) ≠ 1 := ne_one_of_two _ (e0 0) (e0 1) (f.injective.ne (by simp))
    have mA : ∀ i, codegree G (f (some (i, 0))) ≠ 1 :=
      fun i => ne_one_of_two _ (e0 i).symm (e1 i) (f.injective.ne (by simp))
    have mB : ∀ i, codegree G (f (some (i, 1))) ≠ 1 :=
      fun i => ne_one_of_two _ (e1 i).symm (e2 i) (f.injective.ne (by simp))
    have e0' : ∀ i, (deleteCodegreeOne G)ᶜ.Adj ⟨f none, mc⟩ ⟨f (some (i, 0)), mA i⟩ :=
      fun i => (del_adj G _ _).mpr (e0 i)
    have e1' : ∀ i, (deleteCodegreeOne G)ᶜ.Adj ⟨f (some (i, 0)), mA i⟩ ⟨f (some (i, 1)), mB i⟩ :=
      fun i => (del_adj G _ _).mpr (e1 i)
    have mc' : codegree (deleteCodegreeOne G) ⟨f none, mc⟩ ≠ 1 :=
      ne_one_of_two _ (e0' 0) (e0' 1) (by simp)
    have mA' : ∀ i, codegree (deleteCodegreeOne G) ⟨f (some (i, 0)), mA i⟩ ≠ 1 :=
      fun i => ne_one_of_two _ (e0' i).symm (e1' i) (by simp)
    have := path_deg _ hP ⟨⟨f none, mc⟩, mc'⟩
    rw [deg_le2_iff] at this
    apply this
    refine ⟨⟨_, mA' 0⟩, ⟨_, mA' 1⟩, ⟨_, mA' 2⟩, (del_adj _ _ _).mpr (e0' 0),
      (del_adj _ _ _).mpr (e0' 1), (del_adj _ _ _).mpr (e0' 2), ?_, ?_, ?_⟩ <;> simp
  · intro hn
    apply tree_path _ ha'' hp''
    intro v
    rw [deg_le2_iff]
    rintro ⟨a, b, c, hva, hvb, hvc, hab, hac, hbc⟩
    apply hn
    rw [del_adj] at hva hvb hvc
    have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have hac' : a.1 ≠ c.1 := fun h => hac (Subtype.ext h)
    have hbc' : b.1 ≠ c.1 := fun h => hbc (Subtype.ext h)
    let U : Fin 3 → {v // codegree G v ≠ 1} := ![a.1, b.1, c.1]
    have hU : ∀ i, (deleteCodegreeOne G)ᶜ.Adj v.1 (U i) := by
      intro i; fin_cases i
      exacts [hva, hvb, hvc]
    have hUm : ∀ i, codegree (deleteCodegreeOne G) (U i) ≠ 1 := by
      intro i; fin_cases i
      exacts [a.2, b.2, c.2]
    have hUi : Function.Injective U := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [U] at h ⊢
      exacts [hab' h, hac' h, hab' h.symm, hbc' h, hac' h.symm, hbc' h.symm]
    choose Wp hWp hWpv using fun i => exists_other _ (hU i).symm (hUm i)
    have hT1 : ∀ i, Gᶜ.Adj (Wp i).1 (U i).1 := fun i => ((del_adj G _ _).mp (hWp i)).symm
    choose X hX hXU using fun i => exists_other _ (hT1 i) (Wp i).2
    exact spider3 hc ha v.1.1 (fun i => (U i).1) (fun i => (Wp i).1) X
      (fun i => (del_adj G _ _).mp (hU i)) (fun i j h => hUi (Subtype.ext h))
      (fun i => (del_adj G _ _).mp (hWp i)) (fun i h => hWpv i (Subtype.ext h)) hX hXU

end main

end OMA.P415193

theorem OMA.solution : type_of% @OMA.S_mo_415193.main := by
  refine ⟨fun n G hn => ?_, fun n G hT => ?_⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact OMA.P415193.part1 G
  · refine ⟨OMA.P415193.p_color G hT, OMA.P415193.p_chordal G hT,
      fun h2 => OMA.P415193.p_disc G hT ?_, OMA.P415193.p_path G hT,
      OMA.P415193.p_cat G hT, OMA.P415193.p_lob G hT⟩
    intro v
    by_cases hv : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at hv; simp at hv⟩
    · exact ⟨⟨0, by omega⟩, fun h => hv (by rw [← h])⟩
