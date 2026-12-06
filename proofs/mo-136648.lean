import OMAStatements.S_mo_136648
open OMA.S_mo_136648

namespace OMA.Aux

section metric
variable {V W : Type*} {G : SimpleGraph V} {J : SimpleGraph W}

theorem dist_le_of_hom (f : G →g J) {u v : V} (h : G.Reachable u v) :
    J.dist (f u) (f v) ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  calc J.dist (f u) (f v) ≤ (p.map f).length := SimpleGraph.dist_le _
    _ = G.dist u v := by simp [hp]

def isoHom (e : G ≃g J) : G →g J := ⟨e, fun h => e.map_adj_iff.mpr h⟩

@[simp] theorem isoHom_apply (e : G ≃g J) (x : V) : isoHom e x = e x := rfl

theorem dist_iso (e : G ≃g J) (u v : V) : J.dist (e u) (e v) = G.dist u v := by
  by_cases h : G.Reachable u v
  · refine le_antisymm (dist_le_of_hom (isoHom e) h) ?_
    have h2 : J.Reachable (e u) (e v) := h.map (isoHom e)
    simpa using dist_le_of_hom (isoHom e.symm) h2
  · have h2 : ¬ J.Reachable (e u) (e v) := fun h2 => h (by
      simpa using h2.map (isoHom e.symm))
    rw [SimpleGraph.dist_eq_zero_of_not_reachable h, SimpleGraph.dist_eq_zero_of_not_reachable h2]

theorem edist_le_of_hom (f : G →g J) (u v : V) : J.edist (f u) (f v) ≤ G.edist u v := by
  by_cases h : G.Reachable u v
  · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_edist
    calc J.edist (f u) (f v) ≤ ((p.map f).length : ℕ∞) := SimpleGraph.edist_le _
      _ = G.edist u v := by simp [hp]
  · rw [SimpleGraph.edist_eq_top_of_not_reachable h]; exact le_top

theorem ediam_le_iso (e : G ≃g J) : J.ediam ≤ G.ediam := by
  unfold SimpleGraph.ediam SimpleGraph.eccent
  refine iSup_le fun a => iSup_le fun b => ?_
  have h := edist_le_of_hom (isoHom e) (e.symm a) (e.symm b)
  have h2 : J.edist a b ≤ G.edist (e.symm a) (e.symm b) := by simpa using h
  exact h2.trans (le_iSup_of_le (e.symm a) (le_iSup_of_le (e.symm b) le_rfl))

theorem ediam_iso (e : G ≃g J) : J.ediam = G.ediam :=
  le_antisymm (ediam_le_iso e) (ediam_le_iso e.symm)

theorem ncard_nbr (e : G ≃g J) (v : V) :
    (J.neighborSet (e v)).ncard = (G.neighborSet v).ncard := by
  have : J.neighborSet (e v) = e '' G.neighborSet v := by
    ext w
    constructor
    · intro hw
      refine ⟨e.symm w, ?_, by simp⟩
      have : J.Adj (e v) (e (e.symm w)) := by simpa using hw
      exact e.map_adj_iff.mp this
    · rintro ⟨x, hx, rfl⟩
      exact e.map_adj_iff.mpr hx
  rw [this, Set.ncard_image_of_injective _ e.injective]

end metric

variable {k : ℕ} {d : Fin k → ℕ}

theorem cond_iso {trees : Bool} {cap : Option ℕ} {G J : Graph d} (e : G ≃g J)
    (h : graphConditions trees cap G) : graphConditions trees cap J := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨e.connected_iff.mp h1, ?_, fun ht => (e.isTree_iff).mp (h3 ht), ?_⟩
  · simpa [SimpleGraph.diam, ediam_iso e] using h2
  · intro c hc v
    have := h4 c hc (e.symm v)
    have h5 := ncard_nbr e (e.symm v)
    simp only [RelIso.apply_symm_apply] at h5
    rw [h5]; exact this

theorem level_eq_zero_iff (v : Vertex d) : level v = 0 ↔ v = root d := by
  cases v with
  | inl u => simp [level, root]
  | inr p => simp [level, root]

theorem level_le (v : Vertex d) : level v ≤ k := by
  cases v with
  | inl u => simp [level]
  | inr p => simp only [level]; exact p.1.isLt

theorem pred_exists {G : SimpleGraph V} (hc : G.Connected) (a b : V) (hb : a ≠ b) :
    ∃ u, G.Adj b u ∧ G.dist a u + 1 = G.dist a b := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  obtain ⟨q, hq⟩ : ∃ q : G.Walk b a, q.length = G.dist a b := ⟨p.reverse, by simpa using hp⟩
  cases q with
  | nil => exact absurd rfl hb
  | @cons _ u _ h q' =>
    refine ⟨u, h, ?_⟩
    have h1 : G.dist a u ≤ q'.length := by
      have := SimpleGraph.dist_le q'.reverse
      simpa using this
    have h2 := SimpleGraph.Adj.diff_dist_adj (u := a) h
    simp only [SimpleGraph.Walk.length_cons] at hq
    omega

theorem fixedLayers_of_dist {G : Graph d} (hc : G.Connected)
    (h : ∀ v, level v = G.dist (root d) v) : fixedLayers d G := by
  constructor
  · intro u v huv
    rw [h u, h v]
    have := SimpleGraph.Adj.diff_dist_adj (u := root d) huv.symm
    omega
  · intro v hv
    obtain ⟨u, hu, hu2⟩ := pred_exists hc (root d) v (Ne.symm hv)
    exact ⟨u, hu, by rw [h u, h v]; exact hu2⟩

theorem dist_of_fixedLayers {G : Graph d} (hf : fixedLayers d G) (v : Vertex d) :
    G.Reachable (root d) v ∧ G.dist (root d) v = level v := by
  have hA : ∀ (a b : Vertex d) (p : G.Walk a b), level b ≤ level a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy q ih =>
      have := hf.1 y x hxy.symm
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have hB : ∀ n : ℕ, ∀ v : Vertex d, level v = n → ∃ p : G.Walk (root d) v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      have : v = root d := (level_eq_zero_iff v).mp hv
      subst this
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ n ih =>
      intro v hv
      have hne : v ≠ root d := fun h => by
        have := (level_eq_zero_iff v).mpr h; omega
      obtain ⟨u, hu, hu2⟩ := hf.2 v hne
      obtain ⟨p, hp⟩ := ih u (by omega)
      exact ⟨p.concat hu.symm, by simp [hp]⟩
  obtain ⟨p, hp⟩ := hB _ v rfl
  have hr : G.Reachable (root d) v := ⟨p⟩
  refine ⟨hr, le_antisymm ?_ ?_⟩
  · calc G.dist (root d) v ≤ p.length := SimpleGraph.dist_le p
      _ = level v := hp
  · obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
    have := hA _ _ q
    simpa [hq, level_eq_zero_iff, show level (root d) = 0 from rfl] using this


theorem ncard_level_zero : {v : Vertex d | level v = 0}.ncard = 1 := by
  have : {v : Vertex d | level v = 0} = {root d} := by
    ext v; simp [level_eq_zero_iff]
  rw [this]; simp

theorem ncard_level_succ (i : Fin k) : {v : Vertex d | level v = i.val + 1}.ncard = d i := by
  have : {v : Vertex d | level v = i.val + 1} =
      (fun a : Fin (d i) => (Sum.inr ⟨i, a⟩ : Vertex d)) '' Set.univ := by
    ext v
    cases v with
    | inl u => simp [level]
    | inr p =>
      obtain ⟨j, a⟩ := p
      simp only [level, Set.mem_ofPred_eq, Set.image_univ, Set.mem_range]
      constructor
      · intro h
        have : j = i := Fin.ext (by omega)
        subst this
        exact ⟨a, rfl⟩
      · rintro ⟨b, hb⟩
        simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at hb
        obtain ⟨h1, h2⟩ := hb
        subst h1
        rfl
  rw [this, Set.ncard_image_of_injective _ (by
    intro a b h
    simpa using h)]
  simp [Set.ncard_univ]

theorem ncard_level_big {c : ℕ} (hc : k < c) : {v : Vertex d | level v = c}.ncard = 0 := by
  have : {v : Vertex d | level v = c} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have := level_le v
    omega
  rw [this]; simp

theorem ncard_L : {g : Equiv.Perm (Vertex d) | ∀ v, level (g v) = level v}.ncard
    = ∏ i, (d i).factorial := by
  classical
  let f : Vertex d → Fin (k+1) := fun v => ⟨level v, Nat.lt_succ_of_le (level_le v)⟩
  have h1 : {g : Equiv.Perm (Vertex d) | ∀ v, level (g v) = level v} = {g : Equiv.Perm (Vertex d) | f ∘ ⇑g = f} := by
    ext g
    simp only [Set.mem_ofPred_eq, f, funext_iff, Function.comp_apply, Fin.mk.injEq]
  rw [h1, DomMulAct.stabilizer_ncard f, Fin.prod_univ_succ]
  have h0 : {a | f a = 0}.ncard = 1 := by
    have : {a | f a = 0} = {v : Vertex d | level v = 0} := by
      ext a
      simp [f, Fin.ext_iff]
    rw [this, ncard_level_zero]
  have hs : ∀ i : Fin k, {a | f a = i.succ}.ncard = d i := by
    intro i
    have : {a | f a = i.succ} = {v : Vertex d | level v = i.val + 1} := by
      ext a
      simp [f, Fin.ext_iff]
    rw [this, ncard_level_succ i]
  simp [h0, hs]

theorem profile_of_level {G : Graph d} (p : Equiv.Perm (Vertex d)) (r : Vertex d)
    (h : ∀ w, level (p w) = G.dist r w) : profile d G r := by
  intro i
  have h1 : Nat.card {w : Vertex d // level (p w) = i.val + 1} =
      Nat.card {v : Vertex d // level v = i.val + 1} :=
    Nat.card_congr (p.subtypeEquiv (fun a => Iff.rfl))
  have h2 : {v : Vertex d | G.dist r v = i.val + 1} = {w | level (p w) = i.val + 1} := by
    ext w; simp [h w]
  rw [h2]
  have := ncard_level_succ (d := d) i
  rw [← Nat.card_coe_set_eq] at this ⊢
  rw [← this]
  exact h1

theorem exists_perm_levels {G : Graph d} (hc : G.Connected) (hd : G.diam = k) (r : Vertex d)
    (hp : profile d G r) :
    ∃ p : Equiv.Perm (Vertex d), p r = root d ∧ ∀ w, level (p w) = G.dist r w := by
  classical
  have hed : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hc
  have hcard : ∀ c : ℕ, Nat.card {a : Vertex d // G.dist r a = c} =
      Nat.card {b : Vertex d // level b = c} := by
    intro c
    show Nat.card {a : Vertex d | G.dist r a = c} = Nat.card {b : Vertex d | level b = c}
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    rcases Nat.lt_or_ge k c with hk | hk
    · rw [ncard_level_big hk]
      have : {a : Vertex d | G.dist r a = c} = ∅ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have := SimpleGraph.dist_le_diam hed (u := r) (v := a)
        omega
      rw [this]; simp
    · rcases c with _ | c
      · rw [ncard_level_zero]
        have : {a : Vertex d | G.dist r a = 0} = {r} := by
          ext a
          simp [hc.dist_eq_zero_iff, eq_comm]
        rw [this]; simp
      · have := hp ⟨c, by omega⟩
        rw [ncard_level_succ ⟨c, by omega⟩]
        exact this
  have e : ∀ c, {a : Vertex d // G.dist r a = c} ≃ {b : Vertex d // level b = c} := fun c =>
    Classical.choice (Finite.card_eq.mp (hcard c))
  refine ⟨Equiv.ofFiberEquiv e, ?_, fun w => Equiv.ofFiberEquiv_map e w⟩
  have := Equiv.ofFiberEquiv_map e r
  simp only [SimpleGraph.dist_self] at this
  exact (level_eq_zero_iff _).mp this


def act (p : Equiv.Perm (Vertex d)) (G : Graph d) : Graph d := G.comap p.symm

theorem act_adj (p : Equiv.Perm (Vertex d)) (G : Graph d) (a b : Vertex d) :
    (act p G).Adj a b ↔ G.Adj (p.symm a) (p.symm b) := Iff.rfl

theorem act_adj_apply (p : Equiv.Perm (Vertex d)) (G : Graph d) (u v : Vertex d) :
    (act p G).Adj (p u) (p v) ↔ G.Adj u v := by
  simp [act_adj]

def actIso (p : Equiv.Perm (Vertex d)) (G : Graph d) : G ≃g act p G :=
  { toEquiv := p, map_rel_iff' := by intro u v; exact act_adj_apply p G u v }

@[simp] theorem actIso_apply (p : Equiv.Perm (Vertex d)) (G : Graph d) (x : Vertex d) :
    actIso p G x = p x := rfl

theorem act_one (G : Graph d) : act 1 G = G := by
  ext u v
  exact Iff.rfl

theorem act_mul (p q : Equiv.Perm (Vertex d)) (G : Graph d) : act (p * q) G = act p (act q G) := by
  ext u v
  simp [act_adj, Equiv.Perm.mul_def]

theorem act_eq_self_iff (a : Equiv.Perm (Vertex d)) (G : Graph d) :
    act a G = G ↔ ∀ u v, G.Adj (a u) (a v) ↔ G.Adj u v := by
  constructor
  · intro h u v
    rw [← act_adj_apply a G u v, h]
  · intro h
    ext x y
    rw [act_adj]
    have := h (a.symm x) (a.symm y)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm

def good (trees : Bool) (cap : Option ℕ) (G : Graph d) : Prop :=
  graphConditions trees cap G ∧ fixedLayers d G

theorem good_iff {trees : Bool} {cap : Option ℕ} {G : Graph d} (hG : graphConditions trees cap G)
    (p : Equiv.Perm (Vertex d)) :
    good trees cap (act p G) ↔ ∀ w, level (p w) = G.dist (p.symm (root d)) w := by
  have hc' := cond_iso (actIso p G) hG
  constructor
  · rintro ⟨_, hf⟩ w
    have h1 := (dist_of_fixedLayers hf (p w)).2
    have h2 := dist_iso (actIso p G) (p.symm (root d)) w
    simp only [actIso_apply, Equiv.apply_symm_apply] at h2
    rw [← h1, h2]
  · intro h
    refine ⟨hc', fixedLayers_of_dist hc'.1 (fun v => ?_)⟩
    have h2 := dist_iso (actIso p G) (p.symm (root d)) (p.symm v)
    simp only [actIso_apply, Equiv.apply_symm_apply] at h2
    rw [h2, ← h (p.symm v)]
    simp

theorem card_fibers {α β : Type*} [Finite α] (P : α → Prop) (f : α → β) (c : ℕ)
    (hc : ∀ b, (∃ a, P a ∧ f a = b) → Nat.card {a // P a ∧ f a = b} = c) :
    Nat.card {a // P a} = Nat.card {b // ∃ a, P a ∧ f a = b} * c := by
  classical
  have : Finite {a // P a} := inferInstance
  have : Finite {b // ∃ a, P a ∧ f a = b} := by
    have : Finite (Set.range f) := inferInstance
    exact Finite.of_injective (fun b : {b // ∃ a, P a ∧ f a = b} =>
      (⟨b.1, by obtain ⟨a, _, ha⟩ := b.2; exact ⟨a, ha⟩⟩ : Set.range f))
      (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
  have := Fintype.ofFinite {b // ∃ a, P a ∧ f a = b}
  let e : {a // P a} ≃ Σ b : {b // ∃ a, P a ∧ f a = b}, {a // P a ∧ f a = b.1} :=
    { toFun := fun a => ⟨⟨f a.1, a.1, a.2, rfl⟩, ⟨a.1, a.2, rfl⟩⟩
      invFun := fun x => ⟨x.2.1, x.2.2.1⟩
      left_inv := fun a => rfl
      right_inv := by
        rintro ⟨⟨b, hb⟩, ⟨a, ha, h⟩⟩
        change f a = b at h
        subst h
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  rw [Finset.sum_congr rfl (fun b _ => hc b.1 b.2)]
  simp [Nat.card_eq_fintype_card]

theorem isoClass_eq_of_iso (rt : Bool) {G J : Graph d} (e : G ≃g J)
    (he : rt = true → e (root d) = root d) : isoClass d rt G = isoClass d rt J := by
  ext K
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨e.symm.trans f, fun h => ?_⟩
    have h2 := he h
    have h3 : e.symm (root d) = root d := by
      apply e.injective
      simp [h2]
    simp only [RelIso.trans_apply, h3]
    exact hf h
  · rintro ⟨f, hf⟩
    refine ⟨e.trans f, fun h => ?_⟩
    simp only [RelIso.trans_apply, he h]
    exact hf h


def Zp (rt : Bool) (trees : Bool) (cap : Option ℕ) (G : Graph d) (p : Equiv.Perm (Vertex d)) : Prop :=
  (rt = true → p (root d) = root d) ∧ good trees cap (act p G)

theorem profile_root {trees : Bool} {cap : Option ℕ} {G : Graph d} (hg : good trees cap G) :
    profile d G (root d) :=
  profile_of_level 1 (root d) (fun w => by
    have := (dist_of_fixedLayers hg.2 w).2
    simpa using this.symm)

theorem fiberA (rt : Bool) {trees : Bool} {cap : Option ℕ} {G : Graph d}
    (hG : graphConditions trees cap G) (r : Vertex d)
    (hr : profile d G r ∧ (rt = true → r = root d)) :
    Nat.card {p // Zp rt trees cap G p ∧ p.symm (root d) = r} = ∏ i, (d i).factorial := by
  obtain ⟨p0, hp0r, hp0⟩ := exists_perm_levels hG.1 hG.2.1 r hr.1
  have hs0 : p0.symm (root d) = r := by
    rw [Equiv.symm_apply_eq]; exact hp0r.symm
  have e : {p // Zp rt trees cap G p ∧ p.symm (root d) = r} ≃
      {l : Equiv.Perm (Vertex d) // ∀ v, level (l v) = level v} :=
    Equiv.subtypeEquiv (Equiv.mulRight p0⁻¹) (fun p => by
      have key : ∀ v, (Equiv.mulRight p0⁻¹ p) v = p (p0.symm v) := fun v => by
        simp [Equiv.Perm.mul_apply]
      simp only [key]
      constructor
      · rintro ⟨⟨hrt, hgood⟩, hs⟩ v
        have hl := (good_iff hG p).mp hgood
        rw [hl (p0.symm v), hs, ← hp0 (p0.symm v)]
        simp
      · intro h
        have hroot : p r = root d := by
          have := h (root d)
          rw [hs0] at this
          exact (level_eq_zero_iff _).mp (by simpa [show level (root d) = 0 from rfl] using this)
        have hs : p.symm (root d) = r := by
          rw [Equiv.symm_apply_eq]; exact hroot.symm
        refine ⟨⟨fun hrt => ?_, (good_iff hG p).mpr (fun w => ?_)⟩, hs⟩
        · have h' := hr.2 hrt
          rw [h'] at hroot; exact hroot
        · have := h (p0 w)
          simp only [Equiv.symm_apply_apply] at this
          rw [this, hs, hp0])
  rw [Nat.card_congr e, ← ncard_L]
  exact (Nat.card_coe_set_eq _)

theorem rangeA (rt : Bool) {trees : Bool} {cap : Option ℕ} {G : Graph d}
    (hG : graphConditions trees cap G) (r : Vertex d) :
    (∃ p, Zp rt trees cap G p ∧ p.symm (root d) = r) ↔ (profile d G r ∧ (rt = true → r = root d)) := by
  constructor
  · rintro ⟨p, ⟨hrt, hgood⟩, hs⟩
    have hl := (good_iff hG p).mp hgood
    rw [hs] at hl
    refine ⟨profile_of_level p r hl, fun h => ?_⟩
    rw [← hs, Equiv.symm_apply_eq]
    exact (hrt h).symm
  · intro hr
    obtain ⟨p0, hp0r, hp0⟩ := exists_perm_levels hG.1 hG.2.1 r hr.1
    have hs0 : p0.symm (root d) = r := by
      rw [Equiv.symm_apply_eq]; exact hp0r.symm
    refine ⟨p0, ⟨fun h => ?_, (good_iff hG p0).mpr (fun w => ?_)⟩, hs0⟩
    · have h' := hr.2 h
      rw [h'] at hp0r; exact hp0r
    · rw [hs0]; exact hp0 w

theorem fiberB (rt : Bool) {trees : Bool} {cap : Option ℕ} {G : Graph d}
    (q : Equiv.Perm (Vertex d)) (hq : Zp rt trees cap G q) :
    Nat.card {p // Zp rt trees cap G p ∧ act p G = act q G} = automorphisms d rt G := by
  have e : {p // Zp rt trees cap G p ∧ act p G = act q G} ≃
      {p : Equiv.Perm (Vertex d) // (rt = true → p (root d) = root d) ∧
        ∀ u v, G.Adj (p u) (p v) ↔ G.Adj u v} :=
    Equiv.subtypeEquiv (Equiv.mulLeft q⁻¹) (fun p => by
      have key : (Equiv.mulLeft q⁻¹) p = q⁻¹ * p := rfl
      rw [key]
      have hqroot : ∀ h : rt = true, q⁻¹ (root d) = root d := fun h => by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (hq.1 h).symm
      constructor
      · rintro ⟨⟨hrt, hgood⟩, hact⟩
        refine ⟨fun h => ?_, ?_⟩
        · rw [Equiv.Perm.mul_apply, hrt h]; exact hqroot h
        · rw [← act_eq_self_iff, act_mul, hact, ← act_mul]; simp [act_one]
      · rintro ⟨hrt, haut⟩
        have h1 : act (q⁻¹ * p) G = G := (act_eq_self_iff _ _).mpr haut
        have hact : act p G = act q G := by
          have : p = q * (q⁻¹ * p) := by simp
          rw [this, act_mul, h1]
        refine ⟨⟨fun h => ?_, by rw [hact]; exact hq.2⟩, hact⟩
        · have := hrt h
          rw [Equiv.Perm.mul_apply] at this
          have h2 := hqroot h
          have h4 : p (root d) = q (root d) := by
            have h3 : q⁻¹ (p (root d)) = root d := this
            rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq] at h3
            exact h3
          rw [h4]; exact hq.1 h)
  rw [Nat.card_congr e, automorphisms, ← Nat.card_coe_set_eq]
  rfl

theorem rangeB (rt : Bool) {trees : Bool} {cap : Option ℕ} {G : Graph d} (y : Graph d) :
    (∃ p, Zp rt trees cap G p ∧ act p G = y) ↔
      (good trees cap y ∧ isoClass d rt y = isoClass d rt G) := by
  constructor
  · rintro ⟨p, ⟨hrt, hgood⟩, rfl⟩
    exact ⟨hgood, (isoClass_eq_of_iso rt (actIso p G) hrt).symm⟩
  · rintro ⟨hgood, hcl⟩
    have hy : y ∈ isoClass d rt y := ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩
    rw [hcl] at hy
    obtain ⟨e, he⟩ := hy
    have hact : act e.toEquiv G = y := by
      ext a b
      rw [act_adj]
      exact e.symm.map_adj_iff
    refine ⟨e.toEquiv, ⟨he, by rw [hact]; exact hgood⟩, hact⟩


theorem key (rt : Bool) {trees : Bool} {cap : Option ℕ} {G : Graph d} (hg : good trees cap G) :
    Nat.card {y // good trees cap y ∧ isoClass d rt y = isoClass d rt G} * automorphisms d rt G
      = (if rt = true then 1 else {v | profile d G v}.ncard) * ∏ i, (d i).factorial := by
  have hA := card_fibers (Zp rt trees cap G) (fun p => p.symm (root d)) (∏ i, (d i).factorial)
    (fun r hr => by
      obtain ⟨p, hp, hs⟩ := hr
      exact fiberA rt hg.1 r ((rangeA rt hg.1 r).mp ⟨p, hp, hs⟩))
  have hB := card_fibers (Zp rt trees cap G) (fun p => act p G) (automorphisms d rt G)
    (fun b hb => by
      obtain ⟨q, hq, hbq⟩ := hb
      subst hbq
      exact fiberB rt q hq)
  have hNA : Nat.card {r // ∃ p, Zp rt trees cap G p ∧ p.symm (root d) = r} =
      (if rt = true then 1 else {v | profile d G v}.ncard) := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun r => rangeA rt hg.1 r))]
    by_cases h : rt = true
    · have : {r : Vertex d | profile d G r ∧ (rt = true → r = root d)} = {root d} := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, h, true_implies]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨profile_root hg, rfl⟩
      rw [if_pos h]
      show Nat.card ↥{r : Vertex d | profile d G r ∧ (rt = true → r = root d)} = 1
      rw [this]; simp
    · have : {r : Vertex d | profile d G r ∧ (rt = true → r = root d)} = {v | profile d G v} := by
        ext r
        simp [h]
      rw [if_neg h]
      show Nat.card ↥{r : Vertex d | profile d G r ∧ (rt = true → r = root d)} = _
      rw [this, Nat.card_coe_set_eq]
  have hNB : Nat.card {b // ∃ p, Zp rt trees cap G p ∧ act p G = b} =
      Nat.card {y // good trees cap y ∧ isoClass d rt y = isoClass d rt G} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun y => rangeB rt y))
  rw [hNA] at hA
  rw [hNB] at hB
  rw [← hA, hB]

theorem aut_pos (rt : Bool) (G : Graph d) : 0 < automorphisms d rt G := by
  unfold automorphisms
  apply Set.ncard_pos (Set.toFinite _) |>.mpr
  exact ⟨1, fun _ => rfl, fun _ _ => Iff.rfl⟩

theorem card_image_eq_sum {α β : Type*} [DecidableEq β] (T : Finset α) (φ : α → β) :
    ((T.image φ).card : ℚ) = ∑ x ∈ T, 1 / ((T.filter (fun y => φ y = φ x)).card : ℚ) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := T.image φ) (g := φ)
    (fun x hx => Finset.mem_image_of_mem φ hx)]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  have h1 : ∀ x ∈ T.filter (fun y => φ y = b),
      1 / ((T.filter (fun y => φ y = φ x)).card : ℚ) = 1 / ((T.filter (fun y => φ y = b)).card : ℚ) := by
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hpos : 0 < (T.filter (fun y => φ y = b)).card := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have : ((T.filter (fun y => φ y = b)).card : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp
  field_simp

theorem main_gen (rt trees : Bool) (cap : Option ℕ) :
    (classCount d rt trees cap : ℚ) = labeledSum d rt trees cap := by
  classical
  have himg : isoClass d rt '' {G : Graph d | graphConditions trees cap G ∧
      ∃ r : Vertex d, (rt = true → r = root d) ∧ profile d G r} =
      isoClass d rt '' {G : Graph d | good trees cap G} := by
    ext C
    constructor
    · rintro ⟨G, ⟨hc, r, hr, hp⟩, rfl⟩
      obtain ⟨p0, hp0r, hp0⟩ := exists_perm_levels hc.1 hc.2.1 r hp
      have hs0 : p0.symm (root d) = r := by
        rw [Equiv.symm_apply_eq]; exact hp0r.symm
      refine ⟨act p0 G, (good_iff hc p0).mpr (fun w => by rw [hs0]; exact hp0 w), ?_⟩
      refine (isoClass_eq_of_iso rt (actIso p0 G) (fun h => ?_)).symm
      have h' := hr h
      show p0 (root d) = root d
      rw [h'] at hp0r; exact hp0r
    · rintro ⟨G, hg, rfl⟩
      exact ⟨G, ⟨hg.1, root d, fun _ => rfl, profile_root hg⟩, rfl⟩
  set T : Finset (Graph d) := Finset.univ.filter (fun G => graphConditions trees cap G ∧ fixedLayers d G)
    with hT
  have h1 : classCount d rt trees cap = (T.image (isoClass d rt)).card := by
    unfold classCount
    rw [himg, ← Set.ncard_coe_finset]
    congr 1
    ext C
    simp [hT, good]
  rw [h1, card_image_eq_sum]
  unfold labeledSum
  rw [← Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hg : good trees cap x := by
    have := (Finset.mem_filter.mp hx).2
    exact this
  have hk := key rt hg
  have hfib : (T.filter (fun y => isoClass d rt y = isoClass d rt x)).card =
      Nat.card {y // good trees cap y ∧ isoClass d rt y = isoClass d rt x} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  rw [hfib]
  set F := Nat.card {y // good trees cap y ∧ isoClass d rt y = isoClass d rt x} with hF
  have hFpos : 0 < F := by
    rw [hF]
    exact Finite.card_pos_iff.mpr ⟨⟨x, hg, rfl⟩⟩
  have hapos := aut_pos rt x
  have hkQ : (F : ℚ) * (automorphisms d rt x : ℚ) =
      (if rt = true then (1 : ℚ) else ({v | profile d x v}.ncard : ℚ)) *
        ∏ i, ((d i).factorial : ℚ) := by
    have := congrArg (fun n : ℕ => (n : ℚ)) hk
    simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_ite, Nat.cast_one] at this
    exact this
  have hF0 : (F : ℚ) ≠ 0 := by exact_mod_cast hFpos.ne'
  have ha0 : (automorphisms d rt x : ℚ) ≠ 0 := by exact_mod_cast hapos.ne'
  have hprod : (if rt = true then (1 : ℚ) else ({v | profile d x v}.ncard : ℚ)) *
        ∏ i, ((d i).factorial : ℚ) ≠ 0 := by
    rw [← hkQ]; exact mul_ne_zero hF0 ha0
  have hρ : (if rt = true then (1 : ℚ) else ({v | profile d x v}.ncard : ℚ)) ≠ 0 :=
    left_ne_zero_of_mul hprod
  have hL : ∏ i, ((d i).factorial : ℚ) ≠ 0 := right_ne_zero_of_mul hprod
  rw [div_div, div_eq_div_iff hF0 hprod]
  linarith

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_136648.main := by
  intro k d c
  exact ⟨OMA.Aux.main_gen (d := d) true true none, OMA.Aux.main_gen (d := d) true true (some c),
    OMA.Aux.main_gen (d := d) false false none⟩
