import OMAStatements.S_mo_178234

/-!
# Positions in well-orders of the finite graph minors

Source https://mathoverflow.net/questions/178234

The initial sequence need only reflect the minor order. To complete it
without changing the ambient order type, fit a copy of the old tail above
the target graph by adjoining universal vertices. This operation reflects
minors. At each index instead of taking the indicated graph, take a
least-weight still unused minor. This adds missing predecessors at no cost
in order type, without using up any later requirement. The given position
is forced since every proper minor occurs in the initial sequence.
-/

open Set OMA.S_mo_178234

namespace MinorPositions

noncomputable section

/-- Propagation across adjacent pairs characterizes a connected branch set. -/
theorem branch_iff {V : Type} (G : SimpleGraph V) (S : Set V) :
    (G.induce S).Connected ↔ S.Nonempty ∧
      ∀ P : V → Prop, (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → P x → P y) →
        ∀ x ∈ S, ∀ y ∈ S, P x → P y := by
  rw [SimpleGraph.connected_iff, Set.nonempty_coe_sort]
  constructor
  · rintro ⟨hc, hn⟩
    refine ⟨hn, ?_⟩
    intro P hp x hx y hy
    have step (a b : S) (w : (G.induce S).Walk a b) : P a.val → P b.val := by
      induction w with
      | nil => exact id
      | @cons u v z h _ ih => exact fun hu => ih (hp _ u.property _ v.property h hu)
    obtain ⟨w⟩ := hc ⟨x, hx⟩ ⟨y, hy⟩
    exact step _ _ w
  · rintro ⟨hn, h⟩
    refine ⟨?_, hn⟩
    intro x y
    let P := fun z => ∀ hz : z ∈ S, (G.induce S).Reachable x ⟨z, hz⟩
    have hp : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → P a → P b := by
      intro a ha b hb hab hpa hb'
      exact (hpa ha).trans (SimpleGraph.Adj.reachable (G := G.induce S) hab)
    exact h P hp _ x.property _ y.property (fun _ => .rfl) y.property

theorem minor_of_map {G H : Graph} (f : Fin G.1 → Fin H.1)
    (hi : Function.Injective f)
    (ha : ∀ u v, G.2.Adj u v → H.2.Adj (f u) (f v)) : Minor G H := by
  refine ⟨fun x => {f x}, ?_, ?_, ?_⟩
  · intro x
    rw [branch_iff]
    refine ⟨singleton_nonempty _, ?_⟩
    rintro P _ _ rfl _ rfl
    exact id
  · intro u v h
    exact Set.disjoint_singleton_left.mpr fun e => h (hi e)
  · exact fun u v huv => ⟨f u, rfl, f v, rfl, ha u v huv⟩

theorem minor_refl (G : Graph) : Minor G G :=
  minor_of_map id Function.injective_id (fun _ _ h => h)

theorem minor_trans {G H K : Graph} (h : Minor G H) (k : Minor H K) : Minor G K := by
  obtain ⟨B, hb, hb', he⟩ := h
  obtain ⟨D, hd, hd', hf⟩ := k
  let C (u : Fin G.1) := {x | ∃ y ∈ B u, x ∈ D y}
  have hc (u : Fin G.1) : (K.2.induce (C u)).Connected := by
    rw [branch_iff]
    obtain ⟨y, hy⟩ := ((branch_iff _ _).mp (hb u)).1
    obtain ⟨z, hz⟩ := ((branch_iff _ _).mp (hd y)).1
    refine ⟨⟨z, y, hy, hz⟩, ?_⟩
    intro P hp
    have spread (t : Fin H.1) (ht : t ∈ B u) :
        ∀ a ∈ D t, ∀ b ∈ D t, P a → P b :=
      ((branch_iff _ _).mp (hd t)).2 P fun _ ha _ hb'' =>
        hp _ ⟨t, ht, ha⟩ _ ⟨t, ht, hb''⟩
    let Q := fun t => ∃ a ∈ D t, P a
    have hq : ∀ s ∈ B u, ∀ t ∈ B u, H.2.Adj s t → Q s → Q t := by
      rintro s hs t ht hst ⟨a, ha, hpa⟩
      obtain ⟨b, hbb, c, hcc, hbc⟩ := hf s t hst
      exact ⟨c, hcc, hp b ⟨s, hs, hbb⟩ c ⟨t, ht, hcc⟩ hbc
        (spread s hs a ha b hbb hpa)⟩
    rintro a ⟨s, hs, ha⟩ b ⟨t, ht, hbb⟩ hpa
    obtain ⟨c, hcc, hpc⟩ :=
      ((branch_iff _ _).mp (hb u)).2 Q hq s hs t ht ⟨a, ha, hpa⟩
    exact spread t ht c hcc b hbb hpc
  refine ⟨C, hc, ?_, ?_⟩
  · intro u v huv
    apply Set.disjoint_left.mpr
    rintro x ⟨a, ha, hxa⟩ ⟨b, hbb, hxb⟩
    have hab : a ≠ b := fun h' => Set.disjoint_left.mp (hb' u v huv) ha (h' ▸ hbb)
    exact Set.disjoint_left.mp (hd' a b hab) hxa hxb
  · intro u v huv
    obtain ⟨a, ha, b, hbb, hab⟩ := he u v huv
    obtain ⟨x, hx, y, hy, hxy⟩ := hf a b hab
    exact ⟨x, ⟨a, ha, hx⟩, y, ⟨b, hbb, hy⟩, hxy⟩

theorem le_iff {G H : Graph} : cl G ≤ cl H ↔ Minor G H :=
  ⟨fun h => h (show G ∈ ideal G from minor_refl G), fun h _ hx => minor_trans hx h⟩

theorem minor_size {G H : Graph} (h : Minor G H) : G.1 ≤ H.1 := by
  obtain ⟨B, hb, hd, -⟩ := h
  choose f hf using fun v => ((branch_iff _ _).mp (hb v)).1
  have hi : Function.Injective f := by
    intro u v h
    by_contra hn
    exact Set.disjoint_left.mp (hd u v hn) (hf u) (by rw [h]; exact hf v)
  simpa using Fintype.card_le_of_injective f hi

theorem all_reps (x : Classes) : ∃ G : Graph, cl G = x := by
  obtain ⟨G, hg⟩ := x.property
  exact ⟨G, Subtype.ext hg⟩

def rep (x : Classes) : Graph := (all_reps x).choose

theorem cl_rep (x : Classes) : cl (rep x) = x := (all_reps x).choose_spec

theorem finite_ideal (x : Classes) : (Iic x).Finite := by
  have hs : (⋃ n ∈ Iic (rep x).1, range (fun G : SimpleGraph (Fin n) => cl ⟨n, G⟩)).Finite :=
    (Set.finite_Iic _).biUnion fun _ _ => finite_range _
  apply hs.subset
  intro y hy
  obtain ⟨⟨n, G⟩, rfl⟩ := all_reps y
  have h : cl ⟨n, G⟩ ≤ cl (rep x) := by rw [cl_rep]; exact hy
  exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨minor_size (le_iff.mp h), G, rfl⟩⟩

end

noncomputable section

/-- Adjoin one new vertex adjacent to every old vertex. -/
abbrev cone (G : Graph) : Graph :=
  ⟨G.1 + 1, {
    Adj := fun x y => x ≠ y ∧ ∀ u v : Fin G.1, x = u.succ → y = v.succ → G.2.Adj u v
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun u v hu hv => (h.2 v u hv hu).symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }⟩

theorem cone_adj (G : Graph) {u v : Fin G.1} :
    (cone G).2.Adj u.succ v.succ ↔ G.2.Adj u v := by
  refine ⟨fun h => h.2 _ _ rfl rfl, fun h => ⟨fun e => h.ne (Fin.succ_inj.mp e), ?_⟩⟩
  intro a b ha hb
  rwa [← Fin.succ_inj.mp ha, ← Fin.succ_inj.mp hb]

theorem apex (G : Graph) (v : Fin G.1) : (cone G).2.Adj 0 v.succ :=
  ⟨(Fin.succ_ne_zero v).symm, fun u _ h => ((Fin.succ_ne_zero u) h.symm).elim⟩

theorem le_cone (G : Graph) : cl G ≤ cl (cone G) :=
  le_iff.mpr (minor_of_map Fin.succ (fun _ _ h => Fin.succ_inj.mp h)
    (fun _ _ h => (cone_adj G).mpr h))

theorem as_succ {n : ℕ} {x : Fin (n + 1)} (hx : x ≠ 0) : ∃ y : Fin n, x = y.succ := by
  cases x using Fin.cases with
  | zero => exact (hx rfl).elim
  | succ y => exact ⟨y, rfl⟩

/-- A branch avoiding the apex stays connected when the apex is deleted. -/
theorem old_branch {H : Graph} (S : Set (Fin (H.1 + 1)))
    (hc : ((cone H).2.induce S).Connected) (hz : 0 ∉ S) :
    (H.2.induce {x | x.succ ∈ S}).Connected := by
  rw [branch_iff] at hc ⊢
  obtain ⟨z, hzs⟩ := hc.1
  obtain ⟨w, rfl⟩ := as_succ (show z ≠ 0 from fun e => hz (e ▸ hzs))
  refine ⟨⟨w, hzs⟩, ?_⟩
  intro P hp x hx y hy hpx
  let Q := fun z => ∃ a : Fin H.1, z = a.succ ∧ P a
  have hq : ∀ a ∈ S, ∀ b ∈ S, (cone H).2.Adj a b → Q a → Q b := by
    rintro _ ha b hb hab ⟨u, rfl, hu⟩
    obtain ⟨v, rfl⟩ := as_succ (show b ≠ 0 from fun e => hz (e ▸ hb))
    exact ⟨v, rfl, hp _ ha _ hb ((cone_adj H).mp hab) hu⟩
  obtain ⟨a, ha, hpa⟩ := hc.2 Q hq _ hx _ hy ⟨x, rfl, hpx⟩
  rwa [Fin.succ_inj.mp ha]

/-- Delete the one source vertex whose branch uses the target apex
(or the source apex if no branch does). If an old vertex was deleted,
the universal source vertex can stand in for it. -/
theorem reflect_cone {G H : Graph} (h : cl (cone G) ≤ cl (cone H)) : cl G ≤ cl H := by
  obtain ⟨B, hc, hd, he⟩ := le_iff.mp h
  obtain ⟨q, hq⟩ : ∃ q : Fin (G.1 + 1), ∀ v, 0 ∈ B v → v = q := by
    by_cases hz : ∃ v, 0 ∈ B v
    · obtain ⟨q, hq⟩ := hz
      exact ⟨q, fun v hv => by_contra fun hn => Set.disjoint_left.mp (hd v q hn) hv hq⟩
    · exact ⟨0, fun v hv => (hz ⟨v, hv⟩).elim⟩
  let f (v : Fin G.1) : Fin (G.1 + 1) := if v.succ = q then 0 else v.succ
  have hf (v : Fin G.1) : 0 ∉ B (f v) := by
    intro hz
    have h := hq _ hz
    change f v = q at h
    unfold f at h
    split at h
    · rename_i hv
      exact Fin.succ_ne_zero v (hv.trans h.symm)
    · contradiction
  have hi : Function.Injective f := by
    intro a b hab
    unfold f at hab
    split at hab <;> split at hab
    · exact Fin.succ_inj.mp (by grind)
    · exact (Fin.succ_ne_zero b hab.symm).elim
    · exact (Fin.succ_ne_zero a hab).elim
    · exact Fin.succ_inj.mp hab
  have hadj (a b : Fin G.1) (hab : G.2.Adj a b) : (cone G).2.Adj (f a) (f b) := by
    unfold f
    split <;> split
    · exact (hab.ne (Fin.succ_inj.mp (by grind))).elim
    · exact apex G b
    · exact (apex G a).symm
    · exact (cone_adj G).mpr hab
  refine le_iff.mpr ⟨fun v => {x | x.succ ∈ B (f v)},
    fun v => old_branch _ (hc (f v)) (hf v), ?_, ?_⟩
  · intro u v huv
    exact Set.disjoint_left.mpr fun _ ha hb =>
      Set.disjoint_left.mp (hd _ _ (hi.ne huv)) ha hb
  · intro u v huv
    obtain ⟨x, hx, y, hy, hxy⟩ := he _ _ (hadj u v huv)
    obtain ⟨a, rfl⟩ := as_succ (show x ≠ 0 from fun e => hf u (e ▸ hx))
    obtain ⟨b, rfl⟩ := as_succ (show y ≠ 0 from fun e => hf v (e ▸ hy))
    exact ⟨a, hx, b, hy, (cone_adj H).mp hxy⟩

def cones : ℕ → Graph → Graph
  | 0, G => G
  | n + 1, G => cone (cones n G)

theorem reflect_cones {G H : Graph} (n : ℕ)
    (h : cl (cones n G) ≤ cl (cones n H)) : cl G ≤ cl H := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (reflect_cone h)

theorem le_cones (G : Graph) (n : ℕ) : cl G ≤ cl (cones n G) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_cone _)

theorem clique_cones (n : ℕ) (G : Graph) :
    ∃ f : Fin n → Fin (cones n G).1, ∀ i j, i ≠ j → (cones n G).2.Adj (f i) (f j) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    let g : Fin (n + 1) → Fin ((cones n G).1 + 1) :=
      Fin.cases 0 (fun i => (f i).succ)
    refine ⟨g, ?_⟩
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (h rfl).elim
    · exact apex _ _
    · exact (apex _ _).symm
    · exact (cone_adj _).mpr (hf _ _ (fun he => h (congrArg Fin.succ he)))

theorem dominates (H G : Graph) : cl H ≤ cl (cones H.1 G) := by
  obtain ⟨f, hf⟩ := clique_cones H.1 G
  have hi : Function.Injective f := fun i j h => by_contra fun hn => (hf i j hn).ne h
  exact le_iff.mpr (minor_of_map f hi fun i j hij => hf i j hij.ne)

end

noncomputable section

theorem nat_codes : ∃ c : Classes → ℕ, Function.Injective c := by
  have : Countable Classes := (Set.countable_range ideal).to_subtype
  exact Countable.exists_injective_nat Classes

def code : Classes → ℕ := nat_codes.choose

def weight (x : Classes) : ℕ := ∑ y ∈ (finite_ideal x).toFinset, (code y + 1)

theorem small_weights (n : ℕ) : {x | weight x ≤ n}.Finite := by
  apply (Set.finite_Iic n).of_injOn (f := code) _ nat_codes.choose_spec.injOn
  intro x hx
  have h : code x + 1 ≤ weight x :=
    Finset.single_le_sum (f := fun y => code y + 1) (fun _ _ => Nat.zero_le _)
      ((finite_ideal x).mem_toFinset.mpr Set.self_mem_Iic)
  exact (Nat.le_succ _).trans (h.trans hx)

theorem increasing_weight : StrictMono weight := by
  classical
  intro x y h
  let s := (finite_ideal x).toFinset
  let t := (finite_ideal y).toFinset
  have hy : y ∉ s := fun hy => h.not_ge ((finite_ideal x).mem_toFinset.mp hy)
  have hs : insert y s ⊆ t := by
    intro z hz
    apply (finite_ideal y).mem_toFinset.mpr
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Set.self_mem_Iic
    · exact le_trans ((finite_ideal x).mem_toFinset.mp hz) h.le
  have hh : ∑ z ∈ insert y s, (code z + 1) ≤ weight y := Finset.sum_le_sum_of_subset hs
  rw [Finset.sum_insert hy] at hh
  exact lt_of_lt_of_le (lt_add_of_pos_left _ (Nat.succ_pos _)) hh

variable {ι : Type} [LinearOrder ι]

/-- The prescribed upper bounds form a sequence in which no later
entry is a minor of an earlier one. -/
def Reflects (w : ι → Classes) : Prop := ∀ i j, w i ≤ w j → i ≤ j

def Often (w : ι → Classes) : Prop := ∀ x, {i | x ≤ w i}.Infinite

/-- Earlier choices cannot have exhausted the supply at i. -/
theorem pick (w : ι → Classes) (hr : Reflects w) (i : ι)
    (u : ∀ j, j < i → Iic (w j)) :
    ∃ x : Iic (w i), (∀ j h, x.val ≠ (u j h).val) ∧
      ∀ y, y ≤ w i → (∀ j h, y ≠ (u j h).val) → weight x.val ≤ weight y := by
  let s := {y | y ≤ w i ∧ ∀ j h, y ≠ (u j h).val}
  have hs : s.Finite := (finite_ideal _).subset fun _ h => h.1
  have hn : s.Nonempty := by
    refine ⟨w i, le_rfl, ?_⟩
    intro j h he
    exact h.not_ge (hr i j (he ▸ (u j h).property))
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image s weight hs hn
  exact ⟨⟨x, hx.1⟩, hx.2, fun y hy hny => hmin y ⟨hy, hny⟩⟩

variable [WellFoundedLT ι]

def takeMinor (w : ι → Classes) (hr : Reflects w) : ∀ i, Iic (w i) :=
  wellFounded_lt.fix (C := fun i => Iic (w i)) fun i u => (pick w hr i u).choose

def schedule (w : ι → Classes) (hr : Reflects w) (i : ι) : Classes :=
  (takeMinor w hr i).val

variable {w : ι → Classes}

theorem schedule_le (hr : Reflects w) (i : ι) : schedule w hr i ≤ w i :=
  (takeMinor w hr i).property

theorem schedule_spec (hr : Reflects w) (i : ι) :
    (∀ j, j < i → schedule w hr i ≠ schedule w hr j) ∧
    ∀ y, y ≤ w i → (∀ j, j < i → y ≠ schedule w hr j) →
      weight (schedule w hr i) ≤ weight y := by
  have ht : takeMinor w hr i = (pick w hr i (fun j _ => takeMinor w hr j)).choose := by
    exact WellFounded.fix_eq _ _ _
  simp only [schedule, ht]
  exact (pick w hr i (fun j _ => takeMinor w hr j)).choose_spec

theorem schedule_inj (hr : Reflects w) : Function.Injective (schedule w hr) := by
  intro i j h
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact ((schedule_spec hr j).1 i hlt h.symm).elim
  · exact he
  · exact ((schedule_spec hr i).1 j hgt h).elim

theorem schedule_reflects (hr : Reflects w) : Reflects (schedule w hr) := by
  intro i j h
  by_contra! hji
  have hi := schedule_inj hr
  have hlt : schedule w hr i < schedule w hr j := h.lt_of_ne (hi.ne hji.ne')
  have hmin := (schedule_spec hr j).2 _ (h.trans (schedule_le hr j))
    (fun k hk => hi.ne (hk.trans hji).ne')
  exact (increasing_weight hlt).not_ge hmin

/-- Infinitely many opportunities for each graph force it to occur,
since only finitely many graphs have at most its weight. -/
theorem schedule_surj (hr : Reflects w) (ho : Often w) : Function.Surjective (schedule w hr) := by
  intro x
  by_contra hn
  apply ho x
  apply (small_weights (weight x)).of_injOn _ (schedule_inj hr).injOn
  intro i hi
  exact (schedule_spec hr i).2 x hi fun j _ h => hn ⟨j, h.symm⟩

theorem schedule_equiv (hr : Reflects w) (ho : Often w) :
    ∃ e : Classes ≃ ι, Monotone e ∧ ∀ i, e (schedule w hr i) = i := by
  let d := Equiv.ofBijective (schedule w hr) ⟨schedule_inj hr, schedule_surj hr ho⟩
  refine ⟨d.symm, ?_, fun i => d.symm_apply_apply i⟩
  intro x y h
  apply schedule_reflects hr
  change d (d.symm x) ≤ d (d.symm y)
  simpa using h

/-- If the bounds include all proper minors of H, no bound at or
below H can be replaced by a strictly smaller graph. -/
theorem forced (hr : Reflects w) (H : Classes) (hall : ∀ x, x < H → x ∈ range w)
    (i : ι) (hi : w i ≤ H) : schedule w hr i = w i := by
  induction i using (show WellFounded ((· < ·) : ι → ι → Prop) from wellFounded_lt).induction with
  | h i ih =>
    by_contra hn
    have hlt := (schedule_le hr i).lt_of_ne hn
    obtain ⟨j, hj⟩ := hall _ (hlt.trans_le hi)
    have hji : j < i := (hr j i (hj.symm ▸ hlt.le)).lt_of_ne (by
      intro he
      exact hn (hj.symm.trans (congrArg w he)))
    exact (schedule_spec hr i).1 j hji
      (hj.symm.trans (ih j hji (hj.symm ▸ (hlt.trans_le hi).le)).symm)

end

noncomputable section

def completeClass (n : ℕ) := cl ⟨n, ⊤⟩

theorem le_complete {G : Graph} {n : ℕ} (h : G.1 ≤ n) : cl G ≤ completeClass n := by
  have hi : Function.Injective (Fin.castLE h) := fun _ _ e => Fin.ext (congrArg (Fin.val : Fin n → ℕ) e)
  exact le_iff.mpr (minor_of_map (Fin.castLE h) hi fun _ _ hxy =>
    (SimpleGraph.top_adj _ _).mpr (hi.ne hxy.ne))

theorem reflects_complete : Reflects completeClass :=
  fun _ _ h => minor_size (le_iff.mp h)

theorem complete_inj : Function.Injective completeClass := fun _ _ h =>
  le_antisymm (reflects_complete _ _ h.le) (reflects_complete _ _ h.ge)

theorem realizes_nat : Realizable ℕ := by
  have ho : Often completeClass := by
    intro x
    obtain ⟨G, rfl⟩ := all_reps x
    have hi : Function.Injective (fun n : ℕ => G.1 + n) := fun _ _ h => Nat.add_left_cancel h
    apply (infinite_range_of_injective hi).mono
    rintro _ ⟨n, rfl⟩
    exact le_complete (Nat.le_add_right _ _)
  obtain ⟨e, he, -⟩ := schedule_equiv reflects_complete ho
  exact ⟨e, he⟩

variable {ι : Type} [LinearOrder ι] {i : ι} {H : Classes}

theorem necessary (hp : Possible H i) : Candidate H i := by
  obtain ⟨e, he, rfl⟩ := hp
  refine ⟨fun j => e.symm j.val, ?_, ?_, ?_⟩
  · intro j k hjk
    exact show j.val ≤ k.val by simpa using he hjk
  · intro j hj
    exact j.property.not_ge (by simpa using he hj)
  · intro X hx
    have hl : e X < e H := (he hx.le).lt_of_ne (e.injective.ne hx.ne)
    exact ⟨⟨e X, hl⟩, e.symm_apply_apply X⟩

theorem strictly_above (G F : Graph) : cl G < cl (cones (G.1 + 1) F) := by
  have hlt : cl G < cl (cone G) := by
    apply (le_cone G).lt_of_not_ge
    intro h
    exact Nat.not_succ_le_self _ (minor_size (le_iff.mp h))
  exact hlt.trans_le (dominates (cone G) F)

/-- Infinitely many complete graphs in the old tail dominate any fixed graph. -/
theorem large_in_tail (e : Classes ≃ ι) (he : Monotone e) (i : ι) (x : Classes) :
    {j | i < j ∧ x ≤ e.symm j}.Infinite := by
  let b := rep (e.symm i)
  let m := max b.1 (rep x).1
  let n (k : ℕ) := m + 1 + k
  have hinj : Function.Injective n := fun _ _ h => Nat.add_left_cancel h
  apply (infinite_range_of_injective (e.injective.comp (complete_inj.comp hinj))).mono
  rintro _ ⟨k, rfl⟩
  change i < e (completeClass (n k)) ∧ x ≤ e.symm (e (completeClass (n k)))
  rw [e.symm_apply_apply]
  have hb : b.1 < n k :=
    lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_succ_le (Nat.le_add_right _ _))
  have hx : (rep x).1 ≤ n k :=
    (le_max_right _ _).trans ((Nat.le_succ m).trans (Nat.le_add_right _ _))
  have hlt : cl b < completeClass (n k) :=
    (le_complete hb.le).lt_of_not_ge fun h => hb.not_ge (minor_size (le_iff.mp h))
  have eb : e (cl b) = i := by rw [show cl b = e.symm i from cl_rep _, e.apply_symm_apply]
  exact ⟨eb ▸ (he hlt.le).lt_of_ne (e.injective.ne hlt.ne), cl_rep x ▸ le_complete hx⟩

/-- Fit a reflecting sequence above the target graph in the very
same well-order, using a cone over each old graph once per new vertex. -/
theorem suffice [WellFoundedLT ι] (hr : Realizable ι) (G : Graph) (hp : Candidate (cl G) i) :
    Possible (cl G) i := by
  obtain ⟨e, he⟩ := hr
  obtain ⟨f, href, hfree, hall⟩ := hp
  let t (j : ι) := cl (cones (G.1 + 1) (rep (e.symm j)))
  have habove (j : ι) : cl G < t j := strictly_above G _
  have ht (j k : ι) (hjk : t j ≤ t k) : j ≤ k := by
    have h := reflect_cones (G.1 + 1) hjk
    rw [cl_rep, cl_rep] at h
    simpa using he h
  let w := fun j => if h : j < i then f ⟨j, h⟩ else if j = i then cl G else t j
  have hw₁ (j : ι) (h : j < i) : w j = f ⟨j, h⟩ := dif_pos h
  have hw₂ : w i = cl G := by simp [w]
  have hw₃ (j : ι) (h : i < j) : w j = t j := by simp [w, h.not_gt, h.ne']
  have hw : Reflects w := by
    intro j k hjk
    rcases lt_trichotomy j i with hj | rfl | hj
    · rcases lt_or_ge k i with hk | hk
      · rw [hw₁ j hj, hw₁ k hk] at hjk
        exact href _ _ hjk
      · exact hj.le.trans hk
    · by_contra! hk
      rw [hw₂, hw₁ k hk] at hjk
      exact hfree _ hjk
    · rw [hw₃ j hj] at hjk
      rcases lt_trichotomy k i with hk | rfl | hk
      · rw [hw₁ k hk] at hjk
        exact (hfree _ ((habove j).le.trans hjk)).elim
      · rw [hw₂] at hjk
        exact ((habove j).not_ge hjk).elim
      · rw [hw₃ k hk] at hjk
        exact ht _ _ hjk
  have ho : Often w := by
    intro x
    apply (large_in_tail e he i x).mono
    rintro j ⟨hij, hj⟩
    change x ≤ w j
    rw [hw₃ j hij]
    exact hj.trans (by rw [← cl_rep (e.symm j)]; exact le_cones _ _)
  have hpast : ∀ X, X < cl G → X ∈ range w := by
    intro X hx
    obtain ⟨j, rfl⟩ := hall X hx
    exact ⟨j.val, hw₁ _ j.property⟩
  obtain ⟨d, hd, hd'⟩ := schedule_equiv hw ho
  have h := hd' i
  rw [forced hw (cl G) hpast i hw₂.le, hw₂] at h
  exact ⟨d, hd, h⟩

end

noncomputable section

/-- List all proper minors in an order compatible with minor containment. -/
theorem proper_list (H : Classes) :
    ∃ f : Fin (Nat.card (Iio H)) → Classes, Reflects f ∧
      (∀ k, f k < H) ∧ ∀ X, X < H → X ∈ range f := by
  obtain ⟨e, he⟩ := realizes_nat
  let D := e '' Iio H
  have hf : (Iio H).Finite := (finite_ideal H).subset Set.Iio_subset_Iic_self
  have hd : D.Finite := hf.image e
  let := hd.fintype
  let q : Iio H ≃ D := e.image (Iio H)
  have hc : Fintype.card D = Nat.card (Iio H) :=
    (Nat.card_eq_fintype_card.symm).trans (Nat.card_congr q.symm)
  let r := Fintype.orderIsoFinOfCardEq D hc
  let f := fun k => (q.symm (r k)).val
  have hr (k) : e (f k) = (r k).val :=
    congrArg (fun z : D => z.val) (q.apply_symm_apply (r k))
  refine ⟨f, ?_, fun k => (q.symm (r k)).property, ?_⟩
  · intro j k h
    have hjk := he h
    rw [hr, hr] at hjk
    exact r.le_iff_le.mp hjk
  · intro X hx
    refine ⟨r.symm (q ⟨X, hx⟩), ?_⟩
    unfold f
    rw [r.apply_symm_apply, q.symm_apply_apply]

def independentClass (n : ℕ) := cl ⟨n, ⊥⟩

/-- After the proper minors, arbitrarily large edgeless graphs are
available as long as the excluded graph has an edge. -/
theorem early_bounds (G : Graph) (ha : ∃ u v, G.2.Adj u v) :
    ∃ f : ℕ → Classes, Reflects f ∧ (∀ k, ¬cl G ≤ f k) ∧
      ∀ X, X < cl G → ∃ k < Nat.card (Iio (cl G)), f k = X := by
  let n := Nat.card (Iio (cl G))
  obtain ⟨r, hr, hl, hc⟩ := proper_list (cl G)
  let f (k : ℕ) := if h : k < n then r ⟨k, h⟩ else independentClass (G.1 + 1 + k)
  have hs (k) (h : k < n) : f k = r ⟨k, h⟩ := dif_pos h
  have hb (k) (h : ¬k < n) : f k = independentClass (G.1 + 1 + k) := dif_neg h
  refine ⟨f, ?_, ?_, ?_⟩
  · intro j k hjk
    by_cases hk : k < n
    · rw [hs k hk] at hjk
      by_cases hj : j < n
      · rw [hs j hj] at hjk
        exact hr _ _ hjk
      · rw [hb j hj] at hjk
        have hbad : G.1 + 1 + j ≤ G.1 := minor_size (le_iff.mp (hjk.trans (hl _).le))
        omega
    · by_cases hj : j < n
      · omega
      · rw [hb j hj, hb k hk] at hjk
        have h : G.1 + 1 + j ≤ G.1 + 1 + k := minor_size (le_iff.mp hjk)
        omega
  · intro k hk
    by_cases h : k < n
    · rw [hs k h] at hk
      exact (hl _).not_ge hk
    · rw [hb k h] at hk
      obtain ⟨u, v, huv⟩ := ha
      obtain ⟨B, -, -, he⟩ := le_iff.mp hk
      obtain ⟨x, -, y, -, hxy⟩ := he u v huv
      exact (SimpleGraph.bot_adj x y).mp hxy
  · intro X hx
    obtain ⟨k, rfl⟩ := hc X hx
    exact ⟨k.val, k.isLt, hs _ k.isLt⟩

variable {ι : Type} [LinearOrder ι] {i : ι} {H : Classes}

theorem finite_lower_bound {n : ℕ} (a : Iio i ≃o Fin n) (h : Possible H i) :
    Nat.card (Iio H) ≤ n := by
  obtain ⟨e, he, hi⟩ := h
  let f : Iio H → Fin n := fun x => a ⟨e x.val,
    ((he x.property.le).lt_of_ne (e.injective.ne x.property.ne)).trans_eq hi⟩
  have hf : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (e.injective (congrArg (fun z : Iio i => z.val) (a.injective hxy)))
  exact (Nat.card_le_card_of_injective f hf).trans (Nat.card_fin n).le

theorem early_candidate (G : Graph) (ha : ∃ u v, G.2.Adj u v) (a : Iio i → ℕ)
    (hm : StrictMono a) (hc : ∀ k < Nat.card (Iio (cl G)), k ∈ range a) :
    Candidate (cl G) i := by
  obtain ⟨f, hr, hfree, hall⟩ := early_bounds G ha
  refine ⟨f ∘ a, fun j k hjk => hm.le_iff_le.mp (hr _ _ hjk), fun j => hfree _, ?_⟩
  intro X hx
  obtain ⟨k, hk, he⟩ := hall X hx
  obtain ⟨j, rfl⟩ := hc k hk
  exact ⟨j, he⟩

end
end MinorPositions

open MinorPositions

theorem OMA.solution : type_of% @OMA.S_mo_178234.main := by
  refine ⟨realizes_nat, ?_⟩
  intro ι _ _ hr G i
  refine ⟨⟨necessary, suffice hr G⟩, ?_⟩
  intro ha
  constructor
  · rintro n ⟨a⟩
    refine ⟨finite_lower_bound a, fun hn => suffice hr G ?_⟩
    apply early_candidate G ha (fun j => (a j).val) (fun _ _ h => a.strictMono h)
    intro k hk
    exact ⟨a.symm ⟨k, hk.trans_le hn⟩, by simp⟩
  · rintro ⟨a⟩
    exact suffice hr G (early_candidate G ha a a.strictMono fun k _ => a.surjective k)
