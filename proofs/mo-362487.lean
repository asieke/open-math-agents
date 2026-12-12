import OMAStatements.S_mo_362487

/-!
# An analytic proof using the Baire category theorem

Work on a residual set of inputs where each output bit is locally constant
relative to that set. Apply Baire category on the space of triples whose
columns contain both bits. This gives three fixed prefixes and a uniform
threshold after which output triples contain both bits whenever the inputs
are in the residual set and the tails have no constant column.

Complementary tails in any two rows then force opposite output bits. By
flipping one input bit at a time we find a pair of tails on which the first
row's output changes. Applying the triple condition to these tails and their
complements identifies the decisive input coordinate for the whole slice.

For the related continuous case see Lu Liu, The coding power of product
of partitions, CTA 2020, Corollary 12.
-/

open Set Filter Topology OMA.S_mo_362487

namespace Bitwise

private def cyl {α : Type} (x : ℕ → α) (k : ℕ) : Set (ℕ → α) :=
  {y | ∀ i < k, y i = x i}

private lemma clopen_cyl {α : Type} [TopologicalSpace α] [DiscreteTopology α]
    (x : ℕ → α) (k : ℕ) : IsClopen (cyl x k) := by
  have heq : cyl x k = ⋂ i : Fin k, (fun y : ℕ → α => y i.val) ⁻¹' {x i.val} := by
    ext y
    simp only [cyl, mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩
  rw [heq]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_discrete _).preimage (continuous_apply i.val)

private lemma find_cyl {α : Type} [TopologicalSpace α]
    {s : Set (ℕ → α)} (hs : IsOpen s) {x : ℕ → α} (hx : x ∈ s) :
    ∃ k : ℕ, cyl x k ⊆ s := by
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hs x hx
  refine ⟨I.sup id + 1, fun y hy => hsub ?_⟩
  intro i hi
  have hle : i ≤ I.sup id := Finset.le_sup (f := id) (show i ∈ I from hi)
  rw [hy i (Nat.lt_succ_of_le hle)]
  exact (hu i hi).2

private lemma pull {α : Type} [TopologicalSpace α] [DiscreteTopology α]
    (f : ℕ → α → Bool) (hf : ∀ᶠ i in cofinite, Function.Surjective (f i))
    {D : Set Bits} (hD : D ∈ residual Bits) :
    ∀ᶠ x : ℕ → α in residual _, (fun i => f i (x i)) ∈ D := by
  have hc : Continuous (Pi.map f) :=
    continuous_pi fun i => (continuous_of_discreteTopology : Continuous (f i)).comp (continuous_apply i)
  have ho : IsOpenMap (Pi.map f) :=
    IsOpenMap.piMap (fun _ _ _ => isOpen_discrete _) hf
  exact tendsto_residual_of_isOpenMap hc ho hD

private def LocalBits (Γ : Bits → Bits) (D : Set Bits) : Prop :=
  ∀ x ∈ D, ∀ n : ℕ, ∃ k : ℕ, ∀ y ∈ D, y ∈ cyl x k → Γ y n = Γ x n

private lemma local_bits {Γ : Bits → Bits} (hΓ : Measurable Γ) :
    ∃ D : Set Bits, D ∈ residual Bits ∧ LocalBits Γ D := by
  have h (n : ℕ) (b : Bool) : MeasurableSet {x | Γ x n = b} :=
    measurableSet_eq_fun ((measurable_pi_apply n).comp hΓ) measurable_const
  choose U ho he using fun n b => (h n b).residualEq_isOpen
  let D : Set Bits := {x | ∀ n b, Γ x n = b ↔ x ∈ U n b}
  refine ⟨D, ?_, ?_⟩
  · change ∀ᶠ x in residual Bits, ∀ n b, Γ x n = b ↔ x ∈ U n b
    apply eventually_countable_forall.mpr
    intro n
    apply eventually_all.mpr
    intro b
    exact (he n b).mono fun x hx => iff_of_eq hx
  · intro x hx n
    obtain ⟨k, hk⟩ := find_cyl (ho n (Γ x n)) ((hx n _).mp rfl)
    exact ⟨k, fun y hy hyc => (hy n _).mpr (hk hyc)⟩

private def mixed (a b c : Bool) : Prop := ¬ (a = b ∧ a = c)

private abbrev Col := {v : Fin 3 → Bool // mixed (v 0) (v 1) (v 2)}

private abbrev Board := ℕ → Col

private def row (w : Board) (j : Fin 3) : Bits := fun i => (w i).1 j

private def Preserves (Γ : Bits → Bits) : Prop :=
  ∀ P : Set Bits, AlmostDisjoint P → AlmostDisjoint (Γ '' P)

private lemma output_mixed {Γ : Bits → Bits} (hp : Preserves Γ)
    (x y z : Bits) (k : ℕ) (h : ∀ i ≥ k, mixed (x i) (y i) (z i)) :
    ∀ᶠ n in atTop, mixed (Γ x n) (Γ y n) (Γ z n) := by
  have had : AlmostDisjoint {x, y, z} := by
    intro b
    apply (finite_Iio k).subset
    intro i hi
    by_contra! hle
    exact h i (le_of_not_gt hle)
      ⟨(hi x (by simp)).trans (hi y (by simp)).symm,
       (hi x (by simp)).trans (hi z (by simp)).symm⟩
  have hall : ∀ᶠ n in atTop, ∀ b, ¬ ∀ v ∈ Γ '' {x, y, z}, v n = b := by
    apply eventually_all.mpr
    intro b
    obtain ⟨m, hm⟩ := (hp _ had b).bddAbove
    filter_upwards [eventually_gt_atTop m] with n hn h'
    exact hn.not_ge (hm h')
  filter_upwards [hall] with n hn he
  apply hn (Γ x n)
  rintro _ ⟨v, hv, rfl⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · rfl
  · exact he.1.symm
  · exact he.2.symm

private lemma baire_cylinder {α : Type} [TopologicalSpace α] [Nonempty α]
    [BaireSpace (ℕ → α)] (s : ℕ → Set (ℕ → α))
    (hs : (⋃ n, s n) ∈ residual _) :
    ∃ (N : ℕ) (w : ℕ → α) (k : ℕ), cyl w k ⊆ closure (s N) := by
  have h : ∃ N, (interior (closure (s N))).Nonempty := by
    by_contra! h
    apply not_isMeagre_of_mem_residual hs
    exact isMeagre_iUnion fun i =>
      IsNowhereDense.isMeagre (h i)
  obtain ⟨N, w, hw⟩ := h
  obtain ⟨k, hk⟩ := find_cyl isOpen_interior hw
  exact ⟨N, w, k, hk.trans interior_subset⟩

private lemma mixed_board {Γ : Bits → Bits} (hp : Preserves Γ)
    {D : Set Bits} (hD : D ∈ residual Bits) (hl : LocalBits Γ D) :
    ∃ (w : Board) (k N : ℕ), ∀ n ≥ N, ∀ v ∈ cyl w k,
      (∀ j, row v j ∈ D) →
      mixed (Γ (row v 0) n) (Γ (row v 1) n) (Γ (row v 2) n) := by
  have hs : ∀ j : Fin 3, Function.Surjective (fun c : Col => c.1 j) := by
    intro j b
    refine ⟨⟨fun i => if i = j then b else !b, ?_⟩, by simp⟩
    fin_cases j <;> cases b <;> unfold mixed <;> decide
  let _ : Nonempty Col := ⟨⟨![true, false, false], by unfold mixed; decide⟩⟩
  have hd : ∀ᶠ v : Board in residual _, ∀ j, row v j ∈ D := by
    apply eventually_all.mpr
    exact fun j => pull (fun _ (c : Col) => c.1 j) (Eventually.of_forall fun _ => hs j) hD
  let s := fun N : ℕ => {v : Board | (∀ j, row v j ∈ D) ∧
    ∀ n ≥ N, mixed (Γ (row v 0) n) (Γ (row v 1) n) (Γ (row v 2) n)}
  have hcover : (⋃ N, s N) ∈ residual _ := by
    apply mem_of_superset hd
    intro v hv
    obtain ⟨N, hn⟩ := eventually_atTop.mp
      (output_mixed hp (row v 0) (row v 1) (row v 2) 0 (fun i _ => (v i).2))
    exact mem_iUnion.mpr ⟨N, hv, hn⟩
  obtain ⟨N, w, k, hw⟩ := baire_cylinder s hcover
  refine ⟨w, k, N, ?_⟩
  intro n hn v hv hvD
  choose l hl' using fun j => hl (row v j) (hvD j) n
  let m := Finset.univ.sup l
  obtain ⟨u, hu, huD, huN⟩ := mem_closure_iff.mp (hw hv)
    (cyl v m) (clopen_cyl _ _).isOpen (fun _ _ => rfl)
  have he (j : Fin 3) : Γ (row u j) n = Γ (row v j) n := by
    apply hl' j _ (huD j)
    intro i hi
    have hij : i < m := hi.trans_le (Finset.le_sup (f := l) (Finset.mem_univ j))
    unfold row
    rw [hu i hij]
  rw [← he 0, ← he 1, ← he 2]
  exact huN n hn

private def paste (p : Bits) (k : ℕ) (t : Bits) : Bits := fun i =>
  if i < k then p i else t i

private def neg (t : Bits) : Bits := fun i => !(t i)

private def flipFirst (t : Bits) (l : ℕ) : Bits := fun i =>
  if i < l then !(t i) else t i

private lemma generic_tail {D : Set Bits} (hD : D ∈ residual Bits)
    (p : Fin 3 → Bits) (k : ℕ) :
    ∃ t : Bits, ∀ l : ℕ, ∀ j : Fin 3,
      paste (p j) k (flipFirst t l) ∈ D ∧ paste (p j) k (neg (flipFirst t l)) ∈ D := by
  have hh : ∀ᶠ t : Bits in residual _, ∀ l : ℕ, ∀ j : Fin 3,
      paste (p j) k (flipFirst t l) ∈ D ∧ paste (p j) k (neg (flipFirst t l)) ∈ D := by
    apply eventually_countable_forall.mpr
    intro l
    apply eventually_all.mpr
    intro j
    let f := fun i b => if i < l then !b else b
    have h (g : Bool → Bool) (hg : Function.Surjective g) :
        ∀ᶠ t : Bits in residual _, paste (p j) k (fun i => g (flipFirst t l i)) ∈ D := by
      refine pull (fun i b => if i < k then p j i else g (f i b)) ?_ hD
      apply eventually_cofinite.mpr
      apply (finite_Iio k).subset
      intro i hi
      by_contra hne
      have hik : ¬ i < k := hne
      apply hi
      intro b
      obtain ⟨c, hc⟩ := hg b
      by_cases hil : i < l
      · exact ⟨!c, by simp [hik, f, hil, hc]⟩
      · exact ⟨c, by simp [hik, f, hil, hc]⟩
    exact (h id Function.surjective_id).and (h Bool.not fun b => ⟨!b, by simp⟩)
  exact (dense_of_mem_residual hh).nonempty

private def TripleLaw (D : Fin 3 → Set Bits) (f : Fin 3 → Bits → Bool) : Prop :=
  ∀ x ∈ D 0, ∀ y ∈ D 1, ∀ z ∈ D 2, (∀ i, mixed (x i) (y i) (z i)) →
    mixed (f 0 x) (f 1 y) (f 2 z)

private lemma tail_law {D : Set Bits} {Γ : Bits → Bits} {w : Board} {k n : ℕ}
    (h : ∀ v ∈ cyl w k, (∀ j, row v j ∈ D) →
      mixed (Γ (row v 0) n) (Γ (row v 1) n) (Γ (row v 2) n)) :
    TripleLaw (fun j => paste (row w j) k ⁻¹' D)
      (fun j t => Γ (paste (row w j) k t) n) := by
  intro x hx y hy z hz hxyz
  let v : Board := fun i => if i < k then w i else ⟨![x i, y i, z i], hxyz i⟩
  have hv : v ∈ cyl w k := fun i hi => if_pos hi
  have h0 : row v 0 = paste (row w 0) k x := by
    funext i
    by_cases hi : i < k <;> simp [v, row, paste, hi]
  have h1 : row v 1 = paste (row w 1) k y := by
    funext i
    by_cases hi : i < k <;> simp [v, row, paste, hi]
  have h2 : row v 2 = paste (row w 2) k z := by
    funext i
    by_cases hi : i < k <;> simp [v, row, paste, hi]
  have hd : ∀ j, row v j ∈ D := by
    intro j
    fin_cases j
    · exact h0.symm ▸ (show paste (row w 0) k x ∈ D from hx)
    · exact h1.symm ▸ (show paste (row w 1) k y ∈ D from hy)
    · exact h2.symm ▸ (show paste (row w 2) k z ∈ D from hz)
  simpa only [h0, h1, h2] using h v hv hd

private lemma opposite {Γ : Bits → Bits} (hp : Preserves Γ)
    (p t : Bits) (k : ℕ) :
    ∀ᶠ n in atTop, Γ (paste p k t) n ≠ Γ (paste p k (neg t)) n := by
  let x := paste p k t
  let y := paste p k (neg t)
  have hm : ∀ i ≥ k, mixed (x i) (y i) (x i) := by
    intro i hi
    simp [mixed, x, y, paste, neg, not_lt.mpr hi]
  filter_upwards [output_mixed hp x y x k hm] with n hn he
  exact hn ⟨he, rfl⟩

private lemma pivot {Γ : Bits → Bits} {D : Set Bits} (hl : LocalBits Γ D)
    (p t : Bits) (k n : ℕ)
    (hD : ∀ l, paste p k (flipFirst t l) ∈ D)
    (hD' : paste p k (neg (flipFirst t 0)) ∈ D)
    (hne : Γ (paste p k t) n ≠ Γ (paste p k (neg t)) n) :
    ∃ l, Γ (paste p k (flipFirst t l)) n ≠ Γ (paste p k (flipFirst t (l+1))) n := by
  have hzero : flipFirst t 0 = t := by funext i; simp [flipFirst]
  rw [hzero] at hD'
  obtain ⟨m, hm⟩ := hl _ hD' n
  have he := hm _ (hD m) (by
    intro i hi
    simp [paste, flipFirst, neg, hi])
  by_contra! h
  have hc (l : ℕ) : Γ (paste p k (flipFirst t l)) n = Γ (paste p k t) n := by
    induction l with
    | zero => rw [hzero]
    | succ l ih => exact (h l).symm.trans ih
  exact hne ((hc m).symm.trans he)

private def Good (D : Fin 3 → Set Bits) (x : Bits) : Prop :=
  ∀ j, x ∈ D j ∧ neg x ∈ D j

private lemma align_rows {D : Fin 3 → Set Bits} {f : Fin 3 → Bits → Bool}
    (law : TripleLaw D f)
    (both : ∀ j b, ∃ t ∈ D j, f j t = b) {x : Bits} (hx : Good D x) :
    f 1 x = f 0 x ∧ f 2 (neg x) ≠ f 0 x := by
  have h0 : f 0 x ≠ f 2 (neg x) := by
    intro he
    obtain ⟨y, hy, ey⟩ := both 1 (f 0 x)
    apply law x (hx 0).1 y hy (neg x) (hx 2).2 _ ⟨ey.symm, he⟩
    intro i
    simp [mixed, neg]
  have h1 : f 1 x ≠ f 2 (neg x) := by
    intro he
    obtain ⟨y, hy, ey⟩ := both 0 (f 1 x)
    apply law y hy x (hx 1).1 (neg x) (hx 2).2 _ ⟨ey, ey.trans he⟩
    intro i hi
    exact (Bool.not_eq_self _).mp (hi.2.symm.trans hi.1)
  refine ⟨?_, h0.symm⟩
  revert h1 h0
  cases f 1 x <;> cases f 0 x <;> cases f 2 (neg x) <;> decide

private lemma pivot_value {D : Fin 3 → Set Bits} {f : Fin 3 → Bits → Bool}
    (law : TripleLaw D f)
    (both : ∀ j b, ∃ t ∈ D j, f j t = b)
    {x y : Bits} {i : ℕ} (hx : Good D x) (hy : Good D y)
    (hbit : x i ≠ y i) (hrest : ∀ j, j ≠ i → x j = y j)
    (hval : f 0 x ≠ f 0 y) (z : Bits) (hz : z ∈ D 0) (hzi : z i = x i) :
    f 0 z = f 0 x := by
  have halign := (align_rows law both hx).2
  have he : f 2 (neg x) = f 0 y := by
    revert halign hval
    cases f 2 (neg x) <;> cases f 0 x <;> cases f 0 y <;> decide
  have hm : ∀ j, mixed (z j) (y j) (neg x j) := by
    intro j hj
    by_cases hji : j = i
    · subst j
      exact hbit (hzi.symm.trans hj.1)
    · exact (Bool.not_eq_self _).mp (hj.2.symm.trans (hj.1.trans (hrest j hji).symm))
  have hne : f 0 z ≠ f 0 y := by
    intro h
    exact law z hz y (hy 1).1 (neg x) (hx 2).2 hm
      ⟨h.trans (align_rows law both hy).1.symm, h.trans he.symm⟩
  revert hne hval
  cases f 0 z <;> cases f 0 x <;> cases f 0 y <;> decide

private lemma literal {D : Fin 3 → Set Bits} {f : Fin 3 → Bits → Bool}
    (law : TripleLaw D f)
    (both : ∀ j b, ∃ t ∈ D j, f j t = b)
    {t : Bits} (ht : ∀ l, Good D (flipFirst t l))
    {l : ℕ} (hl : f 0 (flipFirst t l) ≠ f 0 (flipFirst t (l+1))) :
    (∀ z ∈ D 0, f 0 z = z l) ∨ (∀ z ∈ D 0, f 0 z = !(z l)) := by
  let x := flipFirst t l
  let y := flipFirst t (l+1)
  have hb : x l ≠ y l := by simp [x, y, flipFirst]
  have hr (j : ℕ) (hj : j ≠ l) : x j = y j := by
    simp only [x, y, flipFirst, show j < l + 1 ↔ j < l by omega]
  have hxy : f 0 x ≠ f 0 y := hl
  have one (z : Bits) (hz : z ∈ D 0) :
      (z l = x l ∧ f 0 z = f 0 x) ∨ (z l = y l ∧ f 0 z = f 0 y) := by
    by_cases he : z l = x l
    · exact .inl ⟨he, pivot_value law both (ht l) (ht (l+1)) hb hr hl z hz he⟩
    have hy : z l = y l := by
      revert he hb
      cases z l <;> cases x l <;> cases y l <;> decide
    exact .inr ⟨hy, pivot_value law both (ht (l+1)) (ht l) hb.symm
      (fun j hj => (hr j hj).symm) hl.symm z hz hy⟩
  have dich : (f 0 x = x l ∧ f 0 y = y l) ∨ (f 0 x = !(x l) ∧ f 0 y = !(y l)) := by
    revert hb hxy
    cases f 0 x <;> cases f 0 y <;> cases x l <;> cases y l <;> decide
  rcases dich with h | h
  · left
    intro z hz
    rcases one z hz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂, h.1]
    · rw [h₁, h₂, h.2]
  · right
    intro z hz
    rcases one z hz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂, h.1]
    · rw [h₁, h₂, h.2]

end Bitwise

open Bitwise

theorem OMA.solution : type_of% @OMA.S_mo_362487.main := by
  intro Γ hm hp
  obtain ⟨D, hD, hl⟩ := local_bits hm
  obtain ⟨w, k, N, hw⟩ := mixed_board hp hD hl
  let p := row w
  let U := cyl (p 0) k
  have hu : IsClopen U := clopen_cyl _ _
  refine ⟨U, U ∩ D, hu, ⟨p 0, fun _ _ => rfl⟩, inter_subset_left,
    fun x hx => hu.isOpen.inter_closure ⟨hx, dense_of_mem_residual hD x⟩, ?_⟩
  obtain ⟨t, ht⟩ := generic_tail hD p k
  let E := fun j => paste (p j) k ⁻¹' D
  have hg : ∀ l, Good E (flipFirst t l) := ht
  have ht0 : Good E t := by
    have hzero : flipFirst t 0 = t := by funext i; simp [flipFirst]
    exact hzero ▸ hg 0
  have hpair : ∀ᶠ n in atTop, ∀ j, Γ (paste (p j) k t) n ≠
      Γ (paste (p j) k (neg t)) n :=
    eventually_all.mpr fun j => opposite hp (p j) t k
  filter_upwards [eventually_ge_atTop N, hpair] with n hN hn
  let f := fun j t => Γ (paste (p j) k t) n
  have law : TripleLaw E f := tail_law (hw n hN)
  have both : ∀ j b, ∃ u ∈ E j, f j u = b := by
    intro j b
    by_cases hb : f j t = b
    · exact ⟨t, (ht0 j).1, hb⟩
    refine ⟨neg t, (ht0 j).2, ?_⟩
    have hne : f j t ≠ f j (neg t) := hn j
    revert hb hne
    cases f j t <;> cases f j (neg t) <;> cases b <;> decide
  obtain ⟨l, hflipFirst⟩ := pivot hl (p 0) t k n
    (fun l => (ht l 0).1) (ht 0 0).2 (hn 0)
  have hfix (x : Bits) (hx : x ∈ U ∩ D) : paste (p 0) k x = x := by
    funext i
    by_cases hi : i < k
    · exact (if_pos hi).trans (hx.1 i hi).symm
    · exact if_neg hi
  have he (x : Bits) (hx : x ∈ U ∩ D) : x ∈ E 0 := by
    change paste (p 0) k x ∈ D
    rw [hfix x hx]
    exact hx.2
  refine ⟨l, ?_⟩
  rcases literal law both hg hflipFirst with h | h
  · left
    intro x hx
    simpa only [f, hfix x hx] using h x (he x hx)
  · right
    intro x hx
    simpa only [f, hfix x hx] using h x (he x hx)
