import OMAStatements.S_mo_248003

/-!
# Directed cages and the first crossing of an extremal number

Source https://mathoverflow.net/questions/248003

The outdegree condition forces average undirected degree four, without
forcing regularity. At the first order supporting this many edges, every
proper nonempty induced subgraph has strictly smaller average degree.
Hall's theorem then supplies an orientation and edge contraction forces
the girth to be exactly the requested one. A bounded-degree maximal
graph argument supplies a finite cutoff for the extremal formula.
-/

open Finset OMA.S_mo_248003

namespace CageOrder

variable {V S T : Finset ℕ} {E F : Family} {g n a b : ℕ}

theorem pair_of_edge (h : GraphOn V E) {e : Finset ℕ} (he : e ∈ E) :
    e ⊆ V ∧ e.card = 2 := mem_powersetCard.mp (h he)

theorem inside_iff {e : Finset ℕ} : e ∈ inside E S ↔ e ∈ E ∧ e ⊆ S := mem_filter

theorem star_iff {e : Finset ℕ} {x : ℕ} :
    e ∈ starAt E x ↔ e ∈ E ∧ x ∈ e := mem_filter

theorem sub_graph (h : GraphOn V E) (hs : F ⊆ inside E S) : GraphOn S F := by
  intro e he
  obtain ⟨he', hsub⟩ := inside_iff.mp (hs he)
  exact mem_powersetCard.mpr ⟨hsub, (pair_of_edge h he').2⟩

theorem sparse_sub (h : Sparse g V E) (hs : S ⊆ V) (hf : F ⊆ E) : Sparse g S F := by
  intro T ht hn hg
  apply lt_of_le_of_lt _ (h T (mem_powerset.mpr ((mem_powerset.mp ht).trans hs)) hn hg)
  exact card_le_card fun _ he => inside_iff.mpr ⟨hf (inside_iff.mp he).1, (inside_iff.mp he).2⟩

theorem handshaking (h : GraphOn V E) : ∑ x ∈ V, (starAt E x).card = 2 * E.card := by
  calc
    _ = ∑ x ∈ V, ∑ e ∈ E, if x ∈ e then 1 else 0 := by simp [sum_boole, starAt]
    _ = ∑ e ∈ E, ∑ x ∈ V, if x ∈ e then 1 else 0 := sum_comm
    _ = ∑ _e ∈ E, 2 := by
      refine sum_congr rfl ?_
      intro e he
      have he' := pair_of_edge h he
      have hf : V.filter (fun x => x ∈ e) = e := by
        ext x
        exact mem_filter.trans ⟨And.right, fun hx => ⟨he'.1 hx, hx⟩⟩
      simpa only [sum_boole, Nat.cast_id, hf] using he'.2
    _ = _ := by simp [mul_comm]

/-- The edges of a cycle outnumber those possible on a smaller forest. -/
theorem cycle_dense (h : GraphOn V E) (hc : Cycle E S) : S.card ≤ (inside E S).card := by
  obtain ⟨-, F, hf, hd, -⟩ := hc
  have hs := handshaking (sub_graph h hf)
  rw [sum_eq_card_nsmul hd, smul_eq_mul] at hs
  have := card_le_card hf
  omega

/-- If every proper nonempty subset spans fewer edges than vertices,
even one edge fewer than the vertex count forces connectedness. -/
theorem crosses (hf : F ⊆ inside E S) (hcard : S.card ≤ F.card + 1)
    (hsmall : ∀ A ⊆ S, A.Nonempty → A.card < S.card → (inside E A).card < A.card) :
    Crosses F S := by
  intro A ha hn hm
  have has := card_le_card ha
  have he := card_sdiff_of_subset ha
  have hc := card_pos.mpr hn
  have hc' := card_pos.mpr hm
  have h₁ := hsmall A ha hn (by omega)
  have h₂ := hsmall (S \ A) sdiff_subset hm (by omega)
  by_contra h
  have hu : F ⊆ inside E A ∪ inside E (S \ A) := by
    intro e hedge
    have hee := (inside_iff.mp (hf hedge)).1
    by_cases heA : e ⊆ A
    · exact mem_union_left _ (inside_iff.mpr ⟨hee, heA⟩)
    · exact mem_union_right _ (inside_iff.mpr ⟨hee, by_contra fun he' => h ⟨e, hedge, heA, he'⟩⟩)
  have hle := (card_le_card hu).trans (card_union_le _ _)
  omega

theorem minimal_cycle (h : GraphOn V E) (hne : S.Nonempty)
    (hd : S.card ≤ (inside E S).card)
    (hsmall : ∀ A ⊆ S, A.Nonempty → A.card < S.card → (inside E A).card < A.card) :
    Cycle E S := by
  obtain ⟨F, hf, hcard⟩ := exists_subset_card_eq hd
  have hF := sub_graph h hf
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < F.card by rw [hcard]; exact card_pos.mpr hne)
  have he' := pair_of_edge hF he
  have htwo : 2 ≤ S.card := he'.2 ▸ card_le_card he'.1
  have hdeg (x : ℕ) (hx : x ∈ S) : 2 ≤ (starAt F x).card := by
    have hcx := card_erase_of_mem hx
    have hd' := hsmall (S.erase x) (erase_subset _ _) (card_pos.mp (by omega)) (by omega)
    have hl : F.filter (fun a => x ∉ a) ⊆ inside E (S.erase x) := by
      intro a ha
      obtain ⟨ha', hx'⟩ := mem_filter.mp ha
      obtain ⟨haE, haS⟩ := inside_iff.mp (hf ha')
      exact inside_iff.mpr ⟨haE, fun y hy =>
        mem_erase.mpr ⟨fun hxy => hx' (hxy ▸ hy), haS hy⟩⟩
    have hsum := card_filter_add_card_filter_not (s := F) (fun a => x ∈ a)
    have hle := card_le_card hl
    unfold starAt
    omega
  refine ⟨hne, F, hf, ?_, crosses hf (by omega) hsmall⟩
  intro x hx
  by_contra hn
  have hlt := sum_lt_sum hdeg ⟨x, hx, (hdeg x hx).lt_of_ne (Ne.symm hn)⟩
  rw [handshaking hF, hcard, sum_const, smul_eq_mul] at hlt
  omega

theorem sparse_iff (h : GraphOn V E) : Sparse g V E ↔ NoShort g V E := by
  constructor
  · intro hs S hS hc
    exact le_of_not_gt fun hl =>
      (hs S (mem_powerset.mpr hS) hc.1 hl).not_ge (cycle_dense h hc)
  · intro hn S hs hne hsg
    by_contra! hge
    let bad := S.powerset.filter fun T => T.Nonempty ∧ T.card ≤ (inside E T).card
    have hb : bad.Nonempty :=
      ⟨S, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hne, hge⟩⟩
    obtain ⟨T, ht, hmin⟩ := exists_min_image bad Finset.card hb
    obtain ⟨hts, htn, htge⟩ := mem_filter.mp ht
    have htS := mem_powerset.mp hts
    have hcy : Cycle E T := by
      apply minimal_cycle h htn htge
      intro A ha han hlt
      exact lt_of_not_ge fun hA => hlt.not_ge <| hmin A
        (mem_filter.mpr ⟨mem_powerset.mpr (ha.trans htS), han, hA⟩)
    exact (hn T (htS.trans (mem_powerset.mp hs)) hcy).not_gt ((card_le_card htS).trans_lt hsg)

def Neighbors (E : Family) (x : ℕ) : Finset ℕ :=
  (starAt E x).biUnion fun e => e.erase x

def grow (E : Family) (U : Finset ℕ) := U ∪ U.biUnion (Neighbors E)

def ball (E : Family) (x : ℕ) : ℕ → Finset ℕ
  | 0 => {x}
  | k + 1 => grow E (ball E x k)

theorem step_card (h : GraphOn V E) (hd : ∀ x ∈ V, (starAt E x).card ≤ 5)
    (U : Finset ℕ) : (grow E U).card ≤ U.card * 6 := by
  have hnb (x : ℕ) : (Neighbors E x).card ≤ 5 := by
    have hdeg : (starAt E x).card ≤ 5 := by
      by_cases hx : x ∈ V
      · exact hd x hx
      · have hz : starAt E x = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro e he
          obtain ⟨he', hxe⟩ := star_iff.mp he
          exact hx ((pair_of_edge h he').1 hxe)
        simp [hz]
    calc
      _ ≤ ∑ e ∈ starAt E x, (e.erase x).card := card_biUnion_le
      _ = ∑ _ ∈ starAt E x, 1 := by
        apply sum_congr rfl
        intro e he
        obtain ⟨he', hxe⟩ := star_iff.mp he
        rw [card_erase_of_mem hxe, (pair_of_edge h he').2]
      _ ≤ 5 := by simpa
  have hsu : (U.biUnion (Neighbors E)).card ≤ U.card * 5 :=
    card_biUnion_le.trans ((sum_le_sum (fun x _ => hnb x)).trans (by simp))
  unfold grow
  have := card_union_le U (U.biUnion (Neighbors E))
  omega

theorem ball_card (h : GraphOn V E) (hd : ∀ x ∈ V, (starAt E x).card ≤ 5)
    (x k : ℕ) : (ball E x k).card ≤ 6 ^ k := by
  induction k with
  | zero => simp [ball]
  | succ k ih => exact (step_card h hd _).trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih)

theorem in_neighbors {x y : ℕ} {e : Finset ℕ} (he : e ∈ E) (hx : x ∈ e)
    (hy : y ∈ e) (hxy : y ≠ x) : y ∈ Neighbors E x :=
  mem_biUnion.mpr ⟨e, star_iff.mpr ⟨he, hx⟩, mem_erase.mpr ⟨hxy, hy⟩⟩

theorem center_mem (E : Family) (x k : ℕ) : x ∈ ball E x k := by
  induction k with
  | zero => exact mem_singleton_self _
  | succ k ih => exact mem_union_left _ ih

/-- Until a ball covers a connected subgraph, each step gains a vertex. -/
theorem ball_covers {x : ℕ} (hx : x ∈ S) (h : Crosses (inside E S) S)
    (k : ℕ) (hk : S.card ≤ k) : S ⊆ ball E x k := by
  have grow_lt (n : ℕ) (hn : ¬ S ⊆ ball E x n) :
      n < (S ∩ ball E x n).card := by
    induction n with
    | zero => exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, center_mem _ _ _⟩⟩
    | succ n ih =>
      let A := S ∩ ball E x n
      have hstep : ball E x n ⊆ ball E x (n + 1) := subset_union_left
      have hl := ih (fun hh => hn (hh.trans hstep))
      have hA : (S \ A).Nonempty := sdiff_nonempty.mpr fun hs =>
        hn ((hs.trans inter_subset_right).trans hstep)
      obtain ⟨e, he, hea, heb⟩ :=
        h A inter_subset_left ⟨x, mem_inter.mpr ⟨hx, center_mem _ _ _⟩⟩ hA
      obtain ⟨heE, heS⟩ := inside_iff.mp he
      obtain ⟨y, hy, hya⟩ := not_subset.mp hea
      obtain ⟨z, hz, hzb⟩ := not_subset.mp heb
      have hza : z ∈ A := by_contra fun no => hzb (mem_sdiff.mpr ⟨heS hz, no⟩)
      have hy' : y ∈ ball E x (n + 1) := by
        exact mem_union_right _ (mem_biUnion.mpr ⟨z, (mem_inter.mp hza).2,
          in_neighbors heE hz hy (fun heq => hya (heq.symm ▸ hza))⟩)
      have hlt : A.card < (S ∩ ball E x (n + 1)).card :=
        card_lt_card ⟨inter_subset_inter (Subset.refl _) hstep,
          fun hs => hya (hs (mem_inter.mpr ⟨heS hy, hy'⟩))⟩
      exact lt_of_le_of_lt hl hlt
  by_contra hn
  exact (grow_lt k hn).not_ge ((card_le_card inter_subset_left).trans hk)

/-- In a maximal graph of maximum degree at most five, two vertices
of degree less than five must be close. -/
theorem loose_close (hg : 3 ≤ g) (h : GraphOn V E) (hs : Sparse g V E)
    (hd : ∀ x ∈ V, (starAt E x).card ≤ 5)
    (hm : ∀ F, GraphOn V F → Sparse g V F → (∀ z ∈ V, (starAt F z).card ≤ 5) →
      F.card ≤ E.card)
    {x y : ℕ} (hx : x ∈ V) (hy : y ∈ V)
    (hxd : (starAt E x).card < 5) (hyd : (starAt E y).card < 5) :
    y ∈ ball E x g := by
  by_cases hxy : x = y
  · rw [hxy]
    exact center_mem _ _ _
  let e : Finset ℕ := {x, y}
  have hxe : x ∈ e := by simp [e]
  have hye : y ∈ e := by simp [e]
  have heV : e ⊆ V := by
    intro z hz
    simp only [e, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  obtain ⟨S, hS, hES, hsg, ht⟩ :
      ∃ S ⊆ V, e ⊆ S ∧ S.card < g ∧ S.card ≤ (inside E S).card + 1 := by
    by_cases he : e ∈ E
    · have hne : (inside E e).Nonempty := ⟨e, inside_iff.mpr ⟨he, Subset.rfl⟩⟩
      have h₂ : e.card = 2 := card_pair hxy
      have := card_pos.mpr hne
      exact ⟨e, heV, Subset.rfl, by omega, by omega⟩
    have hnew : GraphOn V (insert e E) :=
      insert_subset (mem_powersetCard.mpr ⟨heV, card_pair hxy⟩) h
    have hd' (z) (hz : z ∈ V) : (starAt (insert e E) z).card ≤ 5 := by
      by_cases hz' : z ∈ e
      · have hl : (starAt E z).card < 5 := by
          simp only [e, mem_insert, mem_singleton] at hz'
          rcases hz' with rfl | rfl <;> assumption
        rw [starAt, filter_insert, if_pos hz']
        exact (card_insert_le _ _).trans hl
      · rw [starAt, filter_insert, if_neg hz']
        exact hd z hz
    have hbad : ¬ Sparse g V (insert e E) := by
      intro hh
      have := hm _ hnew hh hd'
      rw [card_insert_of_notMem he] at this
      omega
    unfold Sparse at hbad
    push Not at hbad
    obtain ⟨S, hS, hn, hsg, hge⟩ := hbad
    have hlt := hs S hS hn hsg
    by_cases hes : e ⊆ S
    · rw [inside, filter_insert, if_pos hes] at hge
      exact ⟨S, mem_powerset.mp hS, hes, hsg, hge.trans (card_insert_le _ _)⟩
    · rw [inside, filter_insert, if_neg hes] at hge
      exact (hlt.not_ge hge).elim
  have hc : Crosses (inside E S) S := by
    apply crosses (E := E) Subset.rfl ht
    intro A ha hn hlt
    exact hs A (mem_powerset.mpr (ha.trans hS)) hn (hlt.trans hsg)
  exact ball_covers (hES hxe) hc g hsg.le (hES hye)

theorem empty_sparse (g : ℕ) (V : Finset ℕ) : Sparse g V ∅ := by
  intro S _ hn _
  simpa [inside] using card_pos.mpr hn

theorem at_bound (hg : 3 ≤ g) (hn : V.card = bound g) :
    ∃ E, GraphOn V E ∧ Sparse g V E ∧ 2 * V.card ≤ E.card := by
  classical
  let A := (V.powersetCard 2).powerset.filter fun F =>
    Sparse g V F ∧ ∀ x ∈ V, (starAt F x).card ≤ 5
  have ha : A.Nonempty := ⟨∅, mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), empty_sparse g V, by simp [starAt]⟩⟩
  obtain ⟨E, hE, hmax⟩ := exists_max_image A Finset.card ha
  obtain ⟨h₀, hs, hd⟩ := mem_filter.mp hE
  have h : GraphOn V E := mem_powerset.mp h₀
  have hm (F) (hF : GraphOn V F) (hsF : Sparse g V F)
      (hdF : ∀ z ∈ V, (starAt F z).card ≤ 5) : F.card ≤ E.card :=
    hmax F (mem_filter.mpr ⟨mem_powerset.mpr hF, hsF, hdF⟩)
  refine ⟨E, h, hs, ?_⟩
  by_contra! hlt
  let L := V.filter fun x => (starAt E x).card < 5
  let U := V.filter fun x => ¬ (starAt E x).card < 5
  have hparts : L.card + U.card = V.card := card_filter_add_card_filter_not _
  have hfull : U.card * 5 ≤ 2 * E.card := by
    rw [← handshaking h]
    calc
      _ = ∑ _ ∈ U, 5 := by simp
      _ ≤ ∑ z ∈ U, (starAt E z).card :=
        sum_le_sum fun _ hz => le_of_not_gt (mem_filter.mp hz).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  unfold bound at hn
  have hL : 6 ^ g < L.card := by omega
  obtain ⟨x, hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hL)
  obtain ⟨hxV, hxd⟩ := mem_filter.mp hx
  have hsub : L ⊆ ball E x g := by
    intro y hy
    obtain ⟨hyV, hyd⟩ := mem_filter.mp hy
    exact loose_close hg h hs hd hm hxV hyV hxd hyd
  exact hL.not_ge ((card_le_card hsub).trans (ball_card h hd _ _))

def candidates (g n : ℕ) : Finset Family :=
  (((range n).powersetCard 2).powerset.filter fun E =>
    ∀ S ∈ (range n).powerset, S.Nonempty → S.card < g →
      (inside E S).card < S.card)

theorem candidate_iff : E ∈ candidates g n ↔ GraphOn (range n) E ∧ Sparse g (range n) E := by
  unfold candidates
  rw [mem_filter, mem_powerset]
  rfl

theorem le_extremal (h : GraphOn (range n) E) (hs : Sparse g (range n) E) :
    E.card ≤ extremal g n :=
  le_sup (s := candidates g n) (f := Finset.card) (candidate_iff.mpr ⟨h, hs⟩)

theorem ex_exact (h : 2 * n ≤ extremal g n) :
    ∃ E, GraphOn (range n) E ∧ Sparse g (range n) E ∧ E.card = 2 * n := by
  have hne : (candidates g n).Nonempty :=
    ⟨∅, candidate_iff.mpr ⟨empty_subset _, empty_sparse _ _⟩⟩
  obtain ⟨F, hf, he⟩ := exists_mem_eq_sup (candidates g n) hne Finset.card
  obtain ⟨hgF, hsF⟩ := candidate_iff.mp hf
  obtain ⟨E, hE, hcard⟩ := exists_subset_card_eq (h.trans he.le)
  exact ⟨E, hE.trans hgF, sparse_sub hsF Subset.rfl hE, hcard⟩

theorem first_crossing (hg : 3 ≤ g) :
    threshold g ∈ Icc 1 (bound g) ∧ 2 * threshold g ≤ extremal g (threshold g) ∧
      ∀ n : ℕ, 0 < n → 2 * n ≤ extremal g n → threshold g ≤ n := by
  let s := (Icc 1 (bound g)).filter fun n => 2 * n ≤ extremal g n
  have hne : s.Nonempty := by
    have hpos : 0 < bound g := by unfold bound; positivity
    obtain ⟨E, h, hs, he⟩ := at_bound hg (card_range (bound g))
    rw [card_range] at he
    exact ⟨bound g, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hpos, le_rfl⟩, he.trans (le_extremal h hs)⟩⟩
  have heq : threshold g = s.min' hne := dif_pos hne
  rw [heq]
  obtain ⟨hm, hc⟩ := mem_filter.mp (min'_mem s hne)
  refine ⟨hm, hc, ?_⟩
  intro n hn h
  rcases le_total n (bound g) with h₁ | h₂
  · exact min'_le _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn, h₁⟩, h⟩)
  · exact (mem_Icc.mp hm).2.trans h₂

def mapped (f : ℕ → ℕ) (E : Family) := E.image fun e => e.image f

/-- Pull back the edges over a test set, allowing for possible coincidences
of images. -/
theorem pull_count (f : ℕ → ℕ)
    (hp : ∀ e ∈ E, e.image f ⊆ T → e ⊆ S) :
    (inside (mapped f E) T).card ≤ (inside E S).card := by
  have h : inside (mapped f E) T ⊆ mapped f (inside E S) := by
    intro a ha
    obtain ⟨ha', has⟩ := inside_iff.mp ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha'
    exact mem_image.mpr ⟨e, inside_iff.mpr ⟨he, hp e he has⟩, rfl⟩
  exact (card_le_card h).trans card_image_le

theorem relabel (h : GraphOn V E) (hs : Sparse g V E) :
    E.card ≤ extremal g V.card := by
  let f (x : ℕ) := if hx : x ∈ V then (V.equivFin ⟨x, hx⟩).val else 0
  have hi : Set.InjOn f (V : Set ℕ) := by
    intro x hx y hy he
    change x ∈ V at hx
    change y ∈ V at hy
    rw [show f x = (V.equivFin ⟨x, hx⟩).val from dif_pos hx,
      show f y = (V.equivFin ⟨y, hy⟩).val from dif_pos hy] at he
    exact congrArg Subtype.val (V.equivFin.injective (Fin.ext he))
  have hsub {A B : Finset ℕ} (ha : A ⊆ V) (hb : B ⊆ V) (he : A.image f = B.image f) :
      A ⊆ B := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_image.mp (he ▸ mem_image_of_mem f hx : f x ∈ B.image f)
    exact hi (hb hy) (ha hx) hxy ▸ hy
  have heq : (mapped f E).card = E.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    have ha' := (pair_of_edge h ha).1
    have hb' := (pair_of_edge h hb).1
    exact Subset.antisymm (hsub ha' hb' hab) (hsub hb' ha' hab.symm)
  have hF : GraphOn (range V.card) (mapped f E) := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    obtain ⟨hsub', htwo⟩ := pair_of_edge h he
    refine mem_powersetCard.mpr ⟨?_, (card_image_of_injOn (hi.mono hsub')).trans htwo⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    apply mem_range.mpr
    rw [show f x = (V.equivFin ⟨x, hsub' hx⟩).val from dif_pos (hsub' hx)]
    exact Fin.isLt _
  have hsf : Sparse g (range V.card) (mapped f E) := by
    intro T _ ht htg
    let U := V.filter fun x => f x ∈ T
    have hu : U ⊆ V := filter_subset _ _
    have hsize : U.card ≤ T.card :=
      card_le_card_of_injOn f (fun _ hx => (mem_filter.mp hx).2) (hi.mono hu)
    have hp : ∀ e ∈ E, e.image f ⊆ T → e ⊆ U := by
      intro e he he' x hx
      exact mem_filter.mpr ⟨(pair_of_edge h he).1 hx, he' (mem_image_of_mem f hx)⟩
    apply lt_of_le_of_lt (pull_count f hp)
    rcases U.eq_empty_or_nonempty with hem | hn
    · have hzero : inside E U = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he', heU⟩ := inside_iff.mp he
        have hl := card_le_card heU
        rw [(pair_of_edge h he').2, hem, card_empty] at hl
        omega
      rw [hzero, card_empty]
      exact card_pos.mpr ht
    · exact (hs U (mem_powerset.mpr hu) hn (hsize.trans_lt htg)).trans_le hsize
  exact heq ▸ le_extremal hF hsf

theorem threshold_le (hg : 3 ≤ g) (h : GraphOn V E) (hs : Sparse g V E)
    (hv : V.Nonempty) (he : 2 * V.card ≤ E.card) : threshold g ≤ V.card :=
  (first_crossing hg).2.2 V.card (card_pos.mpr hv) (he.trans (relabel h hs))

/-- All proper nonempty induced subgraphs at the threshold fall strictly
below density two. The weak inequality for arbitrary subsets gives Hall. -/
theorem capacity (hg : 3 ≤ g) (h : GraphOn V E) (hs : Sparse g V E)
    (hn : V.card = threshold g) (he : E.card = 2 * V.card) (S : Finset ℕ) (hsV : S ⊆ V) :
    (inside E S).card ≤ 2 * S.card := by
  rcases lt_or_eq_of_le (card_le_card hsV) with hlt | heq
  · by_cases hS : S.Nonempty
    · exact le_of_not_gt fun hd => hlt.not_ge
        (hn.symm ▸ threshold_le hg (sub_graph h Subset.rfl)
          (sparse_sub hs hsV (filter_subset _ _)) hS hd.le)
    · have hz : inside E S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e hedge
        obtain ⟨he', heS⟩ := inside_iff.mp hedge
        have hle := card_le_card heS
        rw [(pair_of_edge h he').2] at hle
        exact hS (card_pos.mp (by omega))
      rw [hz, card_empty]
      exact Nat.zero_le _
  · exact (card_le_card (filter_subset _ _)).trans (by rw [he, heq])

def foldAt (a b x : ℕ) : ℕ := if x = a then b else x

theorem folded_edge (h : GraphOn V E) (hab : a ≠ b) (hd : {a, b} ∈ E)
    {e : Finset ℕ} (he : e ∈ E.erase {a, b}) :
    e.image (foldAt a b) ⊆ V.erase a ∧ (e.image (foldAt a b)).card = 2 := by
  obtain ⟨hne, he'⟩ := mem_erase.mp he
  obtain ⟨hev, hc⟩ := pair_of_edge h he'
  have hb : b ∈ V := (pair_of_edge h hd).1 (by simp)
  have hn (ha : a ∈ e) (hb' : b ∈ e) : False := by
    have hs : ({a, b} : Finset ℕ) ⊆ e := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact hne (eq_of_subset_of_card_le hs (by rw [hc, card_pair hab])).symm
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    by_cases heq : x = a
    · simpa [foldAt, heq] using (mem_erase.mpr ⟨hab.symm, hb⟩ : b ∈ V.erase a)
    · simpa [foldAt, heq] using (mem_erase.mpr ⟨heq, hev hx⟩ : x ∈ V.erase a)
  · rw [← hc]
    apply card_image_of_injOn
    intro x hx y hy heq
    unfold foldAt at heq
    split at heq <;> split at heq
    · exact ‹x = a›.trans ‹y = a›.symm
    · exact (hn (‹x = a› ▸ hx) (heq.symm ▸ hy)).elim
    · exact (hn (‹y = a› ▸ hy) (heq ▸ hx)).elim
    · exact heq

/-- Count original edges whose images are inside T, before identifying
any duplicate images. If T contains b, the preimage gains a vertex but
also contains the contracted edge in addition to all those counted. -/
theorem folded_count (h : GraphOn V E) (hs : Sparse (g + 1) V E) (hd : {a, b} ∈ E)
    (ht : T ⊆ V.erase a) (htn : T.Nonempty) (htg : T.card < g) :
    ((E.erase {a, b}).filter fun e => e.image (foldAt a b) ⊆ T).card < T.card := by
  let F := (E.erase {a, b}).filter fun e => e.image (foldAt a b) ⊆ T
  have htV := ht.trans (erase_subset _ _)
  have ht' {e : Finset ℕ} (he : e ∈ F) :
      e ∈ E ∧ ∀ x ∈ e, foldAt a b x ∈ T := by
    obtain ⟨heE, heT⟩ := mem_filter.mp he
    exact ⟨(mem_erase.mp heE).2, fun x hx => heT (mem_image_of_mem _ hx)⟩
  change F.card < T.card
  by_cases hb : b ∈ T
  · have haV : a ∈ V := (pair_of_edge h hd).1 (by simp)
    have ha : a ∉ T := fun ha => notMem_erase a V (ht ha)
    have hsub : insert ({a, b} : Finset ℕ) F ⊆ inside E (insert a T) := by
      intro e he
      rcases mem_insert.mp he with rfl | he
      · refine inside_iff.mpr ⟨hd, ?_⟩
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem hb
      · refine inside_iff.mpr ⟨(ht' he).1, ?_⟩
        intro x hx
        by_cases hx' : x = a
        · rw [hx']; exact mem_insert_self _ _
        · exact mem_insert_of_mem (by simpa [foldAt, hx'] using (ht' he).2 x hx)
    have hx : ({a, b} : Finset ℕ) ∉ F :=
      fun he => notMem_erase _ _ (mem_filter.mp he).1
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hx] at hle
    have hs' := hs (insert a T) (mem_powerset.mpr (insert_subset haV htV))
      (insert_nonempty _ _) (by rw [card_insert_of_notMem ha]; omega)
    rw [card_insert_of_notMem ha] at hs'
    omega
  · have hsub : F ⊆ inside E T := by
      intro e he
      refine inside_iff.mpr ⟨(ht' he).1, ?_⟩
      intro x hx
      have ht'' := (ht' he).2 x hx
      by_cases hx' : x = a
      · exact (hb (by simpa [foldAt, hx'] using ht'')).elim
      · simpa [foldAt, hx'] using ht''
    exact (card_le_card hsub).trans_lt
      (hs T (mem_powerset.mpr htV) htn (by omega))

/-- Contracting an edge lowers the girth by at most one. When the
original girth exceeds three, there are no duplicate image edges. -/
theorem contract (hg : 3 ≤ g) (h : GraphOn V E) (hs : Sparse (g + 1) V E)
    (hab : a ≠ b) (hd : {a, b} ∈ E) :
    ∃ F, GraphOn (V.erase a) F ∧ Sparse g (V.erase a) F ∧ F.card = E.card - 1 := by
  let D := E.erase {a, b}
  let f := fun e : Finset ℕ => e.image (foldAt a b)
  have hfold {e : Finset ℕ} (he : e ∈ D) := folded_edge h hab hd he
  refine ⟨D.image f, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨e, he, rfl⟩ := mem_image.mp hz
    exact mem_powersetCard.mpr (hfold he)
  · intro T ht htn htg
    have hcnt := folded_count h hs hd (mem_powerset.mp ht) htn htg
    have hsub : inside (D.image f) T ⊆ (D.filter fun e => f e ⊆ T).image f := by
      intro z hz
      obtain ⟨hz', hzt⟩ := inside_iff.mp hz
      obtain ⟨e, he, rfl⟩ := mem_image.mp hz'
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hzt⟩, rfl⟩
    exact ((card_le_card hsub).trans card_image_le).trans_lt hcnt
  · have hi : Set.InjOn f (D : Set (Finset ℕ)) := by
      intro e he e' he' heq
      have htwo : (f e).card = 2 := (hfold he).2
      have hcnt := folded_count h hs hd (T := f e) (hfold he).1
        (card_pos.mp (by omega)) (by omega)
      by_contra hn
      have hl : 1 < (D.filter fun t => f t ⊆ f e).card :=
        one_lt_card.mpr ⟨e, mem_filter.mpr ⟨he, Subset.rfl⟩, e',
          mem_filter.mpr ⟨he', heq.ge⟩, hn⟩
      exact hcnt.not_ge (htwo.le.trans (Nat.succ_le_of_lt hl))
    exact (card_image_of_injOn hi).trans (card_erase_of_mem hd)

theorem exact_at_first (hg : 3 ≤ g) (h : GraphOn V E) (hs : Sparse g V E)
    (hn : V.card = threshold g) (he : E.card = 2 * V.card) : ExactGirth g V E := by
  have hns := (sparse_iff h).mp hs
  refine ⟨hns, ?_⟩
  by_contra hncy
  have hs' : Sparse (g + 1) V E := by
    apply (sparse_iff h).mpr
    intro S ht hc
    exact Nat.succ_le_of_lt ((hns S ht hc).lt_of_ne
      (fun hsg => hncy ⟨S, ht, hc, hsg.symm⟩))
  have hpos := (mem_Icc.mp (first_crossing hg).1).1
  obtain ⟨d, hd⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨hdv, hd₂⟩ := pair_of_edge h hd
  have hV := card_le_card hdv
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hd₂
  have ha : a ∈ V := hdv (by simp)
  obtain ⟨F, hf, hsf, hcard⟩ := contract hg h hs' hab hd
  have hsmall := card_erase_of_mem ha
  have hle := threshold_le hg hf hsf (card_pos.mp (by omega)) (by omega)
  omega

/-- Hall's theorem on the edges, with two possible tail slots per
endpoint. The condition is exactly the induced-subgraph capacity bound. -/
theorem orient (h : GraphOn V E) (hcard : E.card = 2 * V.card)
    (hc : ∀ S ⊆ V, (inside E S).card ≤ 2 * S.card) : TwoOut V E := by
  let slots (e : E) := e.val ×ˢ (univ : Finset (Fin 2))
  have hhall (T : Finset E) : T.card ≤ (T.biUnion slots).card := by
    let S := T.biUnion Subtype.val
    have hs : S ⊆ V := by
      intro x hx
      obtain ⟨e, -, he⟩ := mem_biUnion.mp hx
      exact (pair_of_edge h e.property).1 he
    have ht : T.image Subtype.val ⊆ inside E S := by
      intro e he
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      exact inside_iff.mpr ⟨a.property, fun x hx => mem_biUnion.mpr ⟨a, ha, hx⟩⟩
    have hu : S ×ˢ (univ : Finset (Fin 2)) ⊆ T.biUnion slots := by
      intro z hz
      obtain ⟨h₁, h₂⟩ := mem_product.mp hz
      obtain ⟨e, he, hx⟩ := mem_biUnion.mp h₁
      exact mem_biUnion.mpr ⟨e, he, mem_product.mpr ⟨hx, h₂⟩⟩
    have hl := (card_le_card ht).trans (hc S hs)
    rw [card_image_of_injective _ Subtype.val_injective] at hl
    exact hl.trans (le_trans (by simp [card_product, mul_comm]) (card_le_card hu))
  obtain ⟨f, hi, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective slots).mp hhall
  have htail (e : E) : (f e).1 ∈ e.val := (mem_product.mp (hf e)).1
  let d : E → V × Fin 2 := fun e =>
    (⟨(f e).1, (pair_of_edge h e.property).1 (htail e)⟩, (f e).2)
  have hinj : Function.Injective d := by
    intro e e' he
    apply hi
    exact congrArg (fun z : V × Fin 2 => (z.1.val, z.2)) he
  have hbij : Function.Bijective d := (Fintype.bijective_iff_injective_and_card d).mpr
    ⟨hinj, by simp [hcard, mul_comm]⟩
  exact ⟨Equiv.ofBijective d hbij, htail⟩

theorem at_first (hg : 3 ≤ g) (h : GraphOn (range (threshold g)) E)
    (hs : Sparse g (range (threshold g)) E) (he : E.card = 2 * threshold g) :
    ExactGirth g (range (threshold g)) E ∧ TwoOut (range (threshold g)) E := by
  have hn := card_range (threshold g)
  have hc : E.card = 2 * (range (threshold g)).card := by rw [hn, he]
  exact ⟨exact_at_first hg h hs hn hc, orient h hc (capacity hg h hs hn hc)⟩

theorem directed_lower (hg : 3 ≤ g) {n : ℕ} (h : Directed g n) : threshold g ≤ n := by
  obtain ⟨E, h, ⟨hs, S, hsV, hcy, -⟩, f, -⟩ := h
  have he := Fintype.card_congr f
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin, mul_comm] at he
  exact (threshold_le hg h ((sparse_iff h).mpr hs) (hcy.1.mono hsV) he.ge).trans (card_range n).le

end CageOrder

open CageOrder

theorem OMA.solution : type_of% @OMA.S_mo_248003.main := by
  intro g hg
  obtain ⟨hmem, hc, -⟩ := first_crossing hg
  refine ⟨fun _ _ h => sparse_iff h, hmem, ⟨?_, fun _ hn => directed_lower hg hn⟩, ?_⟩
  · obtain ⟨E, h, hs, he⟩ := ex_exact hc
    exact ⟨E, h, at_first hg h hs he⟩
  · exact fun _ h hs he => at_first hg h hs he
