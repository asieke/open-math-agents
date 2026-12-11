import FormalConjectures.ErdosProblems.«560»

/-!
# Size Ramsey numbers by labelled resolution

Use the Davis–Putnam elimination rule on two lists of signed variables.
Each clause also carries the (squarefree) support of the original
constraints used to derive it. Resolving two clauses unions their supports.
The smallest support on a contradiction gives the answer.

The variables are pairs in an explicit box. We start only with rectangles
and their two possible signs. No iteration over host graphs or over colourings
is needed. To obtain the box we prove the degree bound 2n−1 for every
nonisolated vertex of an edge-minimal witness, and use a bipartite
double-counting construction for the initial budget.

This is a finite, potentially expensive, exact recurrence. It does not
settle the separate asymptotic conjecture.
-/

namespace OMA.Resolution560

open Finset SimpleGraph

abbrev Rule (α : Type) := Finset α × Finset α × Finset α

section Resolution
variable {α : Type} [DecidableEq α]

/-- The first entry pays for the rule. The next two are the red and blue
conditions for it to fire. -/
def fires (c : Rule α) (T R : Finset α) : Prop :=
  c.1 ⊆ T ∧ c.2.1 ⊆ R ∧ ∀ x ∈ c.2.2, x ∉ R

def hit (F : Finset (Rule α)) (T R : Finset α) : Prop :=
  ∃ c ∈ F, fires c T R

def resolve (e : α) (a b : Rule α) : Rule α :=
  (a.1 ∪ b.1, (a.2.1.erase e) ∪ b.2.1, a.2.2 ∪ (b.2.2.erase e))

def step (e : α) (F : Finset (Rule α)) : Finset (Rule α) :=
  let pos := F.filter (fun a => e ∈ a.2.1 ∧ e ∉ a.2.2)
  let neg := F.filter (fun b => e ∉ b.2.1 ∧ e ∈ b.2.2)
  let keep := F.filter (fun a => e ∉ a.2.1 ∧ e ∉ a.2.2)
  keep ∪ (pos ×ˢ neg).image fun z => resolve e z.1 z.2

omit [DecidableEq α] in
lemma keeps {e : α} {a : Rule α} {T R S : Finset α}
    (hr : e ∉ a.2.1) (hb : e ∉ a.2.2) (h : fires a T R)
    (hs : ∀ x, x ≠ e → (x ∈ R ↔ x ∈ S)) : fires a T S := by
  refine ⟨h.1, fun x hx => (hs x ?_).mp (h.2.1 hx),
    fun x hx hxs => h.2.2 x hx ((hs x ?_).mpr hxs)⟩
  · exact fun he => hr (he ▸ hx)
  · exact fun he => hb (he ▸ hx)

lemma step_hit (F : Finset (Rule α)) (T R : Finset α) (e : α) :
    hit (step e F) T R ↔ hit F T (insert e R) ∧ hit F T (R.erase e) := by
  constructor
  · rintro ⟨c, hc, h⟩
    rcases mem_union.mp hc with hk | hp
    · obtain ⟨hf, hr, hb⟩ := mem_filter.mp hk
      exact ⟨⟨c, hf, keeps hr hb h (by intro x hx; simp [hx])⟩,
        ⟨c, hf, keeps hr hb h (by intro x hx; simp [hx])⟩⟩
    · obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hp
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      obtain ⟨ha, _, han⟩ := mem_filter.mp ha
      obtain ⟨hb, hbn, _⟩ := mem_filter.mp hb
      obtain ⟨ht, hr, hblue⟩ := h
      change a.1 ∪ b.1 ⊆ T at ht
      change a.2.1.erase e ∪ b.2.1 ⊆ R at hr
      change ∀ x ∈ a.2.2 ∪ b.2.2.erase e, x ∉ R at hblue
      refine ⟨⟨a, ha, (union_subset_iff.mp ht).1, ?_, ?_⟩,
        ⟨b, hb, (union_subset_iff.mp ht).2, ?_, ?_⟩⟩
      · intro x hx
        by_cases he : x = e
        · simp [he]
        exact mem_insert_of_mem (hr (mem_union_left _ (mem_erase.mpr ⟨he,hx⟩)))
      · intro x hx hxr
        rcases mem_insert.mp hxr with rfl | hxr
        · exact han hx
        exact hblue x (mem_union_left _ hx) hxr
      · intro x hx
        exact mem_erase.mpr ⟨fun he => hbn (he ▸ hx), hr (mem_union_right _ hx)⟩
      · intro x hx hxr
        obtain ⟨he, hxr⟩ := mem_erase.mp hxr
        exact hblue x (mem_union_right _ (mem_erase.mpr ⟨he,hx⟩)) hxr
  · rintro ⟨⟨a, ha, h⟩, ⟨b, hb, g⟩⟩
    have han : e ∉ a.2.2 := fun he => h.2.2 e he (mem_insert_self _ _)
    have hbn : e ∉ b.2.1 := fun he => notMem_erase _ _ (g.2.1 he)
    by_cases hae : e ∈ a.2.1
    · by_cases hbe : e ∈ b.2.2
      · refine ⟨resolve e a b, mem_union_right _ (mem_image.mpr
          ⟨(a,b), mem_product.mpr ⟨mem_filter.mpr ⟨ha,hae,han⟩,
            mem_filter.mpr ⟨hb,hbn,hbe⟩⟩, rfl⟩),
          union_subset h.1 g.1, union_subset ?_ (g.2.1.trans (erase_subset _ _)), ?_⟩
        · intro x hx
          obtain ⟨he, hx⟩ := mem_erase.mp hx
          exact (mem_insert.mp (h.2.1 hx)).resolve_left he
        · intro x hx hxr
          rcases mem_union.mp hx with hx | hx
          · exact h.2.2 x hx (mem_insert_of_mem hxr)
          obtain ⟨he, hx⟩ := mem_erase.mp hx
          exact g.2.2 x hx (mem_erase.mpr ⟨he,hxr⟩)
      · exact ⟨b, mem_union_left _ (mem_filter.mpr ⟨hb,hbn,hbe⟩),
          keeps hbn hbe g (by intro x hx; simp [hx])⟩
    · exact ⟨a, mem_union_left _ (mem_filter.mpr ⟨ha,hae,han⟩),
        keeps hae han h (by intro x hx; simp [hx])⟩

def eliminate (F : Finset (Rule α)) (L : List α) : Finset (Rule α) :=
  L.foldr step F

theorem eliminate_hit (F : Finset (Rule α)) (T R : Finset α) (L : List α) :
    hit (eliminate F L) T R ↔
      ∀ S : Finset α, (∀ x ∉ L, x ∈ S ↔ x ∈ R) → hit F T S := by
  induction L generalizing R with
  | nil =>
    constructor
    · intro h S hs
      rwa [show S = R from Finset.ext fun x => hs x (by simp)]
    · exact fun h => h R fun _ _ => Iff.rfl
  | cons e L ih =>
    change hit (step e (eliminate F L)) T R ↔ _
    rw [step_hit, ih, ih]
    constructor
    · intro h S hs
      by_cases he : e ∈ S
      · apply h.1 S
        intro x hx
        by_cases heq : x = e
        · simp [heq, he]
        simpa [heq] using hs x (by simp [hx, heq])
      · apply h.2 S
        intro x hx
        by_cases heq : x = e
        · simp [heq, he]
        simpa [heq] using hs x (by simp [hx, heq])
    · intro h
      constructor <;> intro S hs <;> apply h S <;> intro x hx <;>
        simp only [List.mem_cons, not_or] at hx <;>
        simpa [hx.1] using hs x hx.2

end Resolution

abbrev Edge (N : ℕ) := Sym2 (Fin N)
abbrev Label (n N : ℕ) := (Fin n ⊕ Fin n) ↪ Fin N

def rectangle {n N : ℕ} (f : Label n N) : Finset (Edge N) :=
  (univ : Finset (Fin n × Fin n)).image fun ij => s(f (.inl ij.1), f (.inr ij.2))

def labels (n N : ℕ) : Finset (Label n N) :=
  let fs := (univ : Finset ((Fin n ⊕ Fin n) → Fin N)).filter
    (fun f => ∀ i j, f i = f j → i = j)
  fs.attach.image fun f => ⟨f.val, fun {i j} => by
    have hf : ∀ i j, f.val i = f.val j → i = j := (mem_filter.mp f.property).2
    exact hf i j⟩

lemma mem_labels {n N : ℕ} (f : Label n N) : f ∈ labels n N := by
  exact mem_image.mpr ⟨⟨f, mem_filter.mpr ⟨mem_univ _, fun _ _ h => f.injective h⟩⟩,
    mem_attach _ _, rfl⟩

def start (n N : ℕ) : Finset (Rule (Edge N)) :=
  let P := (labels n N).image rectangle
  (P.image fun D => (D, D, ∅)) ∪ (P.image fun D => (D, ∅, D))

def pivots (N : ℕ) : List (Edge N) :=
  (List.finRange N).flatMap fun i => (List.finRange N).map fun j => s(i,j)

def certificates (n N : ℕ) : Finset (Finset (Edge N)) :=
  ((eliminate (start n N) (pivots N)).filter (fun c => c.2.1 = ∅)).image Prod.fst

def costs (n N : ℕ) : Finset ℕ := (certificates n N).image Finset.card

def budget (n : ℕ) : ℕ :=
  let h := n ^ 2 / 4 + n
  2 * h * ((n - 1) * (2 * h).descFactorial n / h.descFactorial n + 1)

def box (n : ℕ) : ℕ := 2 * budget n / (2 * n - 1)

def compute (n : ℕ) : ℕ :=
  let C := costs n (box n)
  if h : C.Nonempty then C.min' h else 0

lemma start_hit {n N : ℕ} (T R : Finset (Edge N)) :
    hit (start n N) T R ↔ ∃ f : Label n N,
      rectangle f ⊆ T ∧ (rectangle f ⊆ R ∨ ∀ e ∈ rectangle f, e ∉ R) := by
  simp only [hit, start, mem_union, mem_image, mem_labels, true_and]
  constructor
  · rintro ⟨c, (⟨D, ⟨f,rfl⟩, rfl⟩ | ⟨D, ⟨f,rfl⟩, rfl⟩), h⟩
    · exact ⟨f, h.1, .inl h.2.1⟩
    · exact ⟨f, h.1, .inr h.2.2⟩
  · rintro ⟨f, ht, hr | hb⟩
    · exact ⟨_, .inl ⟨_, ⟨f,rfl⟩, rfl⟩, ht, hr, by simp⟩
    · exact ⟨_, .inr ⟨_, ⟨f,rfl⟩, rfl⟩, ht, empty_subset _, hb⟩

lemma cert_iff (n N : ℕ) (T : Finset (Edge N)) :
    (∃ D ∈ certificates n N, D ⊆ T) ↔ ∀ R, hit (start n N) T R := by
  have hv (x : Edge N) : x ∈ pivots N := by
    induction x using Sym2.inductionOn with
    | _ i j =>
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩⟩
  have hh := eliminate_hit (start n N) T ∅ (pivots N)
  simp only [hv, not_true_eq_false, IsEmpty.forall_iff, implies_true, true_implies] at hh
  rw [← hh]
  constructor
  · rintro ⟨D, hd, ht⟩
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
    obtain ⟨hc, hz⟩ := mem_filter.mp hc
    exact ⟨c, hc, ht, hz.subset, by simp⟩
  · rintro ⟨c, hc, ht, hz, _⟩
    exact ⟨_, mem_image.mpr ⟨c, mem_filter.mpr ⟨hc, subset_empty.mp hz⟩, rfl⟩, ht⟩

abbrev K (n : ℕ) := completeBipartiteGraph (Fin n) (Fin n)

def forces (n : ℕ) {N : ℕ} (F : SimpleGraph (Fin N)) : Prop :=
  ∀ R : SimpleGraph (Fin N), R ≤ F → (K n).IsContained R ∨ (K n).IsContained (F \ R)

lemma copy_iff {n N : ℕ} (G : SimpleGraph (Fin N)) :
    (K n).IsContained G ↔ ∃ f : Label n N, ∀ i j, G.Adj (f (.inl i)) (f (.inr j)) := by
  constructor
  · rintro ⟨g⟩
    exact ⟨g.toEmbedding, fun i j => g.toHom.map_rel (by simp [K, completeBipartiteGraph])⟩
  · rintro ⟨f, hf⟩
    refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    intro x y h
    cases x <;> cases y <;> simp [K, completeBipartiteGraph] at h
    · apply hf
    · exact (hf _ _).symm

lemma pair_mem {n N : ℕ} (f : Label n N) (i j : Fin n) :
    s(f (.inl i), f (.inr j)) ∈ rectangle f :=
  mem_image.mpr ⟨(i,j), mem_univ _, rfl⟩

lemma forces_of_cert {n N : ℕ} {T : Finset (Edge N)} (ht : T ∈ certificates n N) :
    forces n (fromEdgeSet (T : Set (Edge N))) := by
  classical
  intro R _
  obtain ⟨f, h, hr | hb⟩ := (start_hit T R.edgeFinset).mp
    ((cert_iff n N T).mp ⟨T, ht, Subset.rfl⟩ R.edgeFinset)
  · exact .inl ((copy_iff R).mpr ⟨f, fun i j =>
      (R.mem_edgeSet).mp (mem_edgeFinset.mp (hr (pair_mem f i j)))⟩)
  · refine .inr ((copy_iff _).mpr ⟨f, fun i j => ⟨?_, ?_⟩⟩)
    · exact (fromEdgeSet_adj _).mpr ⟨h (pair_mem f i j), fun he => by
        have := f.injective he
        contradiction⟩
    · exact fun he => hb _ (pair_mem f i j) (mem_edgeFinset.mpr ((R.mem_edgeSet).mpr he))

lemma size_le_cost {n N m : ℕ} (hm : m ∈ costs n N) :
    sizeRamsey (K n) (K n) ≤ m := by
  obtain ⟨T, ht, rfl⟩ := mem_image.mp hm
  apply le_trans (b := (fromEdgeSet (T : Set (Edge N))).edgeSet.ncard)
  · exact Nat.sInf_le ⟨N, _, rfl, forces_of_cert ht⟩
  · rw [edgeSet_fromEdgeSet, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard Set.sdiff_subset

section Critical
variable {n N : ℕ}

def without (F : SimpleGraph (Fin N)) (v : Fin N) : SimpleGraph (Fin N) where
  Adj x y := F.Adj x y ∧ x ≠ v ∧ y ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => F.irrefl h.1⟩

def paint (F R : SimpleGraph (Fin N)) (v : Fin N) (A : Finset (Fin N)) :
    SimpleGraph (Fin N) where
  Adj x y := R.Adj x y ∨ (x = v ∧ y ∈ A ∧ F.Adj x y) ∨ (y = v ∧ x ∈ A ∧ F.Adj x y)
  symm := by
    constructor
    rintro x y (h | ⟨hx,hy,h⟩ | ⟨hy,hx,h⟩)
    · exact .inl h.symm
    · exact .inr (.inr ⟨hx,hy,h.symm⟩)
    · exact .inr (.inl ⟨hy,hx,h.symm⟩)
  loopless := by
    constructor
    rintro x (h | ⟨_,_,h⟩ | ⟨_,_,h⟩)
    · exact R.irrefl h
    · exact F.irrefl h
    · exact F.irrefl h

lemma avoid {G H : SimpleGraph (Fin N)} {v : Fin N} (A : Finset (Fin N)) (ha : A.card < n)
    (hv : ∀ y, G.Adj v y → y ∈ A)
    (haway : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → H.Adj x y)
    (h : (K n).IsContained G) : (K n).IsContained H := by
  obtain ⟨f, hf⟩ := (copy_iff G).mp h
  have escape (g : Fin n → Fin N) (hg : Function.Injective g) (x : Fin N)
      (hx : ∀ i, G.Adj x (g i)) : x ≠ v := by
    rintro rfl
    have hsub : univ.image g ⊆ A := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact hv _ (hx i)
    have := card_le_card hsub
    rw [card_image_of_injective _ hg, card_fin] at this
    omega
  exact (copy_iff H).mpr ⟨f, fun i j => haway _ _
    (escape (fun t => f (.inr t)) (f.injective.comp Sum.inr_injective) _ (hf i))
    (escape (fun t => f (.inl t)) (f.injective.comp Sum.inl_injective) _
      (fun t => (hf t j).symm)) (hf i j)⟩

lemma remove_low {F : SimpleGraph (Fin N)} [DecidableRel F.Adj] (v : Fin N) (hn : 1 ≤ n)
    (hf : forces n F) (hd : F.degree v < 2*n-1) : forces n (without F v) := by
  obtain ⟨A, ha, hc⟩ := exists_subset_card_eq (s := F.neighborFinset v)
    (show min (n-1) (F.degree v) ≤ _ by rw [card_neighborFinset_eq_degree]; exact min_le_right _ _)
  intro R hr
  let P := paint F R v A
  have hp : P ≤ F := by
    rintro x y (h | ⟨_,_,h⟩ | ⟨_,_,h⟩)
    · exact (hr h).1
    · exact h
    · exact h
  rcases hf P hp with h | h
  · left
    refine avoid (v := v) A (by omega) ?_ ?_ h
    · rintro y (h | ⟨_,hy,_⟩ | ⟨hy,_,h⟩)
      · exact ((hr h).2.1 rfl).elim
      · exact hy
      · exact (h.ne hy.symm).elim
    · rintro x y hx hy (h | ⟨h,_,_⟩ | ⟨h,_,_⟩)
      · exact h
      · exact (hx h).elim
      · exact (hy h).elim
  · right
    refine avoid (v := v) (F.neighborFinset v \ A) ?_ ?_ ?_ h
    · rw [card_sdiff_of_subset ha, card_neighborFinset_eq_degree]
      omega
    · intro y hy
      exact mem_sdiff.mpr ⟨(F.mem_neighborFinset v y).mpr hy.1,
        fun hya => hy.2 (.inr (.inl ⟨rfl,hya,hy.1⟩))⟩
    · intro x y hx hy hxy
      exact ⟨⟨hxy.1,hx,hy⟩, fun hh => hxy.2 (.inl hh)⟩

lemma min_degree {F : SimpleGraph (Fin N)} [DecidableRel F.Adj] (hn : 1 ≤ n)
    (hf : forces n F) (hmin : F.edgeSet.ncard = sizeRamsey (K n) (K n))
    (v : Fin N) (hv : v ∈ F.support) : 2*n-1 ≤ F.degree v := by
  by_contra! hd
  have hle : sizeRamsey (K n) (K n) ≤ (without F v).edgeSet.ncard :=
    Nat.sInf_le ⟨N, _, rfl, remove_low v hn hf hd⟩
  obtain ⟨w, hw⟩ := (F.mem_support).mp hv
  have hlt : (without F v).edgeSet ⊂ F.edgeSet := by
    refine ⟨edgeSet_mono (fun _ _ h => h.1), fun h => ?_⟩
    exact ((mem_edgeSet _).mp (h ((mem_edgeSet _).mpr hw))).2.1 rfl
  exact (Set.ncard_lt_ncard hlt).not_ge (hmin.trans_le hle)

lemma fit {F : SimpleGraph (Fin N)} (hn : 1 ≤ n)
    (hf : forces n F) (hmin : F.edgeSet.ncard = sizeRamsey (K n) (K n))
    (hbudget : F.edgeSet.ncard ≤ budget n) :
    ∃ g : Fin N → Fin (box n), Set.InjOn g F.support := by
  classical
  have hsize : Fintype.card F.support ≤ Fintype.card (Fin (box n)) := by
    rw [Fintype.card_fin, box, Nat.le_div_iff_mul_le (by omega)]
    calc
      _ = ∑ _v ∈ F.support.toFinset, (2*n-1) := by simp
      _ ≤ ∑ v ∈ F.support.toFinset, F.degree v :=
        sum_le_sum fun v hv => min_degree hn hf hmin v (Set.mem_toFinset.mp hv)
      _ ≤ ∑ v, F.degree v := sum_le_sum_of_subset (subset_univ _)
      _ = 2 * F.edgeSet.ncard := by
        rw [F.sum_degrees_eq_twice_card_edges, ← F.coe_edgeFinset, Set.ncard_coe_finset]
      _ ≤ _ := Nat.mul_le_mul_left 2 hbudget
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsize
  have hpos : 0 < box n := by
    apply (Nat.le_div_iff_mul_le (show 0 < 2*n-1 by omega)).mpr
    have : 2 * (n^2/4+n) ≤ budget n :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  let g : Fin N → Fin (box n) := fun x => if hx : x ∈ F.support then e ⟨x,hx⟩ else ⟨0,hpos⟩
  refine ⟨g, fun x hx y hy h => ?_⟩
  simp only [g, dif_pos hx, dif_pos hy] at h
  exact congrArg Subtype.val (e.injective h)

lemma transfer {M : ℕ} {F : SimpleGraph (Fin N)} (hn : 1 ≤ n)
    (hf : forces n F) {g : Fin N → Fin M} (hg : Set.InjOn g F.support) :
    ∃ m ∈ costs n M, m ≤ F.edgeSet.ncard := by
  classical
  let T := F.edgeFinset.image (Sym2.map g)
  have ht : ∀ R, hit (start n M) T R := by
    intro R
    let G : SimpleGraph (Fin N) := {
      Adj x y := F.Adj x y ∧ s(g x, g y) ∈ R
      symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun _ h => F.irrefl h.1⟩ }
    have hm : ∃ f : Label n N, (∀ i j, F.Adj (f (.inl i)) (f (.inr j))) ∧
        ((∀ i j, s(g (f (.inl i)), g (f (.inr j))) ∈ R) ∨
        (∀ i j, s(g (f (.inl i)), g (f (.inr j))) ∉ R)) := by
      rcases hf G (fun _ _ h => h.1) with h | h
      · obtain ⟨f, hh⟩ := (copy_iff G).mp h
        exact ⟨f, fun i j => (hh i j).1, .inl fun i j => (hh i j).2⟩
      · obtain ⟨f, hh⟩ := (copy_iff _).mp h
        exact ⟨f, fun i j => (hh i j).1,
          .inr fun i j hred => (hh i j).2 ⟨(hh i j).1, hred⟩⟩
    obtain ⟨f, hF, hcolor⟩ := hm
    have hsup (x) : f x ∈ F.support := by
      cases x with
      | inl i => exact (F.mem_support).mpr ⟨_, hF i ⟨0,hn⟩⟩
      | inr j => exact (F.mem_support).mpr ⟨_, (hF ⟨0,hn⟩ j).symm⟩
    let f' : Label n M := ⟨g ∘ f, fun x y h => f.injective (hg (hsup x) (hsup y) h)⟩
    apply (start_hit T R).mpr
    refine ⟨f', ?_, ?_⟩
    · intro a ha
      obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨_, mem_edgeFinset.mpr ((F.mem_edgeSet).mpr (hF i j)), rfl⟩
    · rcases hcolor with hc | hc
      · left
        intro a ha
        obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_image.mp ha
        exact hc i j
      · right
        intro a ha
        obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_image.mp ha
        exact hc i j
  obtain ⟨D, hd, hsub⟩ := (cert_iff n M T).mpr ht
  refine ⟨D.card, mem_image.mpr ⟨D, hd, rfl⟩, (card_le_card hsub).trans ?_⟩
  rw [← F.coe_edgeFinset, Set.ncard_coe_finset]
  exact card_image_le

end Critical

-- The next convexity lemma and the double count in host_of_ratio are
-- adapted from proofs/Erdos560.erdos_560.variants.upper_bound.lean in
-- open-math-agents. We need the witness itself and keep its integer cost.
open Nat
open scoped Nat
private lemma choose_convex {n h x y : ℕ} (hxy : x + y = 2 * h) :
    2 * h.choose n ≤ x.choose n + y.choose n := by
  wlog hx : x ≤ h
  · rw [add_comm]; exact this (by omega) (by omega)
  obtain ⟨d, rfl⟩ := le_iff_exists_add.1 hx
  obtain rfl : y = x + 2 * d := by omega
  clear hxy hx; induction d with
  | zero => simp; omega
  | succ d ih => cases n with
    | zero => simp
    | succ k =>
      rw [← add_assoc, show x + 2 * (d + 1) = x + 2 * d + 1 + 1 by omega]
      simp only [choose_succ_succ']
      linarith [choose_le_choose k (by omega : x + d ≤ x + 2 * d),
        choose_le_choose k (by omega : x + d ≤ x + 2 * d + 1)]

def feasible (n : ℕ) : Set ℕ :=
  {m | ∃ (N : ℕ) (F : SimpleGraph (Fin N)), F.edgeSet.ncard = m ∧ forces n F}

lemma host_of_ratio {n h b : ℕ}
    (H : (n - 1) * (2 * h).descFactorial n < b * h.descFactorial n) :
    2 * h * b ∈ feasible n := by
  classical
  let K := completeBipartiteGraph (Fin n) (Fin n)
  simp only [descFactorial_eq_factorial_mul_choose, mul_left_comm _ (n !)] at H
  replace H := Nat.lt_of_mul_lt_mul_left H
  let e := finSumFinEquiv (m := 2 * h) (n := b)
  let F := (completeBipartiteGraph _ _).comap e.symm
  let N (G : SimpleGraph _) v := univ.filter fun u => G.Adj (e (.inl u)) (e (.inr v))
  let U := (univ : Finset (Fin (2 * h))).powersetCard n
  have mono {G} (hlt : (n - 1) * (2 * h).choose n < ∑ v, (#(N G v)).choose n) : K ⊑ G := by
    let P S := univ.filter (S ⊆ N G ·)
    have hsum : ∑ v, (#(N G v)).choose n = ∑ S ∈ U, #(P S) := by
      simp_rw [← card_powersetCard, P, card_filter]; rw [sum_comm]
      congr; ext v; rw [← card_filter]; congr 1; ext; simp [U, and_comm]
    obtain ⟨S, hS, hSc⟩ := exists_lt_of_sum_lt
      (show ∑ _ ∈ U, (n - 1) < ∑ S ∈ U, #(P S) by simpa [hsum, U, mul_comm] using hlt)
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (show n ≤ #(P S) by omega)
    exact ⟨.completeBipartiteGraph (S.map (.trans .inl e.toEmbedding)) (T.map (.trans .inr e.toEmbedding))
      (by simp_all [U]) (by simp [hc]) fun _ hx _ hy => by
        rcases mem_map.1 hx with ⟨u, hu, rfl⟩; rcases mem_map.1 hy with ⟨v, hv, rfl⟩
        exact (mem_filter.1 ((mem_filter.1 (hT hv)).2 hu)).2⟩
  refine ⟨2 * h + b, F, by
    rw [← card_coe_set_eq, card_congr (Iso.comap e.symm _).mapEdgeSet,
      card_coe_set_eq, Set.ncard_def, encard_edgeSet_completeBipartiteGraph]; simp, fun R _ => ?_⟩
  have htot := sum_le_sum (s := univ) fun (v : Fin b) _ => choose_convex (n := n) <| by
    simpa using card_filter_add_card_filter_not (s := univ) fun u => R.Adj (e (.inl u)) (e (.inr v))
  exact (lt_or_ge _ _).imp mono fun _ => mono (by simp [N, F, sum_add_distrib] at *; nlinarith)

lemma budget_ok (n : ℕ) : budget n ∈ feasible n := by
  let h := n^2/4+n
  have hp : 0 < h.descFactorial n := descFactorial_pos.mpr (by dsimp [h]; omega)
  apply host_of_ratio
  exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)

lemma small_certificate (n : ℕ) :
    ∃ m ∈ costs n (box n), m ≤ sizeRamsey (K n) (K n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have ht : ∀ R, hit (start 0 (box 0)) ∅ R := by
      intro R
      let f : Label 0 (box 0) := ⟨isEmptyElim, fun x => isEmptyElim x⟩
      apply (start_hit _ _).mpr
      refine ⟨f, ?_, .inl ?_⟩ <;> simp [rectangle]
    obtain ⟨D, hd, he⟩ := (cert_iff _ _ _).mpr ht
    exact ⟨_, mem_image.mpr ⟨D, hd, rfl⟩, by simp [subset_empty.mp he]⟩
  · have hmem : sizeRamsey (K n) (K n) ∈ feasible n :=
      Nat.sInf_mem (show (feasible n).Nonempty from ⟨_, budget_ok n⟩)
    obtain ⟨N, F, he, hf⟩ := hmem
    have hle : F.edgeSet.ncard ≤ budget n := he.trans_le (Nat.sInf_le (budget_ok n))
    obtain ⟨g, hg⟩ := fit hn hf he hle
    obtain ⟨m, hm, hle⟩ := transfer hn hf hg
    exact ⟨m, hm, hle.trans_eq he⟩

theorem exact_value (n : ℕ) : compute n = sizeRamsey (K n) (K n) := by
  obtain ⟨m, hm, hle⟩ := small_certificate n
  have hne : (costs n (box n)).Nonempty := ⟨m, hm⟩
  unfold compute
  rw [dif_pos hne]
  exact le_antisymm ((min'_le _ _ hm).trans hle) (size_le_cost (min'_mem _ hne))

end OMA.Resolution560

def OMA.answer : ℕ → ℕ := OMA.Resolution560.compute

theorem OMA.solution : Erdos560.erdos_560.answer = OMA.answer →
    type_of% @Erdos560.erdos_560 := by
  intro ha
  rw [ha]
  exact funext OMA.Resolution560.exact_value
