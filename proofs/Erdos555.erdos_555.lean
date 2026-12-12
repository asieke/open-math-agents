import FormalConjectures.ErdosProblems.«555»

/-!
# A finite sum formula for all multicolour even-cycle Ramsey numbers

For fixed m and n, take the distinct copies of the 2n-cycle on m vertices.
For a subcollection T glue the edges of each selected cycle into one class,
taking the transitive closure of these identifications. Let b(T) count the
resulting classes, including untouched pairs. Form the polynomial

    P(m,n;X) = ∑_T (−1)^|T| X^b(T).

Its coefficients use only the overlap pattern of cycles and are independent
of the number of colours. We count the m below an explicit bipartite cutoff
where P(m,n;k) is positive. This gives an exact, potentially expensive,
formula with no summation over edge colourings. We retain the diagonal
pairs, which are isolated and just contribute a factor X^m.

The proof establishes the polynomial identity for general finite systems
of constraints, then computes the threshold using a monochromatic
rectangle forced by two applications of the pigeonhole principle.
-/

open Finset

namespace OMA.Cycles555

section Polynomial
variable {α : Type} [DecidableEq α] [Fintype α]

def grow (T : Finset (Finset α)) (A : Finset α) : Finset α :=
  A ∪ T.biUnion fun D => if (D ∩ A).Nonempty then D else ∅

def cluster (T : Finset (Finset α)) (x : α) : Finset α :=
  (grow T)^[Fintype.card α] {x}

def poly (C : Finset (Finset α)) (X : ℤ) : ℤ :=
  ∑ T ∈ C.powerset, (-1)^T.card * X ^ (univ.image (cluster T)).card

def constantOn {k : ℕ} (c : α → Fin k) (D : Finset α) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, c x = c y

variable {T : Finset (Finset α)} {x y : α}

omit [Fintype α] in
lemma grows (T : Finset (Finset α)) (A : Finset α) : A ⊆ grow T A :=
  subset_union_left

omit [Fintype α] in
lemma in_grow {A : Finset α} (hy : y ∈ grow T A) :
    y ∈ A ∨ ∃ D ∈ T, y ∈ D ∧ (D ∩ A).Nonempty := by
  rcases mem_union.mp hy with h | h
  · exact .inl h
  obtain ⟨D, hd, hm⟩ := mem_biUnion.mp h
  split at hm
  · exact .inr ⟨D, hd, hm, by assumption⟩
  · simp at hm

lemma seed (T : Finset (Finset α)) (x : α) : x ∈ cluster T x := by
  have h (i : ℕ) : x ∈ (grow T)^[i] {x} := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply']; exact grows T _ ih
  exact h _

lemma closed (T : Finset (Finset α)) (x : α) : grow T (cluster T x) = cluster T x := by
  have h (i : ℕ) : let A := (grow T)^[i] {x}
                   grow T A = A ∨ i < A.card := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      let A := (grow T)^[i] {x}
      by_cases he : grow T A = A
      · change grow T (grow T A) = grow T A ∨ _
        exact .inl (by rw [he, he])
      · have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨grows T A, Ne.symm he⟩)
        exact .inr (Nat.succ_le_of_lt (lt_of_le_of_lt (ih.resolve_left he) hlt))
  exact (h (Fintype.card α)).resolve_right (not_lt.mpr (card_le_univ _))

lemma same_cluster {D : Finset α} (hd : D ∈ T) (hx : x ∈ D) (hy : y ∈ D) :
    cluster T x = cluster T y := by
  suffices ∀ a ∈ D, ∀ b ∈ D, cluster T a ⊆ cluster T b from
    Subset.antisymm (this _ hx _ hy) (this _ hy _ hx)
  intro a ha b hb
  have spread {S : Finset α} (hs : S ∈ T) (h : (S ∩ cluster T b).Nonempty) :
      S ⊆ cluster T b := by
    intro v hv
    rw [← closed T b]
    exact mem_union_right _ (mem_biUnion.mpr ⟨S, hs, by rwa [if_pos h]⟩)
  have hi (i : ℕ) : (grow T)^[i] {a} ⊆ cluster T b := by
    induction i with
    | zero => exact singleton_subset_iff.mpr (spread hd ⟨b,mem_inter.mpr ⟨hb,seed T b⟩⟩ ha)
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      intro v hv
      rcases in_grow hv with h | ⟨S, hs, hvs, z, hz⟩
      · exact ih h
      obtain ⟨hzs, hza⟩ := mem_inter.mp hz
      exact spread hs ⟨z, mem_inter.mpr ⟨hzs, ih hza⟩⟩ hvs
  exact hi _

lemma constant_cluster {k : ℕ} {c : α → Fin k} (h : ∀ D ∈ T, constantOn c D)
    (hy : y ∈ cluster T x) : c y = c x := by
  have hi (i : ℕ) : ∀ v ∈ (grow T)^[i] {x}, c v = c x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      intro v hv
      rcases in_grow hv with h | ⟨S, hs, hvs, z, hz⟩
      · exact ih _ h
      obtain ⟨hzs, hza⟩ := mem_inter.mp hz
      exact (h S hs v hvs z hzs).trans (ih _ hza)
  exact hi _ _ hy

open scoped Classical in
lemma mono_count (T : Finset (Finset α)) (k : ℕ) :
    (univ.filter fun c : α → Fin k => ∀ D ∈ T, constantOn c D).card =
      k ^ (univ.image (cluster T)).card := by
  let B := univ.image (cluster T)
  let p : α → B := fun x => ⟨cluster T x, mem_image_of_mem _ (mem_univ _)⟩
  have hs : Function.Surjective p := by
    rintro ⟨z, hz⟩
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    exact ⟨x, rfl⟩
  have he : (univ.filter fun c : α → Fin k => ∀ D ∈ T, constantOn c D) =
      univ.image (fun q : B → Fin k => q ∘ p) := by
    ext c
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · intro h
      choose r hr using hs
      refine ⟨c ∘ r, funext fun x => ?_⟩
      apply constant_cluster h
      have he : cluster T (r (p x)) = cluster T x := congrArg Subtype.val (hr (p x))
      rw [← he]
      exact seed _ _
    · rintro ⟨q, rfl⟩ D hd x hx y hy
      exact congrArg q (Subtype.ext (same_cluster hd hx hy))
  rw [he, card_image_of_injective _ hs.injective_comp_right, card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe]

open scoped Classical in
lemma poly_count (C : Finset (Finset α)) (k : ℕ) :
    poly C k = ((univ.filter fun c : α → Fin k => ∀ D ∈ C, ¬constantOn c D).card : ℤ) := by
  let g (c : α → Fin k) (D : Finset α) := if constantOn c D then (1 : ℤ) else 0
  have h (c : α → Fin k) :
      (if ∀ D ∈ C, ¬constantOn c D then (1 : ℤ) else 0) =
      ∑ T ∈ C.powerset, (-1)^T.card * (if ∀ D ∈ T, constantOn c D then 1 else 0) := by
    have he (D : Finset α) : 1 - g c D = (if ¬constantOn c D then 1 else 0) := by
      unfold g
      split <;> simp_all
    have hh := prod_sub (fun _ => (1 : ℤ)) (g c) C
    simp only [he, prod_boole, prod_const_one, mul_one] at hh
    simp only [g, prod_boole] at hh
    convert! hh using 1 <;> congr!
  rw [← sum_boole]
  simp_rw [h]
  rw [sum_comm]
  simp only [← mul_sum, sum_boole, mono_count, Nat.cast_pow, poly]

end Polynomial

abbrev Pair (m : ℕ) := Sym2 (Fin m)

def rings (n m : ℕ) : Finset (Finset (Pair m)) :=
  let fs := (univ : Finset (Fin (2*n) → Fin m)).filter (fun f => ∀ a b, f a = f b → a = b)
  let adj := (univ : Finset (Fin (2*n) × Fin (2*n))).filter
    (fun ij => (ij.1.val+1) % (2*n) = ij.2.val ∨ (ij.2.val+1) % (2*n) = ij.1.val)
  fs.image fun f => adj.image fun ij => s(f ij.1, f ij.2)

def leftSize (k n : ℕ) : ℕ := k * (n-1) + 1

def limit (k n : ℕ) : ℕ :=
  let a := leftSize k n
  a + (k * a.choose n * (n-1) + 1)

def formula (k n : ℕ) : ℕ :=
  ((range (limit k n)).filter (fun m => 0 < poly (rings n m) k)).card


def bad (k n m : ℕ) : Prop :=
  ∃ χ : Erdos555.EdgeColoring m k, ¬Erdos555.ContainsMonochromaticCopy (Erdos555.EvenCycleAdj n) χ

def edgeColors {m k : ℕ} (c : Pair m → Fin k) : Erdos555.EdgeColoring m k :=
  ⟨fun i j => c s(i,j), fun _ _ => congrArg c Sym2.eq_swap⟩

lemma ring_iff {m k n : ℕ} (hk : 1 ≤ k) (c : Pair m → Fin k) :
    Erdos555.ContainsMonochromaticCopy (Erdos555.EvenCycleAdj n) (edgeColors c) ↔
      ∃ D ∈ rings n m, constantOn c D := by
  unfold rings
  dsimp only
  constructor
  · rintro ⟨f,hf,b,hb⟩
    refine ⟨_, mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, fun _ _ h => hf h⟩,rfl⟩,?_⟩
    intro x hx y hy
    obtain ⟨⟨i,j⟩, h, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨u,v⟩, g, rfl⟩ := mem_image.mp hy
    exact (hb i j (mem_filter.mp h).2).trans (hb u v (mem_filter.mp g).2).symm
  · rintro ⟨D, hd, h⟩
    obtain ⟨f,hf,he⟩ := mem_image.mp hd
    refine ⟨f, fun a b => (mem_filter.mp hf).2 a b, ?_⟩
    obtain ⟨b,hb⟩ : ∃ b : Fin k, ∀ e ∈ D, c e = b := by
      by_cases hne : D.Nonempty
      · obtain ⟨e,hm⟩ := hne
        exact ⟨c e, fun x hx => h x hx e hm⟩
      · exact ⟨⟨0,hk⟩, fun x hx => (hne ⟨x,hx⟩).elim⟩
    refine ⟨b, fun i j hij => hb _ ?_⟩
    rw [← he]
    exact mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨mem_univ _, hij⟩, rfl⟩

theorem poly_pos {m n k : ℕ} (hk : 1 ≤ k) : 0 < poly (rings n m) k ↔ bad k n m := by
  classical
  rw [poly_count, Nat.cast_pos, card_pos]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨edgeColors c, fun h => ?_⟩
    obtain ⟨D,hd,hm⟩ := (ring_iff hk c).mp h
    exact (mem_filter.mp hc).2 D hd hm
  · rintro ⟨⟨f,hf⟩, h⟩
    let c := Sym2.lift ⟨f,hf⟩
    refine ⟨c, mem_filter.mpr ⟨mem_univ _, fun D hd hm => ?_⟩⟩
    exact h ((ring_iff hk c).mpr ⟨D,hd,hm⟩)

lemma rectangle {a b k n : ℕ} (hn : 2 ≤ n) (ha : k * (n-1) < a)
    (hb : k * a.choose n * (n-1) < b) (f : Fin a → Fin b → Fin k) :
    ∃ (u : Fin n ↪ Fin a) (v : Fin n ↪ Fin b) (d : Fin k),
      ∀ i j, f (u i) (v j) = d := by
  let P := (univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin a)).powersetCard n
  have hp (j : Fin b) : ∃ p ∈ P, ∀ x ∈ p.2, f x j = p.1 := by
    obtain ⟨d,hd⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun i => f i j)
      (n := n-1) (by simpa using ha)
    obtain ⟨A, hs, hc⟩ := exists_subset_card_eq
      (show n ≤ (univ.filter fun i => f i j = d).card from by omega)
    exact ⟨(d,A), mem_product.mpr ⟨mem_univ _,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩,
      fun x hx => (mem_filter.mp (hs hx)).2⟩
  choose p hp hh using hp
  obtain ⟨z,hz,ht⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := univ) (t := P) (f := p) (n := n-1) (fun j _ => hp j) (by simpa [P] using hb)
  obtain ⟨B, hs, hc⟩ := exists_subset_card_eq
    (show n ≤ (univ.filter fun j => p j = z).card from by omega)
  let u := (equivFinOfCardEq (mem_powersetCard.mp (mem_product.mp hz).2).2).symm
  let v := (equivFinOfCardEq hc).symm
  refine ⟨⟨fun i => (u i).val, Subtype.val_injective.comp u.injective⟩,
    ⟨fun j => (v j).val, Subtype.val_injective.comp v.injective⟩, z.1, fun i j => ?_⟩
  have he : p (v j).val = z := (mem_filter.mp (hs (v j).property)).2
  have ht := hh (v j).val
  rw [he] at ht
  exact ht _ (u i).property

def splitIndex {n : ℕ} (x : Fin (2*n)) : Fin n ⊕ Fin n :=
  if x.val % 2 = 0 then .inl ⟨x.val / 2, by omega⟩ else .inr ⟨x.val / 2, by omega⟩

lemma split_inj (n : ℕ) : Function.Injective (@splitIndex n) := by
  intro x y h
  unfold splitIndex at h
  split_ifs at h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at h <;> omega

lemma step_parity {n : ℕ} {x y : Fin (2*n)} (h : (x.val+1) % (2*n) = y.val) :
    x.val % 2 ≠ y.val % 2 := by
  by_cases he : x.val+1 = 2*n
  · rw [he, Nat.mod_self] at h
    omega
  rw [Nat.mod_eq_of_lt (by omega : x.val+1 < 2*n)] at h
  omega

theorem forced {n k : ℕ} (hn : 2 ≤ n) (χ : Erdos555.EdgeColoring (limit k n) k) :
    Erdos555.ContainsMonochromaticCopy (Erdos555.EvenCycleAdj n) χ := by
  let a := leftSize k n
  let b := k * a.choose n * (n-1) + 1
  let e : Fin a ⊕ Fin b ≃ Fin (limit k n) := finSumFinEquiv
  obtain ⟨u,v,d,h⟩ := rectangle (a := a) (b := b) hn (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    (fun x y => χ.color (e (.inl x)) (e (.inr y)))
  let g : Fin n ⊕ Fin n → Fin a ⊕ Fin b := Sum.map u v
  have hg : Function.Injective g := by
    intro x y he
    cases x <;> cases y <;> simp [g] at he ⊢ <;> assumption
  refine ⟨e ∘ g ∘ splitIndex, e.injective.comp (hg.comp (split_inj n)), d, ?_⟩
  intro i j hij
  have hne : i.val % 2 ≠ j.val % 2 :=
    hij.elim (fun h => step_parity (x := i) (y := j) h)
      (fun h => (step_parity (x := j) (y := i) h).symm)
  dsimp only [Function.comp_apply, splitIndex]
  split_ifs <;> first | omega | exact h _ _ | rw [χ.symm]; exact h _ _

lemma bad_down {m r n k : ℕ} (hm : bad k n m) (hle : r ≤ m) : bad k n r := by
  obtain ⟨χ,hχ⟩ := hm
  let e := Fin.castLEEmb hle
  refine ⟨⟨fun x y => χ.color (e x) (e y), fun _ _ => χ.symm _ _⟩, ?_⟩
  rintro ⟨f,hf,d,h⟩
  exact hχ ⟨e ∘ f, e.injective.comp hf, d, h⟩

theorem solves {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    Erdos555.IsEvenCycleRamseyNumber k n (formula k n) := by
  let S : Set ℕ :=
    {m | ∀ χ : Erdos555.EdgeColoring m k, Erdos555.ContainsMonochromaticCopy (Erdos555.EvenCycleAdj n) χ}
  have hh : limit k n ∈ S := forced hn
  let r := sInf S
  have hr : r ∈ S := Nat.sInf_mem ⟨_, hh⟩
  have hle : r ≤ limit k n := Nat.sInf_le hh
  have he : (range (limit k n)).filter (fun m => 0 < poly (rings n m) k) = range r := by
    ext m
    rw [mem_filter, mem_range, poly_pos hk, mem_range]
    constructor
    · rintro ⟨_, hb⟩
      by_contra! hge
      obtain ⟨χ,hχ⟩ := bad_down hb hge
      exact hχ (hr χ)
    · intro hlt
      refine ⟨hlt.trans_le hle, ?_⟩
      by_contra hbad
      have hm : m ∈ S := fun χ => by_contra fun hχ => hbad ⟨χ,hχ⟩
      exact hlt.not_ge (Nat.sInf_le hm)
  rw [formula, he, card_range]
  exact ⟨hn, hr, fun _ hm => Nat.sInf_le (s := S) hm⟩

end OMA.Cycles555

def OMA.answer : ℕ → ℕ → ℕ := OMA.Cycles555.formula

theorem OMA.solution : Erdos555.erdos_555.answer = OMA.answer →
    type_of% @Erdos555.erdos_555 := by
  intro ha
  rw [ha]
  exact fun _ _ hk hn => OMA.Cycles555.solves hk hn
