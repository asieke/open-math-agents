import FormalConjectures.ErdosProblems.«901»
import Mathlib

/-!
# A polynomial vertex compression and an asymptotic formula for property B
Erdős Problem 901, https://www.erdosproblems.com/901.
Proof by @asieke with GPT-6.3 Astra.

Write m(n) for the minimum number of edges in a 3-chromatic n-uniform
hypergraph. For n ≥ 2 and any integer r ≥ 1 use a board of

    N = (r+1)n³ + n²

positions. For any set T of binary masks of length N, let b(T) be the
number of n-subsets of positions where each mask in T takes both values.
Use the integer transform

    Z(j) = Σ_T (−1)^|T| binom(b(T), j).

Let A(n,r) count the zero entries Z(j) at 0 ≤ j < binom(N,n).
The main finite estimate, sandwich, is

    m(n) ≤ A(n,r) ≤ (1 + 1/r) m(n) + n.

In particular A(n,n) has relative error at most 3/n for n ≥ 4, proved in
relative. The answer uses finite integer arithmetic. This is an estimate
by a cut transform, with very high evaluation cost. The question of the
best simple growth bounds in n remains open.

The structural ingredient is compression to a board of polynomial size.
Map vertices independently to (r+1)n³ cells. Include n extra disjoint rows
of n vertices as edges. Both colors must occur in each such row for a
proper binary coloring. When an edge loses d vertices to collisions, use
all n^d extensions that pick one vertex apiece in the first d extra rows.
A monochromatic projected edge then has a monochromatic extension. The
resampling identity bounds the mean cost, including multiple collisions,
by a factor of 1 + 1/r. Taking a minimal obstruction recovers chromatic
number exactly three. The counting bound is the elementary union bound
over masks. No asymptotic estimates on m(n) are assumed.
-/

open Finset
namespace Fold901

variable {V : Type} [Fintype V] [DecidableEq V] {q n : ℕ}

def weight (n : ℕ) (s : Finset V) (f : V → Fin q) : ℕ :=
  n ^ (s.card - (s.image f).card)

def swapAt (v : V) : ((V → Fin q) × Fin q) ≃ ((V → Fin q) × Fin q) where
  toFun p := (Function.update p.1 v p.2, p.1 v)
  invFun p := (Function.update p.1 v p.2, p.1 v)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

lemma resample (v : V) (g : (V → Fin q) → ℕ) :
    (∑ f, ∑ a : Fin q, g (Function.update f v a)) = q * ∑ f, g f := by
  have h := Fintype.sum_equiv (swapAt (q := q) v)
    (fun p => g (Function.update p.1 v p.2)) (fun p => g p.1) (fun _ => rfl)
  simp only [Fintype.sum_prod_type] at h
  simpa [Finset.mul_sum] using h

omit [Fintype V] in
lemma one_step (s : Finset V) (v : V) (hv : v ∉ s) (hs : s.card ≤ n)
    (f : V → Fin q) :
    (∑ a : Fin q, weight n (insert v s) (Function.update f v a)) ≤
      (q + n * n) * weight n s f := by
  have step (a : Fin q) :
      weight n (insert v s) (Function.update f v a) ≤
        (1 + (if a ∈ s.image f then 1 else 0) * n) * weight n s f := by
    have e : s.image (Function.update f v a) = s.image f := by
      exact image_congr fun x hx => Function.update_of_ne
        (show x ≠ v by rintro rfl; contradiction) _ _
    unfold weight
    rw [card_insert_of_notMem hv, image_insert, e, Function.update_self]
    have h : (s.image f).card ≤ s.card := card_image_le
    by_cases ha : a ∈ s.image f
    · rw [insert_eq_of_mem ha, if_pos ha, Nat.succ_sub h, pow_succ]
      rw [one_mul, add_mul, one_mul, mul_comm n]
      exact Nat.le_add_left ..
    · rw [card_insert_of_notMem ha, if_neg ha]
      simp
  refine (sum_le_sum (fun a _ => step a)).trans ?_
  rw [← sum_mul, sum_add_distrib, ← sum_mul, sum_boole]
  have h : (s.image f).card ≤ n := card_image_le.trans hs
  have he : (univ.filter fun a => a ∈ s.image f) = s.image f := by
    ext; simp only [mem_filter, mem_univ, true_and]
  rw [he]
  simpa using Nat.mul_le_mul_right (weight n s f)
    (Nat.add_le_add_left (Nat.mul_le_mul_right n h) q)

lemma moments (s : Finset V) (hs : s.card ≤ n) :
    q ^ s.card * (∑ f : V → Fin q, weight n s f) ≤
      (q + n * n) ^ s.card * Fintype.card (V → Fin q) := by
  induction s using Finset.induction_on with
  | empty => simp [weight]
  | @insert v s hv ih =>
    rw [card_insert_of_notMem hv] at hs ⊢
    have h : s.card ≤ n := by omega
    have u : q * (∑ f : V → Fin q, weight n (insert v s) f) ≤
        (q + n * n) * ∑ f : V → Fin q, weight n s f := by
      rw [← resample v, Finset.mul_sum]
      exact sum_le_sum fun f _ => one_step s v hv h f
    rw [pow_succ, pow_succ]
    calc
      _ = q ^ s.card * (q * ∑ f : V → Fin q, weight n (insert v s) f) := by ring
      _ ≤ q ^ s.card * ((q + n * n) * ∑ f : V → Fin q, weight n s f) :=
        Nat.mul_le_mul_left _ u
      _ = (q + n * n) * (q ^ s.card * ∑ f : V → Fin q, weight n s f) := by ring
      _ ≤ (q + n * n) * ((q + n * n) ^ s.card * Fintype.card (V → Fin q)) :=
        Nat.mul_le_mul_left _ (ih h)
      _ = _ := by ring

lemma geometric (q t k : ℕ) (h : k * t ≤ q) :
    (q - k * t) * (q + t)^k ≤ q * q^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at h ⊢
    have hh : k * t ≤ q := by omega
    have aux : (q - (k * t + t)) * (q + t) ≤ q * (q - k * t) := by
      have e : q - k*t = (q - (k*t+t)) + t := by omega
      rw [e, mul_add, mul_add, mul_comm _ q]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
    rw [pow_succ, pow_succ]
    calc
      _ = (q - (k*t + t)) * (q+t) * (q+t)^k := by ring
      _ ≤ q * (q - k*t) * (q+t)^k := Nat.mul_le_mul_right _ aux
      _ = q * ((q - k*t) * (q+t)^k) := by ring
      _ ≤ q * (q*q^k) := Nat.mul_le_mul_left _ (ih hh)
      _ = _ := by ring

def cells (n r : ℕ) := (r+1) * (n * (n * n))

lemma one_bound {s : Finset V} (hs : s.card = n) (hn : 0 < n) (r : ℕ) :
    r * (∑ f : V → Fin (cells n r), weight n s f) ≤
      (r+1) * Fintype.card (V → Fin (cells n r)) := by
  let q := cells n r
  let d := n * (n*n)
  have hd : 0 < d := by unfold d; positivity
  have hq : q = (r+1)*d := rfl
  have pos : 0 < q := by rw [hq]; positivity
  have g := geometric q (n*n) n (by change d ≤ q; rw [hq]; exact Nat.le_mul_of_pos_left _ (by omega))
  have e : q - n * (n*n) = r * d := by
    change q - d = r * d
    rw [hq, Nat.succ_mul, Nat.add_sub_cancel]
  rw [e] at g
  have z := moments (q := q) s hs.le
  rw [hs] at z
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d * q ^ n by positivity)
  calc
    _ = (r*d) * (q^n * ∑ f : V → Fin q, weight n s f) := by ring
    _ ≤ (r*d) * ((q+n*n)^n * Fintype.card (V → Fin q)) := Nat.mul_le_mul_left _ z
    _ = (r*d * (q+n*n)^n) * Fintype.card (V → Fin q) := by ring
    _ ≤ q * q^n * Fintype.card (V → Fin q) := Nat.mul_le_mul_right _ g
    _ = d * q^n * ((r+1) * Fintype.card (V → Fin q)) := by rw [hq]; ring

lemma good_hash (H : Finset (Finset V)) (hu : H.IsUniform n) (hn : 0 < n) (r : ℕ) :
    ∃ f : V → Fin (cells n r), r * (∑ s ∈ H, weight n s f) ≤ (r+1) * H.card := by
  have : Nonempty (Fin (cells n r)) := ⟨⟨0, by unfold cells; positivity⟩⟩
  by_contra! h
  have a := sum_lt_sum_of_nonempty (univ_nonempty (α := V → Fin (cells n r)))
    (fun f _ => h f)
  rw [sum_const, smul_eq_mul, card_univ, ← Finset.mul_sum, sum_comm, Finset.mul_sum] at a
  have b := sum_le_sum (s := H) (fun s hs => one_bound (hu s hs) hn r)
  rw [sum_const, smul_eq_mul] at b
  exact a.not_ge (b.trans_eq (by ring))

end Fold901

open Finset
namespace Fold901

abbrev Board (q n : ℕ) := Fin q ⊕ (Fin n × Fin n)

variable {V : Type} {n q : ℕ}

def row (q : ℕ) (i : Fin n) : Finset (Board q n) :=
  univ.image fun j => Sum.inr (i,j)

def extras {d : ℕ} (hd : d ≤ n) (a : Fin d → Fin n) : Finset (Board q n) :=
  univ.image fun i => Sum.inr (Fin.castLE hd i, a i)

def extension (s : Finset (Fin q)) (a : Fin (n - s.card) → Fin n) :
    Finset (Board q n) :=
  s.image Sum.inl ∪ extras (Nat.sub_le n s.card) a

def pad (n : ℕ) (s : Finset (Fin q)) : Finset (Finset (Board q n)) :=
  univ.image (extension (n := n) s)

lemma pad_bound (s : Finset (Fin q)) :
    (pad n s).card ≤ n ^ (n - s.card) := by
  unfold pad
  exact card_image_le.trans (by simp)

lemma uniform_row (i : Fin n) : (row q i).card = n := by
  unfold row
  rw [card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

lemma uniform_extension (s : Finset (Fin q)) (hs : s.card ≤ n)
    (a : Fin (n - s.card) → Fin n) : (extension s a).card = n := by
  unfold extension extras
  rw [card_union_of_disjoint, card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective]
  · simp [Nat.add_sub_of_le hs]
  · intro i j hij
    have h := congrArg Prod.fst (Sum.inr.inj hij)
    exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, h⟩ := mem_image.mp hy
    cases h

def folded (H : Finset (Finset V)) (f : V → Fin q) (n : ℕ) :=
  (univ.image (row (n := n) q)) ∪ H.biUnion fun e => pad n (e.image f)

lemma uniform_folded (H : Finset (Finset V)) (hu : H.IsUniform n) (f : V → Fin q) :
    (folded H f n).IsUniform n := by
  intro e he
  obtain he | he := mem_union.mp he
  · obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact uniform_row i
  · obtain ⟨s, hs, h⟩ := mem_biUnion.mp he
    obtain ⟨a, _, rfl⟩ := mem_image.mp h
    exact uniform_extension _ (card_image_le.trans (hu s hs).le) a

lemma size_folded (H : Finset (Finset V)) (hu : H.IsUniform n) (f : V → Fin q) :
    (folded H f n).card ≤ n + ∑ e ∈ H, weight n e f := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · exact card_image_le.trans (by simp)
  · apply card_biUnion_le.trans
    apply sum_le_sum
    intro e he
    unfold weight
    rw [hu e he]
    exact pad_bound _

lemma row_colors (H : Finset (Finset V)) (f : V → Fin q) (c : Board q n → Fin 2)
    (hc : (folded H f n).IsProperHypergraphColoring c) (b : Fin 2) (i : Fin n) :
    ∃ j, c (Sum.inr (i,j)) = b := by
  obtain ⟨x,hx,y,hy,hne⟩ := hc (row q i)
    (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  obtain ⟨u, _, rfl⟩ := mem_image.mp hx
  obtain ⟨v, _, rfl⟩ := mem_image.mp hy
  by_cases h : c (Sum.inr (i,u)) = b
  · exact ⟨u,h⟩
  · exact ⟨v,by omega⟩

lemma pullback (H : Finset (Finset V)) (hu : H.IsUniform n) (hn : 0 < n)
    (f : V → Fin q) (hc : (folded H f n).HypergraphColorable 2) :
    H.HypergraphColorable 2 := by
  obtain ⟨c,hc⟩ := hc
  refine ⟨fun x => c (Sum.inl (f x)), ?_⟩
  intro e he
  by_contra! h
  obtain ⟨x,hx⟩ := card_pos.mp (hn.trans_eq (hu e he).symm)
  let b := c (Sum.inl (f x))
  choose g hg using row_colors H f c hc b
  let s := e.image f
  let a : Fin (n - s.card) → Fin n := fun i => g (Fin.castLE (Nat.sub_le _ _) i)
  have step : ∀ z ∈ extension s a, c z = b := by
    intro z hz
    obtain hz | hz := mem_union.mp hz
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      exact h w hw x hx
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact hg _
  have ht : extension s a ∈ folded H f n :=
    mem_union_right _ (mem_biUnion.mpr ⟨e, he, mem_image_of_mem _ (mem_univ a)⟩)
  obtain ⟨u, hu', v, hv, hne⟩ := hc _ ht
  exact hne ((step u hu').trans (step v hv).symm)

end Fold901

open Finset
namespace Fold901

variable {V : Type} {n : ℕ}

lemma bad_iff (H : Finset (Finset V)) :
    ¬ H.HypergraphColorable 2 ↔
      ∀ c : V → Fin 2, ∃ e ∈ H, ∀ x ∈ e, ∀ y ∈ e, c x = c y := by
  unfold HypergraphColorable IsProperHypergraphColoring
  push Not
  rfl

lemma mono_pair (e : Finset V) (h : 2 ≤ e.card) (a : V) (_ha : a ∈ e) :
    ∃ b ∈ e, b ≠ a := by
  by_contra! H
  have hs : e ⊆ {a} := by simpa [Finset.subset_iff] using H
  have := card_le_card hs
  simp only [card_singleton] at this
  omega

lemma critical (H : Finset (Finset V)) (hu : H.IsUniform n)
    (hb : ¬ H.HypergraphColorable 2) (hn : 2 ≤ n) :
    ∃ K ⊆ H, K.HasHypergraphChromaticNumber 3 := by
  classical
  let C := H.powerset.filter fun K => ¬ K.HypergraphColorable 2
  have hc : H ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (by rfl),hb⟩
  obtain ⟨K,hK,hmin⟩ := C.exists_min_image card ⟨H,hc⟩
  obtain ⟨sub,hbad⟩ := mem_filter.mp hK
  replace sub := mem_powerset.mp sub
  refine ⟨K,sub,?_,?_⟩
  · obtain ⟨e,he,_⟩ := (bad_iff K).mp hbad (fun _ => 0)
    have he2 : 2 ≤ e.card := hn.trans (hu e (sub he)).ge
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
    have ht : (K.erase e).HypergraphColorable 2 := by
      by_contra h
      have hm := hmin (K.erase e)
        (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset e K).trans sub),h⟩)
      exact (card_erase_lt_of_mem he).not_ge hm
    obtain ⟨c, h⟩ := ht
    let d : V → Fin 3 := fun y => if y = x then 2 else (c y).castSucc
    have diff (y : V) (hy : y ≠ x) : d x ≠ d y := by
      simp only [d, if_pos rfl, if_neg hy]
      intro h
      have e := congrArg Fin.val h
      change 2 = (c y).val at e
      omega
    refine ⟨d, ?_⟩
    intro a ha
    by_cases hx' : x ∈ a
    · obtain ⟨y,hy,hne⟩ := mono_pair a (hn.trans (hu a (sub ha)).ge) x hx'
      exact ⟨x,hx',y,hy,diff _ hne⟩
    · have hne : a ≠ e := by rintro rfl; contradiction
      obtain ⟨y,hy,z,hz,hyz⟩ := h _ (mem_erase.mpr ⟨hne,ha⟩)
      have hy' : y ≠ x := by rintro rfl; contradiction
      have hz' : z ≠ x := by rintro rfl; contradiction
      exact ⟨y,hy,z,hz,by simpa [d,hy',hz'] using hyz⟩
  · rintro j hj ⟨c,hc'⟩
    apply hbad
    refine ⟨fun x => Fin.castLE (show j ≤ 2 by omega) (c x), ?_⟩
    intro e he
    obtain ⟨x,hx,y,hy,hne⟩ := hc' _ he
    exact ⟨x,hx,y,hy,fun eq => hne (Fin.ext (congrArg (fun z : Fin 2 => z.val) eq))⟩

lemma complete_bad [Fintype V] (hv : 2 * n ≤ Fintype.card V) :
    ¬ ((univ : Finset V).powersetCard n).HypergraphColorable 2 := by
  classical
  rw [bad_iff]
  intro c
  have hn : ∃ b : Fin 2, n ≤ (univ.filter (fun x => c x = b)).card := by
    by_contra! h
    have h0 := h 0
    have h1 := h 1
    have hcmp := card_filter_add_card_filter_not (s := univ) (fun x => c x = 0)
    have e : (fun x => c x ≠ 0) = (fun x => c x = 1) := by
      funext x; apply propext; omega
    simp only [e, card_univ] at hcmp
    omega
  obtain ⟨b,hb⟩ := hn
  obtain ⟨s,hs,hsize⟩ := exists_subset_card_eq hb
  refine ⟨s,mem_powersetCard.mpr ⟨subset_univ _,hsize⟩,?_⟩
  intro x hx y hy
  exact (mem_filter.mp (hs hx)).2.trans (mem_filter.mp (hs hy)).2.symm

def Goal (n m : ℕ) : Prop :=
  ∃ (k : ℕ) (H : Finset (Finset (Fin k))),
    H.IsUniform n ∧ H.HasHypergraphChromaticNumber 3 ∧ H.card = m

lemma exists_small [Fintype V] (H : Finset (Finset V)) (hu : H.IsUniform n)
    (hb : ¬ H.HypergraphColorable 2) (hn : 2 ≤ n) :
    ∃ m ≤ H.card, Goal n m := by
  let f := Fintype.equivFin V
  let E := H.image (fun e => e.image f)
  have he : E.IsUniform n := by
    intro s hs
    obtain ⟨e,he,rfl⟩ := mem_image.mp hs
    rw [card_image_of_injective _ f.injective, hu e he]
  have hbad : ¬ E.HypergraphColorable 2 := by
    rintro ⟨c,hc⟩
    apply hb
    refine ⟨c ∘ f, ?_⟩
    intro e he'
    obtain ⟨x,hx,y,hy,hne⟩ := hc _ (mem_image_of_mem (fun s => s.image f) he')
    obtain ⟨x',hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
    exact ⟨x',hx',y',hy',hne⟩
  obtain ⟨K,hK,h3⟩ := critical E he hbad hn
  exact ⟨K.card,(card_le_card hK).trans card_image_le,_,K,fun s hs => he s (hK hs),h3,rfl⟩

lemma exact_goal (hn : 2 ≤ n) :
    Goal n (Hypergraph.minChromaticEdges n 3).toNat ∧
    ∀ m, Goal n m → (Hypergraph.minChromaticEdges n 3).toNat ≤ m := by
  classical
  have hex : ∃ m, Goal n m := by
    have b := complete_bad (n := n) (V := Fin (2*n)) (by simp)
    obtain ⟨m,_,h⟩ := exists_small _ (fun e he => (mem_powersetCard.mp he).2) b hn
    exact ⟨m,h⟩
  have eq : Hypergraph.minChromaticEdges n 3 = Nat.find hex := by
    obtain ⟨k,H,hu,h3,he⟩ := Nat.find_spec hex
    unfold Hypergraph.minChromaticEdges
    apply le_antisymm
    · exact iInf_le_of_le k (iInf_le_of_le H (iInf_le_of_le hu
        (iInf_le_of_le h3 (by rw [he]))))
    · refine le_iInf fun v => le_iInf fun G => le_iInf fun hG => le_iInf fun h3' => ?_
      exact ENat.natCast_le_natCast.mpr (Nat.find_min' hex ⟨v,G,hG,h3',rfl⟩)
  rw [eq, ENat.toNat_natCast]
  exact ⟨Nat.find_spec hex,fun _ => Nat.find_min' hex⟩

end Fold901

open Finset
namespace Fold901

variable {V : Type} [Fintype V] [DecidableEq V]

def signatures (e : Finset V) : Finset (V → Fin 2) :=
  univ.filter fun c => ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

def available (L : Finset (Finset V)) (T : Finset (V → Fin 2)) :=
  L.filter fun e => T ⊆ signatures e

def signed (L : Finset (Finset V)) (j : ℕ) : ℤ :=
  ∑ T ∈ (univ : Finset (V → Fin 2)).powerset,
    (-1 : ℤ) ^ T.card * ((available L T).card.choose j : ℤ)

def levels (L : Finset (Finset V)) : ℕ :=
  ∑ j ∈ range L.card, if signed L j = 0 then 1 else 0

def common (H : Finset (Finset V)) : Finset (V → Fin 2) :=
  univ.filter fun c => ∀ e ∈ H, c ∈ signatures e

lemma common_empty (H : Finset (Finset V)) :
    common H = ∅ ↔ ¬ H.HypergraphColorable 2 := by
  simp [common,signatures,HypergraphColorable,IsProperHypergraphColoring,Finset.ext_iff]


lemma switch (L : Finset (Finset V)) (T : Finset (V → Fin 2)) (j : ℕ) :
    (available L T).powersetCard j = (L.powersetCard j).filter (fun H => T ⊆ common H) := by
  ext H
  simp only [mem_filter, mem_powersetCard, available, common, subset_iff, mem_univ, true_and]
  grind

lemma transform (L : Finset (Finset V)) (j : ℕ) :
    signed L j = ((L.powersetCard j).filter fun H => common H = ∅).card := by
  let C := (univ : Finset (V → Fin 2)).powerset
  have per (T : Finset (V → Fin 2)) :
      (-1:ℤ)^T.card * ((available L T).card.choose j : ℤ) =
        ∑ H ∈ L.powersetCard j, if T ⊆ common H then (-1:ℤ)^T.card else 0 := by
    rw [← sum_filter, sum_const, ← switch, card_powersetCard, nsmul_eq_mul, mul_comm]
  have cancel (H : Finset (Finset V)) :
      (∑ T ∈ C, if T ⊆ common H then (-1:ℤ)^T.card else 0) =
        if common H = ∅ then 1 else 0 := by
    have e : C.filter (fun T => T ⊆ common H) = (common H).powerset := by
      ext; simp [C]
    rw [← sum_filter, e, sum_powerset_neg_one_pow_card]
  unfold signed
  simp_rw [per]
  rw [sum_comm]
  change (∑ H ∈ L.powersetCard j, ∑ T ∈ C, _) = _
  simp_rw [cancel]
  rw [sum_boole]

lemma zero_iff (L : Finset (Finset V)) (j : ℕ) :
    signed L j = 0 ↔ ∀ H ⊆ L, H.card = j → H.HypergraphColorable 2 := by
  classical
  rw [transform, Nat.cast_eq_zero, card_eq_zero]
  simp [Finset.ext_iff, common, signatures, HypergraphColorable, IsProperHypergraphColoring, mem_powersetCard]

lemma upper (L H : Finset (Finset V)) (h : H ⊆ L) (hb : ¬ H.HypergraphColorable 2) :
    levels L ≤ H.card := by
  rw [levels, sum_boole, Nat.cast_id]
  conv_rhs => rw [← card_range H.card]
  apply card_le_card
  intro j hj
  obtain ⟨hj, hz⟩ := mem_filter.mp hj
  rw [mem_range] at hj ⊢
  by_contra! hle
  obtain ⟨K,hK,hL,hcard⟩ := exists_subsuperset_card_eq h hle hj.le
  obtain ⟨c,hc⟩ := (zero_iff L j).mp hz K hL hcard
  exact hb ⟨c,fun e he => hc e (hK he)⟩

lemma lower (L : Finset (Finset V)) (hb : ¬ L.HypergraphColorable 2)
    (m : ℕ) (h : ∀ H ⊆ L, ¬ H.HypergraphColorable 2 → m ≤ H.card) :
    m ≤ levels L := by
  rw [levels, sum_boole, Nat.cast_id]
  conv_lhs => rw [← card_range m]
  apply card_le_card
  intro j hj
  rw [mem_range] at hj
  refine mem_filter.mpr ⟨mem_range.mpr (hj.trans_le (h L (by rfl) hb)), (zero_iff _ _).mpr ?_⟩
  intro H hH he
  by_contra hbad
  exact hj.not_ge (he ▸ h H hH hbad)

end Fold901

open Finset
namespace Fold901

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

def flat (e : Finset V) : Finset (V → Fin 2) :=
  univ.filter fun c => ∀ x ∈ e, ∀ y ∈ e, c x = c y

lemma flat_size (e : Finset V) (h : e.Nonempty) :
    (flat e).card ≤ 2 * 2 ^ (Fintype.card V - e.card) := by
  obtain ⟨x,hx⟩ := h
  let f : (V → Fin 2) → Fin 2 × (↥(eᶜ) → Fin 2) :=
    fun c => (c x,fun y => c y.val)
  have hi : Set.InjOn f ↑(flat e) := by
    intro a ha b hb heq
    have h1 : a x = b x := congrArg Prod.fst heq
    have h2 : (fun y : ↥(eᶜ) => a y.val) = (fun y => b y.val) := congrArg Prod.snd heq
    funext y
    by_cases hy : y ∈ e
    · exact ((mem_filter.mp ha).2 y hy x hx).trans
        (h1.trans ((mem_filter.mp hb).2 x hx y hy))
    · exact congrFun h2 ⟨y,mem_compl.mpr hy⟩
  have := card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) hi
  simpa [card_compl] using this

lemma counting_bound (H : Finset (Finset V)) (hu : H.IsUniform n)
    (hb : ¬ H.HypergraphColorable 2) (hn : 0 < n) :
    2 ^ n ≤ 2 * H.card := by
  obtain ⟨e,he,_⟩ := (bad_iff H).mp hb fun _ => 0
  have hv : n ≤ Fintype.card V := (hu e he).symm.le.trans (card_le_univ _)
  have cover : H.biUnion flat = (univ : Finset (V → Fin 2)) := by
    apply eq_univ_of_forall
    intro c
    obtain ⟨s,hs,h⟩ := (bad_iff _).mp hb c
    exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have le : (H.biUnion flat).card ≤ ∑ _s ∈ H, 2 * 2 ^ (Fintype.card V - n) := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro s hs
    have a := flat_size s (card_pos.mp (hn.trans_eq (hu s hs).symm))
    rw [hu s hs] at a
    exact a
  rw [cover, card_univ, Fintype.card_fun, Fintype.card_fin, sum_const, smul_eq_mul] at le
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ (Fintype.card V - n) by positivity)
  rw [Nat.pow_sub_mul_pow _ hv]
  exact le.trans_eq (by ring)

noncomputable abbrev val (n : ℕ) := (Hypergraph.minChromaticEdges n 3).toNat

def formula (n r : ℕ) : ℕ :=
  levels ((univ : Finset (Board (cells n r) n)).powersetCard n)

lemma sandwich (hn : 2 ≤ n) (r : ℕ) :
    val n ≤ formula n r ∧
    r * formula n r ≤ (r+1) * val n + r*n ∧
    2^n ≤ 2 * val n := by
  have hn' : 0 < n := by omega
  obtain ⟨ex,hmin⟩ := exact_goal hn
  obtain ⟨k,H,hu,hc,hsize⟩ := ex
  have hb := hc.2 2 (by decide)
  let q := cells n r
  let B := (univ : Finset (Board q n)).powersetCard n
  have hv : 2 * n ≤ Fintype.card (Board q n) := by
    simp only [Board,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod]
    exact (Nat.mul_le_mul_right n hn).trans (Nat.le_add_left ..)
  constructor
  · apply lower B (complete_bad hv)
    intro K hK hbad
    have hU : K.IsUniform n := fun e he => (mem_powersetCard.mp (hK he)).2
    obtain ⟨m,hm,hm'⟩ := exists_small K hU hbad hn
    exact (hmin _ hm').trans hm
  constructor
  · obtain ⟨f,hf⟩ := good_hash H hu hn' r
    have sub : folded H f n ⊆ B := by
      intro s hs
      exact mem_powersetCard.mpr ⟨subset_univ _, uniform_folded H hu f s hs⟩
    have h := upper B _ sub (fun a => hb (pullback H hu hn' f a))
    have hm := Nat.mul_le_mul_left r (h.trans (size_folded H hu f))
    change H.card = val n at hsize
    rw [hsize] at hf
    rw [Nat.mul_add] at hm
    exact hm.trans ((Nat.add_le_add_left hf _).trans_eq (Nat.add_comm _ _))
  · rw [← show H.card = val n from hsize]
    exact counting_bound H hu hb hn'

end Fold901

open Filter Topology Asymptotics
namespace Fold901

lemma starter {n : ℕ} (hn : 4 ≤ n) : n * n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

lemma relative {n : ℕ} (hn : 4 ≤ n) :
    0 < val n ∧ val n ≤ formula n n ∧ n * formula n n ≤ (n+3) * val n := by
  obtain ⟨h1,h2,h3⟩ := sandwich (show 2 ≤ n by omega) n
  have h4 := (starter hn).trans h3
  refine ⟨?_,h1,h2.trans ?_⟩
  · have : 0 < 2^n := by positivity
    omega
  · nlinarith

lemma accuracy : IsEquivalent atTop (fun n => (formula n n : ℝ)) (fun n => (val n : ℝ)) := by
  have h : Tendsto (fun n : ℕ => (3 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    exact_mod_cast (relative hn).1.ne'
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (1:ℝ))
      (h := fun n : ℕ => 1 + 3 / (n : ℝ)) tendsto_const_nhds ?_ ?_ ?_
    · simpa using (tendsto_const_nhds (x := (1:ℝ))).add h
    · filter_upwards [eventually_ge_atTop 4] with n hn
      have hv : (0:ℝ) < val n := by exact_mod_cast (relative hn).1
      change (1:ℝ) ≤ (formula n n : ℝ) / val n
      rw [le_div_iff₀ hv, one_mul]
      exact_mod_cast (relative hn).2.1
    · filter_upwards [eventually_ge_atTop 4] with n hn
      have hv : (0:ℝ) < val n := by exact_mod_cast (relative hn).1
      have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hx : (n:ℝ) * formula n n ≤ ((n:ℝ)+3)*val n := by
        exact_mod_cast (relative hn).2.2
      change (formula n n : ℝ) / val n ≤ 1 + 3 / (n:ℝ)
      rw [div_le_iff₀ hv]
      field_simp
      nlinarith

end Fold901

noncomputable def OMA.answer (n : ℕ) : ℝ := Fold901.formula n n

theorem OMA.solution : Erdos901.erdos_901.answer = OMA.answer → type_of% @Erdos901.erdos_901 := by
  intro h
  rw [h]
  exact Fold901.accuracy.symm.isTheta
