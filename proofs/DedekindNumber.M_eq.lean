import FormalConjectures.Wikipedia.DedekindNumber

/-!
# Dedekind numbers by alternating flow and signed levels

## Result and interpretation

Write V = 2^n, C(m) = binom(m,⌊m/2⌋), a = ⌊n/2⌋, b = n−a, B = C(a)C(b).
The answer is the finite matrix expression

    (T(d₀)^V T(d₁)^V K)[full cube].

The two sparse matrices and the vector K are explicit, using only finite data from n.
See `transition`, `kernel` and `expression`. K is a single sum of powers of two
with some terms set to zero. The exponents count free bits in isolated levels.

The efficiency gain is an exponential factor in B. The following are proved here.

* `expression_sparse` identifies the matrix expression with a sparse two-stage
  evaluation ending in a sweep along a path. `sweep_identity` verifies the sweep
  for arbitrary incoming weights and `contract_eq` verifies its value on each
  order-convex subproblem. `correct` and `expression_eq` give the value M(n).
* `ledger_total` bounds the aggregate table and query slots over the entire
  branching tree by 4(n+2)·2^E, with explicit integer E = `exponent n`.
  This includes visits to the tables, even when a visit contributes zero.
* `geometric` proves, for every k and every n+1 ≥ 2^(8k+80),

      E ≤ ((2 + 2^(-k)) B + 8) / 3.

  Thus the exponent is at most (2/3 + o(1)) B. This comparison uses elementary
  estimates on binomial coefficients, with no appeal to an asymptotic theorem.

The reference point is the balanced product transfer in @irrationalnum's desk
note of 2 December 2026 on this problem. That method tabulates M(b)^C(a)
entries in its central layer, at least 2^B by the arbitrary subsets of the
middle rank, with exponent (1+o(1)) B by Kleitman's asymptotic. The earlier
rank conditioning in Fidytek et al. (2001), Algorithm 3, is discussed there too,
https://ii.uni.wroc.pl/~lorys/IPL/article79-6-4.pdf . Here we change the graph
of the transfer by peeling comparabilities first. The comparison is to that
specific table method. No lower bound on arbitrary algorithms is asserted.

For scale, Stirling's formula gives B ~ (4/π) V/n. The resulting upper bound
is still doubly exponential in n. I interpret efficient computation here as a
provable asymptotic speedup in the exponent. Polynomial time in V and a practical
computation of M(10) remain open. The finite slot bounds are formal. The translation
to bit complexity and the comparison using Stirling and Kleitman are informal.

## Two peeling stages and the band estimate

A state U consists of unassigned vertices of the Boolean cube. If an inclusive
upper or lower cone in U has at least d vertices, pivot on the lexicographically
first eligible vertex, using sorted coordinate lists. The two branches remove
its upper cone or its lower cone. They represent the assignments true and false.
If no pivot is available the transition fixes U. Both cuts preserve order convexity.

Use d = (s+1)·2^s, first with s = 2L then with s = ⌊3L/4⌋, where L = ⌊log₂(n+1)⌋.
One branch removes at least d vertices and both remove at least one. This gives
the potential (1+2^(-s))^|U| in `split_mass`. At the first stop the ordinary
ranks modulo 4L+1 are antichains. Indeed an interval spanning r ranks forces
at least 2^r vertices in one cone. Sperner's theorem now bounds the starting
size of each second stage by (4L+1) C(n).

For the last stage divide the coordinates into A and its complement, of sizes
a and b. Use levels |x ∩ A| + b − |x ∩ Aᶜ|. All cover edges change level by one.
In two consecutive levels orient the edges upward in the original cube.
They add alternately a coordinate from A and one from Aᶜ. At profile (i,j)
give each vertex mass 1/(binom(a,i) binom(b,j)). Split the mass equally over
outgoing edges. Each edge gets the same amount from an equal division of the
target mass among incoming edges. The sinks have total mass at most one.

For the part S of U in the band, sum over its upward closure inside the band.
Order convexity prevents edges from the rest of the closure back into S.
Consequently mass(S) ≤ 1 + flow(S,S), see `conservation`. On an edge the source
outdegree plus the target indegree is at least a+1. Each internal degree is
less than d. Thus (a+1) flow(S,S) ≤ 2d mass(S). Since each mass is at least
1/B, this proves (a+1−2d)|S| ≤ (a+1)B. We use the trivial V bound when necessary.

## How to evaluate the sparse expression

Use the tree in `evaluate`, generating only the required rows of T. On each
terminal U take D to be its maximum adjacent pair size and set H = ⌈2D/3⌉.
Use a vector indexed by the binary labels of the current retained level.

* A level of size q > 2D/3 is isolated among such levels. Its neighbors have
  total size ≤ 2(D−q). Given both neighboring labels, its bits are individually
  free or pinned. A conflict gives zero. Otherwise multiply by two per free bit.
  This is `jump_eq` and needs at most 2^H pairs.
* For a direct transfer from x bits to y bits, both at most 2D/3, each output
  gives a request for the sum of input weights satisfying given pins to one and
  zero. On p = min(x,H−x) bits tabulate all ternary requests for every binary
  setting of the remaining r = x−p bits. Fill from fully pinned words by
  `pins_base` and `pins_step`. This takes 3^p·2^r ≤ 2^H cells. Also store the
  superset zeta transform on the r bits for every ternary pattern, using one
  pass per bit by `zeta_init` and `zeta_step`.
* On those r bits either enumerate the free bits or remove the forbidden bits
  by inclusion-exclusion on the zeta table. See `free_lookup`, `forbidden_lookup`
  and `fuse`. The cheaper option takes at most 2^⌊r/2⌋ visits per request.
  Crucially y + ⌊r/2⌋ ≤ H in either direction, by x+y ≤ D.

Use shared arrays for these finite functions, reusing zeta storage between
passes. The Lean definitions specify the values mathematically. A literal
evaluation without sharing can be vastly slower. In a random-access implementation
each ledger slot costs at most polynomial work in V, including sorting, generation
of the relevant index sets, forming the pins, and the zeta passes. All partial
label counts have at most V+1 bits. Intermediate sums of up to 2^V such counts,
including signed inclusion-exclusion, still have O(V) bits. The binary peeling
tree has depth at most 2V and every leaf charges at least one slot. This gives
the same leading exponent after accounting for the polynomial factors.
-/

/- ## Peeling -/
namespace RankFlow
open Finset
abbrev Vertex (n : ℕ) := Finset (Fin n)
abbrev Zone (n : ℕ) := Finset (Vertex n)
variable {n : ℕ}

def FullIntervals (u : Zone n) : Prop :=
  ∀ ⦃x⦄, x ∈ u → ∀ ⦃y⦄, y ∈ u → ∀ ⦃z⦄, x ⊆ z → z ⊆ y → z ∈ u

def valid (u s : Zone n) : Prop :=
  ∀ x ∈ s, ∀ y ∈ u, x ⊆ y → y ∈ s

def choices (u : Zone n) : Finset (Zone n) :=
  u.powerset.filter fun s => ∀ x ∈ s, ∀ y ∈ u, x ⊆ y → y ∈ s

lemma mem_choices {s u : Zone n} :
    s ∈ choices u ↔ s ⊆ u ∧ valid u s := by
  rw [choices, mem_filter,mem_powerset]
  rfl

def high (u : Zone n) (x : Vertex n) := u.filter fun y => x ⊆ y
def low (u : Zone n) (x : Vertex n) := u.filter fun y => y ⊆ x
def sparse (d : ℕ) (u : Zone n) : Prop :=
  ∀ x ∈ u, (high u x).card < d ∧ (low u x).card < d

lemma drop_high {u : Zone n} (hu : FullIntervals u) (x : Vertex n) :
    FullIntervals (u \ high u x) := by
  intro a ha b hb z haz hzb
  obtain ⟨ha,_⟩ := mem_sdiff.mp ha
  obtain ⟨hb,hbx⟩ := mem_sdiff.mp hb
  exact mem_sdiff.mpr ⟨hu ha hb haz hzb, fun hz => hbx (mem_filter.mpr
    ⟨hb,(mem_filter.mp hz).2.trans hzb⟩)⟩

lemma drop_low {u : Zone n} (hu : FullIntervals u) (x : Vertex n) :
    FullIntervals (u \ low u x) := by
  intro a ha b hb z haz hzb
  obtain ⟨ha,hax⟩ := mem_sdiff.mp ha
  obtain ⟨hb,_⟩ := mem_sdiff.mp hb
  exact mem_sdiff.mpr ⟨hu ha hb haz hzb, fun hz => hax (mem_filter.mpr
    ⟨ha,haz.trans (mem_filter.mp hz).2⟩)⟩

lemma count_high {u : Zone n} {x : Vertex n} (hx : x ∈ u) :
    ((choices u).filter fun s => x ∈ s).card = (choices (u \ high u x)).card := by
  have hsub : high u x ⊆ u := filter_subset _ _
  refine card_bij' (fun s _ => s \ high u x) (fun s _ => s ∪ high u x) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs,_⟩ := mem_filter.mp hs
    obtain ⟨hs,hv⟩ := mem_choices.mp hs
    apply mem_choices.mpr
    exact ⟨fun _ hz => mem_sdiff.mpr ⟨hs (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩,
      fun a ha b hb hab => mem_sdiff.mpr
        ⟨hv a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hab,(mem_sdiff.mp hb).2⟩⟩
  · intro s hs
    obtain ⟨hs,hv⟩ := mem_choices.mp hs
    refine mem_filter.mpr ⟨mem_choices.mpr ⟨union_subset (hs.trans sdiff_subset) hsub, ?_⟩,
      mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx,Subset.rfl⟩))⟩
    intro a ha b hb hab
    rcases mem_union.mp ha with ha|ha
    · by_cases h : b ∈ high u x
      · exact mem_union.mpr (.inr h)
      exact mem_union.mpr (.inl (hv a ha b (mem_sdiff.mpr ⟨hb,h⟩) hab))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hb,(mem_filter.mp ha).2.trans hab⟩))
  · intro s hs
    obtain ⟨hs,hxs⟩ := mem_filter.mp hs
    exact sdiff_union_of_subset (fun y hy =>
      (mem_choices.mp hs).2 x hxs y (hsub hy) (mem_filter.mp hy).2)
  · intro s hs
    ext z
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,fun h =>
      ⟨Or.inl h,(mem_sdiff.mp ((mem_choices.mp hs).1 h)).2⟩⟩

lemma count_low {u : Zone n} {x : Vertex n} (hx : x ∈ u) :
    (choices u).filter (fun s => x ∉ s) = choices (u \ low u x) := by
  ext s
  rw [mem_filter,mem_choices,mem_choices]
  constructor
  · rintro ⟨⟨hs,hv⟩,hxs⟩
    exact ⟨fun a ha => mem_sdiff.mpr ⟨hs ha,fun h => hxs (hv a ha x hx (mem_filter.mp h).2)⟩,
      fun a ha b hb => hv a ha b (mem_sdiff.mp hb).1⟩
  · rintro ⟨hs,hv⟩
    refine ⟨⟨hs.trans sdiff_subset,?_⟩, fun h =>
      (mem_sdiff.mp (hs h)).2 (mem_filter.mpr ⟨hx,Subset.rfl⟩)⟩
    intro a ha b hb hab
    apply hv a ha b _ hab
    exact mem_sdiff.mpr ⟨hb,fun h => (mem_sdiff.mp (hs ha)).2
      (mem_filter.mpr ⟨(mem_sdiff.mp (hs ha)).1,hab.trans (mem_filter.mp h).2⟩)⟩

lemma split_count {u : Zone n} {x : Vertex n} (hx : x ∈ u) :
    (choices u).card = (choices (u \ high u x)).card + (choices (u \ low u x)).card := by
  have h := card_filter_add_card_filter_not (s := choices u) (fun s => x ∈ s)
  rw [count_high hx,count_low hx] at h
  exact h.symm

def pivots (d : ℕ) (u : Zone n) : Zone n :=
  u.filter fun x => d ≤ (high u x).card ∨ d ≤ (low u x).card

private def first {α : Type} [LinearOrder α] (s : Finset α) (h : s.Nonempty) :=
  s.min' h

private theorem first_mem {α : Type} [LinearOrder α] (s : Finset α) (h : s.Nonempty) :
    first s h ∈ s := s.min'_mem h

abbrev orderV (n : ℕ) : LinearOrder (Vertex n) :=
  LinearOrder.lift' (fun s => s.sort (· ≤ ·)) (by
    intro s t h
    dsimp only at h
    ext x
    rw [← mem_sort (· ≤ ·),h,mem_sort])

def pivot {u : Zone n} {d : ℕ} (h : (pivots d u).Nonempty) : Vertex n :=
  @first _ (orderV n) _ h

lemma pivot_spec {u : Zone n} {d : ℕ} (h : (pivots d u).Nonempty) :
    pivot h ∈ u ∧ (d ≤ (high u (pivot h)).card ∨ d ≤ (low u (pivot h)).card) :=
  mem_filter.mp (@first_mem _ (orderV n) _ h)

lemma decrease {u : Zone n} {x : Vertex n} (hx : x ∈ u) :
    (u \ high u x).card < u.card ∧ (u \ low u x).card < u.card := by
  have hh : x ∈ high u x := mem_filter.mpr ⟨hx,Subset.rfl⟩
  have hl : x ∈ low u x := mem_filter.mpr ⟨hx,Subset.rfl⟩
  have hn := card_pos.mpr ⟨x,hx⟩
  have h1 := card_pos.mpr ⟨x,hh⟩
  have h2 := card_pos.mpr ⟨x,hl⟩
  rw [card_sdiff_of_subset (show high u x ⊆ u from filter_subset _ _),
    card_sdiff_of_subset (show low u x ⊆ u from filter_subset _ _)]
  omega

def split (d : ℕ) (w : Zone n → ℕ) : ℕ → Zone n → ℕ
  | 0,u => w u
  | t+1,u =>
    if h : (pivots d u).Nonempty then
      let x := pivot h
      split d w t (u \ high u x) + split d w t (u \ low u x)
    else w u

lemma no_pivot {d : ℕ} {u : Zone n} (h : ¬(pivots d u).Nonempty) : sparse d u := by
  intro x hx
  exact ⟨lt_of_not_ge fun hh => h ⟨x,mem_filter.mpr ⟨hx,Or.inl hh⟩⟩,
    lt_of_not_ge fun hl => h ⟨x,mem_filter.mpr ⟨hx,Or.inr hl⟩⟩⟩

theorem split_exact {d : ℕ} (w : Zone n → ℕ)
    (hw : ∀ u, FullIntervals u → sparse d u → w u = (choices u).card)
    (t : ℕ) (u : Zone n) (hc : u.card ≤ t) (hu : FullIntervals u) :
    split d w t u = (choices u).card := by
  induction t generalizing u with
  | zero =>
    rw [split]
    apply hw u hu
    intro x hx
    have := card_pos.mpr ⟨x,hx⟩
    omega
  | succ t ih =>
    rw [split]
    split_ifs with h
    · dsimp only
      have hx := (pivot_spec h).1
      have hh := decrease hx
      rw [ih _ (by omega) (drop_high hu _),ih _ (by omega) (drop_low hu _)]
      exact (split_count hx).symm
    · exact hw u hu (no_pivot h)

end RankFlow

/- ## Branch counts -/
namespace RankFlow
open Finset
variable {n : ℕ}

lemma interval_lower {u : Zone n} (hu : FullIntervals u) {x y : Vertex n}
    (hx : x ∈ u) (hy : y ∈ u) (hxy : x ⊆ y) :
    2 ^ (y.card - x.card) ≤ (high u x).card := by
  have hh : ((y \ x).powerset.image (fun z => z ∪ x)) ⊆ high u x := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨hu hx hy subset_union_right
      (union_subset ((mem_powerset.mp hs).trans sdiff_subset) hxy), subset_union_right⟩
  have hin : Set.InjOn (fun z => z ∪ x) (↑(y \ x).powerset : Set (Vertex n)) := by
    intro a ha b hb hab
    change a ∪ x = b ∪ x at hab
    ext v
    by_cases hv : v ∈ x
    · exact iff_of_false (fun h => (mem_sdiff.mp ((mem_powerset.mp ha) h)).2 hv)
        (fun h => (mem_sdiff.mp ((mem_powerset.mp hb) h)).2 hv)
    · simpa [hv] using congrArg (fun s : Vertex n => v ∈ s) hab
  have h := card_le_card hh
  rw [card_image_of_injOn hin,card_powerset,card_sdiff_of_subset hxy] at h
  exact h

def middle (n : ℕ) := n.choose (n/2)

theorem first_width {d r : ℕ} {u : Zone n} (hu : FullIntervals u)
    (hs : sparse d u) (hr : d ≤ 2^r) (hp : 0 < r) :
    u.card ≤ r * middle n := by
  have ha (i : ℕ) : IsAntichain (fun a b => a ⊆ b)
      (↑(u.filter fun x => x.card % r = i) : Set (Vertex n)) := by
    intro x hx y hy hne hxy
    obtain ⟨hx,hxi⟩ := mem_filter.mp hx
    obtain ⟨hy,hyi⟩ := mem_filter.mp hy
    have hlt := card_lt_card (show x ⊂ y from ⟨hxy, fun hyx => hne (Subset.antisymm hxy hyx)⟩)
    have hgap : r ≤ y.card - x.card := by
      have hxq := Nat.mod_add_div x.card r
      have hyq := Nat.mod_add_div y.card r
      have hq : x.card / r < y.card / r := by
        by_contra! h
        have := Nat.mul_le_mul_left r h
        omega
      have hh := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hq)
      rw [Nat.mul_succ] at hh
      omega
    have hpow := (Nat.pow_le_pow_right (by decide : 0 < 2) hgap).trans (interval_lower hu hx hy hxy)
    exact (hs x hx).1.not_ge (hr.trans hpow)
  have hmap : Set.MapsTo (fun x : Vertex n => x.card % r) (↑u : Set _) (↑(range r) : Set ℕ) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)
  rw [card_eq_sum_card_fiberwise hmap]
  calc ∑ i ∈ range r, (u.filter fun x => x.card % r = i).card
    _ ≤ ∑ _i ∈ range r, middle n := by
      exact sum_le_sum fun i _ => by simpa [middle] using (ha i).sperner
    _ = _ := by simp

noncomputable def rate (s : ℕ) : ℝ := 1 + (2^s:ℝ)⁻¹
def threshold (s : ℕ) : ℕ := (s+1) * 2^s

theorem decay (s : ℕ) :
    (rate s)⁻¹ + ((rate s)^threshold s)⁻¹ ≤ 1 := by
  have hpos : 0 < (2^s:ℝ) := by positivity
  have hp : 0 < rate s := by unfold rate; positivity
  have hbase : (2:ℝ) ≤ (rate s) ^ (2^s : ℕ) := by
    have ht := one_add_mul_le_pow (show (-2:ℝ) ≤ (2^s:ℝ)⁻¹ by
      linarith [inv_pos.mpr hpos]) (2^s : ℕ)
    push_cast at ht
    rw [mul_inv_cancel₀ hpos.ne'] at ht
    unfold rate
    linarith
  have hlarge : (2^s:ℝ) + 1 ≤ (rate s)^threshold s := by
    rw [threshold,mul_comm,pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hbase (s+1))
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := s)]
  have h := inv_anti₀ (by positivity : 0 < (2^s:ℝ) + 1) hlarge
  refine le_trans (add_le_add_right h ((rate s)⁻¹)) ?_
  unfold rate
  have he : 0 < 1 + (2^s:ℝ)⁻¹ := by positivity
  field_simp
  linarith

lemma split_estimate (s a b c : ℕ) (ha : a < c) (hb : b < c)
    (h : a + threshold s ≤ c ∨ b + threshold s ≤ c) :
    rate s ^ a + rate s ^ b ≤ rate s ^ c := by
  have hr : 1 ≤ rate s := by unfold rate; simp
  have hp : 0 < rate s := by linarith
  have est (i j : ℕ) (hi : i+j ≤ c) :
      rate s ^ i ≤ rate s ^ c * (rate s ^ j)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ hr hi
  have fin := mul_le_mul_of_nonneg_left (decay s) (pow_pos hp c).le
  rw [mul_add,mul_one] at fin
  rcases h with h|h
  · have hh := est b 1 hb
    rw [pow_one] at hh
    linarith [est a _ h]
  · have hh := est a 1 ha
    rw [pow_one] at hh
    linarith [est b _ h]

theorem split_mass (s : ℕ) (w : Zone n → ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hw : ∀ u, FullIntervals u → sparse (threshold s) u → (w u : ℝ) ≤ b)
    (t : ℕ) (u : Zone n) (hc : u.card ≤ t) (hu : FullIntervals u) :
    (split (threshold s) w t u : ℝ) ≤ b * (rate s)^u.card := by
  have hh : ∀ v : Zone n, b ≤ b * (rate s)^v.card := fun _ =>
    le_mul_of_one_le_right hb (one_le_pow₀ (by unfold rate; simp))
  induction t generalizing u with
  | zero =>
    rw [split]
    refine le_trans (hw u hu ?_) (hh _)
    intro x hx
    have := card_pos.mpr ⟨x,hx⟩
    omega
  | succ t ih =>
    rw [split]
    split_ifs with h
    · dsimp only
      obtain ⟨hx,hp⟩ := pivot_spec h
      obtain ⟨ha,hb'⟩ := decrease hx
      rw [Nat.cast_add]
      apply le_trans (add_le_add (ih _ (by omega) (drop_high hu _)) (ih _ (by omega) (drop_low hu _)))
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left (split_estimate s _ _ _ ha hb' ?_) hb
      have h1 : high u (pivot h) ⊆ u := filter_subset _ _
      have h2 : low u (pivot h) ⊆ u := filter_subset _ _
      have h3 := card_le_card h1
      have h4 := card_le_card h2
      rw [card_sdiff_of_subset h1,card_sdiff_of_subset h2]
      omega
    · exact le_trans (hw u hu (no_pivot h)) (hh _)

end RankFlow

/- ## Signed levels and the count on the whole cube -/
namespace RankFlow
open Finset
variable {n : ℕ}

def level (a x : Vertex n) : ℕ := (x ∩ a).card + (aᶜ.card - (x ∩ aᶜ).card)

lemma level_le (a x : Vertex n) : level a x ≤ n := by
  have h := card_le_card (inter_subset_right (s₁ := x) (s₂ := a))
  have he := card_add_card_compl a
  rw [Fintype.card_fin] at he
  unfold level
  omega

lemma cross_inc (a x : Vertex n) {i : Fin n} (hi : i ∉ x) (ha : i ∈ a) :
    ((insert i x) ∩ a).card = (x ∩ a).card + 1 ∧
    ((insert i x) ∩ aᶜ).card = (x ∩ aᶜ).card ∧ level a (insert i x) = level a x + 1 := by
  have hx : insert i x ∩ a = insert i (x ∩ a) := by
    ext j
    by_cases h : j = i <;> simp [h,ha]
  have hy : insert i x ∩ aᶜ = x ∩ aᶜ := by
    ext j
    by_cases h : j = i <;> simp [h,ha]
  unfold level
  rw [hx,hy,card_insert_of_notMem (by simp [hi])]
  omega

lemma cross_dec (a x : Vertex n) {i : Fin n} (hi : i ∉ x) (ha : i ∈ aᶜ) :
    ((insert i x) ∩ a).card = (x ∩ a).card ∧
    ((insert i x) ∩ aᶜ).card = (x ∩ aᶜ).card + 1 ∧ level a x = level a (insert i x) + 1 := by
  obtain ⟨hh,hh',_⟩ := cross_inc aᶜ x hi ha
  rw [compl_compl] at hh'
  have h : (insert i x ∩ aᶜ).card ≤ aᶜ.card := card_le_card inter_subset_right
  unfold level
  omega

def index (a x : Vertex n) : Fin (n+1) := ⟨level a x, Nat.lt_succ_of_le (level_le _ _)⟩
def layer (a : Vertex n) (u : Zone n) (i : Fin (n+1)) :=
  u.filter fun x => index a x = i

theorem root_count (n : ℕ) : DedekindNumber.M n = (choices (univ : Zone n)).card := by
  let u := (univ : Zone n)
  let p (f : (Fin n → Bool) → Bool) := u.filter fun x => f (DedekindNumber.χ x) = true
  let q (s : Zone n) := fun v : Fin n → Bool => decide (DedekindNumber.supp v ∈ s)
  have hp {f} (hf : Monotone f) : p f ∈ choices u := by
    refine mem_choices.mpr ⟨filter_subset _ _,?_⟩
    intro x hx y hy hxy
    exact mem_filter.mpr ⟨hy,Bool.le_iff_imp.mp (hf ((DedekindNumber.χ_le_iff _ _).mpr hxy))
      (mem_filter.mp hx).2⟩
  have hq {s} (hs : s ∈ choices u) : Monotone (q s) := by
    intro v w hv
    apply Bool.le_iff_imp.mpr
    simp only [q,decide_eq_true_eq]
    intro hv'
    refine (mem_choices.mp hs).2 _ hv' _ (mem_univ _) ((DedekindNumber.χ_le_iff _ _).mp ?_)
    simpa [DedekindNumber.χ_supp] using hv
  rw [DedekindNumber.M,← Fintype.card_coe]
  apply Fintype.card_congr
  exact { toFun := fun f => ⟨p f.val,hp f.property⟩
          invFun := fun s => ⟨q s.val,hq s.property⟩
          left_inv := fun f => Subtype.ext (by
            funext v
            simp [q,p,u,DedekindNumber.χ_supp])
          right_inv := fun s => Subtype.ext (by
            ext x
            simp [p,q,u,DedekindNumber.supp_χ]) }

end RankFlow

/- ## Alternating flow on two neighboring levels -/
namespace RankFlow
open Finset
variable {n : ℕ}

def band (a : Vertex n) (k : ℕ) : Zone n :=
  univ.filter fun x => level a x = k ∨ level a x = k + 1

def forward (a : Vertex n) (k : ℕ) (x : Vertex n) :=
  if level a x = k then a else aᶜ

def outgoing (a : Vertex n) (k : ℕ) (x : Vertex n) : Zone n :=
  (forward a k x \ x).image fun i => insert i x

def incoming (a : Vertex n) (k : ℕ) (x : Vertex n) : Zone n :=
  ((forward a k x)ᶜ ∩ x).image fun i => x.erase i

lemma card_out (a : Vertex n) (k : ℕ) (x : Vertex n) :
    (outgoing a k x).card = (forward a k x).card - (x ∩ forward a k x).card := by
  rw [outgoing,card_image_of_injOn,card_sdiff]
  · intro i hi j hj he
    dsimp only at he
    have hh : i ∈ insert j x := by rw [← he]; simp
    exact (mem_insert.mp hh).resolve_right (mem_sdiff.mp hi).2

lemma card_in (a : Vertex n) (k : ℕ) (x : Vertex n) :
    (incoming a k x).card = (x ∩ (forward a k x)ᶜ).card := by
  rw [incoming,card_image_of_injOn,inter_comm]
  intro i hi j hj he
  dsimp only at he
  by_contra h
  have hh : i ∈ x.erase j := mem_erase.mpr ⟨h,(mem_inter.mp hi).2⟩
  rw [← he] at hh
  exact notMem_erase _ _ hh

lemma band_iff {a x : Vertex n} {k : ℕ} :
    x ∈ band a k ↔ level a x = k ∨ level a x = k+1 := by simp [band]

lemma along {a x y : Vertex n} {k : ℕ} (hx : x ∈ band a k)
    (he : y ∈ outgoing a k x) :
    y ∈ band a k ∧ x ∈ incoming a k y ∧ forward a k y = (forward a k x)ᶜ ∧
    x ⊆ y ∧ (y ∩ forward a k x).card = (x ∩ forward a k x).card + 1 ∧
      (y ∩ (forward a k x)ᶜ).card = (x ∩ (forward a k x)ᶜ).card := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  obtain ⟨hc,hc',_⟩ := cross_inc _ _ hn hi
  have step : insert i x ∈ band a k ∧ forward a k (insert i x) = (forward a k x)ᶜ := by
    rcases band_iff.mp hx with h|h
    · simp [forward,h] at hi
      have he := (cross_inc _ _ hn hi).2.2
      simp [band_iff,forward,h,he]
    · simp only [forward,h,Nat.succ_ne_self,if_false] at hi
      have he := (cross_dec _ _ hn hi).2.2
      have hh : level a (insert i x) = k := by omega
      simp [band_iff,forward,h,hh]
  refine ⟨step.1,?_,step.2,subset_insert _ _,hc,hc'⟩
  apply mem_image.mpr
  exact ⟨i,mem_inter.mpr ⟨by rwa [step.2,compl_compl],mem_insert_self _ _⟩,
    erase_insert hn⟩

lemma backward {a x y : Vertex n} {k : ℕ} (hy : y ∈ band a k)
    (he : x ∈ incoming a k y) : x ∈ band a k ∧ y ∈ outgoing a k x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨hi,hiy⟩ := mem_inter.mp hi
  have step : y.erase i ∈ band a k ∧ forward a k (y.erase i) = (forward a k y)ᶜ := by
    rcases band_iff.mp hy with h|h
    · simp only [forward,h,if_true] at hi
      have he := (cross_dec a (y.erase i) (notMem_erase _ _) hi).2.2
      rw [insert_erase hiy] at he
      simp [band_iff,forward,h,he]
    · simp [forward,h] at hi
      have he := (cross_inc a (y.erase i) (notMem_erase _ _) hi).2.2
      rw [insert_erase hiy] at he
      have hh : level a (y.erase i) = k := by omega
      simp [band_iff,forward,h,hh]
  refine ⟨step.1,mem_image.mpr ⟨i,?_,insert_erase hiy⟩⟩
  exact mem_sdiff.mpr ⟨by rwa [step.2],notMem_erase _ _⟩

def volumeAt (a x : Vertex n) : ℕ :=
  a.card.choose (x ∩ a).card * aᶜ.card.choose (x ∩ aᶜ).card

lemma volume_pos (a x : Vertex n) : 0 < volumeAt a x :=
  Nat.mul_pos (Nat.choose_pos (card_le_card inter_subset_right))
    (Nat.choose_pos (card_le_card inter_subset_right))

lemma volume_symm (a x : Vertex n) : volumeAt aᶜ x = volumeAt a x := by
  simp [volumeAt,mul_comm]

lemma volume_fwd (a x : Vertex n) (k : ℕ) : volumeAt (forward a k x) x = volumeAt a x := by
  unfold forward
  split_ifs <;> simp [volume_symm]

lemma along_balance {a x y : Vertex n} {k : ℕ} (hx : x ∈ band a k)
    (he : y ∈ outgoing a k x) :
    volumeAt a x * (outgoing a k x).card = volumeAt a y * (incoming a k y).card ∧
      (outgoing a k x).card + (incoming a k y).card = (forward a k x).card + 1 := by
  obtain ⟨_,_,hf,_,hc,hc'⟩ := along hx he
  have hh : volumeAt a y = volumeAt (forward a k x) y := by
    unfold forward
    split_ifs <;> simp [volume_symm]
  rw [card_out,card_in,hf,compl_compl,hc]
  constructor
  · rw [← volume_fwd a x k,hh,volumeAt,volumeAt,hc,hc']
    have heq := Nat.choose_succ_right_eq (forward a k x).card (x ∩ forward a k x).card
    rw [mul_right_comm _ _ ((forward a k x).card - _),
      mul_right_comm _ _ ((x ∩ forward a k x).card + 1),heq]
  · have : (x ∩ forward a k x).card ≤ (forward a k x).card := card_le_card inter_subset_right
    omega

noncomputable def weight (a x : Vertex n) : ℝ := (volumeAt a x : ℝ)⁻¹

noncomputable def flow (a : Vertex n) (k : ℕ) (x y : Vertex n) : ℝ :=
  if y ∈ outgoing a k x then weight a x / (outgoing a k x).card else 0

lemma weight_pos (a x : Vertex n) : 0 < weight a x := by
  exact inv_pos.mpr (Nat.cast_pos.mpr (volume_pos _ _))

lemma flow_nn (a : Vertex n) (k : ℕ) (x y : Vertex n) : 0 ≤ flow a k x y := by
  unfold flow
  split_ifs
  · exact div_nonneg (weight_pos _ _).le (Nat.cast_nonneg _)
  · exact le_rfl

lemma flow_in {a x y : Vertex n} {k : ℕ} (hx : x ∈ band a k) (hy : y ∈ band a k) :
    flow a k x y = if x ∈ incoming a k y then weight a y / (incoming a k y).card else 0 := by
  unfold flow
  by_cases he : y ∈ outgoing a k x
  · rw [if_pos he,if_pos (along hx he).2.1]
    have hh := (along_balance hx he).1
    simp only [weight,div_eq_mul_inv,← mul_inv,← Nat.cast_mul,hh]
  · have hn : x ∉ incoming a k y := fun e => he (backward hy e).2
    rw [if_neg he,if_neg hn]

lemma weighted_card (s : Zone n) (a : Vertex n) :
    (s.card : ℝ) ≤ (middle a.card * (middle aᶜ.card : ℝ)) * ∑ x ∈ s, weight a x := by
  rw [mul_sum]
  calc (s.card : ℝ) = ∑ _x ∈ s, (1:ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      unfold weight
      rw [← div_eq_mul_inv, one_le_div (Nat.cast_pos.mpr (volume_pos _ _))]
      exact_mod_cast Nat.mul_le_mul (Nat.choose_le_middle _ _) (Nat.choose_le_middle _ _)

end RankFlow

/- ## Boundary weights and conservation -/
namespace RankFlow
open Finset
variable {n : ℕ}

lemma profile_bound (s : Zone n) (a t : Vertex n)
    (h : ∀ x ∈ s, (x ∩ a).card = (t ∩ a).card ∧ (x ∩ aᶜ).card = (t ∩ aᶜ).card) :
    ∑ x ∈ s, weight a x ≤ 1 := by
  have hh : s.card ≤ volumeAt a t := by
    let f (x : Vertex n) := (x ∩ a, x ∩ aᶜ)
    have hi : Function.Injective f := by
      intro x y he
      have hl : x ∩ a = y ∩ a := congrArg Prod.fst he
      have hr : x ∩ aᶜ = y ∩ aᶜ := congrArg Prod.snd he
      ext i
      by_cases hia : i ∈ a
      · simpa [hia] using congrArg (fun z : Vertex n => i ∈ z) hl
      · simpa [hia] using congrArg (fun z : Vertex n => i ∈ z) hr
    have sub : s.image f ⊆ a.powersetCard (t ∩ a).card ×ˢ aᶜ.powersetCard (t ∩ aᶜ).card := by
      intro b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,(h x hx).1⟩,
        mem_powersetCard.mpr ⟨inter_subset_right,(h x hx).2⟩⟩
    simpa [card_image_of_injective _ hi,card_product,card_powersetCard,volumeAt] using card_le_card sub
  calc ∑ x ∈ s, weight a x
    _ = ∑ _x ∈ s, weight a t := by
      refine sum_congr rfl fun x hx => ?_
      simp only [weight,volumeAt,(h x hx).1,(h x hx).2]
    _ = (s.card:ℝ) * (volumeAt a t : ℝ)⁻¹ := by simp [weight]
    _ ≤ 1 := by
      rw [← div_eq_mul_inv,div_le_one (Nat.cast_pos.mpr (volume_pos _ _))]
      exact_mod_cast hh

lemma sink_spec {a x : Vertex n} {k : ℕ} (hx : x ∈ band a k)
    (ho : (outgoing a k x).card = 0) :
    (level a x = k ∧ (x ∩ a).card = a.card) ∨
      (level a x = k+1 ∧ (x ∩ aᶜ).card = aᶜ.card) := by
  rw [card_out] at ho
  rcases band_iff.mp hx with h|h
  · simp [forward,h] at ho
    exact Or.inl ⟨h,le_antisymm (card_le_card inter_subset_right) (by omega)⟩
  · simp [forward,h] at ho
    exact Or.inr ⟨h,le_antisymm (card_le_card inter_subset_right) (by omega)⟩

lemma sinks_le {a : Vertex n} {k : ℕ} (s : Zone n) (hs : s ⊆ band a k)
    (ho : ∀ x ∈ s, (outgoing a k x).card = 0) :
    ∑ x ∈ s, weight a x ≤ 1 := by
  by_cases hh : s.Nonempty
  · obtain ⟨t,ht⟩ := hh
    apply profile_bound s a t
    intro x hx
    have h1 := sink_spec (hs ht) (ho _ ht)
    have h2 := sink_spec (hs hx) (ho _ hx)
    have h3 : (x ∩ a).card ≤ a.card := card_le_card inter_subset_right
    have h4 : (x ∩ aᶜ).card ≤ aᶜ.card := card_le_card inter_subset_right
    have h5 : (t ∩ a).card ≤ a.card := card_le_card inter_subset_right
    have h6 : (t ∩ aᶜ).card ≤ aᶜ.card := card_le_card inter_subset_right
    unfold level at h1 h2
    omega
  · simp [not_nonempty_iff_eq_empty.mp hh]

lemma sum_flow_out {a x : Vertex n} {k : ℕ} (hx : x ∈ band a k)
    (ho : (outgoing a k x).card ≠ 0) :
    ∑ y ∈ band a k, flow a k x y = weight a x := by
  have hsub : outgoing a k x ⊆ band a k := fun _ he => (along hx he).1
  have hh : (band a k).filter (fun y => y ∈ outgoing a k x) = outgoing a k x :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr hsub)
  unfold flow
  rw [← sum_filter,hh,sum_const,nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ho)]

lemma sum_flow_in {a y : Vertex n} {k : ℕ} (hy : y ∈ band a k) :
    ∑ x ∈ band a k, flow a k x y ≤ weight a y := by
  have hsub : incoming a k y ⊆ band a k := fun _ he => (backward hy he).1
  calc ∑ x ∈ band a k, flow a k x y
    _ = ∑ x ∈ band a k, if x ∈ incoming a k y then
        weight a y / (incoming a k y).card else 0 :=
      sum_congr rfl fun _ hx => flow_in hx hy
    _ ≤ _ := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub,sum_const,nsmul_eq_mul]
      by_cases h : (incoming a k y).card = 0
      · simpa [h] using (weight_pos a y).le
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)]

/-- Every unit of mass either leaves by an outgoing edge or belongs to the
single terminal profile of the alternating chain. -/
lemma source_cost {a : Vertex n} {k : ℕ} (t : Zone n) (ht : t ⊆ band a k) :
    ∑ x ∈ t, weight a x ≤ 1 + ∑ x ∈ t, ∑ y ∈ band a k, flow a k x y := by
  let p (x : Vertex n) := (outgoing a k x).card = 0
  have hs : ∑ x ∈ t.filter p, weight a x ≤ 1 :=
    sinks_le _ ((filter_subset _ _).trans ht) fun _ hx => (mem_filter.mp hx).2
  have hn : ∑ x ∈ t.filter (fun x => ¬p x), weight a x ≤
      ∑ x ∈ t, ∑ y ∈ band a k, flow a k x y := by
    calc ∑ x ∈ t.filter (fun x => ¬p x), weight a x
      _ = ∑ x ∈ t.filter (fun x => ¬p x), ∑ y ∈ band a k, flow a k x y :=
        sum_congr rfl fun _ hx => (sum_flow_out (ht (mem_filter.mp hx).1) (mem_filter.mp hx).2).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        sum_nonneg fun _ _ => flow_nn _ _ _ _
  rw [← sum_filter_add_sum_filter_not t p]
  exact add_le_add hs hn

/-- The upper closure of `s` has no return arrows into `s` from outside, provided
`s` contains all intermediate points of the band. -/
lemma conservation {a : Vertex n} {k : ℕ} {u : Zone n} (hu : FullIntervals u) :
    let s := u ∩ band a k
    ∑ x ∈ s, weight a x ≤ 1 + ∑ x ∈ s, ∑ y ∈ s, flow a k x y := by
  let s := u ∩ band a k
  let t := (band a k).filter fun y => ∃ x ∈ s, x ⊆ y
  have hs : s ⊆ band a k := inter_subset_right
  have ht : t ⊆ band a k := filter_subset _ _
  have hst : s ⊆ t := fun x hx => mem_filter.mpr ⟨hs hx,x,hx,Subset.rfl⟩
  have hprop (x : Vertex n) (hx : x ∈ t) (y : Vertex n) (he : y ∈ outgoing a k x) :
      y ∈ t ∧ (y ∈ s → x ∈ s) := by
    obtain ⟨_,z,hz,hzx⟩ := mem_filter.mp hx
    obtain ⟨hy,_,_,hxy,_⟩ := along (ht hx) he
    exact ⟨mem_filter.mpr ⟨hy,z,hz,hzx.trans hxy⟩,fun hy' => mem_inter.mpr
      ⟨hu (mem_inter.mp hz).1 (mem_inter.mp hy').1 hzx hxy,ht hx⟩⟩
  have h1 (x : Vertex n) (hx : x ∈ t) :
      ∑ y ∈ band a k, flow a k x y = ∑ y ∈ t, flow a k x y := by
    symm
    apply sum_subset ht
    intro y _ hy
    exact if_neg (fun he => hy (hprop x hx y he).1)
  have h2 (y : Vertex n) (hy : y ∈ s) :
      ∑ x ∈ t, flow a k x y = ∑ x ∈ s, flow a k x y := by
    symm
    apply sum_subset hst
    intro x hx hxs
    exact if_neg (fun he => hxs ((hprop x hx y he).2 hy))
  have h3 (y : Vertex n) (hy : y ∈ t) : ∑ x ∈ t, flow a k x y ≤ weight a y :=
    (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => flow_nn _ _ _ _)).trans (sum_flow_in (ht hy))
  have hmain := source_cost t ht
  rw [sum_congr rfl h1, sum_comm, ← sum_sdiff hst (f := fun y => ∑ x ∈ t, flow a k x y), sum_congr rfl h2, sum_comm (s := s)] at hmain
  have htail : ∑ y ∈ t \ s, ∑ x ∈ t, flow a k x y ≤ ∑ y ∈ t \ s, weight a y :=
    sum_le_sum fun y hy => h3 _ (mem_sdiff.mp hy).1
  have htotal := sum_sdiff hst (f := weight a)
  change ∑ x ∈ s, weight a x ≤ 1 + ∑ x ∈ s, ∑ y ∈ s, flow a k x y
  linarith

end RankFlow

/- ## Pair-width bound -/
namespace RankFlow
open Finset
variable {n : ℕ}

lemma edge_budget {a x y : Vertex n} {k : ℕ} (ha : a.card ≤ aᶜ.card)
    (hx : x ∈ band a k) :
    ((a.card:ℝ) + 1) * flow a k x y ≤
      (if x ⊆ y then weight a x else 0) + (if x ⊆ y then weight a y else 0) := by
  by_cases h : y ∈ outgoing a k x
  · obtain ⟨hy,hi,_,hxy,_⟩ := along hx h
    have hout : ((outgoing a k x).card : ℝ) * flow a k x y = weight a x := by
      have hc : (outgoing a k x).card ≠ 0 := (card_pos.mpr ⟨y,h⟩).ne'
      rw [flow,if_pos h,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hc)]
    have hin : ((incoming a k y).card : ℝ) * flow a k x y = weight a y := by
      have hc : (incoming a k y).card ≠ 0 := (card_pos.mpr ⟨x,hi⟩).ne'
      rw [flow_in hx hy,if_pos hi,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hc)]
    have hsum : (a.card:ℝ) + 1 ≤ (outgoing a k x).card + ((incoming a k y).card:ℝ) := by
      have hf : a.card ≤ (forward a k x).card := by unfold forward; split_ifs <;> first | exact ha | exact le_rfl
      exact_mod_cast (Nat.add_le_add_right hf 1).trans_eq (along_balance hx h).2.symm
    rw [if_pos hxy,if_pos hxy,← hout,← hin,← add_mul]
    exact mul_le_mul_of_nonneg_right hsum (flow_nn _ _ _ _)
  · rw [flow,if_neg h,mul_zero]
    split_ifs
    · exact add_nonneg (weight_pos _ _).le (weight_pos _ _).le
    · simp

lemma internal_cost {a : Vertex n} {k d : ℕ} {u : Zone n} (ha : a.card ≤ aᶜ.card)
    (hs : sparse d u) : let s := u ∩ band a k
    ((a.card:ℝ) + 1) * (∑ x ∈ s, ∑ y ∈ s, flow a k x y) ≤
      2 * d * ∑ x ∈ s, weight a x := by
  let s := u ∩ band a k
  have hup (x : Vertex n) (hx : x ∈ s) :
      ∑ y ∈ s, (if x ⊆ y then weight a x else 0) ≤ d * weight a x := by
    have hsub : s.filter (fun y => x ⊆ y) ⊆ high u x := fun _ hy =>
      mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
    have hc := (card_le_card hsub).trans (hs x (mem_inter.mp hx).1).1.le
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (weight_pos _ _).le
  have hdn (y : Vertex n) (hy : y ∈ s) :
      ∑ x ∈ s, (if x ⊆ y then weight a y else 0) ≤ d * weight a y := by
    have hsub : s.filter (fun x => x ⊆ y) ⊆ low u y := fun _ hx =>
      mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    have hc := (card_le_card hsub).trans (hs y (mem_inter.mp hy).1).2.le
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (weight_pos _ _).le
  have h1 : (∑ x ∈ s, ∑ y ∈ s, (if x ⊆ y then weight a x else 0)) ≤
      d * ∑ x ∈ s, weight a x := by rw [mul_sum]; exact sum_le_sum hup
  have h2 : (∑ x ∈ s, ∑ y ∈ s, (if x ⊆ y then weight a y else 0)) ≤
      d * ∑ x ∈ s, weight a x := by rw [sum_comm,mul_sum]; exact sum_le_sum hdn
  change ((a.card:ℝ)+1) * (∑ x ∈ s, ∑ y ∈ s, flow a k x y) ≤
    2 * d * ∑ x ∈ s, weight a x
  simp_rw [mul_sum]
  calc ∑ x ∈ s, ∑ y ∈ s, ((a.card:ℝ)+1) * flow a k x y
    _ ≤ ∑ x ∈ s, ∑ y ∈ s,
        ((if x ⊆ y then weight a x else 0) + (if x ⊆ y then weight a y else 0)) :=
      sum_le_sum fun _ hx => sum_le_sum fun _ _ => edge_budget ha (mem_inter.mp hx).2
    _ ≤ _ := by
      simp_rw [sum_add_distrib]
      rw [← mul_sum]
      linarith

/-- This bound controls an entire neighboring pair, including the case that one
of the layers is empty. For d = o(n) the prefactor tends to one. -/
theorem pair_width {a : Vertex n} {k d : ℕ} {u : Zone n} (ha : a.card ≤ aᶜ.card)
    (hu : FullIntervals u) (hs : sparse d u) :
    (a.card + 1) * (u ∩ band a k).card ≤
      (a.card + 1) * (middle a.card * middle aᶜ.card) + 2*d*(u ∩ band a k).card := by
  let s := u ∩ band a k
  by_cases hd : a.card+1 ≤ 2*d
  · exact (Nat.mul_le_mul_right _ hd).trans (Nat.le_add_left _ _)
  have h0 : 0 ≤ ((a.card:ℝ)+1) - 2*d := by
    have : 2*d ≤ a.card+1 := by omega
    exact sub_nonneg.mpr (by exact_mod_cast this)
  have hm := conservation (a := a) (k := k) hu
  have hh := internal_cost (k := k) ha hs
  have htotal : (((a.card:ℝ)+1) - 2*d) * (∑ x ∈ s, weight a x) ≤ a.card+1 := by
    have hpos : 0 ≤ (a.card:ℝ)+1 := by positivity
    dsimp only [s] at *
    linarith [mul_le_mul_of_nonneg_left hm hpos]
  have hfinal : ((a.card:ℝ)+1) * s.card ≤
      ((a.card:ℝ)+1) * ((middle a.card:ℝ) * middle aᶜ.card) + 2*d*s.card := by
    linarith [mul_le_mul_of_nonneg_left (weighted_card s a) h0,
      mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ (middle a.card:ℝ) * middle aᶜ.card)]
  exact_mod_cast hfinal

def budget (a : Vertex n) (d : ℕ) :=
  if 2*d < a.card + 1 then
    ((a.card+1) * (middle a.card * middle aᶜ.card)) / (a.card+1 - 2*d)
  else 2^n

lemma band_budget {a : Vertex n} {k d : ℕ} {u : Zone n} (ha : a.card ≤ aᶜ.card)
    (hu : FullIntervals u) (hs : sparse d u) :
    (u ∩ band a k).card ≤ budget a d := by
  unfold budget
  split_ifs with h
  · rw [Nat.le_div_iff_mul_le (by omega),mul_comm, Nat.sub_mul]
    have := pair_width (k := k) ha hu hs
    omega
  · have h' := card_le_univ (u ∩ band a k)
    simpa [Vertex] using h'

end RankFlow

/- ## Local contraction identities -/
namespace RankFlow
open Finset
variable {n : ℕ}

/-- A label t on Y imposes two sets of pins on the labels on X. -/
def yes (X t : Zone n) : Zone n := X.filter fun x => ∃ y ∈ t, y ⊆ x
def no (X Y t : Zone n) : Zone n := X.filter fun x => ∃ y ∈ Y, x ⊆ y ∧ y ∉ t

def fits (s l z : Zone n) : Prop := l ⊆ s ∧ Disjoint z s
instance (s l z : Zone n) : Decidable (fits s l z) := by unfold fits; infer_instance

lemma fits_union (s l z l' z' : Zone n) :
    fits s (l ∪ l') (z ∪ z') ↔ fits s l z ∧ fits s l' z' := by
  simp only [fits,union_subset_iff,disjoint_union_left]
  tauto

def lookupPins (X : Zone n) (w : Zone n → ℕ) (l z : Zone n) :=
  ∑ s ∈ X.powerset, if fits s l z then w s else 0

/-- An isolated large level, with any neighboring labels fixed, contributes a
single power of two or zero. Unions of both neighbors' pins are allowed. -/
theorem large_elimination (X l z : Zone n) (hl : l ⊆ X) :
    lookupPins X (fun _ => 1) l z =
      if Disjoint l z then 2 ^ (X \ (l ∪ z)).card else 0 := by
  rw [lookupPins,← card_filter]
  split_ifs with hd
  · rw [← card_powerset]
    refine card_bij' (fun s _ => s \ l) (fun v _ => v ∪ l) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hs,_,hz⟩ := mem_filter.mp hs
      apply mem_powerset.mpr
      intro x hx
      obtain ⟨hx,hxl⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_powerset.mp hs hx,fun h =>
        disjoint_left.mp hz ((mem_union.mp h).resolve_left hxl) hx⟩
    · intro v hv
      have hv' := mem_powerset.mp hv
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hv'.trans sdiff_subset) hl),
        subset_union_right, disjoint_union_right.mpr ⟨?_,hd.symm⟩⟩
      exact disjoint_left.mpr fun _ hx hh => (mem_sdiff.mp (hv' hh)).2 (mem_union.mpr (Or.inr hx))
    · exact fun _ hs => sdiff_union_of_subset (mem_filter.mp hs).2.1
    · intro v hv
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_right h.2,fun h =>
        ⟨Or.inl h,fun hx => (mem_sdiff.mp ((mem_powerset.mp hv) h)).2 (mem_union.mpr (Or.inl hx))⟩⟩
  · rw [card_eq_zero,filter_eq_empty_iff]
    intro s _ h
    exact hd (disjoint_of_subset_left h.1 h.2.symm)

lemma pins_conflict (X l z : Zone n) (w : Zone n → ℕ) (hd : ¬Disjoint l z) :
    lookupPins X w l z = 0 := by
  apply sum_eq_zero
  intro s _
  exact if_neg (fun h => hd (disjoint_of_subset_left h.1 h.2.symm))

lemma pins_base (X l z : Zone n) (w : Zone n → ℕ) (hd : Disjoint l z)
    (hc : X = l ∪ z) : lookupPins X w l z = w l := by
  unfold lookupPins
  rw [sum_eq_single_of_mem l (mem_powerset.mpr (by rw [hc]; exact subset_union_left))]
  · exact if_pos ⟨Subset.rfl,hd.symm⟩
  intro s hs hne
  apply if_neg
  intro h
  apply hne
  apply Subset.antisymm _ h.1
  intro x hx
  have hi := mem_powerset.mp hs hx
  rw [hc,mem_union] at hi
  exact hi.resolve_right (fun hh => disjoint_left.mp h.2 hh hx)

/-- Fill the ternary table in order of increasing number of unpinned bits. -/
lemma pins_step (X l z : Zone n) (w : Zone n → ℕ) (x : Vertex n) :
    lookupPins X w l z = lookupPins X w (insert x l) z + lookupPins X w l (insert x z) := by
  unfold lookupPins
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : x ∈ s <;> simp [fits,insert_subset_iff,disjoint_insert_left,h]

lemma split_sum {X P : Zone n} (h : P ⊆ X) (w : Zone n → ℕ) :
    ∑ s ∈ X.powerset, w s =
      ∑ r ∈ (X \ P).powerset, ∑ v ∈ P.powerset, w (r ∪ v) := by
  rw [← sum_product (f := fun p : Zone n × Zone n => w (p.1 ∪ p.2))]
  refine sum_bij' (fun s _ => (s \ P,s ∩ P)) (fun v _ => v.1 ∪ v.2) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    exact mem_product.mpr ⟨mem_powerset.mpr fun _ hx =>
      mem_sdiff.mpr ⟨mem_powerset.mp hs (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,
      mem_powerset.mpr inter_subset_right⟩
  · intro v hv
    obtain ⟨hr,hp⟩ := mem_product.mp hv
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp hr).trans sdiff_subset)
      ((mem_powerset.mp hp).trans h))
  · exact fun _ _ => sdiff_union_inter _ _
  · rintro ⟨r,v⟩ hv
    obtain ⟨hr,hv⟩ := mem_product.mp hv
    have h1 : r ⊆ X \ P := mem_powerset.mp hr
    have h2 : v ⊆ P := mem_powerset.mp hv
    apply Prod.ext
    · ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_right (fun hz => h.2 (h2 hz)),
        fun h => ⟨Or.inl h,(mem_sdiff.mp (h1 h)).2⟩⟩
    · ext x
      simp only [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_left (fun hz => (mem_sdiff.mp (h1 hz)).2 h.2),
        fun h => ⟨Or.inr h,h2 h⟩⟩
  · intro s _
    dsimp
    rw [sdiff_union_inter]

lemma split_fits {X P r v l z : Zone n} (hr : r ⊆ X \ P) (hv : v ⊆ P) (_hl : l ⊆ X) :
    fits (r ∪ v) l z ↔ fits r (l \ P) z ∧ fits v (l ∩ P) (z ∩ P) := by
  constructor
  · rintro ⟨hh,hd⟩
    obtain ⟨h1,h2⟩ := disjoint_union_right.mp hd
    refine ⟨⟨?_,h1⟩,⟨?_,disjoint_of_subset_left inter_subset_left h2⟩⟩
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      exact (mem_union.mp (hh hx)).resolve_right (fun h => hx' (hv h))
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_inter.mp hx
      exact (mem_union.mp (hh hx)).resolve_left (fun h => (mem_sdiff.mp (hr h)).2 hx')
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
    refine ⟨?_,disjoint_union_right.mpr ⟨h2,disjoint_left.mpr ?_⟩⟩
    · intro x hx
      by_cases hp : x ∈ P
      · exact mem_union.mpr (.inr (h3 (mem_inter.mpr ⟨hx,hp⟩)))
      · exact mem_union.mpr (.inl (h1 (mem_sdiff.mpr ⟨hx,hp⟩)))
    · exact fun x hx hxv => disjoint_left.mp h4 (mem_inter.mpr ⟨hx,hv hxv⟩) hxv

/-- Split the incoming layer X into active bits P and the binary remainder.
For fixed weights w all possible queries use the same ternary tables on P. -/
theorem small_transfer {X P l z : Zone n} (h : P ⊆ X) (hl : l ⊆ X) (w : Zone n → ℕ) :
    lookupPins X w l z =
      ∑ r ∈ (X \ P).powerset, if fits r (l \ P) z then
        lookupPins P (fun v => w (r ∪ v)) (l ∩ P) (z ∩ P) else 0 := by
  rw [lookupPins,split_sum h]
  refine sum_congr rfl fun r hr => ?_
  split_ifs with hh
  · refine sum_congr rfl fun v hv => ?_
    simp only [split_fits (mem_powerset.mp hr) (mem_powerset.mp hv) hl]
    simp [hh]
  · apply sum_eq_zero
    intro v hv
    exact if_neg (fun hf => hh ((split_fits (mem_powerset.mp hr) (mem_powerset.mp hv) hl).mp hf).1)

def trits (p : Zone n) := ∑ l ∈ p.powerset, (p \ l).powerset.card

lemma trits_exact (p : Zone n) : trits p = 3^p.card := by
  unfold trits
  induction p using Finset.induction_on with
  | empty => simp
  | @insert x p hx ih =>
    rw [sum_powerset_insert hx,card_insert_of_notMem hx,pow_succ]
    have h1 : (∑ l ∈ p.powerset, ((insert x p) \ l).powerset.card) =
        2 * ∑ l ∈ p.powerset, (p \ l).powerset.card := by
      rw [mul_sum]
      refine sum_congr rfl fun l hl => ?_
      have he : insert x p \ l = insert x (p \ l) := by
        ext y
        by_cases hh : y = x
        · simp [hh, show x ∉ l from fun h => hx (mem_powerset.mp hl h)]
        · simp [hh]
      rw [he,card_powerset,card_powerset,card_insert_of_notMem (by simp [hx]),pow_succ,mul_comm]
    have h2 (l : Zone n) : insert x p \ insert x l = p \ l := by
      ext y
      by_cases hh : y = x <;> simp [hh,hx]
    rw [h1]
    simp_rw [h2,ih]
    omega

end RankFlow

/- ## Reducing the binary remainder by a second transform -/
namespace RankFlow
open Finset
variable {n : ℕ}

/-- For each disjoint pair of pins on P the slice is an array on the other bits. -/
def slice (P : Zone n) (w : Zone n → ℕ) (l z r : Zone n) :=
  lookupPins P (fun v => w (r ∪ v)) (l ∩ P) (z ∩ P)

theorem fuse {X P l z : Zone n} (h : P ⊆ X) (hl : l ⊆ X) (w : Zone n → ℕ) :
    lookupPins X w l z = lookupPins (X \ P) (slice P w l z) (l \ P) (z \ P) := by
  rw [small_transfer h hl,lookupPins]
  refine sum_congr rfl fun r hr => ?_
  have he : Disjoint z r ↔ Disjoint (z \ P) r := by
    constructor
    · exact fun hh => disjoint_of_subset_left sdiff_subset hh
    · exact fun hh => disjoint_left.mpr fun _ hz hr' =>
        disjoint_left.mp hh (mem_sdiff.mpr ⟨hz,(mem_sdiff.mp (mem_powerset.mp hr hr')).2⟩) hr'
  simp only [fits,he,slice]

/-- First method of handling the remainder. Enumerate just the free entries. -/
theorem free_lookup {X l z : Zone n} (hl : l ⊆ X) (hd : Disjoint l z) (w : Zone n → ℕ) :
    lookupPins X w l z = ∑ r ∈ (X \ (l ∪ z)).powerset, w (r ∪ l) := by
  rw [lookupPins,← sum_filter]
  refine sum_bij' (fun s _ => s \ l) (fun v _ => v ∪ l) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs,_,hz⟩ := mem_filter.mp hs
    apply mem_powerset.mpr
    intro x hx
    obtain ⟨hx,hxl⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_powerset.mp hs hx,fun h =>
      disjoint_left.mp hz ((mem_union.mp h).resolve_left hxl) hx⟩
  · intro v hv
    have hv' := mem_powerset.mp hv
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hv'.trans sdiff_subset) hl),
      subset_union_right, disjoint_union_right.mpr ⟨?_,hd.symm⟩⟩
    exact disjoint_left.mpr fun _ hx hh => (mem_sdiff.mp (hv' hh)).2 (mem_union.mpr (Or.inr hx))
  · exact fun _ hs => sdiff_union_of_subset (mem_filter.mp hs).2.1
  · intro v hv
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,fun h =>
      ⟨Or.inl h,fun hx => (mem_sdiff.mp ((mem_powerset.mp hv) h)).2 (mem_union.mpr (Or.inl hx))⟩⟩
  · intro s hs
    rw [sdiff_union_of_subset (mem_filter.mp hs).2.1]

/-- Subset sum on the processed coordinates A, indexed by the binary word l. -/
def zeta (X : Zone n) (w : Zone n → ℕ) (A l : Zone n) :=
  lookupPins X w l (X \ (l ∪ A))

lemma zeta_init {X l : Zone n} (hl : l ⊆ X) (w : Zone n → ℕ) : zeta X w ∅ l = w l := by
  rw [zeta,union_empty]
  apply pins_base
  · exact disjoint_sdiff_self_right
  · exact (union_sdiff_of_subset hl).symm

lemma zeta_step {x : Vertex n} {A X l : Zone n} (hx : x ∈ X) (ha : x ∉ A)
    (w : Zone n → ℕ) : zeta X w (insert x A) l =
      zeta X w A l + if x ∈ l then 0 else zeta X w A (insert x l) := by
  by_cases h : x ∈ l
  · have he : l ∪ insert x A = l ∪ A := by
      ext y
      by_cases hy : y = x <;> simp [hy,h]
    simp [zeta,he,h]
  have he : l ∪ insert x A = insert x l ∪ A := by ext; simp
  have hs : insert x (X \ (insert x l ∪ A)) = X \ (l ∪ A) := by
    ext y
    by_cases hy : y = x <;> simp [hy,h,hx,ha]
  rw [if_neg h,zeta,he,pins_step _ _ _ _ x,hs,add_comm]
  rfl

/-- Second method. Remove forbidden bits by inclusion-exclusion on the zeta table. -/
theorem forbidden_lookup (X l z : Zone n) (w : Zone n → ℕ) :
    (lookupPins X w l z : ℤ) =
      ∑ t ∈ z.powerset, (-1:ℤ)^t.card * zeta X w X (l ∪ t) := by
  induction z using Finset.induction_on generalizing l with
  | empty =>
    have he : X \ (l ∪ X) = ∅ := sdiff_eq_empty_iff_subset.mpr subset_union_right
    simp [zeta,he]
  | @insert x z hx ih =>
    have h := congrArg (Nat.cast : ℕ → ℤ) (pins_step X l z w x)
    rw [Nat.cast_add,ih,ih (insert x l)] at h
    rw [sum_powerset_insert hx]
    have he : (∑ t ∈ z.powerset, (-1:ℤ)^(insert x t).card * zeta X w X (l ∪ insert x t)) =
        - ∑ t ∈ z.powerset, (-1:ℤ)^t.card * zeta X w X (insert x l ∪ t) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun t ht => ?_
      have hs : l ∪ insert x t = insert x l ∪ t := by ext; simp
      rw [hs,card_insert_of_notMem (fun hh => hx (mem_powerset.mp ht hh)),pow_succ]
      ring
    rw [he]
    omega

/-- Both exact methods work for every consistent request. Choose the shorter one. -/
theorem visits {X l z : Zone n} (hz : z ⊆ X) :
    min (X \ (l ∪ z)).powerset.card z.powerset.card ≤ 2^(X.card/2) := by
  have he : (X \ (l ∪ z)).card ≤ X.card - z.card := by
    rw [← card_sdiff_of_subset hz]
    exact card_le_card (sdiff_subset_sdiff (Subset.rfl) subset_union_right)
  have := card_le_card hz
  rw [card_powerset,card_powerset]
  by_cases h : z.card ≤ X.card/2
  · exact (min_le_right _ _).trans (Nat.pow_le_pow_right (by decide) h)
  exact (min_le_left _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))

end RankFlow

/- ## Explicit finite size estimates -/
namespace RankFlow
open Finset
variable {n : ℕ}

/-- The sum-product contraction uses layers with at most two thirds of the
pair budget as its retained levels. Larger levels are summed out first. -/
def tableBits (D : ℕ) := (2*D+2)/3
def pinCount (D a : ℕ) := min a (tableBits D - a)

theorem small_cells {a b D : ℕ} (ha : 3*a ≤ 2*D) (h : a+b ≤ D) (hb : 3*b ≤ 2*D) :
    let p := pinCount D a
    3^p * 2^(a-p) ≤ 2^tableBits D ∧ 2^b * 2^((a-p)/2) ≤ 2^tableBits D := by
  let p := pinCount D a
  have hp : (3:ℕ)^p ≤ 2^(2*p) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) p
  refine ⟨(Nat.mul_le_mul_right _ hp).trans ?_,?_⟩ <;> rw [← pow_add] <;>
    exact Nat.pow_le_pow_right (by decide) (by simp only [p,pinCount,tableBits]; omega)

theorem separated_size {p q r D : ℕ} (hp : p+q ≤ D) (hr : q+r ≤ D)
    (hq : 2*D < 3*q) :
    3*p ≤ 2*D ∧ 3*r ≤ 2*D ∧ (2:ℕ)^p * 2^r ≤ 2^tableBits D := by
  refine ⟨by omega,by omega,?_⟩
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold tableBits; omega)

def half (n : ℕ) : Vertex n :=
  univ.image (fun i : Fin (n/2) => (⟨i.val,by omega⟩ : Fin n))

lemma half_card (n : ℕ) : (half n).card = n/2 := by
  have h : Function.Injective (fun i : Fin (n/2) => (⟨i.val,by omega⟩ : Fin n)) :=
    fun _ _ he => Fin.ext (congrArg (@Fin.val n) he)
  rw [half,card_image_of_injective _ h,card_univ,Fintype.card_fin]

lemma half_le (n : ℕ) : (half n).card ≤ (half n)ᶜ.card := by
  have h := card_add_card_compl (half n)
  rw [Fintype.card_fin] at h
  have := half_card n
  omega

def rough (n : ℕ) := 2 * Nat.log 2 (n+1)
def fine (n : ℕ) := 3 * Nat.log 2 (n+1) / 4
def strip (n : ℕ) := 2 * rough n + 1

def evaluate (n : ℕ) (w : Zone n → ℕ) :=
  split (threshold (rough n))
    (fun u => split (threshold (fine n)) w u.card u)
    (2^n) univ

lemma coarse_power (n : ℕ) : threshold (rough n) ≤ 2^strip n := by
  have aux (t : ℕ) : t+1 ≤ 2^(t+1) := (Nat.lt_two_pow_self (n := t+1)).le
  rw [threshold,strip,show 2*rough n+1 = (rough n+1) + rough n by omega,pow_add]
  exact Nat.mul_le_mul_right _ (aux _)

noncomputable def effort (n : ℕ) : ℝ :=
  rate (fine n) ^ (strip n * middle n) * rate (rough n) ^ (2^n)

theorem leaf_count (n : ℕ) :
    (evaluate n (fun _ => 1) : ℝ) ≤ effort n := by
  have h0 : (univ : Zone n).card = 2^n := by simp [Vertex]
  have hu : FullIntervals (univ : Zone n) := fun _ _ _ _ _ _ _ => mem_univ _
  have h1 : 1 ≤ rate (fine n) := by unfold rate; simp
  have h2 : 0 ≤ rate (fine n) := by linarith
  unfold evaluate effort
  conv_rhs => rhs; rw [← h0]
  apply split_mass _ _ _ (by positivity) _ _ _ h0.le hu
  intro u hv hs
  have wh := first_width hv hs (coarse_power n) (by unfold strip; omega)
  have est : ((split (threshold (fine n)) (fun _ => 1) u.card u):ℝ) ≤
      (1:ℝ) * rate (fine n) ^ u.card :=
    split_mass _ _ _ (by norm_num) (by intros; simp) _ _ le_rfl hv
  rw [one_mul] at est
  exact est.trans (pow_le_pow_right₀ h1 wh)

theorem terminal_bound (n : ℕ) (w : Zone n → ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hw : ∀ u, FullIntervals u → sparse (threshold (fine n)) u → (w u:ℝ) ≤ b) :
    (evaluate n w : ℝ) ≤ b * effort n := by
  have h0 : (univ : Zone n).card = 2^n := by simp [Vertex]
  have hu : FullIntervals (univ : Zone n) := fun _ _ _ _ _ _ _ => mem_univ _
  have h1 : 1 ≤ rate (fine n) := by unfold rate; simp
  have h2 : 0 ≤ rate (fine n) := by linarith
  unfold evaluate effort
  rw [← mul_assoc]
  conv_rhs => rhs; rw [← h0]
  apply split_mass _ _ _ (by positivity) _ _ _ h0.le hu
  intro u hv hs
  have wh := first_width hv hs (coarse_power n) (by unfold strip; omega)
  exact (split_mass _ _ b hb hw _ _ le_rfl hv).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 wh) hb)

end RankFlow

/- ## Eliminating the large levels directly in the formula -/
namespace RankFlow
open Finset
variable {n : ℕ}

def neighbors (a x y : Vertex n) : Prop :=
  level a x + 1 = level a y ∨ level a y + 1 = level a x

instance (a x y : Vertex n) : Decidable (neighbors a x y) := by unfold neighbors; infer_instance

def nearValid (a : Vertex n) (u s : Zone n) : Prop :=
  ∀ x ∈ s, ∀ y ∈ u, neighbors a x y → x ⊆ y → y ∈ s

instance (a : Vertex n) (u s : Zone n) : Decidable (nearValid a u s) := by
  unfold nearValid
  infer_instance

lemma local_to_global {a : Vertex n} {u s : Zone n} (hu : FullIntervals u)
    (hs : s ⊆ u) (hv : nearValid a u s) : valid u s := by
  intro x hx y hy hxy
  suffices ∀ t : ℕ, y.card ≤ x.card + t → y ∈ s by exact this y.card (by omega)
  intro t
  induction t generalizing x with
  | zero =>
    intro he
    have : x = y := eq_of_subset_of_card_le hxy (by omega)
    rwa [← this]
  | succ t ih =>
    intro he
    by_cases hyx : y ⊆ x
    · rwa [Subset.antisymm hyx hxy]
    obtain ⟨i,hi,hni⟩ := not_subset.mp hyx
    have hsub : insert i x ⊆ y := insert_subset hi hxy
    have hm := hu (hs hx) hy (subset_insert i x) hsub
    have he' : neighbors a x (insert i x) := by
      by_cases ha : i ∈ a
      · exact Or.inl (cross_inc _ _ hni ha).2.2.symm
      · exact Or.inr (cross_dec _ _ hni (mem_compl.mpr ha)).2.2.symm
    apply ih _ (hv x hx _ hm he' (subset_insert _ _)) hsub
    rw [card_insert_of_notMem hni]
    omega

def lockedOne (a : Vertex n) (R t : Zone n) :=
  R.filter fun x => ∃ y ∈ t, neighbors a y x ∧ y ⊆ x

def lockedZero (a : Vertex n) (R C t : Zone n) :=
  R.filter fun x => ∃ y ∈ C, neighbors a x y ∧ x ⊆ y ∧ y ∉ t

/-- The factor on each omitted level depends only on the labels at the two
flanking levels. In this expression the omitted levels are all combined. -/
def reduced (a : Vertex n) (C R : Zone n) : ℕ :=
  ∑ t ∈ C.powerset,
    if nearValid a C t ∧ Disjoint (lockedOne a R t) (lockedZero a R C t)
    then 2 ^ (R \ (lockedOne a R t ∪ lockedZero a R C t)).card else 0

lemma partition_rules {a : Vertex n} {u C R t v : Zone n} (hu : u = C ∪ R)
    (hd : Disjoint C R) (ht : t ⊆ C) (hv : v ⊆ R)
    (hi : ∀ x ∈ R, ∀ y ∈ R, ¬neighbors a x y) :
    nearValid a u (t ∪ v) ↔ nearValid a C t ∧
      fits v (lockedOne a R t) (lockedZero a R C t) := by
  have hC (x : Vertex n) (hx : x ∈ C) (h : x ∈ t ∪ v) :=
    (mem_union.mp h).resolve_right fun h' => disjoint_left.mp hd hx (hv h')
  have hR (x : Vertex n) (hx : x ∈ R) (h : x ∈ t ∪ v) :=
    (mem_union.mp h).resolve_left fun h' => disjoint_left.mp hd (ht h') hx
  rw [hu]
  constructor
  · intro h
    refine ⟨fun x hx y hy ha hxy => hC y hy
      (h x (mem_union.mpr (.inl hx)) y (mem_union.mpr (.inl hy)) ha hxy),?_,
      disjoint_left.mpr ?_⟩
    · intro x hx
      obtain ⟨hx,y,hy,ha,hyx⟩ := mem_filter.mp hx
      exact hR x hx (h y (mem_union.mpr (.inl hy)) x (mem_union.mpr (.inr hx)) ha hyx)
    · intro x hx hxv
      obtain ⟨_,y,hy,ha,hxy,hyt⟩ := mem_filter.mp hx
      exact hyt (hC _ hy (h x (mem_union.mpr (.inr hxv)) y (mem_union.mpr (.inl hy)) ha hxy))
  · rintro ⟨h,h1,h0⟩ x hx y hy ha hxy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact mem_union.mpr (.inl (h x hx y hy ha hxy))
    · exact mem_union.mpr (.inr (h1 (mem_filter.mpr ⟨hy,x,hx,ha,hxy⟩)))
    · apply mem_union.mpr
      left
      by_contra hh
      exact disjoint_left.mp h0 (mem_filter.mpr ⟨hv hx,y,hy,ha,hxy,hh⟩) hx
    · exact False.elim (hi x (hv hx) y hy ha)

theorem reduced_exact (a : Vertex n) {u R : Zone n} (hu : FullIntervals u)
    (hR : R ⊆ u) (hi : ∀ x ∈ R, ∀ y ∈ R, ¬neighbors a x y) :
    reduced a (u \ R) R = (choices u).card := by
  classical
  let C := u \ R
  have hu' : u = C ∪ R := (sdiff_union_of_subset hR).symm
  have hd : Disjoint C R := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)
  have hc : (choices u).card = ∑ s ∈ u.powerset, if nearValid a u s then 1 else 0 := by
    have heq : choices u = u.powerset.filter (nearValid a u) := by
      ext s
      rw [mem_choices,mem_filter,mem_powerset]
      exact ⟨fun ⟨h,hv⟩ => ⟨h,fun x hx y hy _ => hv _ hx _ hy⟩,
        fun ⟨h,hv⟩ => ⟨h,local_to_global hu h hv⟩⟩
    rw [heq,card_filter]
  rw [hc,split_sum hR,reduced]
  refine sum_congr rfl fun t ht => ?_
  have hr (v : Zone n) (hv : v ∈ R.powerset) :=
    partition_rules (a := a) hu' hd (mem_powerset.mp ht) (mem_powerset.mp hv) hi
  by_cases h : nearValid a (u \ R) t
  · have he := large_elimination R (lockedOne a R t) (lockedZero a R C t) (filter_subset _ _)
    simp only [h,true_and]
    rw [← he,lookupPins]
    refine sum_congr rfl fun v hv => ?_
    simp only [hr v hv,C,h,true_and]
  · rw [if_neg (fun hh => h hh.1)]
    symm
    exact sum_eq_zero fun v hv => if_neg fun hh => h ((hr v hv).mp hh).1

def width (a : Vertex n) (u : Zone n) :=
  (range (n+1)).sup fun k => (u ∩ band a k).card

lemma width_le {a : Vertex n} {d : ℕ} {u : Zone n} (ha : a.card ≤ aᶜ.card)
    (hu : FullIntervals u) (hs : sparse d u) : width a u ≤ budget a d :=
  Finset.sup_le fun _ _ => band_budget ha hu hs

lemma width_pair (a : Vertex n) (u : Zone n) (i j : Fin (n+1)) (hij : i.val + 1 = j.val) :
    (layer a u i).card + (layer a u j).card ≤ width a u := by
  have hd : Disjoint (layer a u i) (layer a u j) := by
    apply disjoint_left.mpr
    intro x hi hj
    have he := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
    omega
  rw [← card_union_of_disjoint hd]
  have hb : (u ∩ band a i.val).card ≤ width a u :=
    le_sup (f := fun k => (u ∩ band a k).card) (mem_range.mpr i.isLt)
  refine (card_le_card ?_).trans hb
  intro x hx
  rcases mem_union.mp hx with hi|hj
  · obtain ⟨hx,he⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨hx,band_iff.mpr (.inl (congrArg Fin.val he))⟩
  · obtain ⟨hx,he⟩ := mem_filter.mp hj
    exact mem_inter.mpr ⟨hx,band_iff.mpr (.inr ((congrArg Fin.val he).trans hij.symm))⟩

def wide (a : Vertex n) (u : Zone n) :=
  u.filter fun x => 2 * width a u < 3 * (layer a u (index a x)).card

theorem isolated (a : Vertex n) (u : Zone n) :
    ∀ x ∈ wide a u, ∀ y ∈ wide a u, ¬neighbors a x y := by
  intro x hx y hy he
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hy).2
  rcases he with he|he
  · have := width_pair a u (index a x) (index a y) he
    omega
  · have := width_pair a u (index a y) (index a x) he
    omega

def kernel (a : Vertex n) (u : Zone n) := reduced a (u \ wide a u) (wide a u)

theorem kernel_exact (a : Vertex n) {u : Zone n} (hu : FullIntervals u) :
    kernel a u = (choices u).card :=
  reduced_exact a hu (filter_subset _ _) (isolated _ _)

def fast (n : ℕ) := evaluate n (kernel (half n))

theorem correct (n : ℕ) : DedekindNumber.M n = fast n := by
  have h0 : (univ : Zone n).card ≤ 2^n := by simp [Vertex]
  have hu : FullIntervals (univ : Zone n) := fun _ _ _ _ _ _ _ => mem_univ _
  rw [fast,evaluate,root_count,split_exact _ _ _ _ h0 hu]
  intro u h _
  exact split_exact _ (fun _ hv _ => kernel_exact _ hv) _ _ le_rfl h

end RankFlow

/- ## Cost parameters for both peeling stages -/
namespace RankFlow
open Finset
variable {n : ℕ}

def capacity (n : ℕ) := budget (half n) (threshold (fine n))

def tax (s k : ℕ) := 2*k / 2^s + 1

lemma rate_pow (s k : ℕ) : rate s ^ k ≤ (2:ℝ) ^ tax s k := by
  have h1 : rate s ≤ Real.exp ((2:ℝ)^s)⁻¹ := by
    unfold rate
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hlog : (1:ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  apply le_trans (pow_le_pow_left₀ (by unfold rate; positivity) h1 k)
  rw [← Real.exp_nat_mul]
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  rw [Real.log_pow]
  have hp : 0 < (2:ℝ)^s := by positivity
  have hd : 2*k ≤ tax s k * 2^s := by
    unfold tax
    have he := Nat.div_add_mod (2*k) (2^s)
    have hmod := Nat.mod_lt (2*k) (show 0 < 2^s by positivity)
    rw [Nat.add_mul,one_mul,mul_comm (2*k/2^s)]
    omega
  have hd' : (2:ℝ)*k ≤ (tax s k:ℝ)*2^s := by exact_mod_cast hd
  rw [← div_eq_mul_inv,div_le_iff₀ hp]
  have hh := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (tax s k))
  linarith [mul_le_mul_of_nonneg_right hh hp.le]

def exponent (n : ℕ) :=
  tableBits (capacity n) + tax (fine n) (strip n * middle n) + tax (rough n) (2^n)

end RankFlow

/- ## The sweep with direct and skipping transfers -/
namespace RankFlow
open Finset
variable {n : ℕ}

def row (X Y : Zone n) (w : Zone n → ℕ) (t : Zone n) :=
  lookupPins X w (yes X t) (no X Y t)

lemma reverse_fits {s t X Y : Zone n} (hs : s ⊆ X) (_ht : t ⊆ Y) :
    fits s (yes X t) (no X Y t) → fits t (yes Y s) (no Y X s) := by
  rintro ⟨hp,hn⟩
  constructor
  · intro y hy
    obtain ⟨hy,x,hx,hxy⟩ := mem_filter.mp hy
    by_contra hh
    exact disjoint_left.mp hn (mem_filter.mpr ⟨hs hx,y,hy,hxy,hh⟩) hx
  · apply disjoint_left.mpr
    intro y hy hyt
    obtain ⟨_,x,hx,hyx,hxs⟩ := mem_filter.mp hy
    exact hxs (hp (mem_filter.mpr ⟨hx,y,hyt,hyx⟩))

def bridge (X Y Z s r : Zone n) :=
  let l := yes Y s ∪ yes Y r
  let z := no Y X s ∪ no Y Z r
  if Disjoint l z then 2 ^ (Y \ (l ∪ z)).card else 0

def jump (X Y Z : Zone n) (w : Zone n → ℕ) (r : Zone n) :=
  ∑ s ∈ X.powerset, w s * bridge X Y Z s r

theorem jump_eq (X Y Z : Zone n) (w : Zone n → ℕ) :
    jump X Y Z w = row Y Z (row X Y w) := by
  funext r
  unfold jump row lookupPins
  simp only [ite_sum_zero]
  rw [sum_comm (s := Y.powerset)]
  refine sum_congr rfl fun s hs => ?_
  dsimp only [bridge]
  rw [← large_elimination Y (yes Y s ∪ yes Y r) (no Y X s ∪ no Y Z r)
    (union_subset (filter_subset _ _) (filter_subset _ _)),
    lookupPins,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have he := Iff.intro (reverse_fits (mem_powerset.mp hs) (mem_powerset.mp ht))
    (reverse_fits (mem_powerset.mp ht) (mem_powerset.mp hs))
  simp only [fits_union,he]
  by_cases hh : fits t (yes Y r) (no Y Z r) <;> simp [hh]

def block (a : Vertex n) (u : Zone n) (k : ℕ) := u.filter fun x => level a x = k
def tailZone (a : Vertex n) (u : Zone n) (k : ℕ) := u.filter fun x => k ≤ level a x

def weighted (a : Vertex n) (u : Zone n) (k : ℕ) (w : Zone n → ℕ) :=
  ∑ s ∈ (tailZone a u k).powerset,
    if nearValid a (tailZone a u k) s then w (s ∩ block a u k) else 0

lemma locks {a : Vertex n} {u s : Zone n} {k : ℕ} (hs : s ⊆ tailZone a u (k+1)) :
    lockedOne a (block a u k) s = yes (block a u k) (s ∩ block a u (k+1)) ∧
    lockedZero a (block a u k) (tailZone a u (k+1)) s =
      no (block a u k) (block a u (k+1)) (s ∩ block a u (k+1)) := by
  have ha (x y : Vertex n) (hx : x ∈ block a u k) (hy : y ∈ tailZone a u (k+1))
      (hh : level a y + 1 = level a x ∨ level a x + 1 = level a y) :
      y ∈ block a u (k+1) := by
    have := (mem_filter.mp hx).2
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,by omega⟩
  constructor
  · ext x
    constructor
    · intro h
      obtain ⟨hx,y,hy,hh,hyx⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hx,y,mem_inter.mpr ⟨hy,ha _ _ hx (hs hy) hh⟩,hyx⟩
    · intro h
      obtain ⟨hx,y,hy,hyx⟩ := mem_filter.mp h
      obtain ⟨hy,hb⟩ := mem_inter.mp hy
      exact mem_filter.mpr ⟨hx,y,hy,Or.inr (by
        rw [(mem_filter.mp hx).2,(mem_filter.mp hb).2]),hyx⟩
  · ext x
    constructor
    · intro h
      obtain ⟨hx,y,hy,hh,hxy,hn⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hx,y,ha _ _ hx hy (Or.symm hh),hxy,fun h => hn (mem_inter.mp h).1⟩
    · intro h
      obtain ⟨hx,y,hy,hxy,hn⟩ := mem_filter.mp h
      obtain ⟨hyu,he⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hx,y,mem_filter.mpr ⟨hyu,he.ge⟩,
        Or.inl (by rw [(mem_filter.mp hx).2,he]),hxy,fun h => hn (mem_inter.mpr ⟨h,hy⟩)⟩

theorem weighted_step (a : Vertex n) (u : Zone n) (k : ℕ) (w : Zone n → ℕ) :
    weighted a u k w =
      weighted a u (k+1) (row (block a u k) (block a u (k+1)) w) := by
  have h : tailZone a u k = tailZone a u (k+1) ∪ block a u k := by
    ext x
    by_cases hx : x ∈ u
    · simp only [tailZone,block,mem_filter,mem_union,hx,true_and]
      omega
    simp [tailZone,block,hx]
  have hd : Disjoint (tailZone a u (k+1)) (block a u k) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hh := (mem_filter.mp hx).2
    have he := (mem_filter.mp hy).2
    omega
  have hi : ∀ x ∈ block a u k, ∀ y ∈ block a u k, ¬neighbors a x y := by
    intro x hx y hy he
    unfold neighbors at he
    rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2] at he
    omega
  have hs : block a u k ⊆ tailZone a u k := by rw [h]; exact subset_union_right
  have hh : tailZone a u k \ block a u k = tailZone a u (k+1) := by
    rw [h]
    exact union_sdiff_cancel_right hd
  rw [weighted,weighted,split_sum hs,hh]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_powerset.mp hs
  obtain ⟨hl,hz⟩ := locks hs'
  by_cases hv : nearValid a (tailZone a u (k+1)) s
  · rw [if_pos hv,row,lookupPins]
    refine sum_congr rfl fun t ht => ?_
    have ht' := mem_powerset.mp ht
    have he : (s ∪ t) ∩ block a u k = t := by
      ext x
      simp only [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_left fun hh => disjoint_left.mp hd (hs' hh) h.2,
        fun hh => ⟨Or.inr hh,ht' hh⟩⟩
    simp only [partition_rules h hd hs' ht' hi,hv,true_and,hl,hz,he]
  · rw [if_neg hv]
    exact sum_eq_zero fun t ht =>
      if_neg fun hh => hv ((partition_rules h hd hs' (mem_powerset.mp ht) hi).mp hh).1

end RankFlow

/- ## Direct transfer by the two table lookups -/
namespace RankFlow
open Finset
variable {n : ℕ}

private def initial {α : Type} [LinearOrder α] (X : Finset α) (k : ℕ) :=
  ((X.sort (· ≤ ·)).take k).toFinset

private theorem initial_spec {α : Type} [LinearOrder α] (X : Finset α) (k : ℕ) (h : k ≤ X.card) :
    initial X k ⊆ X ∧ (initial X k).card = k := by
  constructor
  · intro x hx
    exact (mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  · have hd := (sort_nodup X (· ≤ ·)).sublist (List.take_sublist k _)
    rw [initial,List.toFinset_card_of_nodup hd,List.length_take,length_sort,min_eq_left h]

def active (D : ℕ) (X : Zone n) := @initial _ (orderV n) X (pinCount D X.card)

theorem active_spec (D : ℕ) (X : Zone n) :
    active D X ⊆ X ∧ (active D X).card = pinCount D X.card :=
  @initial_spec _ (orderV n) X _ (min_le_left _ _)

def query (X l z : Zone n) (w : Zone n → ℕ) :=
  if Disjoint l z then
    if (X \ (l ∪ z)).card ≤ z.card then
      ∑ r ∈ (X \ (l ∪ z)).powerset, w (r ∪ l)
    else (∑ t ∈ z.powerset, (-1:ℤ)^t.card * zeta X w X (l ∪ t)).toNat
  else 0

lemma query_eq {X l : Zone n} (hl : l ⊆ X) (z : Zone n) (w : Zone n → ℕ) :
    query X l z w = lookupPins X w l z := by
  unfold query
  split_ifs with h
  · exact (free_lookup hl h w).symm
  · rw [← forbidden_lookup,Int.toNat_natCast]
  · exact (pins_conflict _ _ _ _ h).symm

def direct (D : ℕ) (X Y : Zone n) (w : Zone n → ℕ) (t : Zone n) :=
  let P := active D X
  let l := yes X t
  let z := no X Y t
  if Disjoint l z then query (X \ P) (l \ P) (z \ P) (slice P w l z) else 0

theorem direct_eq (D : ℕ) (X Y : Zone n) (w : Zone n → ℕ) :
    direct D X Y w = row X Y w := by
  funext t
  unfold direct row
  dsimp only
  have hl : yes X t ⊆ X := filter_subset _ _
  split_ifs with h
  · rw [query_eq (sdiff_subset_sdiff hl Subset.rfl),fuse (active_spec D X).1 hl]
  · exact (pins_conflict _ _ _ _ h).symm

/-- The next index k comes with count r of layers still to be processed.
At a wide layer do one transfer all the way to k+1, including a final
dummy empty layer when k = n. -/
def sweep (a : Vertex n) (u : Zone n) (D : ℕ) :
    ℕ → ℕ → Zone n → (Zone n → ℕ) → ℕ
  | 0,_,X,w => ∑ s ∈ X.powerset, w s
  | r+1,k,X,w =>
    let Y := block a u k
    if 2*D < 3*Y.card then
      let Z := block a u (k+1)
      sweep a u D (r-1) (k+2) Z (jump X Y Z w)
    else sweep a u D r (k+1) Y (direct D X Y w)
termination_by r _ _ _ => r
decreasing_by all_goals omega

lemma sweep_identity (a : Vertex n) (u : Zone n) (D r k : ℕ) (X : Zone n)
    (w : Zone n → ℕ) (hr : n < k+r) :
    sweep a u D r k X w = weighted a u k (row X (block a u k) w) := by
  induction r using Nat.strong_induction_on generalizing k X w with
  | h r ih =>
    cases r with
    | zero =>
      have ht : tailZone a u k = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        have hh := (mem_filter.mp hx).2
        have := level_le a x
        omega
      have hb : block a u k = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        have hh := (mem_filter.mp hx).2
        have := level_le a x
        omega
      simp [sweep,weighted,ht,hb,row,lookupPins,fits,yes,no,nearValid]
    | succ r =>
      rw [sweep,weighted_step]
      dsimp only
      split_ifs
      · rw [ih (r-1) (by omega) _ _ _ (by omega),jump_eq]
        exact (weighted_step _ _ _ _).symm
      · rw [ih r (by omega) _ _ _ (by omega),direct_eq]

def contract (a : Vertex n) (u : Zone n) :=
  sweep a u (width a u) (n+1) 0 ∅ (fun _ => 1)

theorem contract_eq (a : Vertex n) {u : Zone n} (hu : FullIntervals u) :
    contract a u = kernel a u := by
  rw [kernel_exact a hu,contract,sweep_identity _ _ _ _ _ _ _ (by omega)]
  have heq : choices u = u.powerset.filter (nearValid a u) := by
    ext s
    rw [mem_choices,mem_filter,mem_powerset]
    exact ⟨fun ⟨h,hv⟩ => ⟨h,fun x hx y hy _ => hv _ hx _ hy⟩,
      fun ⟨h,hv⟩ => ⟨h,local_to_global hu h hv⟩⟩
  rw [heq,card_filter,weighted]
  simp [tailZone,row,lookupPins,fits,yes,no]

def sparseValue (n : ℕ) := evaluate n (contract (half n))

theorem sparseValue_eq (n : ℕ) : sparseValue n = fast n := by
  rw [← correct,root_count,sparseValue,evaluate]
  have h0 : (univ : Zone n).card ≤ 2^n := by simp [Vertex]
  have hu : FullIntervals (univ : Zone n) := fun _ _ _ _ _ _ _ => mem_univ _
  refine split_exact _ ?_ _ _ h0 hu
  intro u h _
  exact split_exact _ (fun _ hv _ => (contract_eq _ hv).trans (kernel_exact _ hv)) _ _ le_rfl h

end RankFlow

/- ## A table and query ledger for the sweep -/
namespace RankFlow
open Finset
variable {n : ℕ}

lemma block_pair (a : Vertex n) (u : Zone n) (k : ℕ) :
    (block a u k).card + (block a u (k+1)).card ≤ width a u := by
  by_cases hk : k ≤ n
  · have hd : Disjoint (block a u k) (block a u (k+1)) := by
      apply disjoint_left.mpr
      intro x hx hy
      have hh := (mem_filter.mp hx).2
      have he := (mem_filter.mp hy).2
      omega
    rw [← card_union_of_disjoint hd]
    have hb : (u ∩ band a k).card ≤ width a u :=
      le_sup (f := fun k => (u ∩ band a k).card) (mem_range.mpr (by omega))
    refine (card_le_card ?_).trans hb
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_inter.mpr ⟨(mem_filter.mp h).1,band_iff.mpr (Or.inl (mem_filter.mp h).2)⟩
    · exact mem_inter.mpr ⟨(mem_filter.mp h).1,band_iff.mpr (Or.inr (mem_filter.mp h).2)⟩
  have he (i : ℕ) (hi : n < i) : block a u i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact hi.not_ge ((mem_filter.mp hx).2 ▸ level_le a x)
  simp [he k (by omega),he (k+1) (by omega)]

/-- Number of summands to look up for one output word in a direct transfer. -/
def request (X Y P t : Zone n) :=
  let l := yes X t
  let z := no X Y t
  let f := (X \ P) \ ((l \ P) ∪ (z \ P))
  if Disjoint l z then
    if f.card ≤ (z \ P).card then f.powerset.card else (z \ P).powerset.card
  else 0

lemma request_bound (X Y P t : Zone n) :
    request X Y P t ≤ 2^((X \ P).card/2) := by
  have hz : no X Y t ⊆ X := filter_subset _ _
  have h := visits (l := yes X t \ P) (sdiff_subset_sdiff hz (Subset.rfl : P ⊆ P))
  unfold request
  dsimp only
  split_ifs with h1 h2
  · simp only [card_powerset] at h ⊢
    rw [min_eq_left (Nat.pow_le_pow_right (by decide : 0 < 2) h2)] at h
    exact h
  · simp only [card_powerset] at h ⊢
    rw [min_eq_right (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_ge h2))] at h
    exact h
  · exact Nat.zero_le _

/-- One ternary array, one zeta array, output labels, and visits for all requests. -/
def directCharge (D : ℕ) (X Y : Zone n) :=
  let P := active D X
  2 * (trits P * (X \ P).powerset.card) + Y.powerset.card +
    ∑ t ∈ Y.powerset, request X Y P t

lemma direct_charge {D : ℕ} {X Y : Zone n} (hx : 3*X.card ≤ 2*D)
    (hy : 3*Y.card ≤ 2*D) (h : X.card+Y.card ≤ D) :
    directCharge D X Y ≤ 4 * 2^tableBits D := by
  let P := active D X
  have h1 : ∑ t ∈ Y.powerset, request X Y P t ≤
      Y.powerset.card * 2^((X \ P).card/2) := by
    simpa using sum_le_sum (s := Y.powerset) (fun t _ => request_bound X Y P t)
  have h2 : Y.powerset.card ≤ 2^tableBits D := by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (by unfold tableBits; omega)
  have h3 : trits P * (X \ P).powerset.card ≤ 2 ^ tableBits D ∧
      Y.powerset.card * 2^((X \ P).card/2) ≤ 2 ^ tableBits D := by
    obtain ⟨hp,hc⟩ := active_spec D X
    unfold P
    rw [trits_exact,card_powerset,card_powerset,card_sdiff_of_subset hp,hc]
    exact small_cells hx h hy
  change 2 * (trits P * (X \ P).powerset.card) + Y.powerset.card +
    (∑ t ∈ Y.powerset, request X Y P t) ≤ _
  omega

/-- Follow exactly the branch schedule in sweep. For a jump pay for the
output labels and every pair of labels across the skipped level. At the end
pay for the summands. This counts table positions and query slots. -/
def sweepSlots (a : Vertex n) (u : Zone n) (D : ℕ) :
    ℕ → ℕ → Zone n → ℕ
  | 0,_,X => X.powerset.card
  | r+1,k,X =>
    let Y := block a u k
    if 2*D < 3*Y.card then
      let Z := block a u (k+1)
      Z.powerset.card + X.powerset.card * Z.powerset.card + sweepSlots a u D (r-1) (k+2) Z
    else directCharge D X Y + sweepSlots a u D r (k+1) Y
termination_by r _ _ => r
decreasing_by all_goals omega

theorem sweep_bound (a : Vertex n) (u : Zone n) (D r k : ℕ) (X : Zone n)
    (hD : width a u ≤ D) (hx : 3*X.card ≤ 2*D) (h : X.card + (block a u k).card ≤ D) :
    sweepSlots a u D r k X ≤ (r+1) * (4 * 2^tableBits D) := by
  induction r using Nat.strong_induction_on generalizing k X with
  | h r ih =>
    cases r with
    | zero =>
      rw [sweepSlots,card_powerset]
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show X.card ≤ tableBits D by unfold tableBits; omega)
      omega
    | succ r =>
      have hn := (block_pair a u k).trans hD
      rw [sweepSlots,Nat.succ_mul (r+1)]
      dsimp only
      split_ifs with hy
      · obtain ⟨_,hz,hpair⟩ := separated_size h hn hy
        have hnext := ih (r-1) (by omega) (k+2) _ hz ((block_pair a u (k+1)).trans hD)
        have hsmall := Nat.pow_le_pow_right (by decide : 0 < 2)
          (show (block a u (k+1)).card ≤ tableBits D by unfold tableBits; omega)
        have hle := Nat.mul_le_mul_right (4*2^tableBits D) (show (r-1)+1 ≤ r+1 by omega)
        rw [card_powerset,card_powerset]
        omega
      · rw [add_comm]
        exact Nat.add_le_add (ih r (by omega) _ _ (le_of_not_gt hy) hn)
          (direct_charge hx (le_of_not_gt hy) h)

def ledger (a : Vertex n) (u : Zone n) :=
  sweepSlots a u (width a u) (n+1) 0 ∅

theorem ledger_bound (n : ℕ) :
    (evaluate n (ledger (half n)) : ℝ) ≤
      (((n+2) * (4 * 2^tableBits (capacity n)) : ℕ):ℝ) * effort n := by
  refine terminal_bound n _ _ (by positivity) ?_
  intro u hu hs
  have hb : width (half n) u ≤ capacity n := width_le (half_le n) hu hs
  apply Nat.cast_le.mpr
  unfold ledger
  refine (sweep_bound _ _ _ _ _ _ le_rfl (by simp) ?_).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by unfold tableBits; omega))))
  have := block_pair (half n) u 0
  rw [card_empty]
  omega

theorem ledger_total (n : ℕ) :
    evaluate n (ledger (half n)) ≤ (n+2) * 4 * 2^exponent n := by
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans (ledger_bound n)
  have h := mul_le_mul (rate_pow (fine n) (strip n * middle n)) (rate_pow (rough n) (2^n))
    (by unfold rate; positivity) (by positivity)
  have hh : effort n ≤ (2:ℝ) ^ tax (fine n) (strip n * middle n) *
      2 ^ tax (rough n) (2^n) := h
  refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
  rw [exponent,pow_add,pow_add]
  push_cast
  exact le_of_eq (by ring)

end RankFlow

/- ## Quantitative comparison to the balanced product -/
namespace RankFlow
open Finset

lemma central_upper (m : ℕ) :
    (2*m+1) * (Nat.centralBinom m)^2 ≤ 16^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (2*(m+1)+1) * (2*(2*m+1))^2 ≤ (m+1)^2 * 16 * (2*m+1) := by
      nlinarith
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m+1)^2)
    rw [pow_succ]
    calc
      _ = (2*(m+1)+1) * ((m+1) * Nat.centralBinom (m+1))^2 := by ring
      _ = (2*(m+1)+1) * (2*(2*m+1))^2 * (Nat.centralBinom m)^2 := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ (m+1)^2 * 16 * (2*m+1) * (Nat.centralBinom m)^2 :=
        Nat.mul_le_mul_right _ h
      _ ≤ _ := by rw [mul_assoc _ (2*m+1)]; exact (Nat.mul_le_mul_left _ ih).trans_eq (by ring)

lemma central_lower (m : ℕ) (hm : 0 < m) :
    16^m ≤ 4*m * (Nat.centralBinom m)^2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hp : m = 0
    · subst m; decide
    have h : (m+1)^2 * 16 * (4*m) ≤ 4*(m+1)*(2*(2*m+1))^2 := by
      nlinarith
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m+1)^2)
    rw [pow_succ']
    calc
      _ = (m+1)^2 * 16 * 16^m := by ring
      _ ≤ (m+1)^2 * 16 * (4*m * (Nat.centralBinom m)^2) :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ ≤ 4*(m+1)*(2*(2*m+1))^2 * (Nat.centralBinom m)^2 := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h
      _ = 4*(m+1)*(2*(2*m+1)*Nat.centralBinom m)^2 := by ring
      _ = _ := by rw [← Nat.succ_mul_centralBinom_succ]; ring

lemma middle_sandwich (n : ℕ) :
    (n+1) * (middle n)^2 ≤ 4^n ∧ 4^n ≤ 2*(n+1) * (middle n)^2 := by
  obtain ⟨m,h|h⟩ : ∃ m : ℕ, n = 2*m ∨ n = 2*m+1 := ⟨n/2,by omega⟩
  · subst n
    rw [middle,Nat.mul_div_cancel_left _ (by decide : 0 < 2),← Nat.centralBinom_eq_two_mul_choose,
      pow_mul,show 4^2 = (16:ℕ) by decide]
    refine ⟨central_upper m,?_⟩
    by_cases h : m = 0
    · subst m; decide
    exact (central_lower m (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
  · subst n
    have he : Nat.centralBinom (m+1) = 2 * middle (2*m+1) := by
      rw [middle,show (2*m+1)/2 = m by omega,show 2*m+1 = m+1+m by omega]
      rw [Nat.centralBinom_eq_two_mul_choose,two_mul (m+1),← add_assoc,
        Nat.choose_succ_succ' (m+1+m) m,Nat.choose_symm_add,two_mul]
    have hu := central_upper (m+1)
    have hl := central_lower (m+1) (by omega)
    rw [he,pow_succ (16:ℕ)] at hu hl
    rw [pow_succ (4:ℕ),pow_mul,show 4^2 = (16:ℕ) by decide]
    constructor <;> nlinarith

def rectangle (n : ℕ) := middle (half n).card * middle (half n)ᶜ.card

lemma volume_scale (n : ℕ) : 2^n ≤ 2*(n+1) * rectangle n := by
  let a := (half n).card
  let b := (half n)ᶜ.card
  have he : a+b = n := by simpa only [Fintype.card_fin] using card_add_card_compl (half n)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    ((2:ℕ)^n)^2 = 4^a * 4^b := by
      rw [← pow_add,he,← pow_mul,mul_comm,pow_mul]; rfl
    _ ≤ (2*(n+1) * (middle a)^2) * (2*(n+1) * (middle b)^2) := by
      exact Nat.mul_le_mul
        ((middle_sandwich a).2.trans (Nat.mul_le_mul_right _ (by omega)))
        ((middle_sandwich b).2.trans (Nat.mul_le_mul_right _ (by omega)))
    _ = (2*(n+1)*(middle a * middle b))^2 := by ring

def scale (n : ℕ) := 2^(Nat.log 2 (n+1) / 4)
def digits (n : ℕ) := Nat.log 2 (n+1)+1

lemma scale_bounds (n : ℕ) : scale n ^ 4 ≤ n+1 ∧ n+1 ≤ 16 * scale n ^ 4 := by
  let v := Nat.log 2 (n+1)
  unfold scale
  rw [← pow_mul,show (16:ℕ) = 2^4 by decide,← pow_add]
  constructor
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show v/4 * 4 ≤ v by omega)).trans (Nat.pow_log_le_self _ (by omega))
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))

lemma strip_scale (n : ℕ) : middle n ≤ 8 * scale n ^ 2 * rectangle n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply le_of_mul_le_mul_left _ (by omega : 0 < n+1)
  calc
    _ ≤ 4^n := (middle_sandwich n).1
    _ = ((2:ℕ)^n)^2 := by rw [← pow_mul,mul_comm,pow_mul]; rfl
    _ ≤ (2*(n+1)*rectangle n)^2 := Nat.pow_le_pow_left (volume_scale n) _
    _ = ((n+1) * (4*(rectangle n)^2)) * (n+1) := by ring
    _ ≤ ((n+1) * (4*(rectangle n)^2)) * (16 * scale n ^ 4) :=
      Nat.mul_le_mul_left _ (scale_bounds n).2
    _ = _ := by ring

lemma fine_scale (n : ℕ) : scale n ^ 3 ≤ 2^fine n ∧ 2^fine n ≤ 4 * scale n ^ 3 := by
  unfold scale fine
  rw [← pow_mul,show (4:ℕ) = 2^2 by decide,← pow_add]
  constructor <;> exact Nat.pow_le_pow_right (by decide) (by omega)

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

lemma fine_cost (n : ℕ) :
    scale n * tax (fine n) (strip n * middle n) ≤
      64 * digits n * rectangle n + scale n := by
  let H := scale n
  let g := digits n
  let R := rectangle n
  have hh := scale_pos n
  have he : strip n ≤ 4 * g := by unfold strip rough g digits; omega
  rw [tax,Nat.mul_add,mul_one]
  refine Nat.add_le_add_right ?_ _
  apply le_of_mul_le_mul_left _ (show 0 < H^2 by exact pow_pos hh _)
  calc
    _ = H^3 * (2*(strip n * middle n) / 2^fine n) := by unfold H; ring
    _ ≤ 2^fine n * (2*(strip n * middle n) / 2^fine n) :=
        Nat.mul_le_mul_right _ (fine_scale n).1
    _ ≤ 2*(strip n * middle n) := Nat.mul_div_le _ _
    _ ≤ 2*((4*g) * (8 * H^2 * R)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul he (strip_scale n))
    _ = _ := by unfold H R g; ring

lemma rough_cost (n : ℕ) :
    scale n * tax (rough n) (2^n) ≤ 64 * rectangle n + scale n := by
  have hh := scale_pos n
  have he : scale n ^ 5 ≤ 2^rough n := by
    unfold scale rough
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [tax,Nat.mul_add,mul_one]
  refine Nat.add_le_add_right ?_ _
  apply le_of_mul_le_mul_left _ (show 0 < scale n ^ 4 by positivity)
  calc
    _ = scale n ^ 5 * (2*2^n / 2^rough n) := by ring
    _ ≤ 2^rough n * (2*2^n / 2^rough n) := Nat.mul_le_mul_right _ he
    _ ≤ 2*2^n := Nat.mul_div_le _ _
    _ ≤ 2*(2*(n+1)*rectangle n) := Nat.mul_le_mul_left _ (volume_scale n)
    _ ≤ 2*(2*(16*scale n^4)*rectangle n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (scale_bounds n).2))
    _ = _ := by ring

lemma fine_cutoff (n : ℕ) :
    threshold (fine n) ≤ 4 * digits n * scale n ^ 3 := by
  have h : fine n + 1 ≤ digits n := by unfold fine digits; omega
  exact (Nat.mul_le_mul h (fine_scale n).2).trans_eq (by ring)

lemma capacity_cost (n : ℕ) (h : 32 * digits n ≤ scale n) :
    scale n * capacity n ≤ (scale n + 32 * digits n) * rectangle n := by
  let H := scale n
  let g := digits n
  let d := threshold (fine n)
  let m := (half n).card + 1
  have hm : H^4 ≤ 2*m := (scale_bounds n).1.trans (by unfold m; rw [half_card]; omega)
  have hd : 4 * d ≤ m := by
    have he : 2 * (4*d) ≤ H^4 := by
      calc
        _ ≤ 2*(4*(4*g*H^3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (fine_cutoff n))
        _ = (32*g)*H^3 := by ring
        _ ≤ H*H^3 := Nat.mul_le_mul_right _ h
        _ = _ := by ring
    omega
  have hp : 2*d < m := by unfold m at *; omega
  have hh : (H+32*g)*(2*d) ≤ 32*g*m := by
    calc
      _ ≤ (2*H) * (2*(4*g*H^3)) :=
        Nat.mul_le_mul (by change 32*g ≤ H at h; omega)
          (Nat.mul_le_mul_left _ (fine_cutoff n))
      _ = (16*g)*H^4 := by ring
      _ ≤ (16*g)*(2*m) := Nat.mul_le_mul_left _ hm
      _ = _ := by ring
  have hrat : H*m ≤ (H+32*g)*(m-2*d) := by
    rw [Nat.mul_sub,Nat.add_mul]
    omega
  have heq : capacity n = (m * rectangle n) / (m-2*d) := if_pos hp
  rw [heq]
  apply le_of_mul_le_mul_left _ (show 0 < m-2*d by omega)
  calc
    _ = H * ((m-2*d)* (m * rectangle n / (m-2*d))) := by unfold H; ring
    _ ≤ H * (m * rectangle n) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = H*m * rectangle n := by ring
    _ ≤ (H+32*g)*(m-2*d)*rectangle n := Nat.mul_le_mul_right _ hrat
    _ = _ := by unfold H g; ring

/-- Let g be the bit length of n+1 and H = 2^floor((g−1)/4).
As soon as H ≥ 32g, the main term of the exponent is bounded by two
thirds of the balanced rectangle, with an explicit relative error term. -/
theorem comparison (n : ℕ) (h : 32 * digits n ≤ scale n) :
    3 * scale n * exponent n ≤
      (2 * scale n + 448 * digits n) * rectangle n + 8 * scale n := by
  have ht : 3 * tableBits (capacity n) ≤ 2 * capacity n + 2 := by unfold tableBits; omega
  have hh : rectangle n ≤ digits n * rectangle n :=
    Nat.le_mul_of_pos_left _ (by unfold digits; omega)
  unfold exponent
  linarith only [Nat.mul_le_mul_left (scale n) ht,hh,capacity_cost n h,fine_cost n,rough_cost n]

lemma scale_gap (n k : ℕ) (h : 2^(8*k+80) ≤ n+1) :
    448 * digits n * 2^k ≤ scale n := by
  have aux (j : ℕ) : 1792 * (2*j+21) ≤ 2^(j+20) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show j+1+20 = j+20+1 by omega,pow_succ]
      omega
  let t := Nat.log 2 (n+1) / 4
  have ht : 8*k+80 ≤ Nat.log 2 (n+1) := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h
  let j := t - k - 20
  have he : t = k+(j+20) := by unfold j t; omega
  have hd : digits n ≤ 4 * (2*j+21) := by unfold digits j t; omega
  calc
    _ ≤ 448 * (4 * (2*j+21)) * 2^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
    _ = 1792 * (2*j+21) * 2^k := by ring
    _ ≤ 2^(j+20) * 2^k := Nat.mul_le_mul_right _ (aux j)
    _ = 2^t := by rw [he,pow_add _ k,mul_comm]

/-- An effective two-thirds exponent bound with geometric precision.
This compares the finite ledger to the product of two middle ranks. -/
theorem geometric (n k : ℕ) (h : 2^(8*k+80) ≤ n+1) :
    3 * 2^k * exponent n ≤ (2 * 2^k + 1) * rectangle n + 8 * 2^k := by
  have hg := scale_gap n k h
  have h1 := Nat.le_mul_of_pos_right (448 * digits n) (by positivity : 0 < 2^k)
  have hc := comparison n (by omega)
  apply le_of_mul_le_mul_left _ (scale_pos n)
  linarith only [Nat.mul_le_mul_left (2^k) hc,Nat.mul_le_mul_right (rectangle n) hg]

end RankFlow

/- ## Finite matrix expression -/
namespace RankFlow
open Finset
variable {n : ℕ}

/-- At most two successors per row, with multiplicity. -/
def transition (n d : ℕ) : Matrix (Zone n) (Zone n) ℕ :=
  fun u v => if h : (pivots d u).Nonempty then
    (if u \ high u (pivot h) = v then 1 else 0) +
    (if u \ low u (pivot h) = v then 1 else 0)
  else if u = v then 1 else 0

lemma fixed {d : ℕ} {u : Zone n} (h : ¬(pivots d u).Nonempty) (w : Zone n → ℕ) (t : ℕ) :
    split d w t u = w u := by
  cases t <;> simp [split,h]

lemma matrix_split (d : ℕ) (w : Zone n → ℕ) (t : ℕ) (u : Zone n) :
    ((transition n d)^t).mulVec w u = split d w t u := by
  induction t generalizing u with
  | zero => rw [pow_zero,Matrix.one_mulVec,split]
  | succ t ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,Matrix.mulVec,dotProduct,split]
    by_cases h : (pivots d u).Nonempty
    · simp [transition,h,add_mul,sum_add_distrib,ih]
    · simp [transition,h,ih,fixed h]

lemma stable (d : ℕ) (w : Zone n → ℕ) (t r : ℕ) (u : Zone n)
    (ht : u.card ≤ t) (hr : u.card ≤ r) :
    split d w t u = split d w r u := by
  induction t generalizing r u with
  | zero =>
    have h : ¬(pivots d u).Nonempty := fun hh => by
      have := card_pos.mpr ⟨_,(pivot_spec hh).1⟩
      omega
    rw [fixed h,fixed h]
  | succ t ih =>
    by_cases h : (pivots d u).Nonempty
    · have := decrease (pivot_spec h).1
      cases r with
      | zero => omega
      | succ r =>
        simp only [split, dif_pos h]
        rw [ih r _ (by omega) (by omega),ih r _ (by omega) (by omega)]
    · rw [fixed h,fixed h]

def expression (n : ℕ) :=
  ((transition n (threshold (rough n)))^(2^n : ℕ)).mulVec
    (((transition n (threshold (fine n)))^(2^n : ℕ)).mulVec (kernel (half n))) univ

theorem expression_eq (n : ℕ) : expression n = fast n := by
  have hfun : ((transition n (threshold (fine n)))^(2^n : ℕ)).mulVec (kernel (half n)) =
      fun u => split (threshold (fine n)) (kernel (half n)) u.card u := by
    funext u
    rw [matrix_split]
    exact stable _ _ _ _ u (by simpa [Vertex] using card_le_univ u) le_rfl
  rw [expression,hfun,matrix_split]
  rfl

theorem expression_sparse (n : ℕ) : expression n = sparseValue n :=
  (expression_eq n).trans (sparseValue_eq n).symm

end RankFlow

def OMA.answer : ℕ → ℕ := RankFlow.expression

theorem OMA.solution : DedekindNumber.M_eq.answer = OMA.answer →
    type_of% @DedekindNumber.M_eq := by
  intro h
  rw [h]
  funext n
  exact (RankFlow.correct n).trans (RankFlow.expression_eq n).symm
