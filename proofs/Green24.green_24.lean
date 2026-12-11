import FormalConjectures.GreensOpenProblems.«24»

/-!
# A finite formula for the exact number of affine copies of {0,1,3}

Start with the zero vector and n-1 unit vectors. For every ordered triple
of labels whose residual is nonzero, eliminate the first nonzero coordinate
of the residual by an integer pivot. Discard tables with repeated rows.
Take all the zero patterns reached in at most n-2 steps.

In fact this computes all labelled incidence patterns realizable in the
integers. At most n³ branches per pivot suffice, regardless of the diameter
of the integer set. Each pivot removes a coordinate. The proof in the
opposite direction simultaneously separates finitely many nonzero residuals
by a single integral linear functional.

The formula is exact for every n. It makes no claim about the distinct
asymptotic problem of evaluating the limiting density.
-/

namespace AffineTriples
open Finset

abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev Table (n : ℕ) := Fin n → Vec n
abbrev Trip (n : ℕ) := Fin n × Fin n × Fin n

variable {n : ℕ}

def seed (n : ℕ) : Table n :=
  fun i c => if i = c ∧ c.val ≠ 0 then 1 else 0

def residual (M : Table n) (t : Trip n) : Vec n :=
  fun c => M t.1 c + 3 * (M t.2.1 c - M t.1 c) - M t.2.2 c

def support (v : Vec n) : Finset (Fin n) :=
  univ.filter fun c => v c ≠ 0

def pivot (M : Table n) (r : Vec n) (c : Fin n) : Table n :=
  fun i j => r c * M i j - M i c * r j

def cut (M : Table n) (t : Trip n) : Table n :=
  let r := residual M t
  if h : (support r).Nonempty then pivot M r ((support r).min' h) else M

def zeros (M : Table n) : Finset (Trip n) :=
  univ.filter fun t => residual M t = 0

def branches (M : Table n) : Finset (Trip n) :=
  univ.filter fun t => residual M t ≠ 0 ∧ Function.Injective (cut M t)

def patterns (M : Table n) : ℕ → Finset (Finset (Trip n))
  | 0 => {zeros M}
  | d+1 => insert (zeros M) ((branches M).biUnion fun t => patterns (cut M t) d)

def score (S : Finset (Trip n)) : ℕ :=
  (S.filter fun t => t.1 ≠ t.2.1).card

def active (M : Table n) : Finset (Fin n) :=
  univ.filter fun c => ∃ i, M i c ≠ 0

lemma support_nonempty {v : Vec n} (h : v ≠ 0) : (support v).Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

lemma cut_eq {M : Table n} {t : Trip n} (h : residual M t ≠ 0) :
    ∃ c, residual M t c ≠ 0 ∧ cut M t = pivot M (residual M t) c := by
  let s := support (residual M t)
  have hs : s.Nonempty := support_nonempty h
  refine ⟨s.min' hs, (mem_filter.mp (s.min'_mem hs)).2, ?_⟩
  simp only [cut, dif_pos (support_nonempty h)]
  rfl

lemma cut_decreases {M : Table n} {t : Trip n} (h : residual M t ≠ 0) :
    (active (cut M t)).card < (active M).card := by
  obtain ⟨c, hc, he⟩ := cut_eq h
  rw [he]
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi⟩ := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra! hh
    exact hi (by simp [pivot, residual, hh])
  · intro hsub
    have hc' : c ∈ active M := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra! hh
      exact hc (by simp [residual, hh])
    obtain ⟨i, hi⟩ := (mem_filter.mp (hsub hc')).2
    exact hi (by simp [pivot, mul_comm])

lemma seed_inj (n : ℕ) : Function.Injective (seed n) := by
  intro i j h
  by_contra hij
  have hi := congrFun h i
  have hj := congrFun h j
  simp [seed, hij, Ne.symm hij] at hi hj
  omega

lemma seed_bound (n : ℕ) : (active (seed n)).card ≤ (n - 2) + 1 := by
  by_cases hn : 0 < n
  · let z : Fin n := ⟨0, hn⟩
    have hs : active (seed n) ⊆ univ.erase z := by
      intro c hc
      obtain ⟨i, hi⟩ := (mem_filter.mp hc).2
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      simp [seed, z] at hi
    have h := card_le_card hs
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
    omega
  · have h := card_le_univ (active (seed n))
    rw [Fintype.card_fin] at h
    omega

lemma active_pos {M : Table n} (hM : Function.Injective M) {i j : Fin n} (h : i ≠ j) :
    0 < (active M).card := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp (hM.ne h)
  refine card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  by_contra! hh
  exact hc ((hh i).trans (hh j).symm)

def dot (w r : Vec n) : ℤ := ∑ i, w i * r i

lemma dot_pivot (w : Vec n) (M : Table n) (r : Vec n) (c i : Fin n) :
    dot w (pivot M r c i) = r c * dot w (M i) - M i c * dot w r := by
  simp only [dot, pivot, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intros
  ring

lemma dot_residual (w : Vec n) (M : Table n) (t : Trip n) :
    dot w (residual M t) =
      dot w (M t.1) + 3 * (dot w (M t.2.1) - dot w (M t.1)) - dot w (M t.2.2) := by
  simp only [dot, residual, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

lemma dot_separate (S : Finset (Vec n)) :
    ∃ w : Vec n, ∀ r ∈ S, r ≠ 0 → dot w r ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert v S hv ih =>
    obtain ⟨w, hw⟩ := ih
    by_cases h : v = 0 ∨ dot w v ≠ 0
    · refine ⟨w, ?_⟩
      intro r hr hne
      rcases mem_insert.mp hr with rfl | hr
      · exact h.resolve_left hne
      · exact hw r hr hne
    push Not at h
    obtain ⟨c, hc⟩ := Function.ne_iff.mp h.1
    let B : ℕ := (∑ r ∈ S, (r c).natAbs) + 1
    let u : Vec n := fun i => (B : ℤ) * w i + if c = i then 1 else 0
    have hu (r : Vec n) : dot u r = (B : ℤ) * dot w r + r c := by
      simp only [dot, u, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, ite_mul, one_mul,
        zero_mul, sum_ite_eq, mem_univ, if_true]
    refine ⟨u, ?_⟩
    intro r hr hne
    rw [hu]
    rcases mem_insert.mp hr with rfl | hr
    · simpa [h.2] using hc
    intro he
    have hl : (r c).natAbs < B := Nat.lt_succ_of_le
      (single_le_sum (f := fun s => (s c).natAbs) (fun _ _ => Nat.zero_le _) hr)
    have hge : B ≤ B * (dot w r).natAbs :=
      Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (hw r hr hne))
    have hab := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left he)
    rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at hab
    omega

def incidence (x : Fin n → ℤ) : Finset (Trip n) :=
  univ.filter fun t => x t.1 + 3 * (x t.2.1 - x t.1) = x t.2.2

lemma mem_incidence {x : Fin n → ℤ} {t : Trip n} :
    t ∈ incidence x ↔ x t.1 + 3 * (x t.2.1 - x t.1) = x t.2.2 := by
  simp [incidence]

lemma mem_zeros {M : Table n} {t : Trip n} :
    t ∈ zeros M ↔ residual M t = 0 := by
  simp [zeros]

lemma realize {M : Table n} (hM : Function.Injective M) :
    ∃ x : Fin n → ℤ, Function.Injective x ∧ incidence x = zeros M := by
  obtain ⟨w, hw⟩ := dot_separate (univ.image (residual M))
  let x : Fin n → ℤ := fun i => dot w (M i)
  have he : incidence x = zeros M := by
    ext t
    rw [mem_incidence, mem_zeros, ← sub_eq_zero]
    change dot w (M t.1) + 3 * (dot w (M t.2.1) - dot w (M t.1)) - dot w (M t.2.2) = 0 ↔ _
    rw [← dot_residual]
    exact ⟨fun h => by_contra fun hr => hw _ (mem_image_of_mem _ (mem_univ t)) hr h,
      fun h => by simp [h, dot]⟩
  refine ⟨x, ?_, he⟩
  intro i j hij
  have h : (i, i, j) ∈ incidence x := mem_incidence.mpr (by simpa using hij)
  rw [he, mem_zeros] at h
  apply hM
  ext c
  simpa [residual, sub_eq_zero] using congrFun h c

lemma patterns_realize {M : Table n} (hM : Function.Injective M)
    {d : ℕ} {S : Finset (Trip n)} (hS : S ∈ patterns M d) :
    ∃ x : Fin n → ℤ, Function.Injective x ∧ incidence x = S := by
  induction d generalizing M with
  | zero =>
    rw [patterns, mem_singleton] at hS
    exact hS.symm ▸ realize hM
  | succ d ih =>
    rw [patterns, mem_insert] at hS
    rcases hS with rfl | hS
    · exact realize hM
    obtain ⟨t, ht, h⟩ := mem_biUnion.mp hS
    exact ih (mem_filter.mp ht).2.2 h

def Represents (M : Table n) (x : Fin n → ℤ) : Prop :=
  ∃ (w : Vec n) (D b : ℤ), D ≠ 0 ∧ ∀ i, dot w (M i) = D * x i + b

lemma represents_seed (x : Fin n → ℤ) : Represents (seed n) x := by
  let a := if hn : 0 < n then x ⟨0, hn⟩ else 0
  refine ⟨fun i => x i - a, 1, -a, by decide, ?_⟩
  intro i
  have e (c : Fin n) : (x c - a) * seed n i c = if i = c then x c - a else 0 := by
    by_cases h : c.val = 0
    · have hn : 0 < n := by omega
      have hc : c = ⟨0, hn⟩ := Fin.ext h
      simp [seed, hc, a, hn]
    · simp [seed, h]
  simp only [dot, e, sum_ite_eq, mem_univ, if_true, one_mul]
  exact sub_eq_add_neg _ _

lemma Represents.inj {M : Table n} {x : Fin n → ℤ} (h : Represents M x)
    (hx : Function.Injective x) : Function.Injective M := by
  obtain ⟨w, D, b, hD, hw⟩ := h
  intro i j hij
  have eq := congrArg (dot w) hij
  rw [hw, hw] at eq
  exact hx (mul_left_cancel₀ hD (add_right_cancel eq))

lemma Represents.dot_eq {M : Table n} {x : Fin n → ℤ} {w : Vec n} {D b : ℤ}
    (hw : ∀ i, dot w (M i) = D * x i + b) (t : Trip n) :
    dot w (residual M t) = D * (x t.1 + 3 * (x t.2.1 - x t.1) - x t.2.2) := by
  rw [dot_residual, hw, hw, hw]
  ring

lemma Represents.subset {M : Table n} {x : Fin n → ℤ}
    (h : Represents M x) : zeros M ⊆ incidence x := by
  obtain ⟨w, D, b, hD, hw⟩ := h
  intro t ht
  have he := Represents.dot_eq hw t
  rw [mem_zeros.mp ht] at he
  have e : D * (x t.1 + 3 * (x t.2.1 - x t.1) - x t.2.2) = 0 := by
    simpa [dot] using he.symm
  exact mem_incidence.mpr (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hD))

lemma Represents.cut_of_mem {M : Table n} {x : Fin n → ℤ} {t : Trip n}
    (h : Represents M x) (ht : t ∈ incidence x) (hr : residual M t ≠ 0) :
    Represents (cut M t) x := by
  obtain ⟨w, D, b, hD, hw⟩ := h
  obtain ⟨c, hc, e⟩ := cut_eq hr
  have he := Represents.dot_eq hw t
  rw [mem_incidence.mp ht, sub_self, mul_zero] at he
  refine ⟨w, residual M t c * D, residual M t c * b, mul_ne_zero hc hD, ?_⟩
  intro i
  rw [e, dot_pivot, hw, he]
  ring

lemma mem_patterns_self (M : Table n) (d : ℕ) : zeros M ∈ patterns M d := by
  cases d <;> simp [patterns]

lemma patterns_complete {M : Table n} {x : Fin n → ℤ} (hx : Function.Injective x)
    (h : Represents M x) {d : ℕ} (hd : (active M).card ≤ d + 1) :
    incidence x ∈ patterns M d := by
  by_cases he : incidence x ⊆ zeros M
  · rw [Subset.antisymm he h.subset]
    exact mem_patterns_self _ _
  obtain ⟨t, ht, hn⟩ := not_subset.mp he
  have hr : residual M t ≠ 0 := fun e => hn (mem_zeros.mpr e)
  have hij : t.1 ≠ t.2.1 := by
    intro e
    have ehk := mem_incidence.mp ht
    rw [e, sub_self, mul_zero, add_zero] at ehk
    have hek := hx ehk
    exact hr (by ext c; simp [residual, e, hek])
  have hcut := h.cut_of_mem ht hr
  have hcinj := hcut.inj hx
  have hp := active_pos hcinj hij
  have hl := cut_decreases hr
  cases d with
  | zero => omega
  | succ d =>
    rw [patterns, mem_insert]
    exact Or.inr (mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, hr, hcinj⟩,
      patterns_complete hx hcut (by omega)⟩)
termination_by d

theorem patterns_exact (S : Finset (Trip n)) :
    S ∈ patterns (seed n) (n - 2) ↔
      ∃ x : Fin n → ℤ, Function.Injective x ∧ incidence x = S := by
  refine ⟨patterns_realize (seed_inj n), ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact patterns_complete hx (represents_seed x) (seed_bound n)

def copies (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun (x, y) => x ≠ y ∧ x + 3 * (y - x) ∈ A)

def integerSet (x : Fin n → ℤ) : Finset ℤ := univ.image x

lemma score_eq {x : Fin n → ℤ} (hx : Function.Injective x) :
    score (incidence x) = (copies (integerSet x)).card := by
  refine card_bij (fun t _ => (x t.1, x t.2.1)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht, hij⟩ := mem_filter.mp ht
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩,
      hx.ne hij, ?_⟩
    rw [mem_incidence.mp ht]
    exact mem_image_of_mem _ (mem_univ _)
  · rintro ⟨i,j,k⟩ h₁ ⟨i',j',k'⟩ h₂ h
    have h₁ := mem_incidence.mp (mem_filter.mp h₁).1
    have h₂ := mem_incidence.mp (mem_filter.mp h₂).1
    obtain ⟨hi,hj⟩ := Prod.mk.inj h
    have ei : i = i' := hx hi
    have ej : j = j' := hx hj
    subst i' j'
    have ek : k = k' := hx (h₁.symm.trans h₂)
    rw [ek]
  · rintro ⟨a,b⟩ h
    obtain ⟨hab, hne, mem⟩ := mem_filter.mp h
    obtain ⟨i, _, hi⟩ := mem_image.mp (mem_product.mp hab).1
    obtain ⟨j, _, hj⟩ := mem_image.mp (mem_product.mp hab).2
    obtain ⟨k, _, hk⟩ := mem_image.mp mem
    refine ⟨(i,j,k), mem_filter.mpr ⟨mem_incidence.mpr ?_, ?_⟩, ?_⟩
    · exact (by rw [hk]; change x i + 3 * (x j - x i) = _; rw [hi, hj])
    · intro e
      exact hne (hi.symm.trans ((congrArg x e).trans hj))
    · exact Prod.ext hi hj

lemma enumerate {A : Finset ℤ} (h : A.card = n) :
    ∃ x : Fin n → ℤ, Function.Injective x ∧ integerSet x = A := by
  let e : A ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using h)
  refine ⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact (e.symm i).property
  · intro hy
    exact mem_image.mpr ⟨e ⟨y, hy⟩, mem_univ _, by simp⟩

end AffineTriples

open AffineTriples Finset

/-- Count the thresholds exceeded by one of the realizable incidence patterns. -/
def OMA.answer (n : ℕ) : ℕ :=
  ((patterns (seed n) (n - 2)).biUnion fun S => range (score S)).card

theorem OMA.solution : Green24.green_24.answer = OMA.answer → type_of% @Green24.green_24 := by
  intro h
  rw [h]
  intro n
  let K := { k : ℕ | ∃ A : Finset ℤ, A.card = n ∧ k = (copies A).card }
  have hK : K.Nonempty := by
    let A := (range n).image Int.ofNat
    exact ⟨(copies A).card, A, by simp [A, card_image_of_injective _ Int.ofNat_injective], rfl⟩
  have hb : BddAbove K := by
    refine ⟨n * n, ?_⟩
    rintro k ⟨A, hA, rfl⟩
    exact (card_filter_le _ _).trans_eq (by rw [card_product, hA])
  have he : (patterns (seed n) (n - 2)).biUnion (fun S => range (score S)) =
      range (sSup K) := by
    ext k
    rw [mem_range, mem_biUnion]
    constructor
    · rintro ⟨S, hS, hk⟩
      obtain ⟨x, hx, rfl⟩ := (patterns_exact S).mp hS
      refine (mem_range.mp hk).trans_le (le_csSup hb ?_)
      exact ⟨integerSet x, by simp [integerSet, card_image_of_injective _ hx], score_eq hx⟩
    · intro hk
      obtain ⟨A, hA, ha⟩ := Nat.sSup_mem hK hb
      obtain ⟨x, hx, rfl⟩ := enumerate hA
      refine ⟨incidence x, (patterns_exact _).mpr ⟨x, hx, rfl⟩, mem_range.mpr ?_⟩
      rwa [score_eq hx, ← ha]
  change sSup K = OMA.answer n
  rw [OMA.answer, he, card_range]
