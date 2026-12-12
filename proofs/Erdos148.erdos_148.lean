import FormalConjectures.ErdosProblems.«148»
import Mathlib

/-!
# A two-table formula for the number of unit partitions

The final two terms have a particularly skewed search space. For a positive
reduced residual p/q, use the class -q modulo p in a short interval of the
divisors of q². The divisor identity also occurs in the upper bound proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos148.erdos_148.variants.upper_bound.lean#L621-L680 (via LTS Wiki)

We count this class without walking the divisor lattice. Split the prime power
coordinates greedily until one crosses the square-root threshold. Within
that coordinate use quotient and remainder to get two product tables, even
if the denominator has only one prime factor. For each row only two prefix
ranks in one residue bucket are needed. The size bound concerns the number
of entries and queries, given the prime factorizations.
-/

open Finset Filter

namespace UnitRanks

def mass (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (n.factorization p + 1)

lemma mass_eq {n : ℕ} (hn : 0 < n) : mass n = n.divisors.card :=
  (Nat.card_divisors hn.ne').symm

lemma mass_pos {n : ℕ} (hn : 0 < n) : 0 < mass n := by
  rw [mass_eq hn, card_pos]
  exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩⟩

lemma mass_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    mass (a*b) = mass a * mass b := by
  rw [mass_eq (Nat.mul_pos ha hb), mass_eq ha, mass_eq hb, hc.card_divisors_mul]

lemma mass_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : mass (p^e) = e + 1 := by
  rw [mass_eq (pow_pos hp.pos _), Nat.divisors_prime_pow hp, card_map, card_range]

lemma mul_axes {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    let g : ℕ × ℕ → ℕ := fun z ↦ z.1 * z.2
    Set.InjOn g ↑(a.divisors ×ˢ b.divisors) ∧
      (a.divisors ×ˢ b.divisors).image g = (a*b).divisors := by
  let g : ℕ × ℕ → ℕ := fun z ↦ z.1 * z.2
  have inj : Set.InjOn g ↑(a.divisors ×ˢ b.divisors) := by
    rintro ⟨d,w⟩ h ⟨d',w'⟩ h' he
    obtain ⟨hd,hw⟩ := mem_product.mp h
    obtain ⟨hd',hw'⟩ := mem_product.mp h'
    change d*w = d'*w' at he
    have h₁ := hc.of_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hw')
    have h₂ := hc.of_dvd (Nat.dvd_of_mem_divisors hd') (Nat.dvd_of_mem_divisors hw)
    have hdd : d = d' := dvd_antisymm
      (h₁.dvd_of_dvd_mul_right (he ▸ dvd_mul_right d w : d ∣ d'*w'))
      (h₂.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right d' w' : d' ∣ d*w))
    subst d'
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hd) he)
  have him : (a.divisors ×ˢ b.divisors).image g = (a*b).divisors := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨⟨d,w⟩, h, rfl⟩ := mem_image.mp hz
      obtain ⟨hd, hw⟩ := mem_product.mp h
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hd)
        (Nat.dvd_of_mem_divisors hw), (Nat.mul_pos ha hb).ne'⟩
    · rw [card_image_of_injOn inj, card_product, hc.card_divisors_mul]
  exact ⟨inj,him⟩

lemma mul_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (f : ℕ → ℕ) :
    ∑ z ∈ (a*b).divisors, f z = ∑ d ∈ a.divisors, ∑ w ∈ b.divisors, f (d*w) := by
  obtain ⟨inj,him⟩ := mul_axes ha hb hc
  rw [← him, sum_image inj, sum_product]

/-- List the (smaller) axes from their prime exponents. -/
def expand : ℕ → ℕ → Finset ℕ
  | 0, _ => {1}
  | k+1, n =>
    if n = 1 then {1} else
    let p := n.minFac
    let e := n.factorization p
    ((range (e+1)) ×ˢ expand k (n/p^e)).image fun z ↦ p^z.1*z.2

def axis (n : ℕ) := if n = 0 then (∅ : Finset ℕ) else expand n n

lemma expand_eq (k n : ℕ) (hf : n ≤ k+1) (hn : 0 < n) : expand k n = n.divisors := by
  induction k generalizing n with
  | zero =>
    have : n = 1 := by omega
    rw [this, expand, Nat.divisors_one]
  | succ k ih =>
    rw [expand]
    split
    · subst n
      exact Nat.divisors_one.symm
    next hne =>
      let p := n.minFac
      let e := n.factorization p
      let b := n/p^e
      have hp : p.Prime := Nat.minFac_prime hne
      have he : 0 < e := hp.factorization_pos_of_dvd hn.ne' (Nat.minFac_dvd n)
      have hb : 0 < b := Nat.ordCompl_pos p hn.ne'
      have hlt : b < n := Nat.div_lt_self hn (Nat.one_lt_pow he.ne' hp.one_lt)
      have hbn : p^e*b = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hcp : (p^e).Coprime b := (Nat.coprime_ordCompl hp hn.ne').pow_left _
      change ((range (e+1)) ×ˢ expand k b).image (fun z ↦ p^z.1*z.2) = _
      rw [ih b (by omega) hb]
      have him := (mul_axes (pow_pos hp.pos e) hb hcp).2
      rw [hbn, Nat.divisors_prime_pow hp] at him
      rw [← him]
      ext d
      simp only [mem_image, mem_product, Finset.mem_map, Prod.exists]
      constructor
      · rintro ⟨i,w,⟨hi,hw⟩,rfl⟩
        exact ⟨p^i,w,⟨⟨i,hi,rfl⟩,hw⟩,rfl⟩
      · rintro ⟨_,w,⟨⟨i,hi,rfl⟩,hw⟩,rfl⟩
        exact ⟨i,w,⟨hi,hw⟩,rfl⟩

lemma axis_eq (n : ℕ) : axis n = n.divisors := by
  unfold axis
  split
  · subst n
    simp
  · exact expand_eq n n (by omega) (by omega)


/-- Each row carries a divisor of a and the low digit of an exponent.
Each column carries a divisor of b and the high digit. -/
structure Grid where
  a : ℕ
  b : ℕ
  p : ℕ
  width : ℕ
  offset : ℕ
  stride : ℕ
  height : ℕ

def Grid.rows (G : Grid) := axis G.a ×ˢ range G.width
def Grid.cols (G : Grid) := axis G.b ×ˢ range G.height
def Grid.row (G : Grid) (z : ℕ × ℕ) := z.1 * G.p ^ z.2
def Grid.col (G : Grid) (z : ℕ × ℕ) := G.p ^ (G.offset + G.stride * z.2) * z.1
def Grid.fold (G : Grid) (f : ℕ → ℕ) :=
  ∑ u ∈ G.rows, ∑ v ∈ G.cols, f (G.row u * G.col v)
def Grid.small (G : Grid) (R : ℕ) := G.rows.card ≤ R ∧ G.cols.card ≤ 2*R

lemma small_iff (G : Grid) (R : ℕ) (ha : 0 < G.a) (hb : 0 < G.b) :
    G.small R ↔ mass G.a * G.width ≤ R ∧ mass G.b * G.height ≤ 2*R := by
  simp only [Grid.small, Grid.rows, Grid.cols, axis_eq, card_product, card_range, mass_eq ha, mass_eq hb]

lemma grid_fold (G : Grid) (f : ℕ → ℕ) :
    G.fold f = ∑ d ∈ G.a.divisors, ∑ w ∈ G.b.divisors, ∑ j ∈ range G.height,
      ∑ i ∈ range G.width, f (d * (G.p ^ (G.offset + G.stride*j+i) * w)) := by
  unfold Grid.fold Grid.rows Grid.cols
  rw [axis_eq, axis_eq, sum_product]
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [sum_product]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  simp only [Grid.row, Grid.col, pow_add]
  congr 1
  ring

lemma split_range (f : ℕ → ℕ) (s h : ℕ) :
    ∑ i ∈ range s, f i =
      (∑ j ∈ range (s/h), ∑ i ∈ range h, f (h*j+i)) +
        ∑ i ∈ range (s%h), f (h*(s/h)+i) := by
  have aux (k : ℕ) : ∑ i ∈ range (h*k), f i =
      ∑ j ∈ range k, ∑ i ∈ range h, f (h*j+i) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
  rw [← aux, ← sum_range_add, Nat.div_add_mod]

abbrev Tables := Grid × Grid

def plain (a b : ℕ) : Tables := (⟨a,b,1,1,0,1,1⟩, ⟨1,1,1,0,0,0,0⟩)
def cut (a b p s h : ℕ) : Tables :=
  (⟨a,b,p,h,0,h,s/h⟩, ⟨a,b,p,s%h,h*(s/h),0,1⟩)

lemma cut_fold (a b p s h : ℕ) (f : ℕ → ℕ) :
    (cut a b p s h).1.fold f + (cut a b p s h).2.fold f =
      ∑ d ∈ a.divisors, ∑ w ∈ b.divisors, ∑ i ∈ range s, f (d*(p^i*w)) := by
  rw [grid_fold, grid_fold]
  simp only [cut, zero_add, zero_mul, add_zero, sum_range_one]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun w _ ↦ ?_
  exact (split_range (fun i ↦ f (d*(p^i*w))) s h).symm

lemma cut_sizes {A B s R : ℕ} (ha : 0 < A) (har : A ≤ R) (hover : R < A*s)
    (htot : A*s*B ≤ R*R) :
    (A*(R/A) ≤ R ∧ B*(s/(R/A)) ≤ 2*R) ∧ (A*(s%(R/A)) ≤ R ∧ B*1 ≤ 2*R) := by
  let h := R/A
  have hr : 0 < R := lt_of_lt_of_le ha har
  have hp : 0 < h := Nat.div_pos har ha
  have hh : A*h ≤ R := Nat.mul_div_le R A
  have hd : R ≤ 2*(A*h) := calc
    R ≤ A*(h+1) := (Nat.lt_mul_div_succ R ha).le
    _ ≤ A*(h+h) := Nat.mul_le_mul_left A (by omega)
    _ = 2*(A*h) := by ring
  have hB : B ≤ R := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right B hover.le).trans htot) hr
  refine ⟨⟨hh, ?_⟩, (Nat.mul_le_mul_left A (Nat.mod_lt s hp).le).trans hh, by omega⟩
  apply Nat.le_of_mul_le_mul_left _ hr
  calc
    R*(B*(s/h)) ≤ 2*(A*h)*(B*(s/h)) := Nat.mul_le_mul_right _ hd
    _ = 2*(A*(h*(s/h))*B) := by ring
    _ ≤ 2*(A*s*B) := by gcongr; exact Nat.mul_div_le s h
    _ ≤ 2*(R*R) := Nat.mul_le_mul_left _ htot
    _ = R*(2*R) := by ring

def build (R : ℕ) : ℕ → ℕ → ℕ → Tables
  | 0, a, n => plain a n
  | k+1, a, n =>
    if n = 1 then plain a n else
    let p := n.minFac
    let e := n.factorization p
    let b := n/p^e
    if mass a * (e+1) ≤ R then build R k (a*p^e) b
    else cut a b p (e+1) (R/mass a)

def Good (R n : ℕ) (T : Tables) : Prop :=
  T.1.small R ∧ T.2.small R ∧
  ∀ f : ℕ → ℕ, T.1.fold f + T.2.fold f = ∑ z ∈ n.divisors, f z

lemma plain_good {R a : ℕ} (ha : 0 < a) (har : mass a ≤ R) : Good R (a*1) (plain a 1) := by
  have hr : 0 < R := (mass_pos ha).trans_le har
  have hc : #a.divisors ≤ R := (mass_eq ha) ▸ har
  refine ⟨?_, ?_, fun f ↦ ?_⟩
  · simp [plain, Grid.small, Grid.rows, Grid.cols, axis_eq, hc]
    omega
  · simp [plain, Grid.small, Grid.rows, Grid.cols, axis_eq]
  · simp [plain, grid_fold]

lemma build_good (R k a n : ℕ) (hf : n ≤ k+1) (ha : 0 < a) (hn : 0 < n)
    (hc : a.Coprime n) (har : mass a ≤ R) (htot : mass a * mass n ≤ R*R) :
    Good R (a*n) (build R k a n) := by
  induction k generalizing a n with
  | zero =>
    have : n = 1 := by omega
    subst n
    rw [build]
    exact plain_good ha har
  | succ k ih =>
    rw [build]
    split
    · subst n
      exact plain_good ha har
    next hne =>
      let p := n.minFac
      let e := n.factorization p
      let b := n/p^e
      have hp : p.Prime := Nat.minFac_prime hne
      have he : 0 < e := hp.factorization_pos_of_dvd hn.ne' (Nat.minFac_dvd n)
      have hpow : 0 < p^e := pow_pos hp.pos _
      have hb : 0 < b := Nat.ordCompl_pos p hn.ne'
      have hlt : b < n := Nat.div_lt_self hn (Nat.one_lt_pow he.ne' hp.one_lt)
      have hbn : p^e*b = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hcp : (p^e).Coprime b := (Nat.coprime_ordCompl hp hn.ne').pow_left _
      have hap : a.Coprime (p^e) := hc.of_dvd_right (Nat.ordProj_dvd n p)
      have hab : a.Coprime b := hc.of_dvd_right (hbn ▸ dvd_mul_left b (p^e))
      have hmn : mass n = (e+1)*mass b := by
        calc
          mass n = mass (p^e*b) := congrArg mass hbn.symm
          _ = _ := by rw [mass_mul hpow hb hcp, mass_pow hp]
      rw [hmn, ← mul_assoc] at htot
      dsimp only
      split
      next fit =>
        have hm : mass (a*p^e) = mass a * (e+1) := by
          rw [mass_mul ha hpow hap, mass_pow hp]
        have eq : a*p^e*b = a*n := by rw [mul_assoc, hbn]
        rw [← eq]
        exact ih (a*p^e) b (by omega) (Nat.mul_pos ha hpow) hb (hab.mul_left hcp)
          (hm ▸ fit) (hm ▸ htot)
      next overflow =>
        have bound := cut_sizes (mass_pos ha) har (lt_of_not_ge overflow) htot
        refine ⟨(small_iff _ _ ha hb).mpr bound.1, (small_iff _ _ ha hb).mpr bound.2, ?_⟩
        intro f
        rw [cut_fold, mul_sum ha hn hc]
        refine sum_congr rfl fun d _ ↦ ?_
        have step := mul_sum hpow hb hcp (fun z ↦ f (d*z))
        rw [hbn, Nat.sum_divisors_prime_pow hp] at step
        rw [step, sum_comm]

def radius (n : ℕ) := (mass n).sqrt + 1
def layout (n : ℕ) := build (radius n) n 1 n

theorem layout_good {n : ℕ} (hn : 0 < n) : Good (radius n) n (layout n) := by
  have ht : mass n ≤ radius n * radius n := (Nat.lt_succ_sqrt (mass n)).le
  have h1 : mass 1 = 1 := by simp [mass]
  have h := build_good (radius n) n 1 n (by omega) (by decide) hn (by simp)
    (by rw [h1]; exact Nat.succ_pos _) (by simpa only [h1, one_mul] using ht)
  rw [one_mul] at h
  exact h

/-- One access per binary digit, with a false sentinel beyond the table. -/
def bisect (P : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | k+1, lo =>
    let mid := lo + 2^k
    bisect P k (if P (mid-1) then mid else lo)

lemma bisect_spec {P : ℕ → Bool} {b : ℕ} (hp : ∀ i, P i = true ↔ i < b)
    (k lo : ℕ) (hl : lo ≤ b) (hu : b < lo + 2^k) : bisect P k lo = b := by
  induction k generalizing lo with
  | zero =>
    rw [pow_zero] at hu
    rw [bisect]
    omega
  | succ k ih =>
    rw [pow_succ] at hu
    rw [bisect]
    have hpos : 0 < 2^k := by positivity
    split <;> rename_i h <;> rw [hp] at h <;> apply ih <;> omega

abbrev Mark := ℕ ×ₗ ℕ
abbrev Key := Mark ×ₗ (ℕ ×ₗ ℕ)

def key (G : Grid) (p : ℕ) (v : ℕ × ℕ) : Key :=
  toLex (toLex (((G.col v : ZMod p)).val, G.col v), toLex v)

def Grid.table (G : Grid) (p : ℕ) : Finset Key := G.cols.image (key G p)

lemma key_inj (G : Grid) (p : ℕ) : Function.Injective (key G p) := by
  intro x y h
  exact toLex_inj.mp (congrArg Prod.snd (toLex_inj.mp h))

lemma table_card (G : Grid) (p : ℕ) : (G.table p).card = G.cols.card :=
  card_image_of_injective _ (key_inj G p)

def test (S : Finset Key) (t : Mark) (i : ℕ) : Bool :=
  if hi : i < S.card then decide ((ofLex (S.orderEmbOfFin rfl ⟨i, hi⟩)).1 ≤ t)
  else false

def rank (S : Finset Key) (t : Mark) := bisect (test S t) (Nat.clog 2 (S.card+1)) 0

lemma rank_spec (S : Finset Key) (t : Mark) :
    rank S t = (S.filter fun k ↦ (ofLex k).1 ≤ t).card := by
  let b := (S.filter fun k ↦ (ofLex k).1 ≤ t).card
  have hb : b ≤ S.card := card_filter_le _ _
  have cutIdx (i : ℕ) : test S t i = true ↔ i < b := by
    unfold test
    split
    next hi =>
      rw [decide_eq_true_eq]
      let j : Fin S.card := ⟨i, hi⟩
      let e := S.orderEmbOfFin (k := S.card) rfl
      let A := univ.filter (fun x : Fin S.card ↦ (ofLex (e x)).1 ≤ t)
      have ha : b = A.card := by
        have him : univ.image e = S := image_orderEmbOfFin_univ S rfl
        change (S.filter _).card = _
        conv => lhs; rw [← him, filter_image, card_image_of_injective _ e.injective]
      change (ofLex (e j)).1 ≤ t ↔ _
      constructor
      · intro h
        have hs : Iic j ⊆ A := by
          intro x hx
          exact mem_filter.mpr ⟨mem_univ _, (Prod.Lex.monotone_fst _ _
            (e.monotone (mem_Iic.mp hx))).trans h⟩
        have hc := card_le_card hs
        rw [Fin.card_Iic] at hc
        exact ha.symm ▸ hc
      · intro h
        by_contra hn
        have hs : A ⊆ Iio j := by
          intro x hx
          exact mem_Iio.mpr (lt_of_not_ge fun hge ↦ hn ((Prod.Lex.monotone_fst _ _
            (e.monotone hge)).trans (mem_filter.mp hx).2))
        have hc := card_le_card hs
        rw [Fin.card_Iio, ← ha] at hc
        exact (not_le.mpr h) hc
    next hi => simp only [Bool.false_eq_true, false_iff]; omega
  exact bisect_spec cutIdx _ _ (Nat.zero_le b) (by
    rw [zero_add]
    exact (Nat.succ_le_succ hb).trans (Nat.le_pow_clog (by decide : 1 < 2) _))

def window (S : Finset Key) (r lo hi : ℕ) :=
  rank S (toLex (r,hi)) - rank S (toLex (r,lo))

lemma window_spec (G : Grid) (p r lo hi : ℕ) :
    window (G.table p) r lo hi =
      (G.cols.filter fun v ↦ (G.col v : ZMod p).val = r ∧ lo < G.col v ∧ G.col v ≤ hi).card := by
  unfold window Grid.table
  rw [rank_spec, rank_spec, filter_image, filter_image,
    card_image_of_injective _ (key_inj G p), card_image_of_injective _ (key_inj G p)]
  by_cases h : lo ≤ hi
  · rw [← card_sdiff_of_subset]
    · apply congrArg Finset.card
      apply Finset.ext
      intro v
      rw [Finset.mem_sdiff]
      simp only [mem_filter, key, ofLex_toLex, Prod.Lex.toLex_le_toLex]
      grind
    · intro v hv
      obtain ⟨hm, hl⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hm, hl.trans (Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, h⟩))⟩
  · rw [Nat.sub_eq_zero_of_le]
    · symm
      rw [card_eq_zero, filter_eq_empty_iff]
      intro v _ hh
      omega
    · apply card_le_card
      intro v hv
      obtain ⟨hm, hl⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hm, hl.trans (Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, le_of_not_ge h⟩))⟩

def residue (p q u : ℕ) : ZMod p := (u : ZMod p)⁻¹ * (-(q : ZMod p))

lemma class_iff {p q u v : ℕ} (h : u.Coprime p) :
    p ∣ u*v + q ↔ (v : ZMod p) = residue p q u := by
  have hu : IsUnit (u : ZMod p) := ⟨ZMod.unitOfCoprime u h, ZMod.coe_unitOfCoprime u h⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ← eq_neg_iff_add_eq_zero]
  unfold residue
  constructor
  · intro he
    rw [← he, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
  · intro he
    rw [he, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]

lemma row_unit {p q u v : ℕ} (hc : p.Coprime q) (hd : p ∣ u*v + q) : u.Coprime p := by
  let g := u.gcd p
  have hgp : g ∣ p := Nat.gcd_dvd_right u p
  have hgu : g ∣ u*v := dvd_mul_of_dvd_left (Nat.gcd_dvd_left u p) _
  have hgq : g ∣ q := (Nat.dvd_add_iff_right hgu).mpr (hgp.trans hd)
  exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hgp hgq : g ∣ 1)

def weight (p q L d : ℕ) : ℕ :=
  if p*L-q < d ∧ d < q ∧ p ∣ d+q then 1 else 0

def ask (S : Finset Key) (p q L u : ℕ) :=
  if 0 < u ∧ u.Coprime p then
    window S (residue p q u).val ((p*L-q)/u) ((q-1)/u)
  else 0

lemma ask_eq (G : Grid) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (L u : ℕ) :
    ask (G.table p) p q L u = ∑ v ∈ G.cols, weight p q L (u*G.col v) := by
  unfold ask weight
  rw [← card_filter]
  split
  next h =>
    let : NeZero p := ⟨hp.ne'⟩
    rw [window_spec]
    apply congrArg Finset.card
    apply filter_congr
    intro v _
    have hend : u * G.col v ≤ q - 1 ↔ u * G.col v < q := by omega
    rw [(ZMod.val_injective p).eq_iff, Nat.div_lt_iff_lt_mul h.1,
      Nat.le_div_iff_mul_le h.1, mul_comm (G.col v) u, class_iff h.2, hend]
    tauto
  next h =>
    symm
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro v _ ⟨hpos, _, hd⟩
    exact h ⟨Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt hpos), row_unit hc hd⟩

def tally (G : Grid) (p q L : ℕ) :=
  let S := G.table p
  ∑ z ∈ G.rows, ask S p q L (G.row z)

def lastTwo (p q L : ℕ) :=
  let T := layout (q^2)
  tally T.1 p q L + tally T.2 p q L

theorem lastTwo_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (L : ℕ) :
    lastTwo p q L = ∑ d ∈ (q^2).divisors, weight p q L d := by
  simp only [lastTwo, tally, ask_eq _ hp hq hc]
  exact (layout_good (pow_pos hq 2)).2.2 (weight p q L)

/-- Across the two tables the total number of entries and the number of
rank queries are each bounded by four times the radius. Each rank uses a
binary search of depth at most ceil(log₂(2R+1)). -/
theorem query_bounds {q : ℕ} (hq : 0 < q) (p : ℕ) :
    let T := layout (q^2)
    let R := Nat.sqrt (q^2).divisors.card + 1
    2 * (T.1.rows.card + T.2.rows.card) ≤ 4*R ∧
    (T.1.table p).card + (T.2.table p).card ≤ 4*R ∧
    (T.1.table p).card ≤ 2*R ∧ (T.2.table p).card ≤ 2*R := by
  have hn := pow_pos hq 2
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,_⟩ := layout_good hn
  simp only [radius, mass_eq hn, table_card] at *
  omega

/- The exact correspondence at a leaf. -/

def Sol (r : ℚ) (L k : ℕ) :=
  {S : Finset ℕ | S.card = k ∧ (∀ x ∈ S, L < x) ∧ ∑ x ∈ S, (1:ℚ) / x = r}

def leaf (p q L : ℕ) :=
  (q^2).divisors.filter fun d ↦ p*L-q < d ∧ d < q ∧ p ∣ d+q

def leftD (p q d : ℕ) := (d+q)/p
def rightD (p q d : ℕ) := (q^2/d+q)/p
def pairD (p q d : ℕ) : Finset ℕ := {leftD p q d, rightD p q d}

lemma rat_pair {p q x y : ℕ} (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    (1:ℚ)/x + 1/y = (p:ℚ)/q ↔ p*x*y = q*(x+y) := by
  have hx' : (x:ℚ) ≠ 0 := by positivity
  have hy' : (y:ℚ) ≠ 0 := by positivity
  have hq' : (q:ℚ) ≠ 0 := by positivity
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast
  field_simp
  constructor <;> intro h <;> linarith

lemma de_iff {p q x y d e : ℕ} (hp : 0 < p) (hd : p*x = d+q) (he : p*y = e+q) :
    p*x*y = q*(x+y) ↔ d*e = q^2 := by
  have hlin : p*x*y = q*(x+y) ↔ d*y = q*x := by
    rw [hd, add_mul, mul_add]
    omega
  rw [hlin, ← Nat.mul_right_inj hp.ne']
  calc
    p * (d*y) = p * (q*x) ↔ d*(p*y) = q*(p*x) := by ring_nf
    _ ↔ d*e = q^2 := by rw [he, hd, mul_add, mul_add, pow_two, mul_comm q d]; omega

lemma decode {p q L d : ℕ} (hp : 0 < p) (hc : p.Coprime q) (h : d ∈ leaf p q L) :
    L < leftD p q d ∧ leftD p q d < rightD p q d ∧ p*leftD p q d = d+q ∧
    p * leftD p q d * rightD p q d = q*(leftD p q d + rightD p q d) := by
  obtain ⟨hdiv, hlo, hhi, hclass⟩ := mem_filter.mp h
  have hpos := Nat.pos_of_mem_divisors hdiv
  let e := q^2 / d
  have hde : d*e = q^2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdiv)
  have he : q < e := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [hde, pow_two]
    exact Nat.mul_lt_mul_of_pos_right hhi (by omega)
  have hx : p * leftD p q d = d+q := Nat.mul_div_cancel' hclass
  have hec : p ∣ e+q := by
    apply (row_unit (u := d) (v := 1) hc (by simpa using hclass)).symm.dvd_of_dvd_mul_left
    rw [mul_add, hde, show q^2+d*q = (d+q)*q by ring]
    exact dvd_mul_of_dvd_left hclass _
  have hy : p * rightD p q d = e+q := Nat.mul_div_cancel' hec
  refine ⟨Nat.lt_of_mul_lt_mul_left (a := p) ?_, Nat.lt_of_mul_lt_mul_left (a := p) ?_,
    hx, (de_iff hp hx hy).mpr hde⟩
  · rw [hx]
    omega
  · rw [hx, hy]
    omega

lemma encode {p q L x y : ℕ} (hp : 0 < p) (hq : 0 < q) (hx : L < x) (hy : x < y)
    (heq : p*x*y = q*(x+y)) :
    p*x-q ∈ leaf p q L ∧ pairD p q (p*x-q) = {x,y} := by
  have hx0 : 0 < x := by omega
  have hxq : q < p*x := by
    apply Nat.lt_of_mul_lt_mul_right (a := y)
    rw [heq, mul_add]
    have := Nat.mul_pos hq hx0
    omega
  have hyq : q < p*y := hxq.trans (Nat.mul_lt_mul_of_pos_left hy hp)
  let d := p*x-q
  let e := p*y-q
  have hd : p*x = d+q := (Nat.sub_add_cancel hxq.le).symm
  have he : p*y = e+q := (Nat.sub_add_cancel hyq.le).symm
  have hde : d*e = q^2 := (de_iff hp hd he).mp heq
  have hsmall : d < q := by
    apply Nat.lt_of_mul_lt_mul_right (a := y)
    rw [hd, add_mul, mul_add] at heq
    have := Nat.mul_lt_mul_of_pos_left hy hq
    omega
  have hlarge : p*L-q < d := by
    have := Nat.mul_lt_mul_of_pos_left hx hp
    omega
  have hdiv : d ∣ q^2 := ⟨e, hde.symm⟩
  have hleft : leftD p q d = x := by rw [leftD, ← hd, Nat.mul_div_cancel_left _ hp]
  have hright : rightD p q d = y := by
    have hdpos : 0 < d := by omega
    rw [rightD, ← hde, Nat.mul_div_cancel_left _ hdpos, ← he, Nat.mul_div_cancel_left _ hp]
  change d ∈ leaf p q L ∧ pairD p q d = {x,y}
  refine ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, (pow_pos hq 2).ne'⟩,
    hlarge, hsmall, hd ▸ dvd_mul_right p x⟩, ?_⟩
  rw [pairD, hleft, hright]

lemma pair_image {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (L : ℕ) :
    Sol ((p:ℚ)/q) L 2 = ↑((leaf p q L).image (pairD p q)) := by
  ext S
  rw [mem_coe, mem_image]
  constructor
  · rintro ⟨hcard, hmin, hsum⟩
    obtain ⟨x,y,hxy,rfl⟩ : ∃ x y, x < y ∧ S = {x,y} := by
      obtain ⟨a,b,hne,rfl⟩ := card_eq_two.mp hcard
      rcases lt_or_gt_of_ne hne with hab | hab
      · exact ⟨a,b,hab,rfl⟩
      · exact ⟨b,a,hab,pair_comm _ _⟩
    have hx := hmin x (by simp)
    rw [sum_pair hxy.ne] at hsum
    exact ⟨p*x-q, encode hp hq hx hxy ((rat_pair hq (by omega) (by omega)).mp hsum)⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨hx, hy, _, heq⟩ := decode hp hc hd
    refine ⟨card_pair hy.ne, ?_, ?_⟩
    · intro z hz
      simp only [pairD, mem_insert, mem_singleton] at hz
      omega
    · rw [pairD, sum_pair hy.ne]
      exact (rat_pair hq (by omega) (by omega)).mpr heq

lemma pair_inj {p q L : ℕ} (hp : 0 < p) (hc : p.Coprime q) :
    Set.InjOn (pairD p q) ↑(leaf p q L) := by
  have first {d e : ℕ} (hd : d ∈ leaf p q L) (h : pairD p q d = pairD p q e) :
      leftD p q d ≤ leftD p q e := by
    have hm : leftD p q e ∈ pairD p q d := h.symm ▸ mem_insert_self _ _
    have hxy := (decode hp hc hd).2.1
    simp only [pairD, mem_insert, mem_singleton] at hm
    omega
  intro d hd e he h
  have heq := le_antisymm (first hd h) (first he h.symm)
  have hd' := (decode hp hc hd).2.2.1
  have he' := (decode hp hc he).2.2.1
  rw [heq, he'] at hd'
  omega

lemma pairs {r : ℚ} (hr : 0 < r) (L : ℕ) :
    (Sol r L 2).Finite ∧ (Sol r L 2).ncard = lastTwo r.num.natAbs r.den L := by
  have hnum := Rat.num_pos.mpr hr
  have hp := Int.natAbs_pos.mpr hnum.ne'
  have hr' : (r.num.natAbs:ℚ)/r.den = r := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hnum, Rat.num_div_den]
  have eq := pair_image hp r.den_pos r.reduced L
  rw [hr'] at eq
  rw [eq, Set.ncard_coe_finset, card_image_of_injOn (pair_inj hp r.reduced),
    lastTwo_eq hp r.den_pos r.reduced, leaf, card_filter]
  exact ⟨finite_toSet _, rfl⟩

/- Expand only the first k-2 terms. Both endpoints here come from the
least unused denominator and positivity of the remaining sum. -/

def choices (r : ℚ) (L k : ℕ) := Ioc (max L ⌊1/r⌋₊) ⌊(k:ℚ)/r⌋₊

def countAux : ℕ → ℕ → ℚ → ℕ
  | 0, L, r => if 0 < r then lastTwo r.num.natAbs r.den L else 0
  | j+1, L, r =>
    if 0 < r then ∑ x ∈ choices r L (j+3), countAux j x (r-1/x) else 0

def branch (r : ℚ) (k x : ℕ) :=
  (fun S : Finset ℕ ↦ insert x S) '' Sol (r-1/x) x k

lemma positive {S : Finset ℕ} {r : ℚ} {L k : ℕ} (hk : 0 < k) (hs : S ∈ Sol r L k) :
    0 < r := by
  obtain ⟨hcard, hmin, hsum⟩ := hs
  rw [← hsum]
  refine sum_pos (fun x hx ↦ ?_) (card_pos.mp (hcard.symm ▸ hk))
  have : 0 < x := (Nat.zero_le _).trans_lt (hmin x hx)
  positivity

lemma decompose {r : ℚ} (hr : 0 < r) (L k : ℕ) (hk : 0 < k) :
    Sol r L (k+1) = ⋃ x ∈ (choices r L (k+1) : Set ℕ), branch r k x := by
  ext S
  simp only [Set.mem_iUnion, mem_coe, choices, mem_Ioc]
  constructor
  · rintro ⟨hcard, hmin, hsum⟩
    have hn : S.Nonempty := card_pos.mp (by omega)
    let x := S.min' hn
    have hx : x ∈ S := S.min'_mem hn
    have hxL := hmin x hx
    have hx0 : 0 < (x:ℚ) := by exact_mod_cast (show 0 < x by omega)
    have htail : S.erase x ∈ Sol (r-1/x) x k := by
      refine ⟨?_, ?_, ?_⟩
      · rw [card_erase_of_mem hx, hcard, Nat.add_sub_cancel]
      · intro y hy
        obtain ⟨hne, hy'⟩ := mem_erase.mp hy
        exact lt_of_le_of_ne (S.min'_le y hy') hne.symm
      · rw [sum_erase_eq_sub hx, hsum]
    have hlow : ⌊1/r⌋₊ < x := by
      have hrem := positive hk htail
      have hlt : (1:ℚ)/r < x :=
        (div_lt_iff₀ hr).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hx0).mp (sub_pos.mp hrem))
      exact_mod_cast (Nat.floor_le (by positivity : (0:ℚ) ≤ 1/r)).trans_lt hlt
    have hhigh : x ≤ ⌊((k+1:ℕ):ℚ)/r⌋₊ := by
      apply Nat.le_floor
      rw [le_div_iff₀ hr, mul_comm]
      have hb : r ≤ ((k+1:ℕ):ℚ)*(1/x) := calc
        r = ∑ n ∈ S, (1:ℚ)/n := hsum.symm
        _ ≤ ∑ _ ∈ S, (1:ℚ)/x := by
          refine sum_le_sum fun y hy ↦ one_div_le_one_div_of_le hx0 ?_
          exact_mod_cast (show x ≤ y from S.min'_le _ hy)
        _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]
      simpa only [mul_one_div] using (le_div_iff₀ hx0).mp (by simpa only [mul_one_div] using hb :
        r ≤ ((k+1:ℕ):ℚ)/x)
    exact ⟨x, ⟨max_lt hxL hlow, hhigh⟩, S.erase x, htail, insert_erase hx⟩
  · rintro ⟨x, ⟨hxl, _⟩, T, ⟨hcard, hmin, hsum⟩, rfl⟩
    have hx : L < x := (le_max_left _ _).trans_lt hxl
    have hnot : x ∉ T := fun hm ↦ lt_irrefl _ (hmin _ hm)
    refine ⟨by rw [card_insert_of_notMem hnot, hcard], ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hm
      · exact hx
      · exact hx.trans (hmin _ hm)
    · rw [sum_insert hnot, hsum]
      ring

lemma branches_disjoint (r : ℚ) (k : ℕ) {x y : ℕ} (h : x ≠ y) :
    Disjoint (branch r k x) (branch r k y) := by
  rw [Set.disjoint_left]
  rintro _ ⟨S, ⟨_, hs, _⟩, rfl⟩ ⟨T, ⟨_, ht, _⟩, he⟩
  change insert y T = insert x S at he
  have hxt : x ∈ insert y T := he.symm ▸ mem_insert_self _ _
  have hys : y ∈ insert x S := he ▸ mem_insert_self _ _
  exact lt_asymm (hs y ((mem_insert.mp hys).resolve_left h.symm))
    (ht x ((mem_insert.mp hxt).resolve_left h))

lemma branch_size (r : ℚ) (k x : ℕ) :
    (branch r k x).ncard = (Sol (r-1/x) x k).ncard := by
  apply Set.InjOn.ncard_image
  intro S hs T ht he
  have hxs : x ∉ S := fun h ↦ lt_irrefl _ (hs.2.1 _ h)
  have hxt : x ∉ T := fun h ↦ lt_irrefl _ (ht.2.1 _ h)
  simpa only [erase_insert hxs, erase_insert hxt] using congrArg (fun U : Finset ℕ ↦ U.erase x) he

lemma union_size (r : ℚ) (k : ℕ) (hfin : ∀ x, (branch r k x).Finite) (s : Finset ℕ) :
    (⋃ x ∈ (s : Set ℕ), branch r k x).ncard = ∑ x ∈ s, (branch r k x).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hd : Disjoint (branch r k a) (⋃ x ∈ (s : Set ℕ), branch r k x) := by
      rw [Set.disjoint_left]
      intro T haT hT
      obtain ⟨x,hx,hxT⟩ := Set.mem_iUnion₂.mp hT
      exact Set.disjoint_left.mp (branches_disjoint r k (show a ≠ x from
        fun he ↦ ha (he.symm ▸ hx))) haT hxT
    rw [coe_insert, Set.biUnion_insert, Set.ncard_union_eq hd (hfin a)
      (s.finite_toSet.biUnion (fun x _ ↦ hfin x)), ih, sum_insert ha]

theorem countAux_spec (j L : ℕ) (r : ℚ) :
    (Sol r L (j+2)).Finite ∧ (Sol r L (j+2)).ncard = countAux j L r := by
  induction j generalizing L r with
  | zero =>
    rw [countAux]
    split
    next hr => exact pairs hr L
    next hr =>
      have hem : Sol r L 2 = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hs ↦ hr (positive (by decide) hs)
      rw [hem]
      simp
  | succ j ih =>
    rw [countAux]
    split
    next hr =>
      have hf (x : ℕ) : (branch r (j+2) x).Finite :=
        (ih x (r-1/x)).1.image _
      rw [show j+1+2 = (j+2)+1 by omega, decompose hr L (j+2) (by omega),
        union_size r _ hf]
      exact ⟨(choices r L (j+3)).finite_toSet.biUnion (fun x _ ↦ hf x),
        sum_congr rfl fun x _ ↦ (branch_size r _ x).trans (ih x (r-1/x)).2⟩
    next hr =>
      have hem : Sol r L (j+1+2) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hs ↦ hr (positive (by omega) hs)
      rw [hem]
      simp

def estimate (k : ℕ) := if k < 2 then k else countAux (k-2) 0 1

theorem exact_estimate (k : ℕ) : Erdos148.F k = estimate k := by
  have lift : Erdos148.F k = (Sol 1 0 k).ncard := by
    unfold Erdos148.F Sol
    have pos (S : Finset ℕ) : 0 ∉ S ↔ ∀ x ∈ S, 0 < x := by
      constructor
      · intro h x hx
        exact Nat.pos_of_ne_zero (fun he ↦ h (he ▸ hx))
      · exact fun h hm ↦ lt_irrefl _ (h _ hm)
    simp only [pos]
  rw [estimate]
  split
  next h =>
    interval_cases k
    · rw [lift]
      have hem : Sol 1 0 0 = ∅ := by ext S; simp [Sol]; rintro rfl _; simp
      rw [hem, Set.ncard_empty]
    · exact Erdos148.F_one
  next h =>
    have spec := (countAux_spec (k-2) 0 1).2
    rw [Nat.sub_add_cancel (by omega : 2 ≤ k)] at spec
    exact lift.trans spec

end UnitRanks

def OMA.answer : ℕ → ℝ := fun k ↦ UnitRanks.estimate k

theorem OMA.solution : Erdos148.erdos_148.answer = OMA.answer →
    type_of% @Erdos148.erdos_148 := by
  intro h
  rw [h]
  apply Filter.EventuallyEq.isTheta
  exact Filter.Eventually.of_forall fun k ↦
    congrArg (fun n : ℕ ↦ (n : ℝ)) (UnitRanks.exact_estimate k)
