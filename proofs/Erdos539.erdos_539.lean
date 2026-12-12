import FormalConjectures.ErdosProblems.«539»
import Mathlib

/-!
# A finite formula for the cofactor threshold by independent row tests

Credit: @asieke

This gives an exact algorithm for every n, with no search over sets
of natural numbers, primes, or factorizations. The rough operation
bound is exp(O(n² log(n+2))). This is a computational answer to the
order question. It does not give a simpler asymptotic scale.

For each k from 0 through n−1 try a bit per index (positive or zero)
and a k-color matrix on ordered pairs. For each pair of indices i,j
independently try one row of n digits in [0,2·4^n). Each row must

* separate i and j if distinct, using their bits together with their
  digits (read a zero-bit digit as zero), and
* give the same token at entries of the same color. At (a,b) the
  token is bit a and the positive part of digit a minus digit b,
  or zero for that second component if either bit is zero.

A test passes if one bit string and matrix support all the independent
row tests. The answer counts the failing k. In particular we need only
2^n k^(n²) choices followed by at most n² separate searches of size
(2·4^n)^n, with polynomial work per row, for a given positive k.

The completeness argument is a short simultaneous approximation.
Every row of arbitrary natural exponents can be shrunk to this alphabet
preserving strict order and all equalities of pair sums. For a long row
x, two of 4^n+1 points in the torus fall in the same quarter boxes.
This gives 1/(2·4^n) ≤ c ≤ 1/2 with cx within 1/4 of an integer
vector d in every entry. Subtract d. Strict inequalities survive by
the half margin. A sum equality has integer error strictly below one.
A coordinate at least 2·4^n guarantees descent.

For soundness a different prime realizes each local witness. Common
colors force matching valuations simultaneously, and the bits handle
zero exactly, including 0/0. Thus even the infinite search implicit in
the original lower bound is eliminated. Neither a prior exponent bound
nor an asymptotic result about cofactors is used.
-/

/- # Short integer models of difference coincidences -/
open Finset
namespace ShortRows

def cap (n : ℕ) : ℕ := 2 * 4^n

def Models {n : ℕ} (x y : Fin n → ℕ) : Prop :=
  (∀ i j, x i < x j → y i < y j) ∧
  ∀ i j k l, x i + x j = x k + x l → y i + y j = y k + y l

lemma Models.trans {n : ℕ} {x y z : Fin n → ℕ} (h : Models x y) (g : Models y z) :
    Models x z :=
  ⟨fun i j he => g.1 _ _ (h.1 i j he),fun i j k l he => g.2 _ _ _ _ (h.2 i j k l he)⟩

lemma simultaneous {n : ℕ} (x : Fin n → ℕ) :
    ∃ (c : ℝ) (d : Fin n → ℕ), 1 ≤ c * cap n ∧ c ≤ 1/2 ∧
      ∀ i, |c * (x i : ℝ) - d i| < 1/4 := by
  have hp : 0 < (cap n : ℝ) := by unfold cap; positivity
  let f (k : Fin (4^n+1)) (i : Fin n) := (k.val:ℝ) * (x i:ℝ) / cap n
  have fn (k i) : 0 ≤ f k i := by unfold f; positivity
  let b (k i) := ⌊4 * (f k i - ⌊f k i⌋₊)⌋₊
  have hb (k i) : b k i < 4 := by
    have h := Nat.lt_floor_add_one (f k i)
    apply Nat.floor_lt (by linarith [Nat.floor_le (fn k i)]) |>.mpr
    norm_num
    linarith
  let B (k : Fin (4^n+1)) (i : Fin n) : Fin 4 := ⟨b k i,hb k i⟩
  obtain ⟨s,t,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt B (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    exact Nat.lt_succ_self _)
  have ho : ∃ s t, s < t ∧ B s = B t := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨s,t,h,he⟩
    · exact ⟨t,s,h,he.symm⟩
  obtain ⟨s,t,hst,he⟩ := ho
  let c := ((t.val:ℝ) - s.val) / cap n
  refine ⟨c,fun i => ⌊f t i⌋₊ - ⌊f s i⌋₊,?_,?_,?_⟩
  · rw [show c = _ from rfl,div_mul_cancel₀ _ hp.ne',le_sub_iff_add_le]
    exact_mod_cast (by have : s.val < t.val := hst; omega : 1 + s.val ≤ t.val)
  · have ht : (t.val:ℝ) ≤ 4^n := by exact_mod_cast Nat.le_of_lt_succ t.isLt
    rw [show c = _ from rfl,div_le_iff₀ hp,cap,Nat.cast_mul,Nat.cast_pow]
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) s.val]
  intro i
  have hf : f s i ≤ f t i := by
    unfold f
    have hh : s.val ≤ t.val := le_of_lt hst
    gcongr
  have hbe : b s i = b t i := congrArg Fin.val (congrFun he i)
  have hbound (k) : (b k i:ℝ) ≤ 4 * (f k i - ⌊f k i⌋₊) ∧
      4 * (f k i - ⌊f k i⌋₊) < (b k i:ℝ) + 1 :=
    ⟨Nat.floor_le (by linarith [Nat.floor_le (fn k i)]),Nat.lt_floor_add_one _⟩
  have hs := hbound s
  rw [hbe] at hs
  have hmul : c * x i = f t i - f s i := by unfold c f; ring
  rw [hmul,Nat.cast_sub (Nat.floor_mono hf),abs_lt]
  constructor <;> linarith [(hbound t).1,(hbound t).2]

lemma descend {n : ℕ} (x : Fin n → ℕ) (hx : ∃ i, cap n ≤ x i) :
    ∃ y, Models x y ∧ ∑ i, y i < ∑ i, x i := by
  obtain ⟨c,d,hc,hc',hd⟩ := simultaneous x
  have hp : 0 < (cap n : ℝ) := by unfold cap; positivity
  have hc0 : 0 ≤ c := le_of_mul_le_mul_right (by rw [zero_mul]; linarith : 0*↑(cap n) ≤ c*↑(cap n)) hp
  have hdx (i) : d i ≤ x i := by
    by_contra! h
    have he : (x i:ℝ)+1 ≤ d i := by exact_mod_cast h
    linarith [(abs_lt.mp (hd i)).1, mul_le_mul_of_nonneg_right hc'
      (Nat.cast_nonneg (α := ℝ) (x i)), Nat.cast_nonneg (α := ℝ) (x i)]
  let y (i) := x i - d i
  have hy (i) : |(1-c) * x i - y i| < (1:ℝ)/4 := by
    rw [show y i = _ from rfl,Nat.cast_sub (hdx i),
      show (1-c) * x i - ((x i:ℝ)-d i) = -(c * x i - d i) by ring,abs_neg]
    exact hd i
  refine ⟨y,⟨?_,?_⟩,?_⟩
  · intro i j hij
    have hh : (x i:ℝ)+1 ≤ x j := by exact_mod_cast hij
    have hg := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 1-c)
    exact_mod_cast (show (y i:ℝ) < y j by
      linarith [(abs_lt.mp (hy i)).1,(abs_lt.mp (hy j)).2])
  · intro i j k l he
    have hh : (x i:ℝ)+x j = (x k:ℝ)+x l := by exact_mod_cast he
    have hm := congrArg (fun t => (1-c)*t) hh
    have aux (i j k l : Fin n) (he : (1-c)*((x i:ℝ)+x j) = (1-c)*((x k:ℝ)+x l)) :
        y i + y j ≤ y k + y l := by
      by_contra! he'
      have hz : (y k:ℝ)+y l+1 ≤ (y i:ℝ)+y j := by exact_mod_cast he'
      linarith [(abs_lt.mp (hy i)).1,(abs_lt.mp (hy j)).1,
        (abs_lt.mp (hy k)).2,(abs_lt.mp (hy l)).2]
    exact le_antisymm (aux i j k l hm) (aux k l i j hm.symm)
  · obtain ⟨i,hi⟩ := hx
    have he := hc.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hc0)
    have hp' : (0:ℝ) < d i := by linarith [(abs_lt.mp (hd i)).2]
    have hdi : 0 < d i := by exact_mod_cast hp'
    exact sum_lt_sum (fun j _ => Nat.sub_le _ _) ⟨i,mem_univ i,
      Nat.sub_lt (hdi.trans_le (hdx i)) hdi⟩

theorem compress {n : ℕ} (x : Fin n → ℕ) :
    ∃ y : Fin n → Fin (cap n), Models x (fun i => (y i).val) := by
  by_cases h : ∃ i, cap n ≤ x i
  · obtain ⟨y,hy,hs⟩ := descend x h
    obtain ⟨z,hz⟩ := compress y
    exact ⟨z,hy.trans hz⟩
  push Not at h
  exact ⟨fun i => ⟨x i,h i⟩,fun _ _ e => e,fun _ _ _ _ e => e⟩
termination_by ∑ i, x i

end ShortRows

/- # Colorings supported by local test rows -/
open Finset
namespace ShortRows

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Row (n : ℕ) := Fin n → Fin (cap n)

def token {n : ℕ} (z : Fin n → Bool) (x : Fin n → ℕ) (a : Pair n) : Bool × ℕ :=
  (z a.1, if z a.1 && z a.2 then x a.1 - x a.2 else 0)

def tag {n : ℕ} (z : Fin n → Bool) (x : Fin n → ℕ) (i : Fin n) : Bool × ℕ :=
  (z i, if z i then x i else 0)

def fits {n k : ℕ} (z : Fin n → Bool) (c : Pair n → Fin k) (s : Pair n)
    (x : Fin n → ℕ) : Prop :=
  (s.1 ≠ s.2 → tag z x s.1 ≠ tag z x s.2) ∧
  ∀ a b, c a = c b → token z x a = token z x b

instance {n k : ℕ} (z : Fin n → Bool) (c : Pair n → Fin k) (s : Pair n) (x : Fin n → ℕ) :
    Decidable (fits z c s x) := by unfold fits; infer_instance

def success (n k : ℕ) : Prop :=
  ∃ (z : Fin n → Bool) (c : Pair n → Fin k),
    ∀ s : Pair n, ∃ y : Row n, fits z c s fun i => (y i).val

instance (n k : ℕ) : Decidable (success n k) := by unfold success; infer_instance

def formula (n : ℕ) : ℕ := ∑ k ∈ range n, if success n k then 0 else 1

variable {n k : ℕ} {x y : Fin n → ℕ}

lemma Models.le (h : Models x y) (i j : Fin n) (he : x i ≤ x j) : y i ≤ y j := by
  rcases he.eq_or_lt with he | he
  · have := h.2 i i j i (by omega)
    omega
  exact (h.1 i j he).le

lemma Models.gap (h : Models x y) (i j k l : Fin n)
    (he : x i - x j = x k - x l) : y i - y j = y k - y l := by
  by_cases h' : x i ≤ x j
  · have h1 := h.le i j h'
    have h2 := h.le k l (by omega)
    omega
  have hh := h.2 i l k j (by omega)
  omega

lemma Models.tokens (h : Models x y) {z : Fin n → Bool} {a b : Pair n}
    (he : token z x a = token z x b) : token z y a = token z y b := by
  simp only [token,Prod.mk.injEq] at he ⊢
  refine ⟨he.1,?_⟩
  obtain ⟨_,he⟩ := he
  by_cases u : (z a.1 && z a.2) = true <;> by_cases v : (z b.1 && z b.2) = true <;>
    simp [u,v] at he ⊢ <;>
    first | exact h.gap _ _ _ _ he | exact Nat.sub_eq_zero_of_le (h.le _ _ (by omega)) |
      exact (Nat.sub_eq_zero_of_le (h.le _ _ (by omega))).symm

lemma Models.tags (h : Models x y) {z : Fin n → Bool} {i j : Fin n}
    (he : tag z y i = tag z y j) : tag z x i = tag z x j := by
  simp only [tag,Prod.mk.injEq] at he ⊢
  obtain ⟨hz,he⟩ := he
  rw [hz] at he ⊢
  refine ⟨rfl,?_⟩
  split at he
  next hb =>
    simp only [hb,if_true]
    exact le_antisymm (le_of_not_gt fun hx27 => (h.1 j i hx27).ne he.symm)
      (le_of_not_gt fun hx27 => (h.1 i j hx27).ne he)
  next hb => simp [hb]

lemma Models.fit (h : Models x y) {z : Fin n → Bool} {c : Pair n → Fin k} {s : Pair n}
    (hf : fits z c s x) : fits z c s y :=
  ⟨fun hn he => hf.1 hn (h.tags he), fun a b he => h.tokens (hf.2 a b he)⟩

lemma trivial_upper (n : ℕ) : success n n := by
  let c : Pair n → Fin n := fun s => ⟨s.1.val - s.2.val,
    (Nat.sub_le _ _).trans_lt s.1.isLt⟩
  obtain ⟨y,hy⟩ := compress (n := n) Fin.val
  refine ⟨fun _ => true,c,fun s => ⟨y,hy.fit ⟨?_,?_⟩⟩⟩
  · intro h he
    exact h (Fin.ext (by simpa [tag] using he))
  · intro a b h
    simpa [token,c] using congrArg Fin.val h
end ShortRows

/- # From arbitrary integers to a feasible coloring -/
open Finset
namespace ShortRows
variable {n k : ℕ}

def cof (a b : ℕ) := a / a.gcd b

def values (A : Finset ℕ) := (A ×ˢ A).image fun t => cof t.1 t.2

lemma zero (a b : ℕ) : cof a b = 0 ↔ a = 0 := by
  by_cases h : a = 0
  · simp [cof,h]
  have hp := Nat.pos_of_ne_zero h
  have hd := Nat.gcd_dvd_left a b
  exact iff_of_false (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hp hd)
    (Nat.gcd_pos_of_pos_left b hp))) h

lemma digit (a b p : ℕ) : (cof a b).factorization p =
    if decide (a ≠ 0) && decide (b ≠ 0) then a.factorization p - b.factorization p else 0 := by
  by_cases ha : a = 0
  · simp [ha,cof]
  by_cases hb : b = 0
  · simp [cof,hb,Nat.div_self (Nat.pos_of_ne_zero ha)]
  simp [cof,Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd ha hb,ha,hb]
  omega

def flags (a : Fin n → ℕ) := fun i => decide (a i ≠ 0)
def column (a : Fin n → ℕ) (p : ℕ) := fun i => (a i).factorization p
def code (a : Fin n → ℕ) (s : Pair n) := cof (a s.1) (a s.2)

lemma token_col (a : Fin n → ℕ) (s : Pair n) (p : ℕ) :
    token (flags a) (column a p) s =
    (decide (code a s ≠ 0), (code a s).factorization p) := by
  simp only [token,column,flags,code,digit,Ne,zero]
  rfl

lemma token_iff (a : Fin n → ℕ) (s t : Pair n) :
    code a s = code a t ↔
    ∀ p, token (flags a) (column a p) s = token (flags a) (column a p) t := by
  simp only [token_col]
  constructor
  · intro h p
    rw [h]
  intro h
  have he : code a s ≠ 0 ↔ code a t ≠ 0 := by
    apply not_congr; simpa using (congrArg Prod.fst (h 0))
  by_cases hs : code a s ≠ 0
  · exact Nat.eq_of_factorization_eq hs (he.mp hs) (fun p => congrArg Prod.snd (h p))
  have ht := mt he.mpr hs
  simp only [ne_eq,not_not] at hs ht
  exact hs.trans ht.symm

lemma tag_col (a : Fin n → ℕ) (i : Fin n) (p : ℕ) :
    tag (flags a) (column a p) i = (decide (a i ≠ 0), (a i).factorization p) := by
  by_cases hi : a i = 0 <;> simp [tag,flags,column,hi]

lemma separates (a : Fin n → ℕ) (hi : Function.Injective a) (s : Pair n) :
    ∃ p : ℕ, s.1 = s.2 ∨
      tag (flags a) (column a p) s.1 ≠ tag (flags a) (column a p) s.2 := by
  by_contra! h
  simp only [tag_col] at h
  have he : a s.1 ≠ 0 ↔ a s.2 ≠ 0 := by
    apply not_congr; simpa using congrArg Prod.fst (h 0).2
  apply (h 0).1
  apply hi
  by_cases hs : a s.1 ≠ 0
  · exact Nat.eq_of_factorization_eq hs (he.mp hs) (fun p => congrArg Prod.snd (h p).2)
  have ht := mt he.mpr hs
  simp only [ne_eq,not_not] at hs ht
  exact hs.trans ht.symm

lemma to_test {A : Finset ℕ} (hA : A.card = n) (hk : (values A).card ≤ k) : success n k := by
  let e := (equivFinOfCardEq hA).symm
  let a (i) := (e i).val
  have hi : Function.Injective a := Subtype.val_injective.comp e.injective
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (values A) ≤ Fintype.card (Fin k) by simpa using hk)
  have mem (s) : code a s ∈ values A :=
    mem_image.mpr ⟨(a s.1,a s.2),mem_product.mpr ⟨(e s.1).property,(e s.2).property⟩,rfl⟩
  let c (s : Pair n) := f ⟨code a s,mem s⟩
  refine ⟨flags a,c,?_⟩
  intro s
  obtain ⟨p,hp⟩ := separates a hi s
  obtain ⟨y,hy⟩ := compress (column a p)
  refine ⟨y,hy.fit ⟨fun hn => hp.resolve_left hn,?_⟩⟩
  intro u v huv
  have he : code a u = code a v := congrArg Subtype.val (f.injective huv)
  exact (token_iff a u v).mp he p

end ShortRows

/- # A prime for each separation obligation -/
open Finset
namespace ShortRows
variable {n k : ℕ}
noncomputable section

def prime (s : Pair n) := Nat.nth Nat.Prime ((Fintype.equivFin (Pair n) s).val)

lemma primal (s : Pair n) : (prime s).Prime := Nat.prime_nth_prime _

lemma pinj : Function.Injective (prime (n := n)) := by
  intro a b he
  apply (Fintype.equivFin (Pair n)).injective
  apply Fin.ext
  exact (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).injective he

variable (z : Fin n → Bool) (y : Pair n → Fin n → ℕ)

def pack (i : Fin n) : ℕ := if z i then ∏ s, prime s ^ y s i else 0

lemma regular (i : Fin n) : flags (pack z y) i = z i := by
  have hp : 0 < ∏ s, prime s ^ y s i := prod_pos fun s _ => pow_pos (primal s).pos _
  cases hi : z i <;> simp [flags,pack,hi,hp.ne']

lemma unpack (i : Fin n) (p : ℕ) :
    column (pack z y) p i =
      if z i then ∑ s, if prime s = p then y s i else 0 else 0 := by
  unfold column pack
  split
  · rw [Nat.factorization_prod (fun s _ => pow_ne_zero _ (primal s).ne_zero),
      Finsupp.finsetSum_apply]
    apply sum_congr rfl
    intro s _
    rw [Nat.factorization_pow,(primal s).factorization]
    by_cases h : prime s = p <;> simp [h]
  · simp

lemma read (i : Fin n) (s : Pair n) :
    column (pack z y) (prime s) i = if z i then y s i else 0 := by
  rw [unpack]
  simp [pinj.eq_iff]

lemma distinguish (hi : ∀ s : Pair n,
    s.1 ≠ s.2 → tag z (y s) s.1 ≠ tag z (y s) s.2) :
    Function.Injective (pack z y) := by
  intro i j he
  by_contra h
  apply hi (i,j) h
  have hh (k) : tag z (y (i,j)) k = tag (flags (pack z y))
      (column (pack z y) (prime (i,j))) k := by
    rw [tag,tag,regular,read]
    cases z k <;> simp
  rw [hh,hh,tag_col,tag_col,he]

lemma see (s t : Pair n) :
    token (flags (pack z y)) (column (pack z y) (prime s)) t = token z (y s) t := by
  simp only [token,regular,read]
  cases h : z t.1 <;> cases g : z t.2 <;> simp

lemma equal {a b : Pair n} (hs : ∀ s, token z (y s) a = token z (y s) b) :
    code (pack z y) a = code (pack z y) b := by
  apply (token_iff _ _ _).mpr
  intro p
  by_cases hp : ∃ s : Pair n, prime s = p
  · obtain ⟨s,rfl⟩ := hp
    rw [see,see,hs]
  push Not at hp
  have he (i) : column (pack z y) p i = 0 := by simp [unpack,hp]
  have hz : z a.1 = z b.1 := congrArg Prod.fst (hs a)
  simp [token,he,regular,hz]

lemma from_test (h : success n k) :
    ∃ A : Finset ℕ, A.card = n ∧ (values A).card ≤ k := by
  classical
  obtain ⟨z,c,h⟩ := h
  choose u hu using h
  let y (s : Pair n) (i : Fin n) := (u s i).val
  let a := pack z y
  have hi : Function.Injective a := distinguish z y (fun s => (hu s).1)
  let A := univ.image a
  refine ⟨A,by simp [A,card_image_of_injective _ hi],?_⟩
  have he (s t) (h : c s = c t) : code a s = code a t :=
    equal z y (fun l => (hu l).2 _ _ h)
  have hs (m : values A) : ∃ s : Pair n, code a s = m.val := by
    obtain ⟨⟨b,d⟩,hbd,he⟩ := mem_image.mp m.property
    obtain ⟨hb,hd⟩ := mem_product.mp hbd
    obtain ⟨i,_,hi⟩ := mem_image.mp hb
    obtain ⟨j,_,hj⟩ := mem_image.mp hd
    exact ⟨(i,j),by simpa [code,hi,hj] using he⟩
  choose f hf using hs
  have hin : Function.Injective (fun m => c (f m)) := by
    intro m l hml
    exact Subtype.ext ((hf m).symm.trans ((he _ _ hml).trans (hf l)))
  simpa using Fintype.card_le_of_injective _ hin

end
end ShortRows

/- # Exact arithmetic evaluation -/
open Finset
namespace ShortRows

lemma bounded (n : ℕ) : BddAbove {m | Erdos539.IsCofactorLowerBound n m} := by
  obtain ⟨A,ha,hv⟩ := from_test (trivial_upper n)
  exact ⟨n,fun _ h => (h A ha).trans hv⟩

lemma success_iff (n k : ℕ) :
    success n k ↔ Erdos539.cofactorThreshold n ≤ k := by
  constructor
  · intro h
    obtain ⟨A,ha,hv⟩ := from_test h
    have hn : {m | Erdos539.IsCofactorLowerBound n m}.Nonempty :=
      ⟨0,fun _ _ => Nat.zero_le _⟩
    have hu : Erdos539.IsCofactorLowerBound n (Erdos539.cofactorThreshold n) :=
      Nat.sSup_mem hn (bounded n)
    exact (hu A ha).trans hv
  · intro h
    by_contra hn
    have hb : Erdos539.IsCofactorLowerBound n (k+1) := by
      intro A ha
      exact Nat.lt_of_not_ge (fun hh => hn (to_test ha hh))
    exact (Nat.not_succ_le_self k) ((le_csSup (bounded n) hb).trans h)

theorem exact_formula (n : ℕ) : formula n = Erdos539.cofactorThreshold n := by
  have hu := (success_iff n n).mp (trivial_upper n)
  let m := Erdos539.cofactorThreshold n
  have hs : (range n).filter (fun k => ¬success n k) = range m := by
    ext k
    simp only [mem_filter,mem_range,success_iff,not_le,m]
    omega
  calc
    formula n = ∑ k ∈ (range n).filter (fun k => ¬success n k), (1:ℕ) := by
      rw [sum_filter]
      simp [formula]
    _ = m := by rw [hs]; simp
end ShortRows


def OMA.answer : ℕ → ℝ := fun n => ShortRows.formula n

theorem OMA.solution : Erdos539.erdos_539.answer = OMA.answer →
    type_of% @Erdos539.erdos_539 := by
  intro h
  rw [h]
  have he : OMA.answer = fun n => (Erdos539.cofactorThreshold n : ℝ) := by
    funext n
    simp only [OMA.answer,ShortRows.exact_formula]
  rw [he]
