import FormalConjectures.GreensOpenProblems.«97»

/-!
# A three-digit asymptotic for ordinary n-queens with fewer than 8^n states

This is an algorithmic ratio asymptotic, not a closed-form scale in n.
The expression uses a rounded integer transfer. Its error is bounded
multiplicatively all the way to the output. For n positive,

    F(n) ≤ Q(n) ≤ exp(1/n) F(n).

Here F is Sweep.output. The formula uses only finite sets, shifts,
integer sums and truncations. Neither the queen count nor a list of
permutations enters it. There is no evaluation of the limiting
queenon entropy in this result.

Follow the row sweep of Rivin and Zabih, A dynamic programming solution
to the n-queens problem, Information Processing Letters 41 (1992),
DOI 10.1016/0020-0190(92)90168-U. Use three masks C, A, B, initially
empty. For each free column x outside their union, insert x into all
three. Shift A left and B right and discard bits leaving the board.
Merge identical triples on each layer. Start with value one on the last
layer, go backwards, add the child values at each gate, and keep only
the top three base-(n+1) digits, storing the shift separately. The
empty state's value is F(n).

Two estimates control this approximation.

* The loss factor per gate is at most 1 + 1/n². The shift is at
  most n and the stored mantissa is below (n+1)³. This needs O(log n)
  bits per mass, excluding the masks. See network_storage and accuracy.
* At every depth the number of states is at most

      (8 exp(−1/28))^n.

  In particular gate_bound gives an exponentially smaller circuit
  than the straightforward 8^n mask space up to polynomial factors.
  The inequality also applies to the unrounded transfer. One can
  generate just the reached triples row by row, sorting and merging
  them, with polynomial overhead per gate. The Lean functions define
  the layers mathematically, with no claim about runtime of naive
  kernel evaluation or any particular dictionary implementation.

For the state bound use a weighted projection inequality

    ∑(n+2x)[x∈A] + ∑(3n−2x)[x∈B] ≤ 2n|C| + n²/2.

Prove it simultaneously for every number of further empty rows d by
subtracting 2d from each weight and taking the positive part. The
additive allowance then drops to (max(0,n−2d))²/2. Advancing a row
telescopes the allowance. The displayed inequality puts reachable
triples in an exponential tail for three independent fair masks.
Factoring the exponential moment gives the claimed base.
-/

/- A row sweep with one column mask and two moving attack masks. -/

namespace Sweep
open Finset
abbrev State := Finset ℕ × Finset ℕ × Finset ℕ
def empty : State := (∅,∅,∅)
def left (a : Finset ℕ) := (a.filter fun y => 0 < y).image fun y => y-1
def right (n : ℕ) (b : Finset ℕ) := (b.filter fun y => y+1 < n).image fun y => y+1
def step (n : ℕ) (s : State) (x : ℕ) : State :=
  (insert x s.1, left (insert x s.2.1), right n (insert x s.2.2))

def safe (s : State) (x : ℕ) := x ∉ s.1 ∧ x ∉ s.2.1 ∧ x ∉ s.2.2
instance (s : State) : DecidablePred (safe s) := fun x => by unfold safe; infer_instance

def states (n : ℕ) : ℕ → Finset State
  | 0 => {empty}
  | i+1 => (states n i).biUnion fun s => ((range n).filter (safe s)).image (step n s)

def space (n : ℕ) := (range n).powerset ×ˢ (range n).powerset ×ˢ (range n).powerset

variable {n i x : ℕ} {s : State}

lemma left_mem (a : Finset ℕ) (x : ℕ) : x ∈ left a ↔ x+1 ∈ a := by
  constructor
  · intro h
    obtain ⟨y,hy,h⟩ := mem_image.mp h
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    rwa [show x+1 = y by omega]
  · intro h
    exact mem_image.mpr ⟨x+1,mem_filter.mpr ⟨h,by omega⟩,by omega⟩

lemma right_mem (b : Finset ℕ) (hx : x < n) :
    x ∈ right n b ↔ 0 < x ∧ x-1 ∈ b := by
  constructor
  · intro h
    obtain ⟨y,hy,h⟩ := mem_image.mp h
    subst x
    exact ⟨by omega,(mem_filter.mp hy).1⟩
  · rintro ⟨h,hb⟩
    exact mem_image.mpr ⟨x-1,mem_filter.mpr ⟨hb,by omega⟩,by omega⟩

lemma arrives (hs : s ∈ states n i) (hx : x < n) (hh : safe s x) :
    step n s x ∈ states n (i+1) :=
  mem_biUnion.mpr ⟨s,hs,mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr hx,hh⟩,rfl⟩⟩

lemma inside (hs : s ∈ states n i) : s ∈ space n := by
  induction i generalizing s with
  | zero =>
    simp only [states,mem_singleton] at hs
    simp [hs,space,empty]
  | succ i ih =>
    obtain ⟨u,hu,h⟩ := mem_biUnion.mp (show s ∈ (states n i).biUnion _ from hs)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hc,ha,_⟩ : u.1 ⊆ range n ∧ u.2.1 ⊆ range n ∧ u.2.2 ⊆ range n := by
      simpa only [space,mem_product,mem_powerset] using ih hu
    have hy' := (mem_filter.mp hy).1
    simp only [space,mem_product,mem_powerset,step]
    refine ⟨insert_subset hy' hc,?_,?_⟩
    · intro x hx
      exact mem_range.mpr (Nat.lt_of_succ_lt (mem_range.mp
        (insert_subset hy' ha ((left_mem _ _).mp hx))))
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (mem_filter.mp hy).2

end Sweep

/- Projected loads after skipping d imaginary empty rows. -/

noncomputable section
namespace Sweep
open Finset

def L (n d x : ℕ) : ℝ := max 0 ((n:ℝ)+2*x-2*d)
def R (n d x : ℕ) : ℝ := max 0 (3*(n:ℝ)-2*x-2*d)
def load (n d : ℕ) (s : State) : ℝ :=
  ∑ x ∈ s.2.1, L n d x + ∑ x ∈ s.2.2, R n d x

def tail (n d : ℕ) : ℝ := (max 0 ((n:ℝ)-2*d))^2 / 2

variable {n i x : ℕ} {s : State}

lemma shiftL (n d : ℕ) (a : Finset ℕ) :
    ∑ x ∈ left a, L n d x ≤ ∑ x ∈ a, L n (d+1) x := by
  rw [left,sum_image]
  · refine le_trans (b:=∑ x ∈ a.filter (0 < ·), L n (d+1) x) ?_ ?_
    · apply sum_le_sum
      intro y hy
      have h := (mem_filter.mp hy).2
      rw [L,L,Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_add,Nat.cast_one]
      exact le_of_eq (congrArg (max (0:ℝ)) (by ring))
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => le_max_left _ _
  · intro x hx y hy h
    obtain ⟨_,hx⟩ := mem_filter.mp hx
    obtain ⟨_,hy⟩ := mem_filter.mp hy
    dsimp at h;omega

lemma shiftR (n d : ℕ) (b : Finset ℕ) :
    ∑ x ∈ right n b, R n d x ≤ ∑ x ∈ b, R n (d+1) x := by
  rw [right,sum_image (by intro x _ y _ h;dsimp at h;omega)]
  refine le_trans (b:=∑ x ∈ b.filter (fun y => y+1 < n), R n (d+1) x) ?_ ?_
  · apply sum_le_sum
    intro y _
    simp only [R,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (congrArg (max (0:ℝ)) (by ring))
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => le_max_left _ _

lemma extra (d : ℕ) (hx : x < n) :
    L n (d+1) x + R n (d+1) x + tail n (d+1) ≤ 2*n + tail n d := by
  have hx' : (x:ℝ) < n := by exact_mod_cast hx
  have hx0 : (0:ℝ) ≤ x := by positivity
  have hn0 : (0:ℝ) ≤ n := by positivity
  unfold L R tail
  push_cast
  by_cases h : 0 ≤ (n:ℝ) - 2*(d+1)
  · rw [max_eq_right (by linarith : 0 ≤ (n:ℝ)+2*x-2*(d+1)),
      max_eq_right (by linarith : 0 ≤ 3*(n:ℝ)-2*x-2*(d+1)),
      max_eq_right h,max_eq_right (by linarith)]
    nlinarith
  · have h1 : max 0 ((n:ℝ)+2*x-2*(d+1)) ≤ 2*x := max_le (by linarith) (by linarith)
    have h2 : max 0 (3*(n:ℝ)-2*x-2*(d+1)) ≤ 2*((n:ℝ)-x) := max_le (by linarith) (by linarith)
    rw [max_eq_left (le_of_not_ge h)]
    nlinarith [sq_nonneg (max 0 ((n:ℝ)-2*d))]

theorem projected (hs : s ∈ states n i) (d : ℕ) :
    load n d s ≤ 2 * (n:ℝ) * s.1.card + tail n d := by
  induction i generalizing s d with
  | zero =>
    simp only [states,mem_singleton] at hs
    simp [hs,load,empty,tail]
    positivity
  | succ i ih =>
    obtain ⟨u,hu,h⟩ := mem_biUnion.mp (show s ∈ (states n i).biUnion _ from hs)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hok⟩ := mem_filter.mp hy
    have h1 := shiftL n d (insert y u.2.1)
    have h2 := shiftR n d (insert y u.2.2)
    rw [sum_insert hok.2.1] at h1
    rw [sum_insert hok.2.2] at h2
    have h3 := ih hu (d+1)
    unfold load at h3
    simp only [load,step,card_insert_of_notMem hok.1,Nat.cast_add,Nat.cast_one]
    linarith [extra d (mem_range.mp hy)]

end Sweep
end

/- A Chernoff bound on all reachable states, at every row. -/

noncomputable section
namespace Sweep
open Finset
variable {n i : ℕ} {s : State}

def col (n _x : ℕ) := 2*(n:ℝ)
def aW (n x : ℕ) := -L n 0 x
def bW (n x : ℕ) := -R n 0 x

def signed (n : ℕ) (f : ℕ → ℝ) (A : Finset ℕ) :=
  2 * ∑ x ∈ A, f x - ∑ x ∈ range n, f x

def score (n : ℕ) (s : State) : ℝ :=
  signed n (col n) s.1 + signed n (aW n) s.2.1 + signed n (bW n) s.2.2

lemma weights {x : ℕ} (h : x ∈ range n) :
    aW n x = -((n:ℝ)+2*x) ∧ bW n x = -(3*(n:ℝ)-2*x) := by
  have hx : (x:ℝ) < n := by exact_mod_cast mem_range.mp h
  simp [aW,bW,L,R,max_eq_right (by positivity : 0 ≤ (n:ℝ)+2*x),
    max_eq_right (by linarith : 0 ≤ 3*(n:ℝ)-2*x)]

lemma score_ge (hs : s ∈ states n i) : (n:ℝ)^2 ≤ score n s := by
  have hw : ∑ x ∈ range n, aW n x + ∑ x ∈ range n, bW n x = -4*(n:ℝ)^2 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ range n, -4*(n:ℝ) := by
        apply sum_congr rfl;intro x hx
        rw [(weights hx).1,(weights hx).2];ring
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];ring
  have hp := projected hs 0
  simp only [load,tail,Nat.cast_zero,mul_zero,sub_zero,max_eq_right (Nat.cast_nonneg n)] at hp
  unfold score signed
  simp only [col,sum_const,card_range,nsmul_eq_mul]
  simp only [aW,bW,sum_neg_distrib] at hw ⊢
  linarith

def pair (u x : ℝ) := Real.exp (u*x) + Real.exp (-(u*x))

lemma mgf (n : ℕ) (u : ℝ) (f : ℕ → ℝ) :
    ∑ A ∈ (range n).powerset, Real.exp (u * signed n f A) =
      ∏ x ∈ range n, pair u (f x) := by
  unfold pair
  rw [prod_add (fun x => Real.exp (u*f x)) (fun x => Real.exp (-(u*f x)))]
  apply sum_congr rfl
  intro A hA
  rw [← Real.exp_sum,← Real.exp_sum,← Real.exp_add,sum_neg_distrib,
    ← mul_sum, ← mul_sum, sum_sdiff_eq_sub (mem_powerset.mp hA)]
  unfold signed
  congr 1;ring

lemma factor (n : ℕ) (u : ℝ) :
    ∑ s ∈ space n, Real.exp (u * score n s) =
      ∏ x ∈ range n, pair u (col n x) * pair u (aW n x) * pair u (bW n x) := by
  rw [prod_mul_distrib,prod_mul_distrib,← mgf,← mgf,← mgf,mul_assoc,sum_mul_sum]
  unfold space
  rw [sum_product,sum_mul]
  apply sum_congr rfl;intro c _
  rw [sum_product,mul_sum]
  apply sum_congr rfl;intro a _
  rw [mul_sum]
  apply sum_congr rfl;intro b _
  simp only [score,mul_add,Real.exp_add,mul_assoc]

lemma pair_le (u x : ℝ) : pair u x ≤ 2 * Real.exp ((u*x)^2/2) := by
  have h := Real.cosh_le_exp_half_sq (u*x)
  rw [Real.cosh_eq] at h
  unfold pair;linarith

lemma variance {x : ℕ} (hx : x ∈ range n) :
    (col n x)^2 + (aW n x)^2 + (bW n x)^2 ≤ 14*(n:ℝ)^2 := by
  have hh : (x:ℝ) < n := by exact_mod_cast mem_range.mp hx
  rw [col,(weights hx).1,(weights hx).2]
  nlinarith [mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg (α:=ℝ) x)]

lemma pair_nonneg (u x : ℝ) : 0 ≤ pair u x := by unfold pair;positivity

lemma total_bound (n : ℕ) (u : ℝ) :
    ∑ s ∈ space n, Real.exp (u * score n s) ≤
      (8 * Real.exp (7*u^2*(n:ℝ)^2)) ^ n := by
  rw [factor]
  refine le_trans (b:=∏ _x ∈ range n, 8 * Real.exp (7*u^2*(n:ℝ)^2)) ?_ (by simp)
  apply prod_le_prod (fun x _ => mul_nonneg (mul_nonneg (pair_nonneg _ _) (pair_nonneg _ _))
    (pair_nonneg _ _))
  intro x hx
  refine (mul_le_mul (mul_le_mul (pair_le u _) (pair_le u _) (pair_nonneg _ _)
    (by positivity)) (pair_le u _) (pair_nonneg _ _) (by positivity)).trans ?_
  have hp : (u * col n x)^2/2 + (u * aW n x)^2/2 + (u * bW n x)^2/2 ≤
      7*u^2*(n:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (variance hx) (sq_nonneg u)]
  have h := Real.exp_le_exp.mpr hp
  rw [Real.exp_add,Real.exp_add] at h
  linarith

def base : ℝ := 8 * Real.exp (-(1/28))

theorem states_bound (hn : 0 < n) (i : ℕ) : ((states n i).card : ℝ) ≤ base ^ n := by
  let u : ℝ := 1/(14*n)
  have hu : 0 < u := by unfold u;positivity
  have h : ((states n i).card:ℝ) * Real.exp (u*(n:ℝ)^2) ≤
      (8 * Real.exp (7*u^2*(n:ℝ)^2)) ^ n := by
    calc
      _ = ∑ _s ∈ states n i, Real.exp (u*(n:ℝ)^2) := by simp
      _ ≤ ∑ s ∈ states n i, Real.exp (u * score n s) := sum_le_sum fun _ hs =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (score_ge hs) hu.le)
      _ ≤ ∑ s ∈ space n, Real.exp (u * score n s) :=
        sum_le_sum_of_subset_of_nonneg (fun _ hs => inside hs) fun _ _ _ => (Real.exp_pos _).le
      _ ≤ _ := total_bound n u
  apply le_of_mul_le_mul_right _ (Real.exp_pos (u*(n:ℝ)^2))
  refine h.trans_eq ?_
  rw [base,mul_pow,mul_pow,mul_assoc (8^n),← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add]
  congr 2
  unfold u;field_simp;ring

theorem strict : 0 < base ∧ base < 8 := by
  have h := Real.exp_lt_one_iff.mpr (by norm_num : -(1/28:ℝ) < 0)
  unfold base;constructor
  · positivity
  · linarith

end Sweep
end

/- Correctness of the moving masks for arbitrary continuations. -/

namespace Sweep
open Finset
variable {n k : ℕ}

def allowed (s : State) (d x : ℕ) : Prop :=
  x ∉ s.1 ∧ x+d ∉ s.2.1 ∧ ¬(d ≤ x ∧ x-d ∈ s.2.2)

def apart (i x j y : ℕ) : Prop := x ≠ y ∧ x+j ≠ y+i ∧ x+i ≠ y+j

def valid (s : State) (p : Fin k → Fin n) : Prop :=
  (∀ i, allowed s i.val (p i).val) ∧
  ∀ i j, i < j → apart i.val (p i).val j.val (p j).val

instance (s : State) : DecidablePred (valid (k:=k) (n:=n) s) :=
  fun p => by unfold valid allowed apart; infer_instance

lemma allowed_zero (s : State) (x : ℕ) : allowed s 0 x ↔ safe s x := by simp [allowed,safe]

lemma shiftr (s : State) (d x y : ℕ) (hy : y < n) :
    (d ≤ y ∧ y-d ∈ right n (insert x s.2.2)) ↔
      (d+1 ≤ y ∧ y-(d+1) ∈ s.2.2) ∨ x+(d+1) = y := by
  rw [right_mem _ (show y-d < n by omega),mem_insert, Nat.sub_sub]
  grind

lemma allowed_step (s : State) (d x y : ℕ) (hy : y < n) :
    allowed (step n s x) d y ↔ allowed s (d+1) y ∧ apart 0 x (d+1) y := by
  simp only [allowed,step,mem_insert,left_mem,shiftr s d x y hy,apart]
  rw [Nat.add_assoc]
  grind

lemma valid_cons (s : State) (x : Fin n) (p : Fin k → Fin n) :
    valid s (Fin.cons x p : Fin (k+1) → Fin n) ↔
    safe s x.val ∧ valid (step n s x.val) p := by
  simp only [valid,Fin.forall_fin_succ,Fin.val_zero,Fin.cons_zero,Fin.cons_succ,
    Fin.val_succ,allowed_zero,Fin.succ_lt_succ_iff,Fin.succ_pos,Fin.not_lt_zero,
    false_implies,true_implies,true_and]
  constructor
  · rintro ⟨⟨hx,hp⟩,h0,hh⟩
    refine ⟨hx,fun i => (allowed_step _ _ _ _ (p i).isLt).mpr ⟨hp i,h0 i⟩,?_⟩
    intro i j hij
    have he := hh i j hij
    unfold apart at he ⊢
    omega
  · rintro ⟨hx,hp,hh⟩
    have ht (i) := (allowed_step _ _ _ _ (p i).isLt).mp (hp i)
    refine ⟨⟨hx,fun i => (ht i).1⟩,fun i => (ht i).2,?_⟩
    intro i j hij
    have he := hh i j hij
    unfold apart at he ⊢
    omega

lemma valid_empty (p : Fin n → Fin n) :
    valid empty p ↔ Function.Injective p ∧
      Function.Injective (fun i => ((p i).val:ℤ) - i.val) ∧
      Function.Injective (fun i => ((p i).val:ℤ) + i.val) := by
  simp [valid,allowed,empty]
  constructor
  · intro h
    have hn (i j : Fin n) (hij : i ≠ j) : apart i.val (p i).val j.val (p j).val := by
      rcases lt_or_gt_of_ne hij with hh|hh
      · exact h i j hh
      have ht := h j i hh
      unfold apart at ht ⊢
      omega
    refine ⟨?_,?_,?_⟩ <;> intro i j h <;> by_contra he <;> have hv := hn i j he <;>
      unfold apart at hv <;> grind
  · rintro ⟨hc,hd,ha⟩ i j hij
    have h1 := mt (@hc i j) hij.ne
    have h2 := mt (@hd i j) hij.ne
    have h3 := mt (@ha i j) hij.ne
    unfold apart
    grind

end Sweep

/- Reference counts are used only to bound the rounded transfer. -/

namespace Sweep
open Finset

def advance (n : ℕ) (w : State → ℕ) (s : State) : ℕ :=
  ∑ x : Fin n, if safe s x.val then w (step n s x.val) else 0

def count (n k : ℕ) (s : State) :=
  (univ.filter (valid (k:=k) (n:=n) s)).card

lemma count_zero (n : ℕ) (s : State) : count n 0 s = 1 := by
  rw [count,card_filter]
  simp [valid]

lemma count_step (n k : ℕ) (s : State) : count n (k+1) s = advance n (count n k) s := by
  rw [count,card_filter,← Equiv.sum_comp (Fin.consEquiv (n:=k) (fun _ => Fin n)),
    Fintype.sum_prod_type,advance]
  apply sum_congr rfl
  intro x _
  split
  next h =>
    rw [count,card_filter]
    apply sum_congr rfl
    intro p _
    change (if valid s (Fin.cons x p : Fin (k+1) → Fin n) then 1 else 0) = _
    simp only [valid_cons,h,true_and]
  next h =>
    apply sum_eq_zero
    intro p _
    change (if valid s (Fin.cons x p : Fin (k+1) → Fin n) then 1 else 0) = _
    simp only [valid_cons,h,false_and,if_false]

lemma count_bound (n k : ℕ) (s : State) : count n k s ≤ n^k := by
  simpa [count,Fintype.card_fun] using card_le_univ (univ.filter (valid (k:=k) (n:=n) s))

lemma counts_queens (n : ℕ) : Green97.numQueens n = count n n empty := by
  unfold Green97.numQueens count
  apply card_bij (fun p _ => p.toFun)
  · intro p h
    exact mem_filter.mpr ⟨mem_univ _, (valid_empty p).mpr ⟨p.injective,(mem_filter.mp h).2⟩⟩
  · intro p _ q _ h
    exact Equiv.ext (congrFun h)
  · intro p h
    obtain ⟨hi,hv⟩ := (valid_empty p).mp (mem_filter.mp h).2
    exact ⟨Equiv.ofBijective p ⟨hi,Finite.injective_iff_surjective.mp hi⟩,
      mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

end Sweep

/- Store just three base-(n+1) digits and a shift. -/

namespace Sweep
abbrev Code := ℕ × ℕ

def pack (n x : ℕ) : Code :=
  let b := n+1
  let k := Nat.log b x - 2
  (k,x/b^k)

def read (n : ℕ) (z : Code) := z.2 * (n+1)^z.1
def chop (n x : ℕ) := read n (pack n x)

variable {n k x : ℕ}

lemma chop_le (n x : ℕ) : chop n x ≤ x := Nat.div_mul_le_self _ _

lemma small (hn : 0 < n) (hx : x ≤ n^k) :
    (pack n x).1 ≤ k ∧ (pack n x).2 < (n+1)^3 := by
  have hb : 1 < n+1 := by omega
  constructor
  · have hh : Nat.log (n+1) x ≤ Nat.log (n+1) ((n+1)^k) :=
      Nat.log_mono_right (hx.trans (Nat.pow_le_pow_left (by omega) k))
    rw [Nat.log_pow hb] at hh
    exact Nat.le_trans (Nat.sub_le _ _) hh
  · apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (n+1)^(Nat.log (n+1) x - 2))).mpr
    rw [← pow_add]
    exact (Nat.lt_pow_succ_log_self hb x).trans_le (Nat.pow_le_pow_right (by omega) (by omega))

lemma chop_loss (hn : 0 < n) (x : ℕ) :
    (x:ℝ) ≤ (1+1/(n:ℝ)^2) * (chop n x:ℝ) := by
  let k := Nat.log (n+1) x - 2
  let m := (n+1)^k
  have hm : 0 < m := by unfold m;positivity
  have hd : n^2 * x ≤ n^2 * chop n x + chop n x := by
    by_cases hk : k = 0
    · have hc : chop n x = x := by simp [chop,read,pack,show Nat.log (n+1) x - 2 = 0 from hk]
      rw [hc];omega
    have hn' : 2 ≤ Nat.log (n+1) x := by unfold k at hk;omega
    have hx : x ≠ 0 := by intro h;rw [h] at hn';simp at hn'
    have htop : m * n^2 ≤ x := by
      calc
        _ ≤ m * (n+1)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = (n+1)^Nat.log (n+1) x := Nat.pow_sub_mul_pow _ hn'
        _ ≤ _ := Nat.pow_log_le_self _ hx
    have hmant : n^2 ≤ x/m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm];exact htop)
    have h1 : n^2 * (x%m) ≤ chop n x :=
      Nat.mul_le_mul hmant (Nat.mod_lt x hm).le
    have h2 : chop n x + x%m = x := by
      change x/m*m + x%m = x
      rw [mul_comm,Nat.div_add_mod]
    nlinarith only [h1,congrArg (fun y => n^2*y) h2]
  have hr : (n:ℝ)^2*x ≤ (n:ℝ)^2*chop n x + chop n x := by exact_mod_cast hd
  field_simp
  linarith

end Sweep

/- Approximate transfer and accumulation of local rounding errors. -/

namespace Sweep
open Finset
variable {n : ℕ}

def transfer (n : ℕ) (v : State → Code) (s : State) : Code :=
  pack n (advance n (read n ∘ v) s)

def value (n : ℕ) : ℕ → State → Code
  | 0 => fun _ => (0,1)
  | k+1 => transfer n (value n k)

def mass (n k : ℕ) := read n ∘ value n k

def estimate (n : ℕ) := mass n n empty

lemma mass_step (n k : ℕ) (s : State) : mass n (k+1) s = chop n (advance n (mass n k) s) := rfl

lemma advance_le {v w : State → ℕ} (s : State) (h : ∀ s, v s ≤ w s) :
    advance n v s ≤ advance n w s := by
  apply sum_le_sum;intro i _;split
  · exact h _
  · exact le_rfl

lemma advance_scale {v w : State → ℕ} {a : ℝ} (s : State) (h : ∀ s, (v s:ℝ) ≤ a * w s) :
    (advance n v s:ℝ) ≤ a * advance n w s := by
  unfold advance
  rw [Nat.cast_sum,Nat.cast_sum,mul_sum]
  apply sum_le_sum; intro i _
  split
  · exact h _
  · simp

lemma under (n k : ℕ) (s : State) : mass n k s ≤ count n k s := by
  induction k generalizing s with
  | zero => rw [count_zero];simp [mass,read,value]
  | succ k ih =>
    rw [count_step,mass_step]
    exact (chop_le _ _).trans (advance_le s ih)

theorem storage (hn : 0 < n) (k : ℕ) (s : State) :
    (value n k s).1 ≤ k ∧ (value n k s).2 < (n+1)^3 := by
  cases k with
  | zero =>
    have h : 1 < (n+1)^3 := one_lt_pow₀ (by omega) (by decide)
    exact ⟨le_refl 0,h⟩
  | succ k =>
    exact small hn ((advance_le s (under n k)).trans
      ((count_step n k s).symm.trans_le (count_bound _ _ _)))

lemma approx (hn : 0 < n) (k : ℕ) (s : State) :
    (count n k s:ℝ) ≤ (1+1/(n:ℝ)^2)^k * mass n k s := by
  induction k generalizing s with
  | zero => rw [count_zero];simp [mass,value,read]
  | succ k ih =>
    rw [count_step,mass_step,pow_succ,mul_assoc]
    exact (advance_scale s ih).trans
      (mul_le_mul_of_nonneg_left (chop_loss hn _) (by positivity))

theorem error (hn : 0 < n) :
    (estimate n:ℝ) ≤ Green97.numQueens n ∧
    (Green97.numQueens n:ℝ) ≤ Real.exp (1/(n:ℝ)) * estimate n := by
  rw [counts_queens]
  refine ⟨Nat.cast_le.mpr (under _ _ _),(approx hn _ _).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ (Real.exp (1/(n:ℝ)^2)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by rw [add_comm];exact Real.add_one_le_exp _) n
    _ = _ := by rw [← Real.exp_nat_mul];congr 1;field_simp

end Sweep

/- Layered version. Each output coordinate is a gate with at most n
inputs from the next layer. The initial layer has only the empty state. -/

namespace Sweep
open Finset
abbrev Layer (n i : ℕ) := ↥(states n i) → Code

def gate (n i : ℕ) (v : Layer n (i+1)) (s : ↥(states n i)) : Code :=
  pack n (∑ x : Fin n, if h : safe s.val x.val then
    read n (v ⟨step n s.val x.val,arrives s.prop x.isLt h⟩) else 0)

def network (n : ℕ) : (k i : ℕ) → Layer n i
  | 0,_ => fun _ => (0,1)
  | k+1,i => gate n i (network n k (i+1))

def start (n : ℕ) : ↥(states n 0) := ⟨empty,by simp [states]⟩
def output (n : ℕ) : ℕ := read n (network n n 0 (start n))

lemma network_eq (n k i : ℕ) (s : ↥(states n i)) :
    network n k i s = value n k s.val := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [network,value,gate,transfer,advance]
    apply congrArg (pack n)
    apply sum_congr rfl
    intro x _
    split
    · rw [ih];rfl
    · rfl

theorem network_storage {n : ℕ} (hn : 0 < n) (k i : ℕ) (s : ↥(states n i)) :
    (network n k i s).1 ≤ k ∧ (network n k i s).2 < (n+1)^3 := by
  rw [network_eq]
  exact storage hn _ _

def gates (n : ℕ) := ∑ i ∈ range (n+1), (states n i).card

theorem gate_bound {n : ℕ} (hn : 0 < n) : (gates n:ℝ) ≤ (n+1) * base ^ n := by
  unfold gates
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum (s:=range (n+1)) (fun i _ => states_bound hn i))
  simp

theorem accuracy {n : ℕ} (hn : 0 < n) :
    (output n:ℝ) ≤ Green97.numQueens n ∧
    (Green97.numQueens n:ℝ) ≤ Real.exp (1/(n:ℝ)) * output n := by
  rw [output,network_eq]
  exact error hn

open Asymptotics Filter Topology

theorem ratio :
    (fun n : ℕ => (Green97.numQueens n : ℝ)) ~[atTop] (fun n => (output n : ℝ)) := by
  apply IsLittleO.of_bound
  intro c hc
  have ht : Tendsto (fun n : ℕ => Real.exp (1/(n:ℝ))) atTop (𝓝 1) := by
    simpa using (show Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).rexp
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds (show 1 < 1+c by linarith))]
    with n hn he
  obtain ⟨hl,hu⟩ := accuracy hn
  change ‖(Green97.numQueens n:ℝ) - output n‖ ≤ c * ‖(output n:ℝ)‖
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hl),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hh := hu.trans (mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg _))
  linarith

end Sweep

noncomputable def OMA.answer : ℕ → ℝ := fun n => (Sweep.output n:ℝ)

theorem OMA.solution : Green97.green_97.answer = OMA.answer → type_of% @Green97.green_97 := by
  intro h
  rw [h]
  exact Sweep.ratio
