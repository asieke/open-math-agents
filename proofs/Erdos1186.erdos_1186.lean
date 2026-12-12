import FormalConjectures.ErdosProblems.«1186»
import Mathlib

/-!
# Sparse prediction and a critical exponent for the monochromatic progression constants
Erdős problem 1186. https://www.erdosproblems.com/1186
Proof by @asieke with GPT-6.3 Astra.

Here is a series formula in k. The coefficients require only subexponentially
many evaluations in n at each fixed positive k. The compression theorem
and the error bounds on the coefficients are the main point.

For n ≥ 1 take t = floor(n^(1/(2k))), W = floor(n/t)+1 and m = floor(2n/t²).
Use t rows. In each row write two strings of m symbols in {0,…,n}.
Treat them as two sets of nonzero symbols, ignoring repeats. Strings
may overlap and the two sets may be empty. These are the only inputs.

At x = 1,…,n take row floor((x−1)/W). For each of its two sets count
the k-term progressions in [1,n] of step at least W containing x whose
other terms lie in the set. The bit at x is one if the first count is
at most the second. Let E be the number of those long progressions
on which the resulting bits agree. Define the real function

    F(k) = length of {x in [0,1] where ∑_{n≥1} exp(n x) ∑_{strings} exp(−E/n) converges}.

The n=0 term in the formalization has no effect. We prove F(k) = δ(k)
for every positive k and hence the requested Θ relation. No assumption
about convergence of the densities is needed. This is an analytic
expression in terms of explicit sparse votes. It does not give elementary
decay in k or the numerical value at k=3. Convergence at the boundary
and the cost of truncating the outer series are left open.

## Why the sparse family suffices

Take any colouring. For one block of W consecutive sites, draw a sample
independently with probability p=1/t² per site and record sampled colours
in the two sets. The expected vote counting the other k−1 sites is p^(k−1)
times the true count. A pair of distinct sites belongs to at most k²
progressions. For one site and one bit this bounds the number of dependent
pairs of votes by k⁴ n. A second moment argument and a weighted average
give a simultaneous choice of sample with size ≤ 2n/t² and small total
absolute error on the block. No long progression hits the block twice,
so we can replace all its bits at once. Repeat on the current colouring,
drawing a new sample for each block. The integer code length is at most
4n/t symbols. The (n+1)^(2mt) possible inputs have logarithmic count o(n).

For B = A(n,k)/n² and r = 12(k⁴+1)/t, every input satisfies E/n² ≥ B−r
by counting short steps. Some input has E/n² ≤ B+r by the sweep. Thus
the series converges geometrically in its tail for x < δ(k), while for
x > δ(k) infinitely many terms are at least one.

See SketchAP.small_mask, change_bill, choose_page, sweep, compress,
score_lower, score_upper, subexponential, partition_le, partition_ge, below and above.
For context on polynomial approximation for almost sparse constraint problems,
see Fotakis, Lampis and Paschos, https://arxiv.org/abs/1507.04391.
Here a bounded pair count and a partition into short intervals allow
a direct argument specific to the sparse progression system.
-/

open Finset
namespace SketchAP
noncomputable section

abbrev Mask := Finset ℕ

def wt (U : Mask) (p : ℝ) (M : Mask) : ℝ := ∏ i ∈ U, if i ∈ M then p else 1-p
def avg (U : Mask) (p : ℝ) (f : Mask → ℝ) := ∑ M ∈ U.powerset, wt U p M * f M
def test (S M : Mask) : ℝ := if S ⊆ M then 1 else 0

variable {U V S T : Mask} {p : ℝ}

theorem wt_nn (U M : Mask) (hp : 0 ≤ p) (hq : p ≤ 1) : 0 ≤ wt U p M :=
  prod_nonneg fun _ _ => by split <;> linarith

theorem avg_ins {i : ℕ} (hi : i ∉ U) (p : ℝ) (f : Mask → ℝ) :
    avg (insert i U) p f = (1-p) * avg U p f + p * avg U p (fun M => f (insert i M)) := by
  unfold avg
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun M hM => ?_
    have hm : i ∉ M := fun h => hi (mem_powerset.mp hM h)
    unfold wt
    rw [prod_insert hi,if_neg hm,mul_assoc]
  · refine sum_congr rfl fun M _ => ?_
    unfold wt
    rw [prod_insert hi,if_pos (mem_insert_self _ _),mul_assoc]
    have eq : (∏ j ∈ U, if j ∈ insert i M then p else 1-p) =
        ∏ j ∈ U, if j ∈ M then p else 1-p := by
      refine prod_congr rfl fun j hj => ?_
      simp [show j ≠ i from fun h => hi (h ▸ hj)]
    rw [eq]

theorem avg_test (p : ℝ) (hs : S ⊆ U) : avg U p (test S) = p ^ S.card := by
  induction U using Finset.induction_on generalizing S with
  | empty =>
    have : S = ∅ := by simpa using hs
    simp [this,test,avg,wt]
  | @insert i U hi ih =>
    rw [avg_ins hi]
    by_cases h : i ∈ S
    · have zero : avg U p (test S) = 0 := by
        refine sum_eq_zero fun M hm => ?_
        have h' : ¬ S ⊆ M := fun e => hi (mem_powerset.mp hm (e h))
        simp [test,h']
      have eq : (fun M => test S (insert i M)) = test (S.erase i) := by
        funext M
        simp only [test,subset_insert_iff]
      rw [zero,eq,ih (subset_insert_iff.mp hs),mul_zero,zero_add,
        ← pow_succ',card_erase_add_one h]
    · have eq : (fun M => test S (insert i M)) = test S := by
        funext M
        simp [test,subset_insert_iff_of_notMem h]
      rw [eq,ih ((subset_insert_iff_of_notMem h).mp hs)]
      ring

theorem avg_const (U : Mask) (p c : ℝ) : avg U p (fun _ => c) = c := by
  have e := avg_test p (empty_subset U)
  simp [test,avg] at e
  unfold avg
  rw [← sum_mul,e,one_mul]

theorem avg_add (U : Mask) (p : ℝ) (f g : Mask → ℝ) :
    avg U p (fun M => f M + g M) = avg U p f + avg U p g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (U : Mask) (p : ℝ) (f g : Mask → ℝ) :
    avg U p (fun M => f M - g M) = avg U p f - avg U p g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (U : Mask) (p c : ℝ) (f : Mask → ℝ) :
    avg U p (fun M => c * f M) = c * avg U p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem avg_sum {α : Type} (U : Mask) (p : ℝ) (s : Finset α) (f : α → Mask → ℝ) :
    avg U p (fun M => ∑ i ∈ s, f i M) = ∑ i ∈ s, avg U p (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem avg_size (U : Mask) (p : ℝ) :
    avg U p (fun M => M.card) = U.card * p := by
  have e : avg U p (fun M => M.card) =
      avg U p (fun M => ∑ i ∈ U, test {i} M) := by
    refine sum_congr rfl fun M hM => ?_
    simp [test,inter_eq_right.mpr (mem_powerset.mp hM)]
  rw [e,avg_sum U p U (fun i => test {i})]
  rw [sum_congr rfl (g := fun _ => p) (fun i hi => by
    rw [avg_test p (singleton_subset_iff.mpr hi),card_singleton,pow_one])]
  simp

theorem witness (hp : 0 ≤ p) (hq : p ≤ 1) (U : Mask) (f : Mask → ℝ) :
    ∃ M ∈ U.powerset, f M ≤ avg U p f := by
  obtain ⟨M,hM,e⟩ := exists_min_image U.powerset f (powerset_nonempty U)
  refine ⟨M,hM,?_⟩
  calc
    f M = avg U p (fun _ => f M) := (avg_const ..).symm
    _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (e i hi) (wt_nn _ _ hp hq)

end
end SketchAP

open Finset
namespace SketchAP
noncomputable section
variable {U S T : Mask} {p : ℝ}

theorem moment (p : ℝ) (hs : S ⊆ U) (ht : T ⊆ U) :
    avg U p (fun M => (test S M - p^S.card)*(test T M - p^T.card)) =
      p^(S ∪ T).card - p^S.card * p^T.card := by
  have e : (fun M => (test S M - p^S.card)*(test T M - p^T.card)) =
      fun M => test (S ∪ T) M - p^S.card*test T M - p^T.card*test S M + p^S.card*p^T.card := by
    funext M
    have g : test (S ∪ T) M = test S M * test T M := by
      by_cases u : S ⊆ M <;> by_cases v : T ⊆ M <;> simp [test,union_subset_iff,u,v]
    rw [g]
    ring
  rw [e,avg_add,avg_sub,avg_sub,avg_const,avg_mul,avg_mul,avg_test _ hs,avg_test _ ht,
    avg_test _ (union_subset hs ht)]
  ring

theorem weighted_pair (hp : 0 ≤ p) (hq : p ≤ 1) (hs : S ⊆ U) (ht : T ⊆ U) :
    avg U p (fun M => (test S M - p^S.card)*(test T M - p^T.card)) ≤
      if Disjoint S T then 0 else p^S.card := by
  rw [moment _ hs ht]
  split
  · rename_i h
    rw [card_union_of_disjoint h,pow_add,sub_self]
  · exact (sub_le_self _ (by positivity)).trans
      (pow_le_pow_of_le_one hp hq (card_le_card subset_union_left))

variable {α : Type} {A : Finset α} {e : α → Mask} {s b : ℕ}

def tally (A : Finset α) (e : α → Mask) (M : Mask) := (A.filter fun i => e i ⊆ M).card

theorem variance (hp : 0 ≤ p) (hq : p ≤ 1)
    (he : ∀ i ∈ A, e i ⊆ U) (hs : ∀ i ∈ A, (e i).card = s)
    (hb : ∀ i ∈ A, (A.filter fun j => ¬ Disjoint (e i) (e j)).card ≤ b) :
    avg U p (fun M => ((tally A e M : ℝ) - p^s*A.card)^2) ≤ A.card*(b:ℝ)*p^s := by
  let f := fun i M => test (e i) M - p^(e i).card
  have rep (M : Mask) : (tally A e M : ℝ) - p^s*A.card = ∑ i ∈ A, f i M := by
    dsimp only [f]
    rw [sum_sub_distrib,sum_congr rfl (f := fun i => p^(e i).card) (g := fun _ => p^s) (fun i hi => by rw [hs i hi])]
    simp only [test,tally,sum_boole,sum_const,nsmul_eq_mul,mul_comm]
  have sq : (fun M => ((tally A e M : ℝ) - p^s*A.card)^2) =
      fun M => ∑ i ∈ A, ∑ j ∈ A, f i M * f j M := by
    funext M
    rw [rep,pow_two,sum_mul_sum]
  rw [sq,avg_sum U p A (fun i M => ∑ j ∈ A, f i M * f j M)]
  calc
    _ ≤ ∑ _i ∈ A, (b:ℝ)*p^s := by
      refine sum_le_sum fun i hi => ?_
      rw [avg_sum U p A (fun j M => f i M * f j M)]
      calc
        _ ≤ ∑ j ∈ A, if Disjoint (e i) (e j) then (0:ℝ) else p^(e i).card :=
          sum_le_sum fun j hj => weighted_pair hp hq (he i hi) (he j hj)
        _ = ((A.filter fun j => ¬ Disjoint (e i) (e j)).card:ℝ)*p^s := by
          rw [sum_ite,hs i hi]
          simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb i hi) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

theorem avg_mono (hp : 0 ≤ p) (hq : p ≤ 1) {f g : Mask → ℝ}
    (h : ∀ M, f M ≤ g M) : avg U p f ≤ avg U p g :=
  sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (h M) (wt_nn _ _ hp hq)

theorem l1 (hp : 0 ≤ p) (hq : p ≤ 1) (f : Mask → ℝ) {D B : ℝ} (hB : 0 < B)
    (h : avg U p (fun M => f M ^ 2) ≤ D*B^2) :
    avg U p (fun M => |f M|) ≤ (D+1)*B := by
  have a : 0 ≤ D*B^2 := le_trans (sum_nonneg fun M _ =>
    mul_nonneg (wt_nn _ _ hp hq) (sq_nonneg (f M))) h
  have m : avg U p (fun M => 2*B*|f M|) ≤ avg U p (fun M => f M^2+B^2) := by
    refine avg_mono hp hq fun M => ?_
    nlinarith [sq_nonneg (|f M|-B),sq_abs (f M)]
  rw [avg_mul,avg_add,avg_const] at m
  apply le_of_mul_le_mul_left _ hB
  nlinarith only [a,h,m,sq_nonneg B]

end
end SketchAP

open Finset
namespace SketchAP

abbrev AP := ℕ × ℕ
abbrev Paint := ℕ → Bool
abbrev ground (n : ℕ) := Icc 1 n
@[simp] theorem ground_card (n : ℕ) : (ground n).card = n := by simp [ground]

def atPos (e : AP) (i : ℕ) := e.1 + i*e.2
def cells (k : ℕ) (e : AP) := (range k).image (atPos e)
def rest (k x : ℕ) (e : AP) := (cells k e).erase x
def pool (k n W : ℕ) := (ground n ×ˢ ground n).filter fun e =>
  W ≤ e.2 ∧ atPos e (k-1) ≤ n

variable {k n W x y : ℕ} {e : AP}

theorem spacing (he : e ∈ pool k n W) : W ≤ e.2 ∧ 1 ≤ e.2 ∧ e.2 ≤ n := by
  simp only [pool,mem_filter,mem_product,ground,mem_Icc] at he
  tauto

theorem cell_sub (he : e ∈ pool k n W) : cells k e ⊆ ground n := by
  obtain ⟨⟨h,_⟩,_,g⟩ := mem_filter.mp he |>.imp_left mem_product.mp
  have low := (mem_Icc.mp h).1
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_Icc.mpr ⟨low.trans (Nat.le_add_right ..),
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right e.2
      (Nat.le_sub_one_of_lt (mem_range.mp hi))) _) g⟩

theorem cell_card (he : e ∈ pool k n W) : (cells k e).card = k := by
  refine (card_image_of_injective _ ?_).trans (card_range k)
  intro i j h
  exact Nat.eq_of_mul_eq_mul_right (spacing he).2.1 (Nat.add_left_cancel h)

theorem gap (he : e ∈ pool k n W) (hx : x ∈ cells k e) (hy : y ∈ cells k e) (h : x < y) :
    x + W ≤ y := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  unfold atPos at *
  have hij : i < j := by
    by_contra! h'
    have := Nat.mul_le_mul_right e.2 h'
    omega
  have hv := Nat.mul_le_mul_right e.2 (show i+1 ≤ j from hij)
  rw [Nat.add_mul,one_mul] at hv
  have := (spacing he).1
  omega

theorem union_bound {α β : Type} [DecidableEq α] {A : Finset α} (B : Finset β)
    (P : α → β → Prop) [∀ j, DecidablePred fun i => P i j] {d : ℕ}
    (cover : ∀ i ∈ A, ∃ j ∈ B, P i j)
    (size : ∀ j ∈ B, (A.filter fun i => P i j).card ≤ d) : A.card ≤ B.card*d := by
  let f := fun j => A.filter fun i => P i j
  have hs : A ⊆ B.biUnion f := by
    intro i hi
    obtain ⟨j,hj,h⟩ := cover i hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,h⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ d size).trans_eq (smul_eq_mul ..)))

theorem through {A : Finset AP} (h : ∀ e ∈ A, e ∈ pool k n W ∧ x ∈ cells k e) :
    A.card ≤ k*n := by
  nth_rw 1 [← card_range k]
  apply union_bound (range k) (fun e i => atPos e i = x)
  · exact fun e he => mem_image.mp (h e he).2
  intro i _
  refine (card_le_card_of_injOn (t := range n) (fun e : AP => e.2-1) ?_ ?_).trans ?_
  · intro e he
    have hi := (spacing (h e (mem_filter.mp he).1).1).2
    exact mem_range.mpr (by change e.2-1 < n; omega)
  · intro e he f hf H
    obtain ⟨ha,hx⟩ := mem_filter.mp he
    obtain ⟨hb,hy⟩ := mem_filter.mp hf
    have h₁ := (spacing (h e ha).1).2
    have h₂ := (spacing (h f hb).1).2
    change e.2-1=f.2-1 at H
    have heq : e.2 = f.2 := by omega
    unfold atPos at hx hy
    rw [heq] at hx
    exact Prod.ext (by omega) heq
  · simp

theorem two_positions {i j : ℕ} {a b : AP} (hne : x ≠ y)
    (h₁ : atPos a i = x ∧ atPos a j = y) (h₂ : atPos b i = x ∧ atPos b j = y) : a=b := by
  have hij : i ≠ j := by
    rintro rfl
    exact hne (h₁.1.symm.trans h₁.2)
  have eq : ((i:ℤ)-j) * ((a.2:ℤ)-b.2) = 0 := by
    unfold atPos at h₁ h₂
    obtain ⟨hx,hy⟩ := h₁
    obtain ⟨hx',hy'⟩ := h₂
    zify at hx hy hx' hy'
    linear_combination hx - hy - hx' + hy'
  have h' := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hij))
  have ed : a.2=b.2 := by exact_mod_cast sub_eq_zero.mp h'
  have ha := h₁.1.trans h₂.1.symm
  unfold atPos at ha
  rw [ed] at ha
  exact Prod.ext (Nat.add_right_cancel ha) ed

theorem pair_degree (hne : x ≠ y) {A : Finset AP}
    (h : ∀ e ∈ A, x ∈ cells k e ∧ y ∈ cells k e) : A.card ≤ k^2 := by
  have sz : k^2 = (range k ×ˢ range k).card * 1 := by simp [pow_two]
  rw [sz]
  apply union_bound (range k ×ˢ range k) (fun e ij => atPos e ij.1 = x ∧ atPos e ij.2 = y)
  · intro e he
    obtain ⟨i,hi,hx⟩ := mem_image.mp (h e he).1
    obtain ⟨j,hj,hy⟩ := mem_image.mp (h e he).2
    exact ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,hx,hy⟩
  · intro ij _
    exact card_le_one.mpr fun _ ha _ hb =>
      two_positions hne (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem nearby {A : Finset AP} (h : ∀ e ∈ A, e ∈ pool k n W ∧ x ∈ cells k e)
    (e : AP) (he : e ∈ A) :
    (A.filter fun f => ¬ Disjoint (rest k x e) (rest k x f)).card ≤ k^3 := by
  have ec : (rest k x e).card = k-1 := by
    rw [rest,card_erase_of_mem (h e he).2,cell_card (h e he).1]
  apply le_trans _ (show (rest k x e).card*k^2 ≤ k^3 by
    rw [ec,show k^3=k*k^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.sub_le ..))
  apply union_bound (rest k x e) (fun f j => j ∈ rest k x f)
  · intro f hf
    exact not_disjoint_iff.mp (mem_filter.mp hf).2
  · intro j hj
    apply pair_degree (mem_erase.mp hj).1
    intro f hf
    obtain ⟨ha,hb⟩ := mem_filter.mp hf
    exact ⟨(mem_erase.mp hb).2, (h f (mem_filter.mp ha).1).2⟩

end SketchAP

open Finset
namespace SketchAP

abbrev Page := Mask × Mask
def record (c : Paint) (M : Mask) : Page :=
  (M.filter (fun i => c i = true),M.filter fun i => c i = false)

def names (P : Page) (b : Bool) := if b then P.1 else P.2

@[simp] theorem in_record {c : Paint} {M : Mask} {b : Bool} {i : ℕ} :
    i ∈ names (record c M) b ↔ i ∈ M ∧ c i = b := by
  cases b <;> simp [names,record]

def links (k n W x : ℕ) := (pool k n W).filter fun e => x ∈ cells k e
def votes (k n W x : ℕ) (P : Page) (b : Bool) :=
  ((links k n W x).filter fun e => rest k x e ⊆ names P b).card
def predict (k n W : ℕ) (P : Page) (x : ℕ) :=
  decide (votes k n W x P true ≤ votes k n W x P false)
def star (k n W x : ℕ) (c : Paint) (b : Bool) :=
  (links k n W x).filter fun e => ∀ j ∈ rest k x e, c j = b

variable {k n W x : ℕ} {c : Paint} {b : Bool} {e : AP}

theorem star_sub (he : e ∈ star k n W x c b) :
    e ∈ pool k n W ∧ x ∈ cells k e := mem_filter.mp (mem_filter.mp he).1

theorem votes_tally (M : Mask) :
    votes k n W x (record c M) b = tally (star k n W x c b) (rest k x) M := by
  unfold votes tally star
  congr 1
  ext e
  simp only [mem_filter,subset_iff,in_record]
  grind

theorem least_votes (k n W x : ℕ) (P : Page) (b : Bool) :
    votes k n W x P (predict k n W P x) ≤ votes k n W x P b := by
  unfold predict
  by_cases h : votes k n W x P true ≤ votes k n W x P false
  · cases b <;> simp [h]
  · cases b <;> simp [h,(not_le.mp h).le]

noncomputable section

def err (k n W x : ℕ) (c : Paint) (q : ℝ) (b : Bool) (M : Mask) :=
  |(votes k n W x (record c M) b : ℝ) - q * (star k n W x c b).card|

def total (k n W : ℕ) (c : Paint) (B : Mask) (q : ℝ) (M : Mask) :=
   ∑ i ∈ B, ∑ b : Bool, err k n W i c q b M

theorem mean_err {p D : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hd : 0 < D)
    (h : n * p^(k-1) ≤ D^2) (W x : ℕ) (c : Paint) (b : Bool) :
    avg (ground n) p (err k n W x c (p^(k-1)) b) ≤ ((k:ℝ)^4+1)*D := by
  let A := star k n W x c b
  have hA : ∀ e ∈ A, e ∈ pool k n W ∧ x ∈ cells k e := fun _ he => star_sub he
  have h₁ (e) (he : e ∈ A) : rest k x e ⊆ ground n :=
    (erase_subset ..).trans (cell_sub (hA e he).1)
  have h₂ (e) (he : e ∈ A) : (rest k x e).card = k-1 := by
    rw [rest,card_erase_of_mem (hA e he).2,cell_card (hA e he).1]
  have h₃ := variance hp hq h₁ h₂ (nearby hA)
  unfold err
  simp only [votes_tally]
  refine l1 hp hq (fun M => (tally A (rest k x) M : ℝ) - p^(k-1)*A.card) hd (h₃.trans ?_)
  calc
    _ ≤ ((k:ℝ)*n) * (↑(k^3 : ℕ):ℝ)*p^(k-1) := by
      gcongr
      exact_mod_cast through hA
    _ = (k:ℝ)^4*(n*p^(k-1)) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem mean_total {p D : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hd : 0 < D)
    (h : n * p^(k-1) ≤ D^2) (W : ℕ) (c : Paint) (B : Mask) :
    avg (ground n) p (total k n W c B (p^(k-1))) ≤
      (B.card:ℝ) * (2 * (((k:ℝ)^4+1)*D)) := by
  unfold total
  rw [avg_sum _ _ B (fun i M => ∑ b : Bool, err k n W i c (p^(k-1)) b M)]
  apply le_trans (b := ∑ _i ∈ B, ∑ _b : Bool, ((k:ℝ)^4+1)*D)
  · refine sum_le_sum fun i _ => ?_
    rw [avg_sum _ _ _ (err k n W i c (p^(k-1)))]
    exact sum_le_sum fun b _ => mean_err hp hq hd h W i c b
  · simp

theorem small_mask {p C : ℝ} (hp : 0 < p) (hq : p ≤ 1) (hn : 0 < n)
    (hc : 0 < C) (f : Mask → ℝ) (hf : ∀ M, 0 ≤ f M)
    (h : avg (ground n) p f ≤ C) :
    ∃ M ⊆ ground n, (M.card:ℝ) ≤ 2*n*p ∧ f M ≤ 2*C := by
  have hp' : 0 < n*p := by positivity
  obtain ⟨M,hM,hm⟩ := witness hp.le hq (ground n)
    (fun M => ((n:ℝ)*p)*f M + C*M.card)
  rw [avg_add,avg_mul,avg_mul,avg_size,ground_card] at hm
  have bound := mul_le_mul_of_nonneg_left h hp'.le
  refine ⟨M,mem_powerset.mp hM,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hc
    linarith only [hm,bound,mul_nonneg hp'.le (hf M)]
  · apply le_of_mul_le_mul_left _ hp'
    linarith only [hm,bound,mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) M.card)]

end
end SketchAP

open Finset
namespace SketchAP
noncomputable section

def charge (k : ℕ) (c : Paint) (e : AP) : ℝ :=
  if ∀ j ∈ cells k e, c j = c e.1 then 1 else 0
def bill (k n W : ℕ) (c : Paint) := ∑ e ∈ pool k n W, charge k c e
def term (k x : ℕ) (c : Paint) (b : Bool) (e : AP) : ℝ :=
  if x ∈ cells k e ∧ (∀ j ∈ rest k x e, c j = b) then 1 else 0
def swapBlock (B : Mask) (f c : Paint) : Paint := fun i => if i ∈ B then f i else c i

variable {k n W x : ℕ} {B : Mask} {e : AP}

theorem term_sum (k n W x : ℕ) (c : Paint) (b : Bool) :
    ∑ e ∈ pool k n W, term k x c b e = (star k n W x c b).card := by
  unfold term star links
  rw [sum_boole,filter_filter]

theorem term_eq (hk : 0 < k) (hx : x ∈ cells k e) (f c : Paint)
    (h : ∀ i ∈ rest k x e, f i = c i) : charge k f e = term k x c (f x) e := by
  have h₁ : e.1 ∈ cells k e := mem_image.mpr ⟨0,mem_range.mpr hk,by simp [atPos]⟩
  have hiff : (∀ j ∈ cells k e, f j = f e.1) ↔
      x ∈ cells k e ∧ (∀ j ∈ rest k x e, c j = f x) := by
    constructor
    · intro hc
      exact ⟨hx,fun j hj => (h j hj).symm.trans
        ((hc j (mem_erase.mp hj).2).trans (hc x hx).symm)⟩
    · rintro ⟨_,hc⟩
      have h' (j) (hj : j ∈ cells k e) : f j = f x := by
        by_cases hne : j = x
        · rw [hne]
        have hm := mem_erase.mpr ⟨hne,hj⟩
        exact (h j hm).trans (hc j hm)
      exact fun j hj => (h' j hj).trans (h' _ h₁).symm
  simp only [charge,term,hiff]

def narrow (W : ℕ) (B : Mask) := ∀ x ∈ B, ∀ y ∈ B, y < x + W

theorem single_change (hk : 0 < k) (he : e ∈ pool k n W) (hn : narrow W B)
    (f c : Paint) :
    charge k (swapBlock B f c) e - charge k c e =
      ∑ x ∈ B, (term k x c (f x) e - term k x c (c x) e) := by
  by_cases h : ∃ i ∈ B, i ∈ cells k e
  · obtain ⟨i,hi,hic⟩ := h
    have hrest (j) (hj : j ∈ rest k i e) : j ∉ B := by
      intro hjb
      obtain ⟨hne,hcj⟩ := mem_erase.mp hj
      rcases lt_or_gt_of_ne hne with g|g
      · exact (hn j hjb i hi).not_ge (gap he hcj hic g)
      · exact (hn i hi j hjb).not_ge (gap he hic hcj g)
    rw [sum_eq_single_of_mem i hi]
    · rw [term_eq hk hic (swapBlock B f c) c (fun j hj => if_neg (hrest j hj)),
        term_eq hk hic c c (fun _ _ => rfl)]
      simp [swapBlock,hi]
    · intro j hj hne
      have h₀ : j ∉ cells k e := fun h => hrest j (mem_erase.mpr ⟨hne,h⟩) hj
      simp [term,h₀]
  push Not at h
  have hs : ∑ i ∈ B, (term k i c (f i) e - term k i c (c i) e) = 0 :=
    sum_eq_zero fun i hi => by simp [term,h i hi]
  rw [hs,sub_eq_zero]
  have h₀ (i) (hi : i ∈ cells k e) : swapBlock B f c i = c i :=
    if_neg fun hb => h i hb hi
  have h₁ : e.1 ∈ cells k e := mem_image.mpr ⟨0,mem_range.mpr hk,by simp [atPos]⟩
  have e' : (∀ j ∈ cells k e, swapBlock B f c j = swapBlock B f c e.1) ↔
      ∀ j ∈ cells k e, c j = c e.1 := by
    simp only [h₀ _ h₁]
    exact forall_congr' fun j => forall_congr' fun hj => by rw [h₀ j hj]
  simp only [charge,e']

theorem change_bill (hk : 0 < k) (hn : narrow W B) (f c : Paint) (n : ℕ) :
    bill k n W (swapBlock B f c) - bill k n W c =
      ∑ x ∈ B, ((star k n W x c (f x)).card - ((star k n W x c (c x)).card:ℝ)) := by
  unfold bill
  rw [← sum_sub_distrib]
  simp_rw [← term_sum,← sum_sub_distrib]
  rw [sum_comm (s := B)]
  exact sum_congr rfl fun e he => single_change hk he hn f c

theorem predict_diff (k n W x : ℕ) (c : Paint) (M : Mask) (q : ℝ) :
    let b := predict k n W (record c M) x
    q * ((star k n W x c b).card - ((star k n W x c (c x)).card:ℝ)) ≤
      ∑ a : Bool, err k n W x c q a M := by
  intro b
  have h : (votes k n W x (record c M) b : ℝ) ≤ votes k n W x (record c M) (c x) :=
    by exact_mod_cast least_votes k n W x (record c M) (c x)
  by_cases hb : b = c x
  · simp only [hb,sub_self,mul_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  have e : (∑ a : Bool, err k n W x c q a M) =
      err k n W x c q b M + err k n W x c q (c x) M := by
    revert hb
    cases b <;> cases c x <;> simp [add_comm]
  rw [e]
  unfold err
  linarith only [h,neg_le_abs ((votes k n W x (record c M) b : ℝ)-q*(star k n W x c b).card),
    le_abs_self ((votes k n W x (record c M) (c x) : ℝ)-q*(star k n W x c (c x)).card)]

end
end SketchAP

open Finset
namespace SketchAP
noncomputable section
variable {k n t W : ℕ}

def width (n t : ℕ) := n / t + 1
def block (W j : ℕ) := Icc (j*W+1) ((j+1)*W)
theorem tight (W j : ℕ) : narrow W (block W j) := by
  intro x hx y hy
  simp only [block,mem_Icc,Nat.add_mul,one_mul] at hx hy
  omega
@[simp] theorem size_block (W j : ℕ) : (block W j).card = W := by
  simp only [block,Nat.card_Icc,Nat.add_mul,one_mul]
  omega

def slots (n t : ℕ) := 2*n / (t^2)
def valid (n t : ℕ) (P : Page) :=
  (P.1 ⊆ ground n ∧ P.1.card ≤ slots n t) ∧
  (P.2 ⊆ ground n ∧ P.2.card ≤ slots n t)
def toll (k n t W : ℕ) : ℝ := 4*(W+1:ℝ)*((k:ℝ)^4+1)*n/t

theorem numerical (ht : 0 < t) (hk : 0 < k) (h : t^(2*k) ≤ n) :
    (n:ℝ)*(1/(t:ℝ)^2)^(k-1) ≤ ((1/(t:ℝ)^2)^(k-1)*n/t)^2 := by
  have h₁ : (t:ℝ)^(2*k) ≤ n := by exact_mod_cast h
  rw [div_pow,one_pow,← pow_mul]
  have h₂ : (t:ℝ)^(2*(k-1))*t^2 ≤ n := by
    rwa [← pow_add,show 2*(k-1)+2 = 2*k by omega]
  have hp : 0 < n := lt_of_lt_of_le (pow_pos ht _) h
  field_simp
  exact h₂

theorem choose_page (ht : 0 < t) (hk : 0 < k) (h : t^(2*k) ≤ n)
    (W j : ℕ) (c : Paint) :
    ∃ P, valid n t P ∧
      bill k n W (swapBlock (block W j) (predict k n W P) c) ≤
        bill k n W c + toll k n t W := by
  have hn : 0 < n := lt_of_lt_of_le (pow_pos ht _) h
  let p := 1/(t:ℝ)^2
  let q := p^(k-1)
  let D := q*n/t
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 := by
    have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
    exact div_le_self (by norm_num) (one_le_pow₀ ht')
  have hq : 0 < q := pow_pos hp _
  have hd : 0 < D := by unfold D; positivity
  let C := ((W:ℝ)+1)*(2*(((k:ℝ)^4+1)*D))
  have hb := mean_total hp.le hp' hd (numerical ht hk h) W c (block W j)
  rw [size_block] at hb
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨M,hM,hsize,herr⟩ := small_mask hp hp' hn hc (total k n W c (block W j) q)
    (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    (hb.trans (mul_le_mul_of_nonneg_right (by simp) (by positivity)))
  have hs : M.card ≤ slots n t := by
    apply (Nat.le_div_iff_mul_le (pow_pos ht 2)).mpr
    have h' : (M.card:ℝ) ≤ 2*n/(t:ℝ)^2 := by simpa [p,div_eq_mul_inv] using hsize
    exact_mod_cast (le_div_iff₀ (by positivity : (0:ℝ)<t^2)).mp h'
  have h₀ (f : ℕ → Prop) [DecidablePred f] :
      M.filter f ⊆ ground n ∧ (M.filter f).card ≤ slots n t :=
    ⟨(filter_subset ..).trans hM,(card_filter_le ..).trans hs⟩
  refine ⟨record c M,⟨h₀ _,h₀ _⟩,?_⟩
  rw [add_comm,← sub_le_iff_le_add,change_bill hk (tight W j)]
  apply le_of_mul_le_mul_left _ hq
  rw [mul_sum]
  exact (sum_le_sum fun x _ => predict_diff k n W x c M q).trans (herr.trans (by
    unfold toll C D
    exact le_of_eq (by ring)))

end
end SketchAP

open Finset
namespace SketchAP
noncomputable section

def render (k n W : ℕ) (P : ℕ → Page) (x : ℕ) :=
  predict k n W (P ((x-1)/W)) x

variable {k n t W : ℕ}

theorem sweep_prefix (ht : 0 < t) (hk : 0 < k) (h : t^(2*k) ≤ n)
    (hw : 0 < W) (c : Paint) (j : ℕ) :
    ∃ P : ℕ → Page, (∀ i < j, valid n t (P i)) ∧
      ∃ v : Paint, (∀ x, 1 ≤ x → x ≤ j*W → v x = render k n W P x) ∧
        bill k n W v ≤ bill k n W c + j * toll k n t W := by
  induction j with
  | zero =>
    refine ⟨fun _ => (∅,∅),by simp,c,?_,by simp⟩
    intro x hx h0; simp at h0; omega
  | succ j ih =>
    obtain ⟨P,hP,v,hv,hbill⟩ := ih
    obtain ⟨S,hS,hnew⟩ := choose_page ht hk h W j v
    refine ⟨Function.update P j S,?_,swapBlock (block W j) (predict k n W S) v,?_,?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h₁|rfl
      · rw [Function.update_of_ne h₁.ne]
        exact hP i h₁
      · simpa using hS
    · intro x hx hx'
      unfold render swapBlock
      have hu : (x-1)/W < j+1 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
      by_cases h₀ : x ≤ j*W
      · have hg : (x-1)/W < j := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
        rw [if_neg (by simp [block];omega),Function.update_of_ne hg.ne]
        exact hv x hx h₀
      · have hg : j ≤ (x-1)/W := (Nat.le_div_iff_mul_le hw).mpr (by omega)
        rw [if_pos (show x ∈ block W j from mem_Icc.mpr ⟨by omega,hx'⟩),show (x-1)/W = j by omega,
          Function.update_self]
    · push_cast
      linarith only [hnew,hbill]

theorem bill_congr (k W : ℕ) {f g : Paint} (h : ∀ i ∈ ground n, f i = g i) :
    bill k n W f = bill k n W g := by
  apply sum_congr rfl
  intro e he
  have ha : e.1 ∈ ground n := (mem_product.mp (mem_filter.mp he).1).1
  have h' : (∀ j ∈ cells k e, f j = f e.1) ↔ ∀ j ∈ cells k e, g j = g e.1 := by
    rw [h _ ha]
    exact forall_congr' fun j => forall_congr' fun hj => by rw [h j (cell_sub he hj)]
  simp only [charge,h']

theorem coverage (n : ℕ) (ht : 0 < t) : n < t * width n t := by
  rw [width,Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)

theorem sweep (ht : 0 < t) (hk : 0 < k) (h : t^(2*k) ≤ n) (c : Paint) :
    ∃ P : ℕ → Page, (∀ i < t, valid n t (P i)) ∧
    bill k n (width n t) (render k n (width n t) P) ≤
      bill k n (width n t) c + t * toll k n t (width n t) := by
  obtain ⟨P,hP,v,hv,hbill⟩ := sweep_prefix ht hk h (show 0 < width n t from Nat.succ_pos _) c t
  refine ⟨P,hP,?_⟩
  rw [← bill_congr (f:=v) k (width n t) (g:=render k n (width n t) P)
    (fun i hi => hv i (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans (coverage n ht).le))]
  exact hbill
end
end SketchAP

open Finset
namespace SketchAP

abbrev Tape (n t : ℕ) := Fin (slots n t) → Fin (n+1)
abbrev Script (n t : ℕ) := Fin t → Tape n t × Tape n t
def decode {n t : ℕ} (v : Tape n t) : Mask := (univ.image fun i => (v i).val).erase 0

def load {n t : ℕ} (u : Script n t) (j : ℕ) : Page :=
  if h : j < t then (decode (u ⟨j,h⟩).1,decode (u ⟨j,h⟩).2) else (∅,∅)

variable {k n t : ℕ}
theorem tape_exists {A : Mask} (h : A ⊆ ground n ∧ A.card ≤ slots n t) :
    ∃ v : Tape n t, decode v = A := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card (Fin (slots n t)) by simpa using h.2)
  let f : A → Fin (n+1) := fun i => ⟨i.val,Nat.lt_succ_of_le (mem_Icc.mp (h.1 i.property)).2⟩
  let g : Fin (slots n t) → Fin (n+1) := fun _ => 0
  refine ⟨Function.extend e f g,?_⟩
  ext x
  simp only [decode,mem_erase,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨hne,i,rfl⟩
    by_cases hh : ∃ a, e a = i
    · obtain ⟨a,rfl⟩ := hh
      rw [e.injective.extend_apply]
      exact a.property
    · rw [Function.extend_apply' f g _ hh] at hne
      exact (hne rfl).elim
  · intro hx
    refine ⟨ne_of_gt (mem_Icc.mp (h.1 hx)).1,e ⟨x,hx⟩,?_⟩
    rw [e.injective.extend_apply]

theorem script_exists {P : ℕ → Page} (h : ∀ i < t, valid n t (P i)) :
    ∃ u : Script n t, ∀ i < t, load u i = P i := by
  have ha (i : Fin t) := tape_exists (h i i.isLt).1
  have hb (i : Fin t) := tape_exists (h i i.isLt).2
  choose a ha using ha
  choose b hb using hb
  refine ⟨fun i => (a i,b i),fun i hi => ?_⟩
  simp only [load,dif_pos hi,ha,hb,Prod.mk.eta]

theorem size_script (n t : ℕ) :
    Fintype.card (Script n t) = (n+1) ^ (2 * slots n t * t) := by
  simp only [Script,Tape,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
  rw [← pow_add,two_mul,pow_mul]

theorem storage (n t : ℕ) : 2 * slots n t * t * t ≤ 4 * n := by
  have h := Nat.div_mul_le_self (2*n) (t^2)
  unfold slots
  rw [mul_assoc,← sq,mul_assoc]
  exact (Nat.mul_le_mul_left 2 h).trans (by omega)

noncomputable section
def energy (k : ℕ) (u : Script n t) :=
  bill k n (width n t) (render k n (width n t) (load u))

theorem compress (ht : 0 < t) (hk : 0 < k) (h : t^(2*k) ≤ n) (c : Paint) :
    ∃ u : Script n t, energy k u ≤ bill k n (width n t) c + t * toll k n t (width n t) := by
  obtain ⟨P,hP,hbill⟩ := sweep ht hk h c
  obtain ⟨u,hu⟩ := script_exists hP
  refine ⟨u,le_trans (le_of_eq ?_) hbill⟩
  apply bill_congr
  intro i hi
  have h₁ : (i-1) / width n t < t :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      ((Nat.sub_le ..).trans_lt ((mem_Icc.mp hi).2.trans_lt (coverage n ht)))
  unfold render
  rw [hu _ h₁]
end
end SketchAP

open Finset
namespace SketchAP
noncomputable section
variable {n t k : ℕ}

def monos (k n W : ℕ) (c : Paint) :=
  (pool k n W).filter fun e => ∀ j ∈ cells k e, c j = c e.1

theorem bill_eq (k n W : ℕ) (c : Paint) : bill k n W c = (monos k n W c).card := by
  rw [bill,monos]
  simp only [charge,sum_boole]

theorem monos_eq (k n : ℕ) (c : Paint) : (monos k n 0 c).card = Erdos1186.monoCount k n c := by
  simp only [monos,pool,zero_le,true_and,filter_filter,cells,forall_mem_image,mem_range,
    atPos,ground,Erdos1186.monoCount]

theorem compare_counts (k n W : ℕ) (c : Paint) :
    bill k n W c ≤ Erdos1186.monoCount k n c ∧
      (Erdos1186.monoCount k n c : ℝ) ≤ bill k n W c + n*W := by
  have sub : monos k n W c ⊆ monos k n 0 c := by
    simp only [subset_iff,monos,mem_filter,pool]
    grind
  have h : monos k n 0 c ⊆ monos k n W c ∪ ground n ×ˢ range W := by
    simp only [subset_iff,monos,mem_filter,pool,mem_union,mem_product,mem_range]
    grind
  have h' := (card_le_card h).trans (card_union_le _ _)
  rw [card_product,ground_card,card_range] at h'
  rw [← monos_eq,bill_eq]
  exact_mod_cast And.intro (card_le_card sub) h'

def benchmark (k n : ℕ) : ℝ := Erdos1186.minMonoCount k n / (n:ℝ)^2

theorem range_bench (k n : ℕ) : 0 ≤ benchmark k n ∧ benchmark k n ≤ 1 := by
  have h := (Erdos1186.minMonoCount_le k n (fun _ => true)).trans (card_filter_le ..)
  change Erdos1186.minMonoCount k n ≤ (ground n ×ˢ ground n).card at h
  rw [card_product,ground_card,←sq] at h
  unfold benchmark
  refine ⟨by positivity,?_⟩
  by_cases hn : n = 0
  · simp [hn]
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast h

theorem width_estimate (_ht : 0 < t) (htn : t ≤ n) :
    ((width n t:ℝ)+1) * t ≤ 3*n := by
  have h := Nat.div_mul_le_self n t
  have : (width n t+1)*t ≤ 3*n := by rw [width,add_mul,add_mul,one_mul];omega
  exact_mod_cast this

def penalty (k t : ℕ) : ℝ := 12*((k:ℝ)^4+1)/t
def score (k : ℕ) (u : Script n t) := energy k u / (n:ℝ)^2

theorem score_lower (ht : 0 < t) (htn : t ≤ n) (k : ℕ) (u : Script n t) :
    benchmark k n - penalty k t ≤ score k u := by
  have hn := ht.trans_le htn
  have ha := width_estimate ht htn
  let v := render k n (width n t) (load u)
  have hb : (Erdos1186.minMonoCount k n : ℝ) ≤ energy k u + n*width n t :=
    (Nat.cast_le.mpr (Erdos1186.minMonoCount_le k n v)).trans (compare_counts k n (width n t) v).2
  have hc : (n:ℝ)*width n t / (n:ℝ)^2 ≤ penalty k t := by
    unfold penalty
    field_simp
    nlinarith [mul_nonneg (show (0:ℝ) ≤ k^4 by positivity) (Nat.cast_nonneg (α:=ℝ) n)]
  unfold benchmark score
  have hd := div_le_div_of_nonneg_right hb (sq_nonneg (n:ℝ))
  rw [add_div] at hd
  linarith only [hd,hc]

theorem score_upper (ht : 0 < t) (htn : t ≤ n) (hk : 0 < k) (h : t^(2*k) ≤ n) :
    ∃ u : Script n t, score k u ≤ benchmark k n + penalty k t := by
  have hn := ht.trans_le htn
  have ha := width_estimate ht htn
  obtain ⟨v,hv⟩ : ∃ v, Erdos1186.monoCount k n v = Erdos1186.minMonoCount k n :=
    Nat.sInf_mem (s:={m : ℕ | ∃ c, Erdos1186.monoCount k n c = m}) ⟨_,fun _ => true,rfl⟩
  obtain ⟨u,hu⟩ := compress ht hk h v
  have hb := (compare_counts k n (width n t) v).1
  rw [hv] at hb
  have hc : (t:ℝ)*toll k n t (width n t) / (n:ℝ)^2 ≤ penalty k t := by
    unfold toll penalty
    field_simp
    linarith only [ha]
  refine ⟨u,?_⟩
  unfold benchmark score
  have hd := div_le_div_of_nonneg_right (hu.trans (add_le_add_left hb _)) (sq_nonneg (n:ℝ))
  rw [add_div] at hd
  exact hd.trans (add_le_add le_rfl hc)

end
end SketchAP

open Filter Topology
namespace SketchAP
noncomputable section

def scale (k n : ℕ) := Nat.findGreatest (fun t => t^(2*k) ≤ n) n
abbrev Atlas (k n : ℕ) := Script n (scale k n)

variable {k n : ℕ}

theorem scale_large (k : ℕ) : Tendsto (scale k) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (b^(2*k))] with n hn hn'
  exact Nat.le_findGreatest hn hn'

theorem scale_size (k n : ℕ) : scale k n ≤ n := Nat.findGreatest_le _

theorem scale_bounds (hk : 0 < k) (n : ℕ) :
    (scale k n)^(2*k) ≤ n ∧ n+1 ≤ (scale k n+1)^(2*k) := by
  constructor
  · refine Nat.findGreatest_spec (P:=fun t : ℕ => t^(2*k) ≤ n) (Nat.zero_le n) ?_
    simp [zero_pow (show 2*k ≠ 0 by omega)]
  · by_contra! h
    have h' : scale k n + 1 ≤ n :=
      (Nat.le_self_pow (show 2*k ≠ 0 by omega) _).trans (Nat.le_of_lt_succ h)
    exact Nat.findGreatest_is_greatest (P:=fun t : ℕ => t^(2*k) ≤ n) (Nat.lt_succ_self (scale k n)) h' (Nat.le_of_lt_succ h)

theorem penalty_small (k : ℕ) : Tendsto (fun n => penalty k (scale k n)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (scale_large k))

theorem subexponential (hk : 0 < k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, Real.log (Fintype.card (Atlas k n)) ≤ ε*n := by
  let a := ε/(16*k)
  have ha : 0 < a := by unfold a; positivity
  have hg : Tendsto (fun n => ((scale k n:ℝ)+1)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp (scale_large k))
  filter_upwards [hg.eventually (Real.isLittleO_log_id_atTop.bound ha),
    (scale_large k).eventually (eventually_ge_atTop 1)] with n h hn
  let t := scale k n
  let m := 2 * slots n t * t
  have ht : (1:ℝ) ≤ t := by exact_mod_cast hn
  have h₁ : Real.log (t+1:ℝ) ≤ a * (2*t) := by
    simp only [id,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (scale k n:ℝ)+1)] at h
    exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left (show (t:ℝ)+1 ≤ 2*t by linarith only [ht]) ha.le))
  have h₂ : Real.log (n+1:ℝ) ≤ (2*k) * (a * (2*t)) := by
    have hl : (n+1:ℝ) ≤ (t+1:ℝ)^(2*k) := by exact_mod_cast (scale_bounds hk n).2
    have hm := Real.log_le_log (by positivity) hl
    rw [Real.log_pow] at hm
    push_cast at hm
    exact hm.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have hm : (m:ℝ)*t ≤ 4*n := by exact_mod_cast storage n t
  rw [size_script,Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]
  change m * Real.log (n+1:ℝ) ≤ _
  calc
    _ ≤ (m:ℝ) * ((2*k) * (a * (2*t))) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = (m*t:ℝ) * (ε/4) := by unfold a;field_simp;ring
    _ ≤ (4*n:ℝ) * (ε/4) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring
end
end SketchAP

open Finset Filter Topology
namespace SketchAP
noncomputable section
variable {k n : ℕ} {x : ℝ}

def partition (k : ℕ) (x : ℝ) (n : ℕ) :=
  ∑ u : Atlas k n, Real.exp (n*(x - score k u))

theorem partition_positive (k : ℕ) (x : ℝ) (n : ℕ) : 0 < partition k x n := by
  apply sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem partition_le (ht : 0 < scale k n) (x : ℝ) :
    partition k x n ≤ Real.exp (Real.log (Fintype.card (Atlas k n)) +
      n*(x - benchmark k n + penalty k (scale k n))) := by
  rw [Real.exp_add,Real.exp_log (by exact_mod_cast Fintype.card_pos)]
  calc
    _ ≤ ∑ _u : Atlas k n, Real.exp (n*(x - benchmark k n + penalty k (scale k n))) := by
      apply sum_le_sum
      intro u _
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [score_lower ht (scale_size k n) k u]
    _ = _ := by simp

theorem partition_ge (hk : 0 < k) (ht : 0 < scale k n) (x : ℝ) :
    Real.exp (n*(x - benchmark k n - penalty k (scale k n))) ≤ partition k x n := by
  obtain ⟨u,hu⟩ := score_upper ht (scale_size k n) hk (scale_bounds hk n).1
  refine le_trans ?_ (single_le_sum (f:=fun v : Atlas k n => Real.exp (n*(x - score k v)))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ u))
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hu]

theorem below (hk : 0 < k) (hx : x < Erdos1186.δ k) : Summable (partition k x) := by
  let a := (Erdos1186.δ k - x)/4
  have ha : 0 < a := by unfold a;linarith
  have hb : x + 3*a < liminf (benchmark k) atTop := by
    change x + 3*a < Erdos1186.δ k
    unfold a;linarith
  have hc : IsBoundedUnder (· ≥ ·) atTop (benchmark k) :=
    isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall fun n => (range_bench k n).1)
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  refine hg.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_lt_of_lt_liminf hb hc,subexponential hk ha,
    (penalty_small k).eventually (gt_mem_nhds ha),
    (scale_large k).eventually (eventually_gt_atTop 0)] with n h₁ h₂ h₃ ht
  change penalty k (scale k n) < a at h₃
  rw [Real.norm_of_nonneg (partition_positive k x n).le,← Real.exp_nat_mul]
  refine (partition_le ht x).trans (Real.exp_le_exp.mpr ?_)
  have hd : x - benchmark k n + penalty k (scale k n) ≤ -(2*a) := by
    linarith only [h₁,h₃]
  linarith only [h₂,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) n)]

theorem above (hk : 0 < k) (hx : Erdos1186.δ k < x) : ¬ Summable (partition k x) := by
  intro h
  obtain ⟨y,hy,hy'⟩ := exists_between hx
  have hb : IsBoundedUnder (· ≤ ·) atTop (benchmark k) :=
    isBoundedUnder_of_eventually_le (a:=1) (Eventually.of_forall fun n => (range_bench k n).2)
  have hf : ∃ᶠ n in atTop, benchmark k n < y :=
    frequently_lt_of_liminf_lt hb.isCoboundedUnder_ge hy
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := (hf.and_eventually
    (((scale_large k).eventually (eventually_gt_atTop 0)).and
      (((penalty_small k).eventually (gt_mem_nhds (sub_pos.mpr hy'))).and
        (h.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))))).exists
  change penalty k (scale k n) < x-y at h₃
  change partition k x n < 1 at h₄
  apply h₄.not_ge
  refine le_trans (Real.one_le_exp_iff.mpr ?_) (partition_ge hk h₂ x)
  exact mul_nonneg (by positivity) (by linarith only [h₁,h₃])

end
end SketchAP

open MeasureTheory Filter Topology
namespace SketchAP
noncomputable section

theorem unit_range (k : ℕ) : 0 ≤ Erdos1186.δ k ∧ Erdos1186.δ k ≤ 1 := by
  have ha : IsBoundedUnder (· ≤ ·) atTop (benchmark k) :=
    isBoundedUnder_of_eventually_le (a:=1) (Eventually.of_forall fun n => (range_bench k n).2)
  have hb : IsBoundedUnder (· ≥ ·) atTop (benchmark k) :=
    isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall fun n => (range_bench k n).1)
  exact ⟨le_liminf_of_le ha.isCoboundedUnder_ge (Eventually.of_forall fun n =>
    (range_bench k n).1), liminf_le_of_le hb (fun _ h => by
      obtain ⟨i,hi⟩ := h.exists
      exact hi.trans (range_bench k i).2)⟩

end
end SketchAP

noncomputable def OMA.answer : ℕ → ℝ := fun k =>
  volume.real {x ∈ Set.Icc (0:ℝ) 1 | Summable (SketchAP.partition k x)}

theorem OMA.solution : Erdos1186.erdos_1186.answer = OMA.answer →
    type_of% @Erdos1186.erdos_1186 := by
  intro h
  rw [h]
  apply Filter.EventuallyEq.isTheta
  filter_upwards [Filter.eventually_gt_atTop 0] with k hk
  obtain ⟨hl,hu⟩ := SketchAP.unit_range k
  let S := {x ∈ Set.Icc (0:ℝ) 1 | Summable (SketchAP.partition k x)}
  have h₁ : Set.Ioo 0 (Erdos1186.δ k) ⊆ S :=
    fun _ hx => ⟨⟨hx.1.le,hx.2.le.trans hu⟩,SketchAP.below hk hx.2⟩
  have h₂ : S ⊆ Set.Icc 0 (Erdos1186.δ k) :=
    fun _ hx => ⟨hx.1.1,le_of_not_gt fun he => SketchAP.above hk he hx.2⟩
  change Erdos1186.δ k = (volume S).toReal
  have h₃ : volume S = ENNReal.ofReal (Erdos1186.δ k) := by
    have hl' := (measure_mono (μ:=volume) h₁)
    have hu' := (measure_mono (μ:=volume) h₂)
    rw [Real.volume_Ioo,sub_zero] at hl'
    rw [Real.volume_Icc,sub_zero] at hu'
    exact le_antisymm hu' hl'
  rw [h₃,ENNReal.toReal_ofReal hl]
