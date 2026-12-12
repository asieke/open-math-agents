import FormalConjectures.GreensOpenProblems.«37»

/-!
# Integer progression covers via a sparse cyclic conditional mean

For positive k,N let b be the first integer with b^k > N. Put M = b^k
and B = k b^(k−1). Form the cyclic masks A ⊆ {0,...,M−1} of size at
most B. Keep a mask if for every d from 1 to N some x has all k residues
x + id mod M in A, with i = 0,...,k−1. Assign a retained mask of size s
weight (M+1)^(3(M−s)). The answer F(k,N) is their weighted mean size.

Equivalently, keep residues independently with probability 1/(1+(M+1)³)
and condition on passing the two tests. There is no optimization in the
formula. For N ≥ 1 and k ≥ 1 the formal bounds are

    m(N,k) ≤ k F(k,N),       F(k,N) ≤ 3 m(N,k).

Lifting a mask to k consecutive periods gives the first inequality.
Projection of an integer cover gives a cyclic mask. To justify the size
cutoff we also construct one with at most B elements, by taking numbers
with a zero digit and forcing digit i of x+id to vanish. Thus some
retained mask has size at most m(N,k). The weight in each size class
above 2m(N,k) is small enough to bound the first moment.

The candidate count is at most M^(2B) and its log divided by N tends
to zero for every fixed positive k. Both facts are proved below. The
elementary estimates for k ≥ 2 are

    N ≤ m(N,k)²,       m(N,k)^k ≤ (k²)^k (2^k N)^(k−1).

The order is therefore elementary for k ≤ 2. The conditional mean gives
a subexponential finite rate formula for all fixed k. It leaves a gap
between the elementary powers 1/2 and 1−1/k for k ≥ 3.
-/

namespace SparseMask
open Finset

variable {b k M N : ℕ}

def base (k N : ℕ) : ℕ := ((range (N+1)).filter fun t => t^k ≤ N).card

def period (k N : ℕ) : ℕ := base k N ^ k

def cap (k N : ℕ) : ℕ := k * base k N ^ (k-1)

lemma base_spec (hk : 0 < k) :
    N < base k N ^ k ∧ (base k N - 1) ^ k ≤ N := by
  let F := (range (N+1)).filter fun t => t^k ≤ N
  have h (t : ℕ) : t ∈ F ↔ t^k ≤ N := by
    rw [show F = _ from rfl, mem_filter, mem_range]
    exact ⟨And.right, fun ht => ⟨Nat.lt_succ_of_le ((Nat.le_self_pow hk.ne' t).trans ht),ht⟩⟩
  change N < F.card^k ∧ (F.card-1)^k ≤ N
  constructor
  · by_contra! hh
    have hs : range (F.card+1) ⊆ F := fun i hi =>
      (h i).mpr ((Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (mem_range.mp hi)) k).trans hh)
    have := card_le_card hs
    rw [card_range] at this
    omega
  · by_contra! hh
    have hs : F ⊆ range (F.card-1) := by
      intro i hi
      apply mem_range.mpr
      by_contra! hv
      exact hh.not_ge ((Nat.pow_le_pow_left hv k).trans ((h i).mp hi))
    have := card_le_card hs
    rw [card_range] at this
    have h0 : 0 ∈ F := (h 0).mpr (by simp [zero_pow hk.ne'])
    have := card_pos.mpr ⟨0,h0⟩
    omega

lemma base_ge (hk : 0 < k) (hN : 0 < N) : 2 ≤ base k N := by
  by_contra! hb
  have h := Nat.pow_le_pow_left (show base k N ≤ 1 by omega) k
  rw [one_pow] at h
  have := (base_spec hk).1.trans_le h; omega

lemma period_gt (hk : 0 < k) : N < period k N := (base_spec hk).1

lemma period_le (hk : 0 < k) (hN : 0 < N) : period k N ≤ 2^k * N := by
  have hb := base_ge hk hN
  calc
    _ ≤ (2 * (base k N - 1)) ^ k := Nat.pow_le_pow_left (by omega) _
    _ = 2^k * (base k N - 1)^k := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (base_spec hk).2

def Cyclic (M k N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ d ∈ range N, ∃ x ∈ range M, ∀ i ∈ range k, (x + i * (d+1)) % M ∈ A

instance (M k N : ℕ) (A : Finset ℕ) : Decidable (Cyclic M k N A) := by
  unfold Cyclic
  infer_instance

def plane (b k i : ℕ) : Finset ℕ :=
  (range (b^i) ×ˢ range (b^(k-(i+1)))).image fun t => t.1 + b^(i+1) * t.2

def zeroDigits (b k : ℕ) : Finset ℕ := (range k).biUnion (plane b k)

lemma digits_card (b k : ℕ) : (zeroDigits b k).card ≤ k * b^(k-1) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i ∈ range k, b^(k-1) := by
      apply sum_le_sum
      intro i hi
      apply card_image_le.trans
      rw [card_product, card_range, card_range, ← pow_add]
      have := mem_range.mp hi
      rw [show i + (k-(i+1)) = k-1 by omega]
    _ = _ := by simp

lemma force_digits (hb : 0 < b) (d k : ℕ) :
    ∃ x : ℕ, ∀ i < k, (x + i*d) % (b^(i+1)) < b^i := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨x,hx⟩ := ih
    let q := (x + j*d) / b^j
    let r := (x + j*d) % b^j
    let t := q*b-q
    have hq : q + t = q*b := Nat.add_sub_of_le (Nat.le_mul_of_pos_right q hb)
    have hr : r + q*b^j = x + j*d := Nat.mod_add_div' _ _
    refine ⟨x + t*b^j, fun i hi => ?_⟩
    by_cases he : i = j
    · subst i
      have ha : x + t*b^j + j*d = r + q*b^(j+1) := by
        rw [pow_succ]
        nlinarith [congrArg (fun a => a * b^j) hq]
      rw [ha,Nat.add_mul_mod_self_right]
      exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (pow_pos hb j))
    · obtain ⟨u,hu⟩ := pow_dvd_pow b (show i+1 ≤ j by omega)
      have h : x + t*b^j + i*d = x + i*d + (t*u)*b^(i+1) := by rw [hu]; ring
      rw [h,Nat.add_mul_mod_self_right]
      exact hx i (by omega)

lemma digits_cover (hb : 0 < b) (k N : ℕ) :
    Cyclic (b^k) k N (zeroDigits b k) := by
  intro d _
  obtain ⟨x,hx⟩ := force_digits hb (d+1) k
  refine ⟨x % (b^k),mem_range.mpr (Nat.mod_lt _ (pow_pos hb k)),fun i hi => ?_⟩
  rw [Nat.mod_add_mod]
  have hik : i < k := mem_range.mp hi
  let y := (x + i*(d+1)) % b^k
  have hlt : y < b^k := Nat.mod_lt _ (pow_pos hb k)
  refine mem_biUnion.mpr ⟨i, hi, mem_image.mpr
    ⟨(y % b^(i+1), y / b^(i+1)),mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,
    Nat.mod_add_div _ _⟩⟩
  · change y % b^(i+1) < b^i
    rw [show y = _ from rfl, Nat.mod_mod_of_dvd _ (pow_dvd_pow b hik)]
    exact hx i hik
  · apply Nat.div_lt_of_lt_mul
    rw [← pow_add, Nat.add_sub_of_le hik]
    exact hlt

end SparseMask

/- Passing between cyclic masks and integer covers. The bridge from
ContainsAP to coordinates is also used in the merged Green37.green_37 proof. -/

namespace SparseMask
open Finset

variable {k M N : ℕ}

lemma cover_iff (A : Finset ℕ) :
    Green37.IsAPCover A N k ↔ ∀ d ∈ range N, ∃ x : ℕ, ∀ i ∈ range k, x + i*(d+1) ∈ A := by
  constructor
  · intro h d hd
    obtain ⟨x,B,hB,_,e⟩ := h (d+1) ⟨by omega,mem_range.mp hd⟩
    refine ⟨x, fun i hi => hB ?_⟩
    rw [e]
    exact ⟨i,by exact_mod_cast mem_range.mp hi, by simp⟩
  · rintro h (_|d) hd
    · omega
    obtain ⟨x,hx⟩ := h d (mem_range.mpr hd.2)
    let S := (range k).image fun i => x + i*(d+1)
    refine ⟨x,(S : Set ℕ),?_,?_,?_⟩
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact hx i hi
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
      have hf : Function.Injective (fun i : ℕ => x + i*(d+1)) := by
        intro i j h
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) (Nat.add_left_cancel h)
      rw [show S = _ from rfl, card_image_of_injective _ hf, card_range]
    · ext t
      simp [S]

lemma witness (N k : ℕ) :
    ∃ A : Finset ℕ, A.card = Green37.m N k ∧ Green37.IsAPCover A N k := by
  apply Nat.sInf_mem (s := {m | ∃ A : Finset ℕ, A.card = m ∧ Green37.IsAPCover A N k})
  refine ⟨_,range (k*N+1),rfl,(cover_iff _).mpr ?_⟩
  intro d hd
  refine ⟨0, fun i hi => mem_range.mpr ?_⟩
  rw [zero_add]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul (mem_range.mp hi).le (mem_range.mp hd))

lemma cover_bound {A : Finset ℕ} (ha : Green37.IsAPCover A N k) :
    Green37.m N k ≤ A.card :=
  Nat.sInf_le (s := {m | ∃ S : Finset ℕ, S.card = m ∧ Green37.IsAPCover S N k}) ⟨A,rfl,ha⟩

lemma m_pos (hk : 0 < k) (hN : 0 < N) : 0 < Green37.m N k := by
  obtain ⟨A,hA,ha⟩ := witness N k
  obtain ⟨x,hx⟩ := (cover_iff A).mp ha 0 (mem_range.mpr hN)
  exact hA ▸ card_pos.mpr ⟨_,hx 0 (mem_range.mpr hk)⟩

lemma lower_bound (hk : 2 ≤ k) (N : ℕ) : N ≤ Green37.m N k ^ 2 := by
  obtain ⟨A,hA,ha⟩ := witness N k
  let R := (A ×ˢ A).image fun p => p.2 - p.1 - 1
  have hs : range N ⊆ R := by
    intro d hd
    obtain ⟨x,hx⟩ := (cover_iff A).mp ha d hd
    refine mem_image.mpr ⟨(x,x+(d+1)), mem_product.mpr ⟨?_,?_⟩, ?_⟩
    · simpa using hx 0 (mem_range.mpr (by omega))
    · simpa using hx 1 (mem_range.mpr (by omega))
    · simp
  have h := (card_le_card hs).trans card_image_le
  rwa [card_range, card_product, hA, ← sq] at h

def repeatMask (A : Finset ℕ) (M k : ℕ) : Finset ℕ :=
  (range k ×ˢ A).image fun p => p.2 + M * p.1

lemma lift_bound (hM : N < M) {A : Finset ℕ} (h : Cyclic M k N A) :
    Green37.m N k ≤ k * A.card := by
  have hc : Green37.IsAPCover (repeatMask A M k) N k := by
    apply (cover_iff _).mpr
    intro d hd
    obtain ⟨x,hx,hx'⟩ := h d hd
    refine ⟨x, fun i hi => ?_⟩
    let y := x + i*(d+1)
    refine mem_image.mpr ⟨(y / M,y % M),mem_product.mpr
      ⟨mem_range.mpr ?_,hx' i hi⟩,Nat.mod_add_div _ _⟩
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr
    have h1 := mem_range.mp hx
    have h2 : d+1 ≤ M := (show d+1 ≤ N from mem_range.mp hd).trans hM.le
    have h3 := Nat.mul_le_mul_right M (show i+1 ≤ k from mem_range.mp hi)
    have h4 := Nat.mul_le_mul_left i h2
    unfold y
    nlinarith
  apply (cover_bound hc).trans
  exact card_image_le.trans (by rw [card_product, card_range])

def masks (M B : ℕ) : Finset (Finset ℕ) :=
  (range (B+1)).biUnion fun s => (range M).powersetCard s

lemma mem_masks {A : Finset ℕ} {B : ℕ} :
    A ∈ masks M B ↔ A ⊆ range M ∧ A.card ≤ B := by
  simp [masks, mem_powersetCard, and_left_comm, and_comm]

def selected (k N : ℕ) : Finset (Finset ℕ) :=
  (masks (period k N) (cap k N)).filter (Cyclic (period k N) k N)

lemma mem_selected {A : Finset ℕ} : A ∈ selected k N ↔
    (A ⊆ range (period k N) ∧ A.card ≤ cap k N) ∧ Cyclic (period k N) k N A := by
  rw [selected, mem_filter, mem_masks]

lemma digit_mask (hk : 0 < k) (hN : 0 < N) :
    ∃ A ∈ selected k N, A.card ≤ cap k N := by
  let b := base k N
  have hb : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) (base_ge hk hN)
  let A := zeroDigits b k ∩ range (period k N)
  have hs : A.card ≤ cap k N := (card_le_card inter_subset_left).trans (digits_card b k)
  refine ⟨A,mem_selected.mpr ⟨⟨inter_subset_right,hs⟩,?_⟩,hs⟩
  intro d hd
  obtain ⟨x,hx,hx'⟩ := digits_cover hb k N d hd
  exact ⟨x,hx,fun i hi => mem_inter.mpr ⟨hx' i hi,
    mem_range.mpr (Nat.mod_lt _ (pow_pos hb k))⟩⟩

theorem upper_bound (hk : 0 < k) (hN : 0 < N) : Green37.m N k ≤ k * cap k N := by
  obtain ⟨A,hA,hs⟩ := digit_mask hk hN
  exact (lift_bound (period_gt hk) (mem_selected.mp hA).2).trans (Nat.mul_le_mul_left k hs)

lemma small_mask (hk : 0 < k) (hN : 0 < N) :
    ∃ A ∈ selected k N, A.card ≤ Green37.m N k := by
  by_cases h : cap k N ≤ Green37.m N k
  · obtain ⟨A,hA,hs⟩ := digit_mask hk hN
    exact ⟨A,hA,hs.trans h⟩
  obtain ⟨A,hA,ha⟩ := witness N k
  let M := period k N
  have hm : 0 < M := hN.trans (period_gt hk)
  let S := A.image (fun x => x % M)
  have hs : S.card ≤ Green37.m N k := card_image_le.trans_eq hA
  refine ⟨S,mem_selected.mpr ⟨⟨?_,hs.trans (le_of_not_ge h)⟩,?_⟩,hs⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ hm)
  intro d hd
  obtain ⟨x,hx⟩ := (cover_iff _).mp ha d hd
  refine ⟨x%M,mem_range.mpr (Nat.mod_lt _ hm),fun i hi => ?_⟩
  change (x%M + i*(d+1)) % M ∈ S
  rw [Nat.mod_add_mod]
  exact mem_image_of_mem _ (hx i hi)

end SparseMask

/- Controlling the mean by a power-law bound on the tail at each mask size. -/

namespace SparseMask
open Finset

variable {M s m k N : ℕ} {F : Finset (Finset ℕ)}

def weight (M s : ℕ) : ℕ := (M+1)^(3*(M-s))

def total (M : ℕ) (F : Finset (Finset ℕ)) : ℕ := ∑ A ∈ F, weight M A.card

def moment (M : ℕ) (F : Finset (Finset ℕ)) : ℕ := ∑ A ∈ F, A.card * weight M A.card

noncomputable def mean (k N : ℕ) : ℝ :=
  if k = 0 then 0 else
    (moment (period k N) (selected k N) : ℝ) / total (period k N) (selected k N)

lemma mass_lower (hs : ∃ A ∈ F, A.card ≤ m) : weight M m ≤ total M F := by
  obtain ⟨A,hA,ha⟩ := hs
  apply le_trans _ (single_le_sum (s := F) (f := fun B => weight M B.card)
    (fun _ _ => Nat.zero_le _) hA)
  exact Nat.pow_le_pow_right (by omega : 0 < M+1) (by omega : 3*(M-m) ≤ 3*(M-A.card))

def freq (F : Finset (Finset ℕ)) (s : ℕ) : ℕ := (F.filter fun A => A.card = s).card

lemma freq_bound (hf : ∀ A ∈ F, A ⊆ range M) (s : ℕ) : freq F s ≤ (M+1)^s := by
  have hs : (F.filter fun A => A.card = s) ⊆ (range M).powersetCard s := by
    intro A hA
    obtain ⟨ha,he⟩ := mem_filter.mp hA
    exact mem_powersetCard.mpr ⟨hf A ha,he⟩
  apply (card_le_card hs).trans
  rw [card_powersetCard, card_range]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)

lemma regroup (hf : ∀ A ∈ F, A ⊆ range M) (f : ℕ → ℕ) :
    ∑ A ∈ F, f A.card = ∑ s ∈ range (M+1), freq F s * f s := by
  have h (A) (hA : A ∈ F) : A.card ∈ range (M+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card (hf A hA)).trans_eq (card_range _)))
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro i _
  change (∑ A ∈ F with A.card = i, f A.card) = _
  calc
    _ = ∑ _A ∈ F with _A.card = i, f i := by
      apply sum_congr rfl
      intro A hA
      rw [(mem_filter.mp hA).2]
    _ = _ := by simp [freq]

lemma size_bound (hf : ∀ A ∈ F, A ⊆ range M) (hs : ∃ A ∈ F, A.card ≤ m) (hsM : s ≤ M) :
    (M+1) * (freq F s * (s * weight M s)) ≤
      (M+1) * (2*m) * (freq F s * weight M s) + total M F := by
  by_cases h : s ≤ 2*m
  · apply le_add_right
    calc
      _ ≤ (M+1) * (freq F s * (2*m * weight M s)) := by gcongr
      _ = _ := by ring
  apply le_add_left
  calc
    _ ≤ (M+1) * ((M+1)^s * ((M+1) * weight M s)) := by
      gcongr
      · exact freq_bound hf s
      · omega
    _ = (M+1)^(1+(s+(1+3*(M-s)))) := by simp only [weight,pow_add,pow_one]
    _ ≤ weight M m := Nat.pow_le_pow_right (by omega : 0 < M+1)
      (by omega : 1+(s+(1+3*(M-s))) ≤ 3*(M-m))
    _ ≤ _ := mass_lower hs

lemma moment_upper (hf : ∀ A ∈ F, A ⊆ range M) (hs : ∃ A ∈ F, A.card ≤ m) :
    moment M F ≤ (2*m+1) * total M F := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos M)
  have h := sum_le_sum (s := range (M+1)) fun s h =>
    size_bound hf hs (Nat.lt_succ_iff.mp (mem_range.mp h))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, Nat.nsmul_eq_mul,
    ← regroup hf (fun s => s * weight M s), ← regroup hf (weight M)] at h
  unfold moment total
  unfold total at h
  linarith

lemma moment_lower (hk : 0 < k) (N : ℕ) :
    Green37.m N k * total (period k N) (selected k N) ≤
      k * moment (period k N) (selected k N) := by
  unfold moment total
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro A hA
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (lift_bound (period_gt hk) (mem_selected.mp hA).2)

lemma mean_nonneg (k N : ℕ) : 0 ≤ mean k N := by
  unfold mean
  split <;> positivity

theorem mean_bound (hk : 0 < k) (hN : 0 < N) :
    (Green37.m N k : ℝ) ≤ (k : ℝ) * mean k N ∧ mean k N ≤ 3 * (Green37.m N k : ℝ) := by
  have hs := small_mask hk hN
  have hp : 0 < total (period k N) (selected k N) :=
    lt_of_lt_of_le (by unfold weight; positivity) (mass_lower hs)
  have hp' : 0 < (total (period k N) (selected k N) : ℝ) := by exact_mod_cast hp
  rw [mean, if_neg hk.ne']
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ hp']
    exact_mod_cast moment_lower hk N
  · rw [div_le_iff₀ hp']
    have hm := m_pos hk hN
    have h := moment_upper (M := period k N)
      (fun A hA => (mem_selected.mp hA).1.1) hs
    exact_mod_cast h.trans (Nat.mul_le_mul_right _ (by omega : 2 * Green37.m N k + 1 ≤
      3 * Green37.m N k))

end SparseMask

/- Elementary bounds and subexponential candidate count. -/

open Filter Asymptotics Topology
namespace SparseMask
open Finset

variable {k N : ℕ}

lemma m_zero (N : ℕ) : Green37.m N 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact cover_bound (A := ∅) ((cover_iff _).mpr fun _ _ => ⟨0,by simp⟩)

lemma m_one (hN : 0 < N) : Green37.m N 1 = 1 := by
  apply le_antisymm _ (m_pos (by decide) hN)
  simpa [cap] using upper_bound (by decide : 0 < 1) hN

theorem bounds (hk : 2 ≤ k) (hN : 0 < N) :
    N ≤ Green37.m N k ^ 2 ∧
    Green37.m N k ^ k ≤ (k^2)^k * (2^k*N)^(k-1) := by
  refine ⟨lower_bound hk _, ?_⟩
  have hk' : 0 < k := by omega
  calc
    _ ≤ (k * cap k N)^k := Nat.pow_le_pow_left (upper_bound hk' hN) _
    _ = (k^2)^k * (period k N)^(k-1) := by
      rw [cap, period, ← mul_assoc, ← sq, mul_pow, ← pow_mul (base k N) (k-1) k, pow_mul' (base k N)]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (period_le hk' hN) _)

theorem masks_card (hk : 0 < k) (hN : 0 < N) :
    (masks (period k N) (cap k N)).card ≤ (period k N)^(2 * cap k N) := by
  let M := period k N
  let B := cap k N
  have hM : 2 ≤ M := by have h : N < M := period_gt hk; omega
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _s ∈ range (B+1), M^B := by
      apply sum_le_sum
      intro s hs
      rw [card_powersetCard, card_range]
      exact (Nat.choose_le_pow M s).trans (Nat.pow_le_pow_right (by omega)
        (Nat.lt_succ_iff.mp (mem_range.mp hs)))
    _ = (B+1) * M^B := by simp
    _ ≤ M^B * M^B := Nat.mul_le_mul_right _ (show B+1 ≤ M^B from
      (show B+1 ≤ 2^B from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hM _))
    _ = M^(2*B) := by rw [two_mul,pow_add]

lemma base_tendsto (hk : 0 < k) : Tendsto (base k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro t
  filter_upwards [eventually_ge_atTop (t^k)] with N hN
  by_contra! h
  exact (period_gt hk : N < period k N).not_ge ((Nat.pow_le_pow_left h.le _).trans hN)

lemma log_bound (hk : 0 < k) (hN : 0 < N) :
    Real.log ((masks (period k N) (cap k N)).card : ℝ) / N ≤
      (2 * k^2 * (2:ℝ)^k) * (Real.log (base k N : ℝ) / base k N) := by
  have hpos : 0 < (masks (period k N) (cap k N)).card :=
    card_pos.mpr ⟨∅,mem_masks.mpr (by simp)⟩
  have hN' : 0 < (N : ℝ) := by positivity
  have hb : 0 < (base k N : ℝ) := by exact_mod_cast (show 0 < base k N by have := base_ge hk hN; omega)
  have hp : (period k N : ℝ) ≤ 2^k * (N : ℝ) := by exact_mod_cast period_le hk hN
  have he : (cap k N : ℝ) * base k N = (k : ℝ) * period k N := by
    rw [cap, period]
    push_cast
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
  calc
    _ ≤ Real.log (((period k N)^(2 * cap k N) : ℕ) : ℝ) / N :=
      div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
        (by exact_mod_cast masks_card hk hN)) hN'.le
    _ = 2 * (cap k N : ℝ) * (k * Real.log (base k N : ℝ)) / N := by
      rw [period]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      ring
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ hN' hb]
      have hz := Real.log_natCast_nonneg (base k N)
      calc
        _ = 2 * (k:ℝ) * Real.log (base k N : ℝ) * ((cap k N : ℝ) * base k N) := by ring
        _ = 2 * (k:ℝ)^2 * Real.log (base k N : ℝ) * period k N := by rw [he];ring
        _ ≤ 2 * (k:ℝ)^2 * Real.log (base k N : ℝ) * (2^k * (N:ℝ)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by ring

theorem subexponential (hk : 0 < k) :
    Tendsto (fun N => Real.log ((masks (period k N) (cap k N)).card : ℝ) / N)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun N => (base k N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (base_tendsto hk)
  have hu := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul
    (2 * k^2 * (2:ℝ)^k)
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact log_bound hk hN

end SparseMask

noncomputable def OMA.answer : ℕ → ℕ → ℝ := SparseMask.mean

theorem OMA.solution : Green37.green_37_theta.answer = OMA.answer →
    type_of% @Green37.green_37_theta := by
  intro h
  rw [h]
  intro k
  change (fun N => (Green37.m N k : ℝ)) =Θ[atTop] SparseMask.mean k
  by_cases hk : k = 0
  · subst k
    have hz : SparseMask.mean 0 = fun _ => 0 := by funext N; simp [SparseMask.mean]
    simp only [hz, SparseMask.m_zero, Nat.cast_zero]
    exact isTheta_refl _ _
  have hp := Nat.pos_of_ne_zero hk
  constructor
  · apply IsBigO.of_bound k
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (SparseMask.mean_nonneg _ _)]
    exact (SparseMask.mean_bound hp hN).1
  · apply IsBigO.of_bound 3
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (SparseMask.mean_nonneg _ _)]
    exact (SparseMask.mean_bound hp hN).2
