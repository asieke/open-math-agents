import FormalConjectures.ErdosProblems.«840»

/-!
# The sumset frontier and quasi-Sidon constants

Signed counts on pairs determine an entire asymptotic frontier. The
quasi-Sidon constants fill a closed interval whose length is expressed
by the contact set of this frontier with the quadratic bound.

For S ⊆ [1,2n] form the pairs (i,j) in [1,n]² with i+j ∈ S. For each
subcollection J of these pairs with r distinct endpoints take the signed
binomial (−1)^|J| choose(n−r,k−r), zero when r>k. Let a(S) be their sum.
Use the polynomial

    ∑_S a(S) (1−X)^|S| X^(2n−|S|).

At size k = min(n, floor(c√n)), let F(c) be the lower limit of twice the
degree divided by n. The answer is the length of {c ≥ 0 | F(c) = c²}.
This gives an analytic expression without a numerical evaluation.

The spectrum theorem identifies all possible limits of 2|A+A|/n for
sequences of size asymptotic to c√n, for every c>0. They fill [0,F(c)].
The proof uses a discrete intermediate value argument along single-point
exchanges. Moreover 0 ≤ F(d)−F(c) ≤ d²−c² for 0 ≤ c ≤ d. The endpoint
of the interval of quasi-Sidon constants is itself attained.
-/

open Finset Filter Asymptotics
open scoped Pointwise Classical
namespace SumsetFrontier

noncomputable section
variable {n k j : ℕ} {A B S : Finset ℕ}

abbrev ground (n : ℕ) := Icc 1 n
abbrev total (n : ℕ) := ground (2*n)

@[simp] lemma ground_card (n : ℕ) : #(ground n) = n := by simp [ground]

lemma sum_sub (ha : A ⊆ ground n) : A + A ⊆ total n := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hz
  have := mem_Icc.mp (ha hx)
  have := mem_Icc.mp (ha hy)
  apply mem_Icc.mpr
  omega

def pairs (n : ℕ) (S : Finset ℕ) :=
  ((ground n) ×ˢ (ground n)).filter fun p => p.1+p.2 ∈ S

def labels (p : ℕ × ℕ) : Finset ℕ := {p.1,p.2}

def hits (n : ℕ) (S A : Finset ℕ) := (pairs n S).filter fun p => labels p ⊆ A

lemma disjoint_iff (ha : A ⊆ ground n) : hits n S A = ∅ ↔ Disjoint S (A+A) := by
  rw [eq_empty_iff_forall_notMem, disjoint_left]
  constructor
  · intro h z hz he
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp he
    exact h (x,y) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha hx,ha hy⟩,hz⟩,
      by simp [labels,insert_subset_iff,hx,hy]⟩)
  · rintro h ⟨x,y⟩ hp
    obtain ⟨hm,hl⟩ := mem_filter.mp hp
    exact h (mem_filter.mp hm).2
      (Finset.mem_add.mpr ⟨x,hl (by simp [labels]),y,hl (by simp [labels]),rfl⟩)

def chooseRest (n k r : ℕ) := if r ≤ k then (n-r).choose (k-r) else 0

def avoid (n k : ℕ) (S : Finset ℕ) : ℤ :=
  ∑ J ∈ (pairs n S).powerset, (-1:ℤ)^#J * chooseRest n k #(J.biUnion labels)

lemma joint (hR : A ⊆ ground n) (k : ℕ) :
    #((powersetCard k (ground n)).filter fun T => A ⊆ T) = chooseRest n k #A := by
  unfold chooseRest
  split
  next h =>
    let M := ground n \ A
    have he : ((powersetCard k (ground n)).filter fun T => A ⊆ T) =
        (powersetCard (k-#A) M).image (A ∪ ·) := by
      ext T
      constructor
      · intro ht
        obtain ⟨hm,hs⟩ := mem_filter.mp ht
        exact mem_image.mpr ⟨T \ A,mem_powersetCard.mpr
          ⟨sdiff_subset_sdiff (mem_powersetCard.mp hm).1 Subset.rfl,
            by rw [card_sdiff_of_subset hs,(mem_powersetCard.mp hm).2]⟩,
          union_sdiff_of_subset hs⟩
      · intro ht
        obtain ⟨U,hU,rfl⟩ := mem_image.mp ht
        obtain ⟨hu,he⟩ := mem_powersetCard.mp hU
        have hd : Disjoint A U := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hu hj)).2 hi
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hR (hu.trans sdiff_subset),
          by rw [card_union_of_disjoint hd]; omega⟩,subset_union_left⟩
    rw [he, card_image_of_injOn, card_powersetCard]
    · rw [show #M = n-#A by rw [card_sdiff_of_subset hR, ground_card]]
    · intro U hU W hW e
      have hU' := (mem_powersetCard.mp hU).1
      have hW' := (mem_powersetCard.mp hW).1
      ext i
      have hu : i ∈ U → i ∉ A := fun hi => (mem_sdiff.mp (hU' hi)).2
      have hw : i ∈ W → i ∉ A := fun hi => (mem_sdiff.mp (hW' hi)).2
      change A ∪ U = A ∪ W at e
      have hiff : i ∈ A ∪ U ↔ i ∈ A ∪ W := by rw [e]
      simp only [mem_union] at hiff
      tauto
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨hm,hs⟩ := mem_filter.mp ht
    exact h ((card_le_card hs).trans_eq (mem_powersetCard.mp hm).2)

lemma avoid_eq (n k : ℕ) (S : Finset ℕ) :
    avoid n k S = ∑ A ∈ powersetCard k (ground n), if Disjoint S (A+A) then 1 else 0 := by
  have hs (J : Finset (ℕ × ℕ)) (h : J ∈ (pairs n S).powerset) :
      (-1 : ℤ)^#J * chooseRest n k #(J.biUnion labels) =
      ∑ A ∈ powersetCard k (ground n), if J ⊆ hits n S A then (-1:ℤ)^#J else 0 := by
    have he (A : Finset ℕ) : J ⊆ hits n S A ↔ J.biUnion labels ⊆ A := by
      rw [biUnion_subset_iff_forall_subset]
      exact ⟨fun h _ hi => (mem_filter.mp (h hi)).2, fun he _ hi =>
        mem_filter.mpr ⟨mem_powerset.mp h hi, he _ hi⟩⟩
    have hsub : J.biUnion labels ⊆ ground n := by
      rw [biUnion_subset_iff_forall_subset]
      rintro ⟨a,b⟩ hp
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_powerset.mp h hp)).1
      simp only [labels,insert_subset_iff,singleton_subset_iff]
      exact ⟨ha,hb⟩
    simp_rw [he]
    rw [← sum_filter, sum_const, nsmul_eq_mul, joint hsub, mul_comm]
  unfold avoid
  rw [sum_congr rfl hs, sum_comm]
  refine sum_congr rfl fun A hA => ?_
  have he : ((pairs n S).powerset.filter fun J => J ⊆ hits n S A) =
      (hits n S A).powerset := by
    ext J
    simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
    exact fun h => Subset.trans h (filter_subset _ _)
  rw [← sum_filter, he, sum_powerset_neg_one_pow_card]
  simp only [disjoint_iff (mem_powersetCard.mp hA).1]

open Polynomial

def series (n k : ℕ) : ℤ[X] :=
  ∑ S ∈ (total n).powerset, C (avoid n k S) * ((1-X)^#S * X^(2*n-#S))

lemma factor (ha : A ⊆ ground n) :
    (∑ S ∈ (total n).powerset, C (if Disjoint S (A+A) then (1:ℤ) else 0) *
      ((1-X)^#S * X^(2*n-#S))) = (X : ℤ[X])^#(A+A) := by
  let f : ℕ → ℤ[X] := fun s => if s ∈ A+A then 0 else 1-X
  have he : (∏ s ∈ total n, (f s + X)) = X^#(A+A) := by
    have h (s : ℕ) : f s + X = if s ∈ A+A then X else 1 := by
      unfold f
      split <;> simp
    simp_rw [h]
    rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr (sum_sub ha), prod_const]
  rw [← he, prod_add]
  refine sum_congr rfl fun S hs => ?_
  rw [prod_const, card_sdiff_of_subset (mem_powerset.mp hs), ground_card]
  split
  next h =>
    have he : ∏ i ∈ S, f i = (1-X)^#S := by
      rw [← prod_const]
      exact prod_congr rfl fun i hi => if_neg (disjoint_left.mp h hi)
    rw [C_1, one_mul, he]
  next h =>
    obtain ⟨i,hi,hm⟩ := not_disjoint_iff.mp h
    rw [C_0, zero_mul, prod_eq_zero hi (show f i = 0 from if_pos hm), zero_mul]

lemma expand (n k : ℕ) :
    series n k = ∑ A ∈ powersetCard k (ground n), (X : ℤ[X])^#(A+A) := by
  unfold series
  simp_rw [avoid_eq, map_sum, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun A ha => factor (mem_powersetCard.mp ha).1

lemma layer (n k j : ℕ) : (series n k).coeff j ≠ 0 ↔
    ∃ A ⊆ ground n, #A = k ∧ #(A+A) = j := by
  rw [expand, finsetSum_coeff]
  simp_rw [coeff_X_pow]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_ne_zero,
    ← Nat.pos_iff_ne_zero, card_pos]
  constructor
  · rintro ⟨A,ha⟩
    obtain ⟨hm,he⟩ := mem_filter.mp ha
    exact ⟨A,(mem_powersetCard.mp hm).1,(mem_powersetCard.mp hm).2,he.symm⟩
  · rintro ⟨A,ha,hk,he⟩
    exact ⟨A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ha,hk⟩,he.symm⟩⟩

def topSize (n k : ℕ) := (series n k).natDegree

lemma maximum (ha : A ⊆ ground n) : #(A+A) ≤ topSize n #A :=
  le_natDegree_of_ne_zero ((layer _ _ _).mpr ⟨A,ha,rfl,rfl⟩)

lemma attain (hk : k ≤ n) :
    ∃ A ⊆ ground n, #A = k ∧ #(A+A) = topSize n k := by
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (show k ≤ #(ground n) by simpa)
  have hn : series n k ≠ 0 := by
    have he := (layer n k _).mpr ⟨A,ha,hc,rfl⟩
    intro h
    simp [h] at he
  exact (layer _ _ _).mp (by rw [topSize, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn)

lemma insert_bound (x : ℕ) (A : Finset ℕ) :
    #(insert x A + insert x A) ≤ #(A+A) + #A + 1 := by
  have hs : insert x A + insert x A ⊆ A+A ∪ ({x} + insert x A) := by
    intro z hz
    obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp hz
    rcases mem_insert.mp hi with rfl|hia
    · exact mem_union_right _ (Finset.mem_add.mpr ⟨_,mem_singleton_self _,_,hj,rfl⟩)
    rcases mem_insert.mp hj with rfl|hja
    · exact mem_union_right _ (Finset.mem_add.mpr
        ⟨_,mem_singleton_self _,_,mem_insert_of_mem hia,add_comm _ _⟩)
    · exact mem_union_left _ (add_mem_add hia hja)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  rw [card_singleton_add]
  have := card_insert_le x A
  omega

def tri (k : ℕ) := k * (k+1)

lemma tri_succ (k : ℕ) : tri (k+1) = tri k + 2*(k+1) := by unfold tri; ring

lemma increment (h : k < n) :
    topSize n k ≤ topSize n (k+1) ∧ topSize n (k+1) ≤ topSize n k + k+1 := by
  constructor
  · obtain ⟨A,ha,hc,he⟩ := attain h.le
    obtain ⟨B,hb,hb',hbc⟩ := exists_subsuperset_card_eq ha
      (show #A ≤ k+1 by omega) (show k+1 ≤ #(ground n) by simpa)
    have := maximum hb'
    rw [hbc] at this
    rw [← he]
    exact (card_le_card (Finset.add_subset_add hb hb)).trans this
  · obtain ⟨B,hb,hc,he⟩ := attain h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #B by omega)
    have h' := maximum ((erase_subset x B).trans hb)
    have h'' := insert_bound x (B.erase x)
    rw [card_erase_of_mem hx,hc,Nat.succ_sub_one] at h'
    rw [insert_erase hx,card_erase_of_mem hx,hc,Nat.succ_sub_one] at h''
    rw [← he]
    omega

lemma top_zero (n : ℕ) : topSize n 0 = 0 := by
  obtain ⟨A,_,hs,he⟩ := attain (Nat.zero_le n)
  simpa [card_eq_zero.mp hs] using he.symm

lemma bounds (h : j ≤ k) (hk : k ≤ n) :
    topSize n j ≤ topSize n k ∧ 2 * topSize n k + tri j ≤ 2 * topSize n j + tri k := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    obtain ⟨h3,h4⟩ := increment (show k < n by omega)
    rw [tri_succ]
    omega

lemma triangle (hk : k ≤ n) : 2 * topSize n k ≤ tri k := by
  simpa [tri,top_zero] using (bounds (Nat.zero_le _) hk).2

/- Normalize twice the sumset size by n, so the trivial bound tends to c². -/

def size (c : ℝ) (n : ℕ) := min n ⌊c * Real.sqrt n⌋₊
def rate (n k : ℕ) : ℝ := 2 * (topSize n k : ℝ) / n
def cap (n k : ℕ) : ℝ := (tri k : ℝ) / n
def curve (c : ℝ) (n : ℕ) := rate n (size c n)
def frontier (c : ℝ) := liminf (curve c) atTop

variable {c d : ℝ}

lemma cap_bound (hk : k ≤ n) : rate n k ≤ cap n k :=
  div_le_div_of_nonneg_right (by exact_mod_cast triangle hk) (by positivity)

lemma rate_bounds (h : j ≤ k) (hk : k ≤ n) :
    rate n j ≤ rate n k ∧ rate n k - cap n k ≤ rate n j - cap n j := by
  obtain ⟨h1,h2⟩ := bounds h hk
  constructor
  · exact div_le_div_of_nonneg_right (by gcongr) (by positivity)
  · have h : rate n k + cap n j ≤ rate n j + cap n k := by
      unfold rate cap
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h2) (by positivity)
    linarith

lemma perturb (hj : j ≤ n) (hk : k ≤ n) :
    rate n j - |cap n j - cap n k| ≤ rate n k := by
  rcases le_total j k with h|h
  · exact (sub_le_self _ (abs_nonneg _)).trans (rate_bounds h hk).1
  · have := (rate_bounds h hj).2
    linarith [le_abs_self (cap n j - cap n k)]

lemma rate_four (hk : k ≤ n) : rate n k ≤ 4 := by
  obtain ⟨A,ha,-,he⟩ := attain hk
  have hh : topSize n k ≤ 2*n := by
    rw [← he]
    exact (card_le_card (sum_sub ha)).trans_eq (ground_card _)
  by_cases h : n = 0
  · simp [rate,h]
  unfold rate
  rw [div_le_iff₀ (show (0 : ℝ) < n by positivity)]
  exact_mod_cast (show 2 * topSize n k ≤ 4*n by omega)

lemma size_le (c : ℝ) (n : ℕ) : size c n ≤ n := min_le_left _ _

lemma root_top : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma size_rate (h : 0 ≤ c) :
    Tendsto (fun n => (size c n : ℝ) / Real.sqrt n) atTop (nhds c) := by
  have ht : Tendsto (fun n : ℕ => c - (Real.sqrt n)⁻¹) atTop (nhds c) := by
    simpa using (tendsto_const_nhds (x:=c)).sub (tendsto_inv_atTop_zero.comp root_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, root_top.eventually (eventually_ge_atTop c)]
      with n hn hcn
    have hp : 0 < Real.sqrt n := by positivity
    have hh : c * Real.sqrt n ≤ n := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)]
    have he : ⌊c * Real.sqrt n⌋₊ ≤ n := by
      exact_mod_cast (Nat.floor_le (mul_nonneg h hp.le)).trans hh
    rw [size, min_eq_right he, le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
    linarith [Nat.lt_floor_add_one (c * Real.sqrt n)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (by positivity : 0 < Real.sqrt n)]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))

lemma cap_limit {a : ℕ → ℕ} (h : Tendsto (fun n => (a n : ℝ) / Real.sqrt n) atTop (nhds c)) :
    Tendsto (fun n => cap n (a n)) atTop (nhds (c^2)) := by
  have hh := h.mul (h.add (tendsto_inv_atTop_zero.comp root_top))
  rw [add_zero, ← sq] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, cap, tri, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have he := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have hp : 0 < Real.sqrt n := by positivity
  field_simp
  nlinarith [congrArg (fun z : ℝ => z * (a n : ℝ)) he]

lemma pairs_limit {a : ℕ → ℕ} (h : Tendsto (fun n => (a n : ℝ) / Real.sqrt n) atTop (nhds c)) :
    Tendsto (fun n => 2 * ((a n).choose 2 : ℝ) / n) atTop (nhds (c^2)) := by
  have hh := h.mul (h.sub (tendsto_inv_atTop_zero.comp root_top))
  rw [sub_zero, ← sq] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, Nat.cast_choose_two]
  have he := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have hp : 0 < Real.sqrt n := by positivity
  field_simp
  nlinarith [congrArg (fun z : ℝ => z * (a n : ℝ)) he]

lemma curve_below (c : ℝ) : IsBoundedUnder (· ≥ ·) atTop (curve c) :=
  isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall fun n =>
    by unfold curve rate; positivity)

lemma curve_above (c : ℝ) : IsBoundedUnder (· ≤ ·) atTop (curve c) :=
  isBoundedUnder_of_eventually_le (a:=4) (Eventually.of_forall fun n => rate_four (size_le c n))

lemma frontier_le_four (c : ℝ) : frontier c ≤ 4 := by
  exact liminf_le_of_le (curve_below c) fun _ h => by
    obtain ⟨n,hn⟩ := h.exists
    exact hn.trans (rate_four (size_le _ _))

lemma frontier_le_sq (h : 0 ≤ c) : frontier c ≤ c^2 := by
  have ht := cap_limit (size_rate h)
  exact (liminf_le_liminf (Eventually.of_forall fun n => cap_bound (size_le c n))
    (curve_below c) ht.isBoundedUnder_le.isCoboundedUnder_ge).trans_eq ht.liminf_eq

lemma frontier_mono (h : c ≤ d) : frontier c ≤ frontier d := by
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_) (curve_below _) <|
    (curve_above _).isCoboundedUnder_ge
  apply (rate_bounds _ (size_le d n)).1
  exact min_le_min le_rfl (Nat.floor_mono (mul_le_mul_of_nonneg_right h (by positivity)))

/-- Viewed as a function of squared size the frontier is 1-Lipschitz. -/
lemma lipschitz_sq (hc : 0 ≤ c) (h : c ≤ d) :
    frontier d - d^2 ≤ frontier c - c^2 := by
  suffices hh : frontier d - (d^2 - c^2) ≤ frontier c by linarith
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  apply le_liminf_of_le (curve_above c).isCoboundedUnder_ge
  obtain ⟨u,hu,hu'⟩ := _root_.exists_between (show r + (d^2-c^2) < frontier d by linarith)
  have ht := (cap_limit (size_rate (hc.trans h))).sub (cap_limit (size_rate hc))
  filter_upwards [eventually_lt_of_lt_liminf hu' (curve_below d),
    ht.eventually (gt_mem_nhds (show d^2-c^2 < u-r by linarith))] with n hn he
  have hsz : size c n ≤ size d n :=
    min_le_min le_rfl (Nat.floor_mono (mul_le_mul_of_nonneg_right h (by positivity)))
  have hb := (rate_bounds hsz (size_le d n)).2
  change cap n (size d n) - cap n (size c n) < u-r at he
  unfold curve at *
  linarith

lemma contact_limit (hc : 0 ≤ c) (h : frontier c = c^2) :
    Tendsto (curve c) atTop (nhds (c^2)) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    exact eventually_lt_of_lt_liminf (hx.trans_eq h.symm) (curve_below c)
  · intro y hy
    filter_upwards [(cap_limit (size_rate hc)).eventually (gt_mem_nhds hy)] with n hn
    exact (cap_bound (size_le c n)).trans_lt hn

def density (A : ℕ → Finset ℕ) (n : ℕ) : ℝ := 2 * (#(A n + A n) : ℝ) / n

lemma density_bound {A : ℕ → Finset ℕ} (ha : ∀ n, A n ⊆ ground n)
    (hs : Tendsto (fun n => (#(A n) : ℝ) / Real.sqrt n) atTop (nhds c))
    (hd : Tendsto (density A) atTop (nhds d)) : d ≤ frontier c := by
  have hc : 0 ≤ c := ge_of_tendsto hs (Eventually.of_forall fun n => by positivity)
  have he := hd.sub ((cap_limit hs).sub (cap_limit (size_rate hc))).abs
  rw [sub_self, abs_zero, sub_zero] at he
  refine he.liminf_eq.ge.trans
    (liminf_le_liminf (Eventually.of_forall fun n => ?_) he.isBoundedUnder_ge
      (curve_above _).isCoboundedUnder_ge)
  have hkn : #(A n) ≤ n := (card_le_card (ha n)).trans_eq (ground_card n)
  have hb : density A n ≤ rate n #(A n) := by
    unfold density rate
    have := maximum (ha n)
    gcongr
  exact (sub_le_sub hb le_rfl).trans (perturb hkn (size_le _ _))

lemma to_contact (h : Erdos840.IsQuasiSidonConstant c) : 0 ≤ c ∧ frontier c = c^2 := by
  obtain ⟨A,ha,hs,hd⟩ := h
  have he : Tendsto (fun n : ℕ => c * Real.sqrt n / Real.sqrt n) atTop (nhds c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (mul_div_cancel_right₀ c (by positivity : Real.sqrt n ≠ 0)).symm
  have hsize : Tendsto (fun n => (#(A n) : ℝ) / Real.sqrt n) atTop (nhds c) :=
    (hs.div (IsEquivalent.refl (u:=fun n : ℕ => Real.sqrt n))).tendsto_nhds_iff.mpr he
  have hden : Tendsto (density A) atTop (nhds (c^2)) :=
    (((IsEquivalent.refl (u:=fun _ : ℕ => (2:ℝ))).mul hd).div
      (IsEquivalent.refl (u:=fun n : ℕ => (n:ℝ)))).tendsto_nhds_iff.mpr (pairs_limit hsize)
  have hc : 0 ≤ c := ge_of_tendsto hsize (Eventually.of_forall fun _ => by positivity)
  exact ⟨hc,le_antisymm (frontier_le_sq hc) (density_bound ha hsize hden)⟩

lemma from_contact (hc : 0 ≤ c) (h : frontier c = c^2) : Erdos840.IsQuasiSidonConstant c := by
  rcases hc.eq_or_lt with e|hp
  · subst c
    exact Erdos840.isQuasiSidonConstant_zero
  choose A ha hs he using fun n => attain (size_le c n)
  have hsize : Tendsto (fun n => (#(A n) : ℝ) / Real.sqrt n) atTop (nhds c) := by
    simp_rw [hs]
    exact size_rate hc
  have hden : Tendsto (density A) atTop (nhds (c^2)) := by
    unfold density
    simp_rw [he]
    exact contact_limit hc h
  refine ⟨A,ha,isEquivalent_of_tendsto_one ?_,isEquivalent_of_tendsto_one ?_⟩
  · have hz := hsize.div_const c
    rw [div_self hp.ne'] at hz
    refine hz.congr' (Eventually.of_forall fun n => ?_)
    simp only [Pi.div_apply]
    rw [div_div, mul_comm]
  · have hz := hden.div (pairs_limit hsize) (by positivity)
    rw [div_self (by positivity : c^2 ≠ 0)] at hz
    refine hz.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [density,Pi.div_apply]
    rw [div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0), mul_div_mul_left _ _ (by norm_num)]

def contact : Set ℝ := {c | 0 ≤ c ∧ frontier c = c^2}

lemma attainable : {c : ℝ | Erdos840.IsQuasiSidonConstant c} = contact := by
  ext c
  exact ⟨to_contact,fun h => from_contact h.1 h.2⟩

lemma compact_interval : ∃ q : ℝ, 0 ≤ q ∧ q ≤ 2 ∧ contact = Set.Icc 0 q := by
  have hz : (0:ℝ) ∈ contact := to_contact Erdos840.isQuasiSidonConstant_zero
  have h2 : (2:ℝ) ∈ upperBounds contact := by
    intro c hc
    have h : c^2 ≤ 4 := hc.2.symm.trans_le (frontier_le_four c)
    nlinarith
  have hb : BddAbove contact := ⟨2,h2⟩
  let q := sSup contact
  have hq : 0 ≤ q := le_csSup hb hz
  have he : frontier q = q^2 := by
    apply le_antisymm (frontier_le_sq hq)
    have hle : q ≤ Real.sqrt (frontier q) := by
      refine csSup_le ⟨0,hz⟩ ?_
      intro c hc
      have hs : c^2 ≤ frontier q := hc.2.symm.trans_le (frontier_mono (le_csSup hb hc))
      exact (Real.le_sqrt hc.1 ((sq_nonneg c).trans hs)).mpr hs
    have hp : 0 ≤ frontier q :=
      (sq_nonneg (0:ℝ)).trans (hz.2.symm.trans_le (frontier_mono hq))
    exact (sq_le_sq₀ hq (Real.sqrt_nonneg _)).mpr hle |>.trans_eq (Real.sq_sqrt hp)
  refine ⟨q,hq,csSup_le ⟨0,hz⟩ h2,?_⟩
  ext c
  constructor
  · exact fun hc => ⟨hc.1,le_csSup hb hc⟩
  · rintro ⟨hc,hle⟩
    refine ⟨hc,le_antisymm (frontier_le_sq hc) ?_⟩
    linarith [lipschitz_sq hc hle]

/-- In particular the extremal quasi-Sidon constant is attained. -/
theorem interval :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 2 ∧
      {c : ℝ | Erdos840.IsQuasiSidonConstant c} = Set.Icc 0 q := by
  rw [attainable]
  exact compact_interval

/- A one-point exchange gives a discrete intermediate value estimate.
The error vanishes at square-root scale. -/

lemma bridge {A : Finset ℕ} (ha : A ⊆ ground n) (hb : B ⊆ ground n) (he : #A = #B)
    (t : ℝ) (hlo : (#(A+A) : ℝ) ≤ t) (hhi : t ≤ (#(B+B) : ℝ)) :
    ∃ C ⊆ ground n, #C = #B ∧ |(#(C+C) : ℝ) - t| ≤ (#B : ℝ) := by
  by_cases h : B ⊆ A
  · have eq := eq_of_subset_of_card_le h he.le
    subst A
    exact ⟨B,hb,rfl,by rw [le_antisymm hlo hhi, sub_self,abs_zero]; positivity⟩
  obtain ⟨b,hb',hn⟩ := not_subset.mp h
  have h' : ¬ A ⊆ B := fun hs => h (eq_of_subset_of_card_le hs he.ge).ge
  obtain ⟨a,ha',hn'⟩ := not_subset.mp h'
  let U := insert b (A.erase a)
  have hs : U ⊆ ground n := insert_subset (hb hb') ((erase_subset _ _).trans ha)
  have hc : #U = #B := by
    rw [show U = insert b (A.erase a) from rfl,
      card_insert_of_notMem (fun h => hn (mem_of_mem_erase h)),card_erase_of_mem ha']
    have hp := card_pos.mpr (show A.Nonempty from ⟨a,ha'⟩)
    omega
  have ht : #(U+U) ≤ #(A+A) + #B := by
    have hle := insert_bound b (A.erase a)
    have hd := card_le_card (Finset.add_subset_add (erase_subset a A) (erase_subset a A))
    have hp := card_pos.mpr (show A.Nonempty from ⟨a,ha'⟩)
    rw [card_erase_of_mem ha'] at hle
    unfold U
    omega
  by_cases hm : (#(U+U) : ℝ) ≤ t
  · have hlt : #(B \ U) < #(B \ A) := by
      apply card_lt_card
      refine ⟨?_,fun hh => ?_⟩
      · intro x hx
        obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
        have hxa : x ≠ a := fun e => hn' (e ▸ hx)
        exact mem_sdiff.mpr ⟨hx,fun h => hx' (mem_insert_of_mem (mem_erase.mpr ⟨hxa,h⟩))⟩
      · exact (mem_sdiff.mp (hh (mem_sdiff.mpr ⟨hb',hn⟩))).2 (mem_insert_self _ _)
    exact bridge hs hb hc t hm hhi
  · refine ⟨U,hs,hc,?_⟩
    have h' : (#(U+U) : ℝ) ≤ (#(A+A) : ℝ) + #B := by exact_mod_cast ht
    rw [abs_of_pos (by linarith)]
    linarith
termination_by #(B \ A)

lemma approximate (hk : k ≤ n) (t : ℝ) (hl : 0 ≤ t) (hu : t ≤ (topSize n k : ℝ)) :
    ∃ A ⊆ ground n, #A = k ∧ |(#(A+A) : ℝ) - t| ≤ 2 * k := by
  obtain ⟨B,hb,hc,he⟩ := attain hk
  have hs : ground k ⊆ ground n := Icc_subset_Icc le_rfl hk
  by_cases h : (#(ground k + ground k) : ℝ) ≤ t
  · obtain ⟨C,hC,hc',ht⟩ := bridge hs hb ((ground_card _).trans hc.symm) t h (he.symm ▸ hu)
    rw [hc] at ht hc'
    exact ⟨C,hC,hc',ht.trans (by linarith)⟩
  · refine ⟨ground k,hs,ground_card _,?_⟩
    rw [abs_of_pos (by linarith)]
    have hb : #(ground k + ground k) ≤ 2*k :=
      (card_le_card (sum_sub (Subset.refl (ground k)))).trans_eq (ground_card _)
    exact (sub_le_self _ hl).trans (by exact_mod_cast hb)

lemma clipped_limit (hd : d ≤ frontier c) :
    Tendsto (fun n => min d (curve c n)) atTop (nhds d) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    filter_upwards [eventually_lt_of_lt_liminf (hx.trans_le hd) (curve_below c)] with n hn
    exact lt_min hx hn
  · intro y hy
    exact Eventually.of_forall fun _ => (min_le_left _ _).trans_lt hy

lemma negligible (hc : 0 ≤ c) :
    Tendsto (fun n => 4 * (size c n : ℝ) / n) atTop (nhds 0) := by
  have h := ((size_rate hc).mul (tendsto_inv_atTop_zero.comp root_top)).const_mul 4
  rw [mul_zero,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, ← div_eq_mul_inv, div_div, ← sq, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

theorem spectrum (hc : 0 ≤ c) (d : ℝ) :
    (∃ A : ℕ → Finset ℕ, (∀ n, A n ⊆ ground n) ∧
      Tendsto (fun n => (#(A n) : ℝ) / Real.sqrt n) atTop (nhds c) ∧
      Tendsto (density A) atTop (nhds d)) ↔ d ∈ Set.Icc 0 (frontier c) := by
  constructor
  · rintro ⟨A,ha,hs,ht⟩
    exact ⟨ge_of_tendsto ht (Eventually.of_forall fun _ => by unfold density; positivity),
      density_bound ha hs ht⟩
  · rintro ⟨hl,hu⟩
    let f := fun n => min d (curve c n)
    have hf : Tendsto f atTop (nhds d) := clipped_limit hu
    have hp (n : ℕ) : 0 ≤ f n :=
      le_min hl (by unfold curve rate; positivity)
    have hq (n : ℕ) : f n * n / 2 ≤ topSize n (size c n) := by
      by_cases h : n = 0
      · simp [h]
      have hn : (0:ℝ) < n := by positivity
      have hb : f n ≤ 2 * (topSize n (size c n) : ℝ) / n := min_le_right _ _
      linarith [(le_div_iff₀ hn).mp hb]
    choose A ha hs he using fun n => approximate (size_le c n) (f n * n / 2)
      (by have := hp n; positivity) (hq n)
    have hb (n : ℕ) (hn : 0 < n) :
        f n - 4 * (size c n : ℝ) / n ≤ density A n ∧
          density A n ≤ f n + 4 * (size c n : ℝ) / n := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (he n)
      have hn' : (0:ℝ) < n := by positivity
      unfold density
      constructor <;> field_simp <;> linarith
    refine ⟨A,ha,by simp_rw [hs]; exact size_rate hc, ?_⟩
    have lo := hf.sub (negligible hc)
    have hi := hf.add (negligible hc)
    rw [sub_zero] at lo
    rw [add_zero] at hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
      ((eventually_gt_atTop 0).mono fun n hn => (hb n hn).1)
      ((eventually_gt_atTop 0).mono fun n hn => (hb n hn).2)

end
end SumsetFrontier

/-- Length of the contact set of the normalized pair polynomial frontier. -/
noncomputable def OMA.answer : ℝ :=
  (MeasureTheory.volume SumsetFrontier.contact).toReal

theorem OMA.solution :
    Erdos840.erdos_840.answer = OMA.answer → type_of% @Erdos840.erdos_840 := by
  intro e
  obtain ⟨q,hq,_,he⟩ := SumsetFrontier.compact_interval
  rw [e, SumsetFrontier.attainable, OMA.answer, he, Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal hq]
  exact ⟨fun _ hx => hx.2,fun _ hb => hb (show q ∈ Set.Icc 0 q from ⟨hq,le_rfl⟩)⟩
