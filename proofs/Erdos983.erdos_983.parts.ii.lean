import FormalConjectures.ErdosProblems.«983»

/-!
# A single coefficient table for all k

For a fixed n, build local blocks from the prime supports of at most
2π(√n)+2 integers at a time. Aggregate unions of blocks by their sizes.
An alternating binomial transform gives a row of coefficients for all k
at once. The resulting finite profile is exact throughout k > π(n).
It can be costly to evaluate and gives no simple asymptotic expansion.

We also prove a quantitative analytic lower estimate by a second moment
argument. In particular, for every ε > 0 one has f(k,n) ≥ (1−ε) log log n
eventually, uniformly over π(n) < k ≤ n/2.

Erdős and Straus's bound (1970, p. 139): keep all primes ≤ √n, split the primes in (√n, n]
into heavy (dividing ≥ 2 elements of A) and light (≤ 1), and choose π(√n) + 1 large primes
either all heavy or containing all heavy primes. -/

open Finset Nat Filter Asymptotics
namespace SupportSieve
open scoped Nat.Prime

/-- Adapted from the merged proof of Erdos983.erdos_983.variants.upper_bound
in open-math-agents (PRs 525, 63510, 123841 by Genbox, jacklarmer and
pankajarm). We use the proof for the full range k > π(n). -/
lemma upper {n k : ℕ} (hk : π n < k) : Erdos983.f k n ≤ 2 * π n.sqrt + 1 := by
  by_cases hn : π n ≤ 2 * π n.sqrt + 1
  · exact (Erdos983.erdos_983.variants.le_primeCounting hk).trans hn
  refine Erdos983.f_le fun A hA hcard => ?_
  let P := primesLE n.sqrt
  let B := primesLE n \ P
  let F p := A.filter (p ∈ primeFactors ·)
  let H := B.filter fun p => 2 ≤ #(F p)
  have hHB : H ⊆ B := filter_subset _ _
  have hP : #P = π n.sqrt := by simp [P]
  have hB : #B + #P = π n := by grind [primesLE_card_eq_primeCounting, primesLE_mono n.sqrt_le_self]
  obtain ⟨T, hTB, hTc, hT⟩ : ∃ T ⊆ B, #T = #P + 1 ∧ (T ⊆ H ∨ H ⊆ T) :=
    (le_total (#P + 1) #H).elim
      (fun h => (exists_subset_card_eq h).imp fun _ ⟨h, c⟩ => ⟨h.trans hHB, c, .inl h⟩)
      fun h => (exists_subsuperset_card_eq hHB h (by omega)).imp fun _ ⟨h1, h2, c⟩ => ⟨h2, c, .inr h1⟩
  refine ⟨P ∪ T, by have : P ∩ T = ∅ := by { ext; grind }; grind,
    fun _ _ => by grind [mem_primesLE], ?_⟩
  dsimp [Erdos983.numSmooth]
  set S := A.filter fun m => ∀ p ∈ m.primeFactors, p ∈ P ∪ T
  rcases hT with hTH | hHT
  · have hfac {m p q} (hm : m ∈ F q) (hq : q ∈ T) (hp : p ∈ m.primeFactors) : p ∈ P ∨ p = q := by
      by_contra h
      simp [F] at hm hp
      have := le_of_dvd (by omega)
        (Nat.Prime.dvd_mul_of_dvd_ne (by grind) hp.1 hm.2.1 hp.2.1 hm.2.2.1)
      have h1 : n.sqrt < p ∧ n.sqrt < q := by grind [mem_primesLE]
      have := Nat.mul_le_mul h1.1 h1.2
      grind [n.lt_succ_sqrt]
    have : #T * 2 ≤ #S :=
      (card_nsmul_le_sum _ _ 2 fun _ hp => (mem_filter.1 (hTH hp)).2).trans <|
        (card_biUnion fun _ _ _ hq _ => disjoint_left.2 fun _ hmp hmq =>
          by grind [hfac hmq hq (mem_filter.1 hmp).2]).symm.trans_le <|
        card_le_card <| biUnion_subset.2 fun _ hq _ hmq =>
          mem_filter.2 ⟨by grind, fun _ hp => by grind [hfac hmq hq hp]⟩
    omega
  · have : #(A \ S) ≤ #(B \ T) * 1 :=
      (card_le_card fun _ hm => by
        simp [S] at hm
        obtain ⟨p, _, hpm, _⟩ := hm.2 hm.1
        have := le_of_dvd (by omega) hpm
        exact mem_biUnion.2 ⟨p, by grind [mem_primesLE], by simp [F, *]⟩).trans <|
      (card_biUnion_le (t := F)).trans <| sum_le_card_nsmul _ _ 1 fun _ _ => by grind
    grind

variable {n k r : ℕ} {A : Finset ℕ}

abbrev ground (n : ℕ) := Icc 1 n

lemma ground_card (n : ℕ) : #(ground n) = n := by simp [ground]

/-- Only local blocks, independent of k, are needed. -/
def blocks (n r : ℕ) :=
  ((ground n).powersetCard (r+1)).filter fun B => #(B.biUnion primeFactors) ≤ r

def weight (n k j : ℕ) : ℕ :=
  if j ≤ k then (n-j).choose (k-j) else 0

/-- Coefficient of degree k in a signed sum of X^d(1+X)^(n−d).
Here d is just the size of the union of the selected blocks. -/
def coeff (n r k : ℕ) : ℤ :=
  ∑ J ∈ (blocks n r).powerset, (-1:ℤ)^#J * (weight n k #(J.biUnion id):ℤ)

def hits (n r : ℕ) (A : Finset ℕ) := (blocks n r).filter (· ⊆ A)

def failures (n r k : ℕ) := ((ground n).powersetCard k).filter (fun A => hits n r A = ∅)

lemma count_supersets (h : A ⊆ ground n) :
    #(((ground n).powersetCard k).filter (A ⊆ ·)) = weight n k #A := by
  unfold weight
  split
  · rename_i hle
    rw [card_filter_powersetCard_subset _ _ _ h hle,ground_card]
  · rw [Finset.card_eq_zero,eq_empty_iff_forall_notMem]
    intro B hb
    obtain ⟨hB,hs⟩ := mem_filter.mp hb
    have := (mem_powersetCard.mp hB).2
    have := card_le_card hs
    omega

lemma coeff_eq (n r k : ℕ) : coeff n r k = #(failures n r k) := by
  have hmul (J : Finset (Finset ℕ)) (hJ : J ∈ (blocks n r).powerset) :
      (-1:ℤ)^#J * (weight n k #(J.biUnion id):ℤ) =
      ∑ A ∈ (ground n).powersetCard k, if J ⊆ hits n r A then (-1:ℤ)^#J else 0 := by
    have hs := mem_powerset.mp hJ
    have hsub : J.biUnion id ⊆ ground n := biUnion_subset.mpr fun B hb =>
      (mem_powersetCard.mp (mem_filter.mp (hs hb)).1).1
    have he (A : Finset ℕ) : J ⊆ hits n r A ↔ J.biUnion id ⊆ A :=
      ⟨fun h => biUnion_subset.mpr (fun B hb => (mem_filter.mp (h hb)).2),
        fun h B hb => mem_filter.mpr ⟨hs hb,biUnion_subset.mp h B hb⟩⟩
    simp_rw [he]
    rw [← sum_filter,sum_const,count_supersets hsub] -- count the supersets of the union
    simp [mul_comm]
  unfold coeff failures
  rw [sum_congr rfl hmul,sum_comm,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun A _ => ?_
  have hs : ((blocks n r).powerset.filter fun J => J ⊆ hits n r A) =
      (hits n r A).powerset := by
    ext J
    simp only [mem_filter,mem_powerset,and_iff_right_iff_imp]
    exact fun h => Subset.trans h (filter_subset _ _)
  rw [← sum_filter,hs,sum_powerset_neg_one_pow_card]
  simp

def test (n k r : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ ground n → #A = k → ∃ S : Finset ℕ, #S = r ∧
    (∀ p ∈ S, p.Prime) ∧ r < Erdos983.numSmooth A S

lemma all_primes (hk : π n < k) : test n k (π n) := by
  intro A ha hcard
  refine ⟨n.primesLE,primesLE_card_eq_primeCounting _,fun _ h =>
    (mem_primesLE.mp h).2,?_⟩
  have h (m : ℕ) (hm : m ∈ A) (p : ℕ) (hp : p ∈ m.primeFactors) : p ∈ n.primesLE := by
    obtain ⟨hpr,hdiv,hn⟩ := mem_primeFactors.mp hp
    exact mem_primesLE.mpr ⟨(le_of_dvd (Nat.pos_of_ne_zero hn) hdiv).trans
      (mem_Icc.mp (ha hm)).2,hpr⟩
  rwa [Erdos983.numSmooth,filter_true_of_mem h,hcard]

lemma min_ok (hk : π n < k) : test n k (Erdos983.f k n) :=
  Nat.sInf_mem (s:={r | test n k r}) ⟨_,all_primes hk⟩

lemma test_iff (hr : r ≤ π n) : test n k r ↔ coeff n r k = 0 := by
  rw [coeff_eq,Nat.cast_eq_zero,Finset.card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · intro h A ha
    obtain ⟨hA,he⟩ := mem_filter.mp ha
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp hA
    obtain ⟨S,hcard,_,hh⟩ := h A hs hk
    obtain ⟨B,hb,he'⟩ := exists_subset_card_eq (show r+1 ≤
      #(A.filter fun m => ∀ p ∈ m.primeFactors, p ∈ S) from hh)
    have hsub : B.biUnion primeFactors ⊆ S :=
      biUnion_subset.mpr (fun a ha => fun _ hp => (mem_filter.mp (hb ha)).2 _ hp)
    have hBA := hb.trans (filter_subset _ _)
    have hin : B ∈ hits n r A := mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨hBA.trans hs,he'⟩,(card_le_card hsub).trans_eq hcard⟩,hBA⟩
    simp [he] at hin
  · intro h A ha hk
    obtain ⟨B,hB⟩ := nonempty_iff_ne_empty.mpr
      (show hits n r A ≠ ∅ from fun he => h A (mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨ha,hk⟩,he⟩))
    obtain ⟨hb,hBA⟩ := mem_filter.mp hB
    obtain ⟨hb,hs⟩ := mem_filter.mp hb
    have hsub : B.biUnion primeFactors ⊆ n.primesLE := by
      intro p hp
      obtain ⟨a,ha',hp⟩ := mem_biUnion.mp hp
      obtain ⟨hpr,hd,hn⟩ := mem_primeFactors.mp hp
      exact mem_primesLE.mpr ⟨(le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans
        (mem_Icc.mp (ha (hBA ha'))).2,hpr⟩
    obtain ⟨S,hbs,hp,hcard⟩ := exists_subsuperset_card_eq hsub hs (by simpa using hr)
    refine ⟨S,hcard,fun _ h => (mem_primesLE.mp (hp h)).2,?_⟩
    apply lt_of_lt_of_le (show r < #B by rw [(mem_powersetCard.mp hb).2];omega)
    exact card_le_card (fun a ha' => mem_filter.mpr ⟨hBA ha',fun p h =>
      hbs (mem_biUnion.mpr ⟨a,ha',h⟩)⟩)

def cap (n : ℕ) := min (π n) (2 * π n.sqrt + 1)

/-- One finite sign table indexed by block size and coefficient works
for every k. Testing prefixes avoids any monotonicity assumption in r. -/
def profile (n k : ℕ) :=
  #((range (cap n)).filter fun i => ((range (i+1)).filter fun j => coeff n j k = 0) = ∅)

theorem eval (hk : π n < k) : Erdos983.f k n = profile n k := by
  have hu := Erdos983.erdos_983.variants.le_primeCounting hk
  have hb : Erdos983.f k n ≤ cap n := le_min hu (upper hk)
  have hs : ((range (cap n)).filter fun i => ((range (i+1)).filter fun j => coeff n j k = 0) = ∅) =
      range (Erdos983.f k n) := by
    ext i
    rw [mem_filter,mem_range,mem_range,eq_empty_iff_forall_notMem]
    simp only [mem_filter,not_and]
    constructor
    · rintro ⟨_,h⟩
      exact lt_of_not_ge fun hle =>
        h _ (mem_range.mpr (Nat.lt_succ_of_le hle)) ((test_iff hu).mp (min_ok hk))
    · intro hi
      refine ⟨hi.trans_le hb,?_⟩
      intro j hj he
      have hj' := mem_range.mp hj
      have h : Erdos983.f k n ≤ j :=
        Nat.sInf_le ((test_iff (by omega : j ≤ π n)).mpr he)
      omega
  rw [profile,hs,card_range]

noncomputable section

/-- First and second moments of support size. -/
def mass (n : ℕ) := ∑ p ∈ n.primesLE, (p:ℝ)⁻¹

lemma mass_nonneg (n : ℕ) : 0 ≤ mass n := sum_nonneg (fun _ _ => by positivity)

def inverse : ℕ →* ℝ where
  toFun n := (n:ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_comm]

lemma harmonic_product (n : ℕ) :
    (harmonic n:ℝ) ≤ ∏ p ∈ n.primesLE, (1 - (p:ℝ)⁻¹)⁻¹ := by
  have hnorm {p : ℕ} (hp : p.Prime) : ‖inverse p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have ht := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f:=inverse) hnorm (n+1)).2
  let S := ground n
  have hm (m : ℕ) (h : m ∈ S) : m ∈ (n+1).smoothNumbers := by
    have := mem_Icc.mp h
    refine mem_smoothNumbers.mpr ⟨by omega,?_⟩
    intro p hp
    have := (mem_primeFactorsList (by omega : m ≠ 0)).mp hp
    have := le_of_dvd (by omega : 0 < m) this.2
    omega
  let T := S.attach.map (⟨fun m => (⟨m.val,hm _ m.property⟩ : (n+1).smoothNumbers),
      fun _ _ h => Subtype.ext (congrArg (fun m : (n+1).smoothNumbers => m.val) h)⟩ : S ↪ (n+1).smoothNumbers)
  have h := sum_le_hasSum T (fun m _ => by
    change (m.val:ℝ)⁻¹ ≥ 0
    positivity) ht
  have hh : (harmonic n:ℝ) = ∑ m ∈ T, inverse m.val := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum,sum_map]
    simp only [inverse,MonoidHom.coe_mk,OneHom.coe_mk,
      Rat.cast_inv,Rat.cast_natCast]
    exact (sum_attach S (fun m => (m:ℝ)⁻¹)).symm
  rw [hh]
  exact h

def err : ℝ := ∑' m : ℕ, 2 * (1 / (m:ℝ)^2)

lemma mass_lb (hn : 1 < n) : Real.log (Real.log n) ≤ mass n + err := by
  have hi (p : ℕ) (hp : p ∈ n.primesLE) : (2:ℝ) ≤ p :=
    by exact_mod_cast (mem_primesLE.mp hp).2.two_le
  have h₀ (p : ℕ) (hp : p ∈ n.primesLE) : 0 < 1-(p:ℝ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [hi p hp]))
  have hm : Real.log n ≤ (harmonic n:ℝ) :=
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)).trans
      (log_add_one_le_harmonic n)
  have h := Real.log_le_log (Real.log_pos (by exact_mod_cast hn))
    (hm.trans (harmonic_product n))
  rw [Real.log_prod (fun p hp => (inv_pos.mpr (h₀ p hp)).ne')] at h
  apply h.trans
  have he : Summable (fun m : ℕ => 2 * (1 / (m:ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _
  refine le_trans ?_ (add_le_add (le_refl (mass n))
    (he.sum_le_tsum n.primesLE (fun _ _ => by positivity)))
  rw [mass,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  apply (Real.log_le_sub_one_of_pos (inv_pos.mpr (h₀ p hp))).trans
  have h2 := hi p hp
  have hp' : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  rw [show (1-(p:ℝ)⁻¹)⁻¹ = (p:ℝ)/(p-1) by field_simp]
  field_simp
  nlinarith

def bit (p i : ℕ) : ℝ := if p ∣ i+1 then 1 else 0
def score (n i : ℕ) : ℝ := ∑ p ∈ n.primesLE, bit p i

lemma score_eq {i : ℕ} (hi : i ∈ range n) :
    score n i = (#(i+1).primeFactors:ℝ) := by
  have he : (n.primesLE.filter (· ∣ i+1)) = (i+1).primeFactors := by
    ext p
    rw [mem_filter,mem_primesLE,mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2,h.2,by omega⟩,fun h =>
      ⟨⟨(Nat.le_of_dvd (by omega : 0 < i+1) h.2.1).trans (mem_range.mp hi),h.1⟩,h.2.1⟩⟩
  rw [← he,card_filter,Nat.cast_sum]
  simp [score,bit]

lemma bit_sum (p n : ℕ) : ∑ i ∈ range n, bit p i = (↑(n/p:ℕ):ℝ) := by
  rw [← Nat.card_multiples,card_filter,Nat.cast_sum]
  simp [bit]

lemma first_moment (n : ℕ) : (n:ℝ)*mass n - n ≤ ∑ i ∈ range n, score n i := by
  have hh (p : ℕ) (hp : p ∈ n.primesLE) :
      (n:ℝ)*(p:ℝ)⁻¹-1 ≤ ∑ i ∈ range n, bit p i := by
    rw [bit_sum,sub_le_iff_le_add,← div_eq_mul_inv]
    have h := (mem_primesLE.mp hp).2.pos
    rw [div_le_iff₀ (by positivity : 0 < (p:ℝ))]
    have ht : n ≤ (n/p+1)*p := by
      rw [Nat.add_mul,one_mul,mul_comm]
      have := Nat.div_add_mod n p
      have := Nat.mod_lt n h
      omega
    exact_mod_cast ht
  have hb := sum_le_sum hh
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hb
  have hc : #n.primesLE ≤ n := (card_le_card (show n.primesLE ⊆ ground n from
    fun _ h => mem_Icc.mpr ⟨(mem_primesLE.mp h).2.pos,(mem_primesLE.mp h).1⟩)).trans_eq
      (ground_card n)
  unfold score mass
  rw [sum_comm]
  exact (sub_le_sub_left (Nat.cast_le.mpr hc) _).trans hb

lemma pair_sum (n p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    ∑ i ∈ range n, bit p i * bit q i ≤
      (n:ℝ) * (p:ℝ)⁻¹ * (q:ℝ)⁻¹ + (if p=q then (n:ℝ)*(p:ℝ)⁻¹ else 0) := by
  by_cases h : p = q
  · subst q
    simp only [if_true,show ∀ i, bit p i * bit p i = bit p i from
      fun i => by unfold bit; split <;> simp,bit_sum]
    exact le_add_of_nonneg_of_le (by positivity) (by rw [← div_eq_mul_inv]; exact Nat.cast_div_le)
  · have hc := (Nat.coprime_primes hp hq).mpr h
    have hmul (i : ℕ) : bit p i * bit q i = bit (p*q) i := by
      have he : p*q ∣ i+1 ↔ p ∣ i+1 ∧ q ∣ i+1 :=
        ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      simp [bit,he,ite_and]
      split_ifs <;> rfl
    simp_rw [hmul]
    rw [bit_sum,if_neg h,add_zero,mul_assoc,← mul_inv,← Nat.cast_mul,← div_eq_mul_inv]
    exact Nat.cast_div_le

lemma second_moment (n : ℕ) :
    ∑ i ∈ range n, (score n i)^2 ≤ (n:ℝ)*mass n*mass n + n*mass n := by
  unfold score
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ n.primesLE, ∑ q ∈ n.primesLE, ((n:ℝ) * (p:ℝ)⁻¹ * (q:ℝ)⁻¹ +
        (if p=q then (n:ℝ)*(p:ℝ)⁻¹ else 0)) := by
      refine sum_le_sum fun p hp => ?_
      rw [sum_comm]
      exact sum_le_sum fun q hq =>
        pair_sum n p q (mem_primesLE.mp hp).2 (mem_primesLE.mp hq).2
    _ = _ := by
      unfold mass
      simp_rw [sum_add_distrib,← mul_sum]
      simp [← sum_mul,← mul_sum]

lemma variance (n : ℕ) :
    ∑ i ∈ range n, (score n i - mass n)^2 ≤ 3*n*mass n := by
  simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,
    ← sum_mul,← mul_sum]
  linarith only [second_moment n,mul_le_mul_of_nonneg_right (first_moment n) (mass_nonneg n)]

lemma few_large (hk : π n < k) :
    #((range n).filter fun i => (Erdos983.f k n:ℝ) < score n i) < k := by
  by_contra! h
  obtain ⟨B,hB,hk'⟩ := exists_subset_card_eq h
  let A := B.image Nat.succ
  have hs : A ⊆ ground n := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr ⟨by omega,mem_range.mp (mem_filter.mp (hB hi)).1⟩
  have he : #A = k := by rwa [show A = B.image Nat.succ from rfl,
    card_image_of_injective _ Nat.succ_injective]
  obtain ⟨S,hS,_,hh⟩ := min_ok hk A hs he
  obtain ⟨a,ha⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hh)
  obtain ⟨ha,hp⟩ := mem_filter.mp ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨hi,ht⟩ := mem_filter.mp (hB hi)
  rw [score_eq hi,← hS] at ht
  exact ht.not_ge (Nat.cast_le.mpr (card_le_card (show (i+1).primeFactors ⊆ S from
    fun _ h => hp _ h)))

/-- A uniform quantitative bound even when k is as large as n/2. -/
lemma concentration (hk : π n < k) (hs : 2*k ≤ n) :
    mass n - Real.sqrt (6*mass n) ≤ (Erdos983.f k n:ℝ) := by
  let r : ℝ := Erdos983.f k n
  let T := (range n).filter fun i => ¬(r < score n i)
  have ht : n ≤ 2*#T := by
    have h := card_filter_add_card_filter_not (s:=range n) (fun i => r < score n i)
    rw [card_range] at h
    have hh : #((range n).filter fun i => r < score n i) < k := few_large hk
    unfold T;omega
  by_cases hle : mass n ≤ r
  · exact (sub_le_self _ (Real.sqrt_nonneg _)).trans hle
  have hh : (#T:ℝ)*(mass n-r)^2 ≤ 3*n*mass n := by
    calc
      _ = ∑ _i ∈ T, (mass n-r)^2 := by simp
      _ ≤ ∑ i ∈ T, (score n i - mass n)^2 := by
        refine sum_le_sum fun i hi => ?_
        have h := not_lt.mp (mem_filter.mp hi).2
        rw [← neg_sub (mass n) (score n i),neg_sq]
        exact pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ ∑ i ∈ range n, (score n i - mass n)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := variance n
  have hn : 0 < n := by omega
  have htr : (n:ℝ) ≤ 2*(#T:ℝ) := by exact_mod_cast ht
  have he : (mass n-r)^2 ≤ 6*mass n := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right htr (sq_nonneg (mass n-r))]
  have hl := (Real.le_sqrt (by linarith : 0 ≤ mass n-r)
    ((sq_nonneg _).trans he)).mpr he
  change mass n - _ ≤ r
  linarith

theorem uniform_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, π n < k → 2*k ≤ n →
      (1-ε)*Real.log (Real.log n) ≤ (Erdos983.f k n:ℝ) := by
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have h1 : δ ≤ 1 := min_le_right ..
  have he : δ ≤ ε := min_le_left ..
  have ht : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1,ht.eventually_ge_atTop (24/δ^2 + err),
    ht.eventually_ge_atTop (2*err/δ),ht.eventually_ge_atTop 0] with n hn hb hc hl
  intro k hk hs
  have hm := mass_lb hn
  have hm0 := mass_nonneg n
  have h2 : 24 ≤ mass n * δ^2 := (div_le_iff₀ (by positivity : 0 < δ^2)).mp
    (by linarith)
  have h3 : Real.sqrt (6*mass n) ≤ δ/2 * mass n := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right h2 hm0]
  apply le_trans _ (concentration hk hs)
  have h4 : 2*err ≤ Real.log (Real.log n) * δ := (div_le_iff₀ hδ).mp hc
  have herr : 0 ≤ err := tsum_nonneg fun _ => by positivity
  linarith only [h3,h4,mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 1-δ/2),
    mul_le_mul_of_nonneg_right he hl,mul_nonneg hδ.le herr]

end
end SupportSieve

/-- A finite coefficient formula, with no optimization over k-element sets. -/
def OMA.answer (k n : ℕ) : ℝ := SupportSieve.profile n k

theorem OMA.solution :
    Erdos983.erdos_983.parts.ii.answer = OMA.answer → type_of% @Erdos983.erdos_983.parts.ii := by
  intro e
  rw [e]
  intro k hk _
  apply Filter.EventuallyEq.isEquivalent
  filter_upwards [hk] with n h
  exact congrArg Nat.cast (SupportSieve.eval (show Nat.primeCounting n < k n by omega))
