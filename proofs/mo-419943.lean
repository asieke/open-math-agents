import OMAStatements.S_mo_419943

open Finset Filter OMA.S_mo_419943

/-!
For k ≥ 4 the two smallest residues in the sampling space are consecutive
primes. Apply Markov's inequality to the excess of the minimum over the
first prime, and control the error by the probability of missing both.
This gives progressively sharper bounds from one marginal alone.

For the independence question we work on the full tuple spaces. Starting
with product mass, a signed adjustment on a two-by-two rectangle changes
the joint law of the minima without changing either tuple marginal.
-/

private lemma idxStrict : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma primeP (k : ℕ) : (p k).Prime := Nat.prime_nth_prime _

private lemma pIncreasing {k : ℕ} (hk : 1 ≤ k) : p k < p (k+1) :=
  idxStrict (show k - 1 < k + 1 - 1 by omega)

private lemma nextLe {k r : ℕ} (hk : 1 ≤ k) (hr : r.Prime) (h : p k < r) :
    p (k+1) ≤ r := by
  have he := Nat.nth_count hr
  unfold p at h ⊢
  rw [← he] at h ⊢
  exact idxStrict.monotone (by have := idxStrict.lt_iff_lt.mp h; omega)

private lemma nextBound {k : ℕ} (hk : 1 ≤ k) : p (k+1) ≤ 2 * p k := by
  obtain ⟨r, hr, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ (primeP k).ne_zero
  exact (nextLe hk hr hlt).trans hle

private lemma modulusStep {k : ℕ} (hk : 1 ≤ k) :
    modulus (k+1) = modulus k * p k := by
  unfold modulus p
  rw [show k+1-1 = k-1+1 by omega, prod_range_succ]

private lemma modBound {k : ℕ} (hk : 4 ≤ k) : 2 * p k ≤ modulus k := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num [modulus, p, prod_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
  | succ k hk ih =>
    rw [modulusStep (by omega)]
    have h : 4 ≤ modulus k := by have := (primeP k).two_le; omega
    exact (Nat.mul_le_mul_left 2 (nextBound (by omega))).trans
      (by nlinarith [Nat.mul_le_mul_right (p k) h])

private lemma inPool {k r : ℕ} (hr : r.Prime) (hi : p k ≤ r) (hm : r ≤ modulus k) :
    r ∈ pool k := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.two_le, hm⟩, hr.coprime_iff_not_dvd.mpr ?_⟩
  intro h
  obtain ⟨i, hi', hri⟩ := (hr.prime.dvd_finsetProd_iff _).mp h
  have := (idxStrict (mem_range.mp hi')).trans_le hi
  exact this.ne' ((Nat.prime_dvd_prime_iff_eq hr (Nat.prime_nth_prime i)).mp hri)

private lemma firstMem {k : ℕ} (hk : 4 ≤ k) : p k ∈ pool k :=
  inPool (primeP k) le_rfl (by have := modBound hk; omega)

private lemma secondMem {k : ℕ} (hk : 4 ≤ k) : p (k+1) ∈ pool k :=
  inPool (primeP _) (pIncreasing (by omega)).le ((nextBound (by omega)).trans (modBound hk))

private lemma twoLe {k : ℕ} (hk : 4 ≤ k) : 2 ≤ (pool k).card := by
  have h : ({p k, p (k+1)} : Finset ℕ) ⊆ pool k :=
    insert_subset (firstMem hk) (singleton_subset_iff.mpr (secondMem hk))
  simpa [(pIncreasing (show 1 ≤ k by omega)).ne] using card_le_card h

private lemma firstTwo {k a : ℕ} (hk : 4 ≤ k) (ha : a ∈ pool k) :
    a = p k ∨ p (k+1) ≤ a := by
  obtain ⟨hi, hc⟩ := mem_filter.mp ha
  have h2 := (mem_Icc.mp hi).1
  have hp := Nat.minFac_prime (n := a) (by omega)
  have hl : p k ≤ a.minFac := by
    by_contra! h
    have he := Nat.nth_count hp
    rw [← he] at h
    have hd : a.minFac ∣ modulus k := by
      rw [← he]
      exact dvd_prod_of_mem _ (mem_range.mpr (idxStrict.lt_iff_lt.mp h))
    exact hp.not_dvd_one (by
      rw [← hc.gcd_eq_one]
      exact Nat.dvd_gcd (Nat.minFac_dvd a) hd)
  have hmin := Nat.minFac_le (show 0 < a by omega)
  by_cases he : a.minFac = p k
  · obtain ⟨b, hb⟩ := Nat.minFac_dvd a
    rw [he] at hb
    by_cases hb1 : b = 1
    · left; simpa [hb1] using hb
    have hb2 : 2 ≤ b := by
      by_contra! h
      have : b = 0 := by omega
      simp [this] at hb
      omega
    right
    exact (nextBound (by omega)).trans (by rw [hb, mul_comm]; exact Nat.mul_le_mul_left _ hb2)
  · exact Or.inr ((nextLe (by omega) hp (lt_of_le_of_ne hl (Ne.symm he))).trans hmin)

private lemma poolThree : pool 3 = {5} := by
  have h : modulus 3 = 6 := by
    norm_num [modulus, prod_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three]
  unfold pool
  rw [h]
  decide

private abbrev onlyDraw (m : ℕ) : Unique (Draw 3 m) where
  default := fun _ => ⟨5, by simp [poolThree]⟩
  uniq x := by
    funext i
    apply Subtype.ext
    exact mem_singleton.mp (poolThree ▸ (x i).property : (x i).val ∈ ({5} : Finset ℕ))

private lemma prodJoint {k l m : ℕ} : Joint (fun (_ : Draw k m) (_ : Draw l m) => 1) := by
  simp [Joint]

private lemma prodInd {k l m : ℕ} : Independent (fun (_ : Draw k m) (_ : Draw l m) => 1) := by
  intro u v
  simp

private lemma forcedLeft {l m : ℕ} {w : Draw 3 m → Draw l m → ℝ} (hw : Joint w) :
    Independent w := by
  let := onlyDraw m
  have he : w = fun _ _ => 1 := by
    funext x y
    rw [Subsingleton.elim x (default : Draw 3 m)]
    simpa using hw.2.2 y
  rw [he]
  exact prodInd

private lemma forcedRight {k m : ℕ} {w : Draw k m → Draw 3 m → ℝ} (hw : Joint w) :
    Independent w := by
  let := onlyDraw m
  have he : w = fun _ _ => 1 := by
    funext x y
    rw [Subsingleton.elim y (default : Draw 3 m)]
    simpa using hw.2.1 x
  rw [he]
  exact prodInd

private lemma leastConst {k m a : ℕ} (hm : 0 < m) (ha : a ∈ pool k) :
    least (fun _ : Fin m => (⟨a,ha⟩ : ↥(pool k))) = a := by
  rw [least, dif_pos hm]
  exact le_antisymm (inf'_le _ (mem_univ (⟨0, hm⟩ : Fin m)))
    (le_inf' _ _ (fun _ _ => le_rfl))

private lemma twoValues {k m : ℕ} (hk : 4 ≤ k) (hm : 0 < m) :
    ∃ x y : Draw k m, least x ≠ least y := by
  refine ⟨fun _ => ⟨p k, firstMem hk⟩, fun _ => ⟨p (k+1), secondMem hk⟩, ?_⟩
  rw [leastConst hm, leastConst hm]
  exact (pIncreasing (by omega)).ne

private noncomputable def spike {α : Type} [DecidableEq α] (x z a : α) : ℝ :=
  (if a = x then 1 else 0) - (if a = z then 1 else 0)

private lemma spikeSum {α : Type} [DecidableEq α] (A : Finset α) (x z : α) :
    (∑ a ∈ A, spike x z a) =
      (if x ∈ A then 1 else 0) - (if z ∈ A then 1 else 0) := by
  simp only [spike, sum_sub_distrib, sum_ite_eq']

private lemma varied {k l m : ℕ} (hk : 4 ≤ k) (hl : 4 ≤ l) (hm : 0 < m) :
    ∃ w : Draw k m → Draw l m → ℝ, Joint w ∧ ¬ Independent w := by
  obtain ⟨x, z, hx⟩ := twoValues hk hm
  obtain ⟨y, t, hy⟩ := twoValues hl hm
  let w : Draw k m → Draw l m → ℝ :=
    fun a b => 1 + spike x z a * spike y t b
  refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b
    simp only [w, spike]
    split_ifs <;> norm_num
  · intro a
    simp [w, sum_add_distrib, ← mul_sum, spikeSum]
  · intro b
    simp [w, sum_add_distrib, ← sum_mul, spikeSum]
  · intro hind
    have h := hind (least x) (least y)
    simp [w, sum_add_distrib, ← mul_sum, spikeSum, hx.symm, hy.symm] at h

private lemma leastMem {k m : ℕ} {s : Finset ℕ} (hm : 0 < m) {x : Draw k m}
    (h : ∀ i, (x i).val ∈ s) : least x ∈ s := by
  rw [least, dif_pos hm]
  obtain ⟨i, _, he⟩ := exists_mem_eq_inf'
    (show (univ : Finset (Fin m)).Nonempty from ⟨⟨0, hm⟩, mem_univ _⟩)
    (fun j => (x j).val)
  rw [he]
  exact h i

private lemma leastLE {k m : ℕ} (hm : 0 < m) (x : Draw k m) (i : Fin m) :
    least x ≤ (x i).val := by
  rw [least, dif_pos hm]
  exact inf'_le _ (mem_univ i)

private lemma countTuples {k m : ℕ} {s : Finset ℕ} (hs : s ⊆ pool k) :
    (univ.filter (fun x : Draw k m => ∀ i, (x i).val ∈ s)).card = s.card ^ m := by
  rw [show s.card ^ m = (univ : Finset (Fin m → ↥s)).card by simp]
  refine card_bij'
    (fun x hx i => ⟨(x i).val, (mem_filter.mp hx).2 i⟩)
    (fun y _ i => ⟨(y i).val, hs (y i).property⟩)
    (fun _ _ => mem_univ _) ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  intro y _
  exact mem_filter.mpr ⟨mem_univ _, fun i => (y i).property⟩

private noncomputable def payment {k m : ℕ} (s : Finset ℕ) (a : ℝ) (x : Draw k m) : ℝ :=
  if ∀ i, (x i).val ∈ s then a else 0

private lemma paymentSum {k : ℕ} (m : ℕ) {s : Finset ℕ} (hs : s ⊆ pool k) (a : ℝ) :
    (∑ x : Draw k m, payment s a x) = (s.card : ℝ)^m * a := by
  simp only [payment, ← sum_filter, sum_const, nsmul_eq_mul, countTuples hs, Nat.cast_pow]

private lemma smaller {k m : ℕ} (hk : 4 ≤ k) (hm : 0 < m) (x : Draw k m) :
    payment ((pool k).erase (p k)) ((p (k+1) : ℝ) - p k) x ≤
      (least x : ℝ) - p k := by
  have hx : least x ∈ pool k := leastMem hm (fun i => (x i).property)
  have hle := pIncreasing (show 1 ≤ k by omega)
  unfold payment
  split
  · next h =>
    have hne := (mem_erase.mp (leastMem hm h)).1
    gcongr
    exact (firstTwo hk hx).resolve_left hne
  · have : p k ≤ least x := by rcases firstTwo hk hx with h | h <;> omega
    exact sub_nonneg.mpr (by exact_mod_cast this)

private lemma larger {k m : ℕ} (hk : 4 ≤ k) (hm : 0 < m) (x : Draw k m) :
    (least x : ℝ) - p k ≤
      payment ((pool k).erase (p k)) ((p (k+1) : ℝ) - p k) x +
        payment (((pool k).erase (p k)).erase (p (k+1))) (modulus k) x := by
  have hx : least x ∈ pool k := leastMem hm (fun i => (x i).property)
  have hle : (least x : ℝ) ≤ modulus k := by
    exact_mod_cast (mem_Icc.mp (mem_filter.mp hx).1).2
  have hq : (p k : ℝ) < p (k+1) := by exact_mod_cast pIncreasing (show 1 ≤ k by omega)
  unfold payment
  by_cases h : ∀ i, (x i).val ∈ (pool k).erase (p k)
  · rw [if_pos h]
    split
    · linarith [Nat.cast_nonneg (α := ℝ) (p k)]
    · next ht =>
      have he : least x ≤ p (k+1) := by
        by_contra! hgt
        exact ht fun i => mem_erase.mpr ⟨(hgt.trans_le (leastLE hm x i)).ne', h i⟩
      linarith [show (least x : ℝ) ≤ p (k+1) by exact_mod_cast he]
  · have he : least x ≤ p k := by
      by_contra! hgt
      exact h fun i => mem_erase.mpr ⟨(hgt.trans_le (leastLE hm x i)).ne', (x i).property⟩
    rw [if_neg h]
    have : (least x : ℝ) ≤ p k := by exact_mod_cast he
    split <;> linarith [Nat.cast_nonneg (α := ℝ) (modulus k)]

private lemma divideBounds (A d r b c g : ℝ) (hb : 0 < b) (hr : 0 < r)
    (h₁ : b * g ≤ A - r * d) (h₂ : A - r * d ≤ b * g + c) :
    (A / r - d) / (b / r) - c / b ≤ g ∧ g ≤ (A / r - d) / (b / r) := by
  have he : (A / r - d) / (b / r) = (A - r * d) / b := by
    field_simp
  rw [he, ← sub_div]
  constructor
  · exact (div_le_iff₀ hb).mpr (by linarith)
  · exact (le_div_iff₀ hb).mpr (by linarith)

private lemma sandwich {k m : ℕ} (hk : 4 ≤ k) (hm : 0 < m) :
    upper k m - width k m ≤ (p (k+1) : ℝ) - p k ∧
      (p (k+1) : ℝ) - p k ≤ upper k m := by
  have h1 := sum_le_sum (s := univ) (fun x _ => smaller hk hm (x : Draw k m))
  have h2 := sum_le_sum (s := univ) (fun x _ => larger hk hm (x : Draw k m))
  have hq : p (k+1) ∈ (pool k).erase (p k) :=
    mem_erase.mpr ⟨(pIncreasing (by omega)).ne', secondMem hk⟩
  have hfe := erase_subset (p k) (pool k)
  have hse := (erase_subset (p (k+1)) _).trans hfe
  have hc := twoLe hk
  have he1 : (((pool k).erase (p k)).card : ℝ) = (pool k).card - (1 : ℝ) := by
    rw [card_erase_of_mem (firstMem hk), Nat.cast_sub (by omega), Nat.cast_one]
  have he2 : ((((pool k).erase (p k)).erase (p (k+1))).card : ℝ) = (pool k).card - (2 : ℝ) := by
    rw [card_erase_of_mem hq, card_erase_of_mem (firstMem hk), Nat.sub_sub,
      Nat.cast_sub (by omega)]
    norm_num
  have hd : Fintype.card (Draw k m) = (pool k).card ^ m := by
    simp [Draw]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    paymentSum m hfe, paymentSum m hse, he1, he2, hd, Nat.cast_pow] at h1 h2
  unfold upper mean width
  rw [hd, Nat.cast_pow, div_pow, div_pow, ← mul_div_assoc, mul_comm (modulus k : ℝ)]
  have hc' : 2 ≤ ((pool k).card : ℝ) := by exact_mod_cast hc
  exact divideBounds _ _ _ _ _ _ (pow_pos (by linarith) _) (pow_pos (by linarith) _) h1 h2

private lemma shrink {k : ℕ} (hk : 4 ≤ k) : Tendsto (width k) atTop (nhds 0) := by
  have hc : 2 ≤ ((pool k).card : ℝ) := by exact_mod_cast twoLe hk
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (((pool k).card : ℝ) - 2) / ((pool k).card - 1 : ℝ) from
      div_nonneg (by linarith) (by linarith))
    ((div_lt_one (by linarith)).mpr (by linarith))
  unfold width
  simpa only [mul_zero] using h.const_mul (modulus k : ℝ)

theorem OMA.solution : type_of% @OMA.S_mo_419943.main := by
  refine ⟨?_, ?_, fun _ hk => ⟨fun _ hm => sandwich hk hm, shrink hk⟩⟩
  · intro k l m hk hl _ hm
    refine ⟨⟨_, prodJoint, prodInd⟩, ?_, fun h => varied h.1 h.2 hm⟩
    rintro ⟨w, hw, hn⟩
    constructor
    · by_contra! h
      obtain rfl : k = 3 := by omega
      exact hn (forcedLeft hw)
    · by_contra! h
      obtain rfl : l = 3 := by omega
      exact hn (forcedRight hw)
  · norm_num [p, Nat.nth_prime_three_eq_seven, Nat.nth_prime_two_eq_five]
