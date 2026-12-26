import OMAStatements.S_minc_maximum_permanent_k_regular_nondivisible

/-!
# A coefficient formula for the maximum permanent
Source: https://yair-lavi.com/mincs-list/problem-4/ (Minc, 1978).

For every m, the specified coefficient is the mth power sum of the
permanents. This follows by labelling positions in one column and collecting
exponents in the nth power. Each label must give a permutation.
For each integer a between 1 and n!, at order m = (n²+1)n! the ratio
(a+1)^m / a^m exceeds the total number of binary matrices. Thus the integer root is the
exact maximum. This can involve very high degrees and many variables.
-/

open OMA.S_minc_maximum_permanent_k_regular_nondivisible MvPolynomial
namespace OMAMinc

noncomputable def oneCol {n : ℕ} (S : Finset (Fin n)) (m : ℕ) :
    MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℕ :=
  (∏ i ∈ S, X (Sum.inl i)) * ∏ j : Fin m, ∑ i ∈ S, X (Sum.inr (j, i))

def okRow {n : ℕ} (C : Fin n → Finset (Fin n)) (k : ℕ) : Prop :=
  ∀ i, ∑ j, binary C i j = k

noncomputable def tables (n k : ℕ) : Finset (Fin n → Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun C => (∀ j, (C j).card = k) ∧ okRow C k

private lemma fixedExpand {n : ℕ} (C : Fin n → Finset (Fin n)) (m : ℕ) :
    (∏ c, oneCol (C c) m) =
      ∑ F ∈ Fintype.piFinset (fun _ : Fin m => Fintype.piFinset C),
        monomial ((∑ c, ∑ i ∈ C c, Finsupp.single (Sum.inl i) 1) +
          ∑ j, ∑ c, Finsupp.single (Sum.inr (j, F j c)) 1) (1 : ℕ) := by
  classical
  unfold oneCol
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  simp_rw [Finset.prod_univ_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  simp only [X, ← monomial_sum_one, monomial_mul, one_mul]

private lemma fixedBijective {n : ℕ} (f : Fin n → Fin n) :
    (∀ i, (∑ c, if f c = i then 1 else 0 : ℕ) = 1) ↔ Function.Bijective f := by
  constructor
  · intro h
    apply Function.Surjective.bijective_of_finite
    intro i
    by_contra hmiss
    have hne : ∀ c, f c ≠ i := fun c hc => hmiss ⟨c, hc⟩
    simpa [hne] using h i
  · intro h i
    obtain ⟨a, rfl⟩ := h.2 i
    simp [h.1.eq_iff]

private lemma fixedExponent {n m : ℕ} (C : Fin n → Finset (Fin n)) (k : ℕ)
    (F : Fin m → Fin n → Fin n) :
    ((∑ c, ∑ i ∈ C c, Finsupp.single (Sum.inl i) 1) +
      ∑ j, ∑ c, Finsupp.single (Sum.inr (j, F j c)) 1) = exponents n k m ↔
      okRow C k ∧ ∀ j, Function.Bijective (F j) := by
  rw [Finsupp.ext_iff, Sum.forall, Prod.forall]
  apply and_congr
  · simp [Finsupp.single_apply, exponents, okRow, binary]
  · apply forall_congr'
    intro j
    rw [← fixedBijective]
    apply forall_congr'
    intro i
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply]
    rw [Finset.sum_comm]
    simp [Finsupp.single_apply, ite_and, exponents]

open scoped Classical in
private lemma fixedPermanent {n : ℕ} (C : Fin n → Finset (Fin n)) :
    (∑ f ∈ Fintype.piFinset C, if Function.Bijective f then 1 else 0 : ℕ) =
      (binary C).permanent := by
  unfold Matrix.permanent
  simp only [binary, Matrix.of_apply, Fintype.prod_boole]
  rw [← Finset.sum_filter]
  symm
  trans ∑ σ : Equiv.Perm (Fin n) with ∀ i, σ i ∈ C i, (1 : ℕ)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> rfl
  refine Finset.sum_bij (fun σ _ => ⇑σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hσ).2, σ.bijective⟩
  · intro σ _ τ _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    obtain ⟨hC, hb⟩ := Finset.mem_filter.mp hf
    refine ⟨Equiv.ofBijective f hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact Fintype.mem_piFinset.mp hC
  · intro σ _
    rfl

theorem oneCoeff (n k m : ℕ) (C : Fin n → Finset (Fin n)) :
    coeff (exponents n k m) (∏ c, oneCol (C c) m) =
      @ite ℕ (okRow C k) (Classical.propDecidable _) ((binary C).permanent ^ m) 0 := by
  classical
  rw [fixedExpand, coeff_sum]
  simp only [coeff_monomial, fixedExponent]
  by_cases h : okRow C k
  · simp only [h, true_and, if_true]
    rw [← fixedPermanent C, Finset.sum_pow']
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Fintype.prod_boole]
    split_ifs <;> rfl
  · simp [h]

theorem moment (n k m : ℕ)
    (h : ∀ C : Fin n → Finset (Fin n),
        coeff (exponents n k m) (∏ c, oneCol (C c) m) =
          @ite ℕ (okRow C k) (Classical.propDecidable _) ((binary C).permanent ^ m) 0) :
    coeff (exponents n k m) (column n k m ^ n) =
      ∑ C ∈ tables n k, (binary C).permanent ^ m := by
  classical
  change coeff (exponents n k m)
    ((∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, oneCol S m) ^ n) = _
  rw [Finset.sum_pow', MvPolynomial.coeff_sum]
  simp only [h]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext C
  simp [tables, Fintype.mem_piFinset, Finset.mem_powersetCard]

private lemma power_double {M d : ℕ} (hd : 0 < d) (hM : M ≤ d) :
    2 * M ^ d ≤ (M + 1) ^ d := by
  have h : M ^ d ≤ d * M ^ (d - 1) := by
    calc
      M ^ d = M * M ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
      _ ≤ d * M ^ (d - 1) := Nat.mul_le_mul_right _ hM
  rw [two_mul]
  calc
    M ^ d + M ^ d ≤ M ^ d + d * M ^ (d - 1) := Nat.add_le_add_left h _
    _ ≤ (M + 1) ^ d := by
      simpa using pow_add_mul_le_add_pow (Nat.zero_le M) (Nat.zero_le (2 * M + 1)) d

private lemma power_gap {n M : ℕ} (hM : M ≤ Nat.factorial n) :
    2 ^ (n * n) * M ^ order n < (M + 1) ^ order n := by
  have h : 2 * (2 ^ (n * n) * M ^ order n) ≤ (M + 1) ^ order n := by
    calc
      _ = (2 * M ^ Nat.factorial n) ^ (n * n + 1) := by
        rw [mul_pow, pow_succ' 2, mul_assoc, ← pow_mul, order, Nat.mul_comm (n * n + 1)]
      _ ≤ ((M + 1) ^ Nat.factorial n) ^ (n * n + 1) :=
        Nat.pow_le_pow_left (power_double (Nat.factorial_pos n) hM) _
      _ = _ := by rw [← pow_mul, order, Nat.mul_comm (n * n + 1)]
  have hpos : 0 < (M + 1) ^ order n := pow_pos (Nat.succ_pos M) _
  omega

theorem separate (n : ℕ) (s : Finset (Fin n → Finset (Fin n))) (hs : s.Nonempty)
    (f : (Fin n → Finset (Fin n)) → ℕ) (hf : ∀ C, f C ≤ Nat.factorial n) :
    IsGreatest {p : ℕ | ∃ C ∈ s, f C = p}
      (Nat.nthRoot (order n) (∑ C ∈ s, f C ^ order n)) := by
  obtain ⟨A, hA, hmax⟩ := s.exists_max_image f hs
  have hcard : s.card ≤ 2 ^ (n * n) := by
    calc
      s.card ≤ Fintype.card (Fin n → Finset (Fin n)) := s.card_le_univ
      _ = 2 ^ (n * n) := by
        rw [Fintype.card_pi_const, Fintype.card_finset, Fintype.card_fin, pow_mul]
  have hlower : f A ^ order n ≤ ∑ C ∈ s, f C ^ order n :=
    Finset.single_le_sum (fun C _ => Nat.zero_le (f C ^ order n)) hA
  have hupper : (∑ C ∈ s, f C ^ order n) < (f A + 1) ^ order n := by
    calc
      (∑ C ∈ s, f C ^ order n) ≤ ∑ _C ∈ s, f A ^ order n :=
        Finset.sum_le_sum fun C hC => Nat.pow_le_pow_left (hmax C hC) _
      _ = s.card * f A ^ order n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ (n * n) * f A ^ order n := Nat.mul_le_mul_right _ hcard
      _ < (f A + 1) ^ order n := power_gap (hf A)
  rw [Nat.nthRoot_eq_of_le_of_lt hlower hupper]
  refine ⟨⟨A, hA, rfl⟩, ?_⟩
  rintro p ⟨C, hC, rfl⟩
  exact hmax C hC

theorem perm_le (n : ℕ) (C : Fin n → Finset (Fin n)) : (binary C).permanent ≤ Nat.factorial n := by
  unfold Matrix.permanent
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (1 : ℕ) := by
      refine Finset.sum_le_sum fun σ _ => Finset.prod_le_one (fun _ _ => Nat.zero_le _) ?_
      intro j _
      simp only [binary, Matrix.of_apply]
      split <;> simp
    _ = Nat.factorial n := by simp [Fintype.card_perm]

theorem feasible (n k : ℕ) (hk : 2 ≤ k) (hn : k < n) : (tables n k).Nonempty := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset (Fin n)).card by simpa using hn.le)
  -- Column j consists of the rows i for which i - j belongs to S.
  let C := fun j : Fin n => S.map (Equiv.subRight j).symm.toEmbedding
  refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · intro j
    simp [C, hS]
  · intro i
    calc
      ∑ j, binary C i j = ∑ d : Fin n, if d ∈ S then 1 else 0 := by
        apply Fintype.sum_equiv (Equiv.subLeft i)
        intro j
        simp only [binary, Matrix.of_apply, C, Finset.mem_map_equiv, Equiv.symm_symm,
          Equiv.subRight_apply, Equiv.subLeft_apply]
      _ = k := by simp [hS]

end OMAMinc

open OMAMinc

theorem OMA.solution : type_of% @OMA.S_minc_maximum_permanent_k_regular_nondivisible.main := by
  classical
  intro n k hk hn _
  unfold value
  rw [moment n k (order n) (oneCoeff n k (order n))]
  have hmem (C : Fin n → Finset (Fin n)) :
      C ∈ tables n k ↔ (∀ j, (C j).card = k) ∧ (∀ i, ∑ j, binary C i j = k) := by
    unfold tables
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  simpa only [hmem, and_assoc]
    using separate n (tables n k) (feasible n k hk hn)
      (fun C => (binary C).permanent) (perm_le n)
