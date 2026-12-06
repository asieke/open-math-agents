import OMAStatements.S_mo_263680

namespace OMA.Sol263680

open Finset Polynomial

section Lag
variable {ι : Type*}

lemma Qc_natDegree (s : Finset ι) (v : ι → ℚ) (c : ℚ) : ((∏ z ∈ s, (X - C (v z - c)))).natDegree = s.card := by
  exact natDegree_finsetProd_X_sub_C_eq_card s _

lemma Qc_monic (s : Finset ι) (v : ι → ℚ) (c : ℚ) : ((∏ z ∈ s, (X - C (v z - c)))).Monic := by
  exact monic_prod_X_sub_C _ s

lemma Qc_coeff_card (s : Finset ι) (v : ι → ℚ) (c : ℚ) : ((∏ z ∈ s, (X - C (v z - c)))).coeff s.card = 1 := by
  have h := (Qc_monic s v c).coeff_natDegree
  rwa [Qc_natDegree] at h

lemma Qc_coeff_gt (s : Finset ι) (v : ι → ℚ) (c : ℚ) {j : ℕ} (h : s.card < j) :
    ((∏ z ∈ s, (X - C (v z - c)))).coeff j = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [Qc_natDegree]; exact h)

lemma Qc_coeff_pred (s : Finset ι) (v : ι → ℚ) (c : ℚ) {k : ℕ} (h : s.card = k + 1) :
    ((∏ z ∈ s, (X - C (v z - c)))).coeff k = - ∑ i ∈ s, (v i - c) := by
  have h2 := prod_X_sub_C_coeff_card_pred s (fun i => v i - c) (by omega)
  rw [h] at h2
  simpa using h2

lemma Qc_eval (s : Finset ι) (v : ι → ℚ) (c : ℚ) (x : ℚ) :
    ((∏ z ∈ s, (X - C (v z - c)))).eval x = ∏ i ∈ s, (x - (v i - c)) := by
  simp [eval_prod]

variable [DecidableEq ι]

lemma Qc_insert (s : Finset ι) (v : ι → ℚ) (c : ℚ) {a : ι} (ha : a ∉ s) :
    (∏ z ∈ (insert a s), (X - C (v z - c))) = (X - C (v a - c)) * (∏ z ∈ s, (X - C (v z - c))) := by
  rw [prod_insert ha]

lemma Dlem (s : Finset ι) (v : ι → ℚ) (c : ℚ) :
    (∀ j, s.card ≤ j → ((∏ z ∈ s, (X - C (v z - c))) - (∏ z ∈ s, (X - C (v z - 0)))).coeff j = 0) ∧
    (∀ k, s.card = k + 1 → ((∏ z ∈ s, (X - C (v z - c))) - (∏ z ∈ s, (X - C (v z - 0)))).coeff k = c * (k + 1) ∧
      (X * ((∏ z ∈ s, (X - C (v z - c))) - (∏ z ∈ s, (X - C (v z - 0))))).coeff k
        = - c * k * ∑ i ∈ s, v i + c ^ 2 * ((k + 1) * k / 2)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun j _ => by simp, fun k hk => by simp at hk⟩
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have key : (∏ z ∈ (insert a s), (X - C (v z - c))) - (∏ z ∈ (insert a s), (X - C (v z - 0)))
        = (X - C (v a)) * ((∏ z ∈ s, (X - C (v z - c))) - (∏ z ∈ s, (X - C (v z - 0)))) + C c * (∏ z ∈ s, (X - C (v z - c))) := by
      rw [Qc_insert s v c ha, Qc_insert s v 0 ha]
      simp only [sub_zero, C_sub]; ring
    have hcard : (insert a s).card = s.card + 1 := card_insert_of_notMem ha
    refine ⟨fun j hj => ?_, fun k hk => ?_⟩
    · rw [hcard] at hj
      rw [key]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [coeff_add, coeff_X_sub_C_mul, coeff_C_mul, ih1 j' (by omega), ih1 (j' + 1) (by omega),
        Qc_coeff_gt _ _ _ (by omega)]
      simp
    · rw [hcard] at hk
      have hk' : s.card = k := by omega
      constructor
      · rw [key]
        rcases k with _ | k'
        · have h1 : ((∏ z ∈ s, (X - C (v z - c)))).coeff 0 = 1 := by rw [← hk']; exact Qc_coeff_card s v c
          rw [coeff_add, mul_coeff_zero, coeff_C_mul, ih1 0 (by omega), h1]
          simp
        · have h1 : ((∏ z ∈ s, (X - C (v z - c)))).coeff (k' + 1) = 1 := by rw [← hk']; exact Qc_coeff_card s v c
          rw [coeff_add, coeff_X_sub_C_mul, coeff_C_mul, (ih2 k' hk').1, ih1 (k' + 1) (by omega),
            h1]
          push_cast; ring
      · have key2 : X * ((∏ z ∈ (insert a s), (X - C (v z - c))) - (∏ z ∈ (insert a s), (X - C (v z - 0))))
            = (X - C (v a)) * (X * ((∏ z ∈ s, (X - C (v z - c))) - (∏ z ∈ s, (X - C (v z - 0))))) + C c * (X * (∏ z ∈ s, (X - C (v z - c)))) := by
          rw [key]; ring
        rw [key2]
        rcases k with _ | k'
        · rw [coeff_add, mul_coeff_zero, coeff_C_mul, coeff_X_mul_zero, coeff_X_mul_zero]
          simp
        · rw [coeff_add, coeff_X_sub_C_mul, coeff_C_mul, coeff_X_mul, coeff_X_mul,
            (ih2 k' hk').2, (ih2 k' hk').1, Qc_coeff_pred _ _ _ hk', sum_insert ha]
          simp only [sum_sub_distrib, sum_const, hk', nsmul_eq_mul]
          push_cast; ring

/-- lower Kerov identity -/
lemma lagL (s : Finset ι) (v : ι → ℚ) (hv : Set.InjOn v s) :
    ∑ i ∈ s, v i * (∏ j ∈ s.erase i, (v i - 1 - v j)) / ∏ j ∈ s.erase i, (v i - v j)
      = ∑ i ∈ s, v i - (s.card : ℚ) * (s.card - 1) / 2 := by
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · have hs : s = ∅ := card_eq_zero.mp h0
    subst hs; simp
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by omega⟩
  obtain ⟨d1, d2⟩ := Dlem s v (-1)
  obtain ⟨d2a, d2b⟩ := d2 k hk
  have hdeg : (- (X * ((∏ z ∈ s, (X - C (v z - (-1)))) - (∏ z ∈ s, (X - C (v z - 0))))) - C (s.card : ℚ) * (∏ z ∈ s, (X - C (v z - 0)))).degree < ((s.card : ℕ) : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_sub, coeff_neg, coeff_C_mul]
    rcases Nat.lt_or_ge s.card j with h | h
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [coeff_X_mul, d1 j' (by omega), Qc_coeff_gt _ _ _ h]; simp
    · have hj2 : j = k + 1 := by omega
      subst hj2
      rw [coeff_X_mul, d2a]
      have h1 : ((∏ z ∈ s, (X - C (v z - 0)))).coeff (k + 1) = 1 := by rw [← hk]; exact Qc_coeff_card s v 0
      rw [h1, hk]; push_cast; ring
  have hc := Lagrange.coeff_eq_sum hv hdeg
  have hcoef : (- (X * ((∏ z ∈ s, (X - C (v z - (-1)))) - (∏ z ∈ s, (X - C (v z - 0))))) - C (s.card : ℚ) * (∏ z ∈ s, (X - C (v z - 0)))).coeff (s.card - 1)
      = ∑ i ∈ s, v i - (s.card : ℚ) * (s.card - 1) / 2 := by
    have h1 : s.card - 1 = k := by omega
    rw [h1, coeff_sub, coeff_neg, coeff_C_mul, d2b, Qc_coeff_pred _ _ _ hk, hk]
    simp only [sub_zero]
    push_cast; ring
  rw [← hcoef, hc]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  simp only [eval_sub, eval_neg, eval_mul, eval_X, eval_C, Qc_eval]
  have h0 : ∏ j ∈ s, (v i - (v j - 0)) = 0 := prod_eq_zero hi (by simp)
  rw [h0, ← mul_prod_erase s _ hi]
  have h2 : ∏ j ∈ s.erase i, (v i - (v j - -1)) = ∏ j ∈ s.erase i, (v i - 1 - v j) :=
    prod_congr rfl fun j _ => by ring
  rw [h2]; ring

/-- upper Kerov identity -/
lemma lagU (s : Finset ι) (v : ι → ℚ) (hv : Set.InjOn v s) (i0 : ι) (hi0 : i0 ∈ s)
    (h0 : v i0 = 0) (hne : ∀ i ∈ s, v i + 1 ≠ 0) (τ : ℚ) :
    ∑ i ∈ s, (τ + v i + 1) ^ 2 * ((∏ j ∈ s.erase i, (v i + 1 - v j)) / (v i + 1))
        / ∏ j ∈ s.erase i, (v i - v j)
      = (τ + s.card) ^ 2 + ∑ i ∈ s, v i - (s.card : ℚ) * (s.card - 1) / 2 := by
  have hpos : 0 < s.card := card_pos.mpr ⟨i0, hi0⟩
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by omega⟩
  obtain ⟨d1, d2⟩ := Dlem s v 1
  obtain ⟨d2a, d2b⟩ := d2 k hk
  have hk0 : (s.erase i0).card = k := by rw [card_erase_of_mem hi0]; omega
  have hdeg : ((X + 1 + C (2 * τ)) * ((∏ z ∈ s, (X - C (v z - 1))) - (∏ z ∈ s, (X - C (v z - 0)))) + C (τ ^ 2) * (∏ z ∈ (s.erase i0), (X - C (v z - 1)))
      - C (s.card : ℚ) * (∏ z ∈ s, (X - C (v z - 0)))).degree < ((s.card : ℕ) : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    have e1 : (X + 1 + C (2 * τ)) * ((∏ z ∈ s, (X - C (v z - 1))) - (∏ z ∈ s, (X - C (v z - 0))))
        = X * ((∏ z ∈ s, (X - C (v z - 1))) - (∏ z ∈ s, (X - C (v z - 0)))) + C (1 + 2 * τ) * ((∏ z ∈ s, (X - C (v z - 1))) - (∏ z ∈ s, (X - C (v z - 0)))) := by
      simp only [C_add, C_1]; ring
    rw [e1, coeff_sub, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
    rcases Nat.lt_or_ge s.card j with h | h
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [coeff_X_mul, d1 j' (by omega), d1 (j' + 1) (by omega), Qc_coeff_gt _ _ _ h,
        Qc_coeff_gt _ _ _ (by omega)]
      simp
    · have hj2 : j = k + 1 := by omega
      subst hj2
      have h1 : ((∏ z ∈ s, (X - C (v z - 0)))).coeff (k + 1) = 1 := by rw [← hk]; exact Qc_coeff_card s v 0
      rw [coeff_X_mul, d2a, d1 (k + 1) (by omega), Qc_coeff_gt _ _ _ (by omega), h1, hk]
      push_cast; ring
  have hc := Lagrange.coeff_eq_sum hv hdeg
  have hcoef : ((X + 1 + C (2 * τ)) * ((∏ z ∈ s, (X - C (v z - 1))) - (∏ z ∈ s, (X - C (v z - 0)))) + C (τ ^ 2) * (∏ z ∈ (s.erase i0), (X - C (v z - 1)))
      - C (s.card : ℚ) * (∏ z ∈ s, (X - C (v z - 0)))).coeff (s.card - 1)
      = (τ + s.card) ^ 2 + ∑ i ∈ s, v i - (s.card : ℚ) * (s.card - 1) / 2 := by
    have h1 : s.card - 1 = k := by omega
    have e1 : (X + 1 + C (2 * τ)) * ((∏ z ∈ s, (X - C (v z - 1))) - (∏ z ∈ s, (X - C (v z - 0))))
        = X * ((∏ z ∈ s, (X - C (v z - 1))) - (∏ z ∈ s, (X - C (v z - 0)))) + C (1 + 2 * τ) * ((∏ z ∈ s, (X - C (v z - 1))) - (∏ z ∈ s, (X - C (v z - 0)))) := by
      simp only [C_add, C_1]; ring
    have h2 : ((∏ z ∈ (s.erase i0), (X - C (v z - 1)))).coeff k = 1 := by
      rw [← hk0]; exact Qc_coeff_card _ v 1
    rw [h1, e1, coeff_sub, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, d2b, d2a,
      h2, Qc_coeff_pred _ _ _ hk, hk]
    simp only [sub_zero]
    push_cast; ring
  rw [← hcoef, hc]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  simp only [eval_sub, eval_add, eval_mul, eval_X, eval_C, eval_one, Qc_eval]
  have hz : ∏ j ∈ s, (v i - (v j - 0)) = 0 := prod_eq_zero hi (by simp)
  have hA : ∏ j ∈ s, (v i - (v j - 1)) = ∏ j ∈ s.erase i, (v i + 1 - v j) := by
    rw [← mul_prod_erase s _ hi]
    have : ∏ j ∈ s.erase i, (v i - (v j - 1)) = ∏ j ∈ s.erase i, (v i + 1 - v j) :=
      prod_congr rfl fun j _ => by ring
    rw [this]; ring
  have hB : ∏ j ∈ s, (v i - (v j - 1)) = (v i + 1) * ∏ j ∈ s.erase i0, (v i - (v j - 1)) := by
    rw [← mul_prod_erase s _ hi0, h0]; ring
  have hne' := hne i hi
  rw [hz, ← hA, hB]
  field_simp
  ring

end Lag

section Moves
variable {n : ℕ}

def cp (t : ℚ) (b : Fin n → ℕ) : ℚ :=
  ∏ i : Fin n, ∏ j ∈ range (b i - (n - 1 - (i : ℕ))), (t + (j : ℚ) - ((i : ℕ) : ℚ))

def vdq (x : Fin n → ℚ) : ℚ := ∏ i : Fin n, ∏ k : Fin n, if i < k then x i - x k else 1

def fp (b : Fin n → ℕ) : ℚ := ∏ i : Fin n, ((b i).factorial : ℚ)

def gw (t : ℚ) (b : Fin n → ℕ) : ℚ := cp t b * vdq (fun i => (b i : ℚ)) / fp b

def up (b : Fin n → ℕ) (i : Fin n) : Fin n → ℕ := Function.update b i (b i + 1)

def dn (b : Fin n → ℕ) (i : Fin n) : Fin n → ℕ := Function.update b i (b i - 1)

def vu (b : Fin n → ℕ) (i : Fin n) : Prop := ∀ k, b k ≠ b i + 1

def vdn (b : Fin n → ℕ) (i : Fin n) : Prop := b i ≠ 0 ∧ ∀ k, b k + 1 ≠ b i

instance (b : Fin n → ℕ) (i : Fin n) : Decidable (vu b i) := by unfold vu; infer_instance

instance (b : Fin n → ℕ) (i : Fin n) : Decidable (vdn b i) := by unfold vdn; infer_instance

def piw (b : Fin n → ℕ) (i : Fin n) : ℚ :=
  (∏ k ∈ univ.erase i, ((b i : ℚ) + 1 - b k)) / ((b i : ℚ) + 1)
    / ∏ k ∈ univ.erase i, ((b i : ℚ) - b k)

def rho (b : Fin n → ℕ) (i : Fin n) : ℚ :=
  (b i : ℚ) * (∏ k ∈ univ.erase i, ((b i : ℚ) - 1 - b k)) / ∏ k ∈ univ.erase i, ((b i : ℚ) - b k)

def S (n M : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.Nat.antidiagonalTuple n M).filter (fun b => ∀ i j : Fin n, i < j → b j < b i)

lemma mem_S {M : ℕ} {b : Fin n → ℕ} : b ∈ S n M ↔ StrictAnti b ∧ ∑ i, b i = M := by
  unfold S
  rw [mem_filter, Finset.Nat.mem_antidiagonalTuple]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun i j hij => h2 i j hij, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, fun i j hij => h1 hij⟩

lemma vdq_split (x : Fin n → ℚ) (i : Fin n) :
    vdq x = (∏ k ∈ univ.erase i, if i < k then x i - x k else x k - x i) *
      ∏ a ∈ univ.erase i, ∏ k ∈ univ.erase i, if a < k then x a - x k else 1 := by
  unfold vdq
  rw [← mul_prod_erase univ _ (mem_univ i)]
  have h1 : ∏ k, (if i < k then x i - x k else 1)
      = ∏ k ∈ univ.erase i, (if i < k then x i - x k else 1) := by
    rw [← mul_prod_erase univ _ (mem_univ i)]; simp
  have h2 : ∀ a ∈ univ.erase i, ∏ k, (if a < k then x a - x k else 1)
      = (if a < i then x a - x i else 1)
        * ∏ k ∈ univ.erase i, (if a < k then x a - x k else 1) :=
    fun a _ => (mul_prod_erase univ _ (mem_univ i)).symm
  rw [h1, prod_congr rfl h2, prod_mul_distrib, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  have hki : k ≠ i := ne_of_mem_erase hk
  rcases lt_or_gt_of_ne hki with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le]

lemma vdq_update (x : Fin n → ℚ) (i : Fin n) (y : ℚ) :
    vdq (Function.update x i y) * ∏ k ∈ univ.erase i, (x i - x k)
      = vdq x * ∏ k ∈ univ.erase i, (y - x k) := by
  rw [vdq_split (Function.update x i y) i, vdq_split x i]
  have hW : ∏ a ∈ univ.erase i, ∏ k ∈ univ.erase i,
        (if a < k then Function.update x i y a - Function.update x i y k else 1)
      = ∏ a ∈ univ.erase i, ∏ k ∈ univ.erase i, (if a < k then x a - x k else 1) := by
    refine prod_congr rfl fun a ha => prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (ne_of_mem_erase ha), Function.update_of_ne (ne_of_mem_erase hk)]
  rw [hW]
  have hP : (∏ k ∈ univ.erase i, (if i < k then Function.update x i y i - Function.update x i y k
        else Function.update x i y k - Function.update x i y i))
          * ∏ k ∈ univ.erase i, (x i - x k)
      = (∏ k ∈ univ.erase i, (if i < k then x i - x k else x k - x i))
          * ∏ k ∈ univ.erase i, (y - x k) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    rw [Function.update_self, Function.update_of_ne (ne_of_mem_erase hk)]
    split_ifs <;> ring
  linear_combination
    (∏ a ∈ univ.erase i, ∏ k ∈ univ.erase i, (if a < k then x a - x k else 1)) * hP

lemma prod_upd (F : ℕ → Fin n → ℚ) (b : Fin n → ℕ) (i : Fin n) (v : ℕ) :
    ∏ a, F (Function.update b i v a) a = F v i * ∏ a ∈ univ.erase i, F (b a) a := by
  rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha)]

lemma prod_spl (F : ℕ → Fin n → ℚ) (b : Fin n → ℕ) (i : Fin n) :
    ∏ a, F (b a) a = F (b i) i * ∏ a ∈ univ.erase i, F (b a) a :=
  (mul_prod_erase univ _ (mem_univ i)).symm

lemma cp_up (t : ℚ) (b : Fin n → ℕ) (i : Fin n) (h : n - 1 - (i : ℕ) ≤ b i) :
    cp t (up b i) = cp t b * (t + b i + 1 - n) := by
  have e1 : cp t (up b i) = (∏ j ∈ range (b i + 1 - (n - 1 - (i : ℕ))),
        (t + (j : ℚ) - ((i : ℕ) : ℚ))) * ∏ a ∈ univ.erase i,
        ∏ j ∈ range (b a - (n - 1 - (a : ℕ))), (t + (j : ℚ) - ((a : ℕ) : ℚ)) :=
    prod_upd (fun (v : ℕ) (a : Fin n) =>
      ∏ j ∈ range (v - (n - 1 - (a : ℕ))), (t + (j : ℚ) - ((a : ℕ) : ℚ))) b i (b i + 1)
  have e2 : cp t b = (∏ j ∈ range (b i - (n - 1 - (i : ℕ))),
        (t + (j : ℚ) - ((i : ℕ) : ℚ))) * ∏ a ∈ univ.erase i,
        ∏ j ∈ range (b a - (n - 1 - (a : ℕ))), (t + (j : ℚ) - ((a : ℕ) : ℚ)) :=
    prod_spl (fun (v : ℕ) (a : Fin n) =>
      ∏ j ∈ range (v - (n - 1 - (a : ℕ))), (t + (j : ℚ) - ((a : ℕ) : ℚ))) b i
  rw [e1, e2]
  have h3 : b i + 1 - (n - 1 - (i : ℕ)) = (b i - (n - 1 - (i : ℕ))) + 1 := by omega
  have hi : (i : ℕ) < n := i.isLt
  have hc : ((b i - (n - 1 - (i : ℕ)) : ℕ) : ℚ) = (b i : ℚ) - ((n : ℚ) - 1 - ((i : ℕ) : ℚ)) := by
    rw [Nat.cast_sub h, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [h3, prod_range_succ, hc]
  ring

lemma fp_up (b : Fin n → ℕ) (i : Fin n) : fp (up b i) = fp b * ((b i : ℚ) + 1) := by
  have e1 : fp (up b i) = (((b i + 1).factorial : ℕ) : ℚ) * ∏ a ∈ univ.erase i,
        (((b a).factorial : ℕ) : ℚ) :=
    prod_upd (fun (v : ℕ) (_ : Fin n) => ((v.factorial : ℕ) : ℚ)) b i (b i + 1)
  have e2 : fp b = (((b i).factorial : ℕ) : ℚ) * ∏ a ∈ univ.erase i,
        (((b a).factorial : ℕ) : ℚ) :=
    prod_spl (fun (v : ℕ) (_ : Fin n) => ((v.factorial : ℕ) : ℚ)) b i
  rw [e1, e2, Nat.factorial_succ]
  push_cast; ring

lemma fp_ne (b : Fin n → ℕ) : fp b ≠ 0 := by
  unfold fp
  exact prod_ne_zero_iff.mpr fun i _ => by positivity

lemma gw_up (t : ℚ) (b : Fin n → ℕ) (i : Fin n) (h : n - 1 - (i : ℕ) ≤ b i) :
    gw t (up b i) * (((b i : ℚ) + 1) * ∏ k ∈ univ.erase i, ((b i : ℚ) - b k))
      = gw t b * (t + b i + 1 - n) * ∏ k ∈ univ.erase i, ((b i : ℚ) + 1 - b k) := by
  have h1 := cp_up t b i h
  have h2 := fp_up b i
  have h3 := vdq_update (fun k => (b k : ℚ)) i ((b i : ℚ) + 1)
  have h4 : (fun k => ((up b i k : ℕ) : ℚ))
      = Function.update (fun k => (b k : ℚ)) i ((b i : ℚ) + 1) := by
    funext k
    unfold up
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  have hfp := fp_ne b
  have hb1 : (b i : ℚ) + 1 ≠ 0 := by positivity
  unfold gw
  rw [h1, h2, h4]
  field_simp
  linear_combination (cp t b * (t + b i + 1 - n)) * h3

lemma prod_diff_ne (b : Fin n → ℕ) (hb : Function.Injective b) (i : Fin n) :
    ∏ k ∈ univ.erase i, ((b i : ℚ) - b k) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun k hk => ?_
  have hki : k ≠ i := ne_of_mem_erase hk
  exact sub_ne_zero.mpr (Nat.cast_injective.ne (hb.ne hki.symm))

lemma sa_gap (b : Fin n → ℕ) (hb : StrictAnti b) :
    ∀ d (i j : Fin n), (j : ℕ) = i + d → b j + d ≤ b i := by
  intro d
  induction d with
  | zero =>
    intro i j h
    have : i = j := Fin.ext (by omega)
    subst this; simp
  | succ d ih =>
    intro i j h
    have hlt : (i : ℕ) + d < n := by have := j.isLt; omega
    have h1 := ih i ⟨i + d, hlt⟩ rfl
    have h2 : b j < b ⟨i + d, hlt⟩ := hb (by rw [Fin.lt_def]; simp; omega)
    omega

lemma sa_ge (b : Fin n → ℕ) (hb : StrictAnti b) (i : Fin n) : n - 1 - (i : ℕ) ≤ b i := by
  have hi := i.isLt
  have := sa_gap b hb (n - 1 - i) i ⟨n - 1, by omega⟩ (by simp; omega)
  omega

lemma gw_up' (t : ℚ) (b : Fin n → ℕ) (hb : StrictAnti b) (i : Fin n) :
    gw t (up b i) = gw t b * (t + b i + 1 - n) * piw b i := by
  have h := gw_up t b i (sa_ge b hb i)
  have hne := prod_diff_ne b hb.injective i
  have hb1 : (b i : ℚ) + 1 ≠ 0 := by positivity
  unfold piw
  field_simp
  linear_combination h

lemma piw_zero (b : Fin n → ℕ) (i : Fin n) (h : ¬ vu b i) : piw b i = 0 := by
  unfold vu at h
  obtain ⟨k, hk'⟩ := not_forall.mp h
  have hk : b k = b i + 1 := not_not.mp hk'
  have hki : k ≠ i := by rintro rfl; omega
  unfold piw
  rw [prod_eq_zero (mem_erase.mpr ⟨hki, mem_univ k⟩) (by rw [hk]; push_cast; ring)]
  simp

lemma sum_up (b : Fin n → ℕ) (i : Fin n) : ∑ k, up b i k = ∑ k, b k + 1 := by
  unfold up
  rw [Finset.sum_update_of_mem (mem_univ i), ← Finset.add_sum_erase univ b (mem_univ i),
    Finset.sdiff_singleton_eq_erase]
  ring

lemma sum_dn (b : Fin n → ℕ) (i : Fin n) (h : b i ≠ 0) : ∑ k, dn b i k + 1 = ∑ k, b k := by
  unfold dn
  rw [Finset.sum_update_of_mem (mem_univ i), ← Finset.add_sum_erase univ b (mem_univ i),
    Finset.sdiff_singleton_eq_erase]
  omega

lemma sa_up (b : Fin n → ℕ) (hb : StrictAnti b) (i : Fin n) (h : vu b i) :
    StrictAnti (up b i) := by
  intro a c hac
  unfold up
  simp only [Function.update_apply]
  have h1 := hb hac
  have h2 := h a
  split_ifs with hc ha ha
  · subst hc; subst ha; exact absurd hac (lt_irrefl _)
  · subst hc; omega
  · subst ha; omega
  · exact h1

lemma sa_dn (b : Fin n → ℕ) (hb : StrictAnti b) (i : Fin n) (h : vdn b i) :
    StrictAnti (dn b i) := by
  intro a c hac
  unfold dn
  simp only [Function.update_apply]
  have h1 := hb hac
  have h2 := h.2 c
  have h3 := h.1
  split_ifs with hc ha ha
  · subst hc; subst ha; exact absurd hac (lt_irrefl _)
  · subst hc; omega
  · subst ha; omega
  · exact h1

lemma up_dn (b : Fin n → ℕ) (i : Fin n) (h : b i ≠ 0) : up (dn b i) i = b := by
  unfold up dn
  have : b i - 1 + 1 = b i := by omega
  simp [this]

lemma dn_up (b : Fin n → ℕ) (i : Fin n) : dn (up b i) i = b := by
  unfold up dn
  simp

lemma vu_dn (b : Fin n → ℕ) (hb : StrictAnti b) (i : Fin n) (h : vdn b i) : vu (dn b i) i := by
  intro k
  unfold dn
  have h3 := h.1
  by_cases hk : k = i
  · subst hk; simp
  · have := hb.injective.ne hk
    simp [Function.update_of_ne hk]; omega

lemma vdn_up (b : Fin n → ℕ) (hb : StrictAnti b) (i : Fin n) : vdn (up b i) i := by
  unfold vdn up
  refine ⟨by simp, fun k => ?_⟩
  by_cases hk : k = i
  · subst hk; simp
  · have := hb.injective.ne hk
    simp [Function.update_of_ne hk]; omega

lemma reindex (M : ℕ) (Ψ : (Fin n → ℕ) → Fin n → ℚ) :
    ∑ c ∈ S n (M + 1), ∑ i, (if vdn c i then Ψ c i else 0)
      = ∑ d ∈ S n M, ∑ i, (if vu d i then Ψ (up d i) i else 0) := by
  rw [← sum_product', ← sum_product', ← sum_filter, ← sum_filter]
  refine sum_bij' (fun p _ => (dn p.1 p.2, p.2)) (fun p _ => (up p.1 p.2, p.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, i⟩ hp
    simp only [mem_filter, mem_product, mem_univ, and_true] at hp ⊢
    obtain ⟨hc, hv⟩ := hp
    rw [mem_S] at hc ⊢
    refine ⟨⟨sa_dn c hc.1 i hv, ?_⟩, vu_dn c hc.1 i hv⟩
    have := sum_dn c i hv.1
    omega
  · rintro ⟨d, i⟩ hp
    simp only [mem_filter, mem_product, mem_univ, and_true] at hp ⊢
    obtain ⟨hd, hv⟩ := hp
    rw [mem_S] at hd ⊢
    refine ⟨⟨sa_up d hd.1 i hv, ?_⟩, vdn_up d hd.1 i⟩
    rw [sum_up, hd.2]
  · rintro ⟨c, i⟩ hp
    simp only [mem_filter, mem_product, mem_univ, and_true] at hp
    simp [up_dn c i hp.2.1]
  · rintro ⟨d, i⟩ hp
    simp [dn_up d i]
  · rintro ⟨c, i⟩ hp
    simp only [mem_filter, mem_product, mem_univ, and_true] at hp
    simp [up_dn c i hp.2.1]

end Moves

section Rec
variable {n : ℕ}

lemma rho_zero (b : Fin n → ℕ) (i : Fin n) (h : ¬ vdn b i) : rho b i = 0 := by
  unfold vdn at h
  unfold rho
  by_cases h0 : b i = 0
  · simp [h0]
  · have h1 : ¬ ∀ k, b k + 1 ≠ b i := fun hh => h ⟨h0, hh⟩
    obtain ⟨k, hk'⟩ := not_forall.mp h1
    have hk : b k + 1 = b i := not_not.mp hk'
    have hki : k ≠ i := by rintro rfl; omega
    rw [prod_eq_zero (mem_erase.mpr ⟨hki, mem_univ k⟩) (by rw [← hk]; push_cast; ring)]
    simp

lemma gw_dn (t : ℚ) (c : Fin n → ℕ) (hc : StrictAnti c) (i : Fin n) :
    gw t c * rho c i = if vdn c i then gw t (dn c i) * (t + c i - n) else 0 := by
  split_ifs with hv
  · have hd := sa_dn c hc i hv
    have hup := gw_up' t (dn c i) hd i
    rw [up_dn c i hv.1] at hup
    have hci : c i ≠ 0 := hv.1
    have hdi : ((dn c i i : ℕ) : ℚ) = (c i : ℚ) - 1 := by
      unfold dn; rw [Function.update_self, Nat.cast_sub (by omega)]; simp
    have hdk : ∀ k ∈ univ.erase i, ((dn c i k : ℕ) : ℚ) = (c k : ℚ) := fun k hk => by
      unfold dn; rw [Function.update_of_ne (ne_of_mem_erase hk)]
    have hA : ∏ k ∈ univ.erase i, (((dn c i i : ℕ) : ℚ) + 1 - ((dn c i k : ℕ) : ℚ))
        = ∏ k ∈ univ.erase i, ((c i : ℚ) - c k) :=
      prod_congr rfl fun k hk => by rw [hdi, hdk k hk]; ring
    have hB : ∏ k ∈ univ.erase i, (((dn c i i : ℕ) : ℚ) - ((dn c i k : ℕ) : ℚ))
        = ∏ k ∈ univ.erase i, ((c i : ℚ) - 1 - c k) :=
      prod_congr rfl fun k hk => by rw [hdi, hdk k hk]
    have hne1 := prod_diff_ne c hc.injective i
    have hne2 := prod_diff_ne (dn c i) hd.injective i
    rw [hB] at hne2
    have hci' : (c i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hci
    have h11 : (c i : ℚ) - 1 + 1 = c i := by ring
    have h12 : t + ((c i : ℚ) - 1) + 1 - n = t + c i - n := by ring
    rw [hup]
    unfold piw rho
    rw [hA, hB, hdi, h11, h12]
    field_simp
  · rw [rho_zero c i hv, mul_zero]

lemma comb_finset (B : Finset ℕ) (h0 : 0 ∈ B) (φ : ℕ → ℚ) :
    ∑ x ∈ B.filter (fun x => x + 1 ∉ B), φ (x + 1)
      - ∑ x ∈ B.filter (fun x => x ≠ 0 ∧ ∀ y ∈ B, y + 1 ≠ x), φ x
      = ∑ x ∈ B, (φ (x + 1) - φ x) + φ 0 := by
  have hinj : Function.Injective (fun x : ℕ => x + 1) := fun a b h => by simpa using h
  have h1 : ∑ x ∈ B.filter (fun x => x + 1 ∉ B), φ (x + 1)
      = ∑ y ∈ B.image (fun x : ℕ => x + 1) \ B, φ y := by
    have : B.image (fun x : ℕ => x + 1) \ B
        = (B.filter (fun x => x + 1 ∉ B)).image (fun x : ℕ => x + 1) := by
      ext y
      simp only [mem_sdiff, mem_image, mem_filter]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hy⟩
    rw [this, sum_image (fun a _ b _ h => hinj h)]
  have h2 : B.filter (fun x => x ≠ 0 ∧ ∀ y ∈ B, y + 1 ≠ x)
      = (B \ B.image (fun x : ℕ => x + 1)).erase 0 := by
    ext x
    simp only [mem_filter, mem_erase, mem_sdiff, mem_image, not_exists, not_and]
    tauto
  have h3 : 0 ∈ B \ B.image (fun x : ℕ => x + 1) := by simp [h0]
  have h4 : ∑ y ∈ B.image (fun x : ℕ => x + 1), φ y = ∑ x ∈ B, φ (x + 1) :=
    sum_image (fun a _ b _ h => hinj h)
  rw [h1, h2, sum_erase_eq_sub h3, sum_sub_distrib, ← h4]
  have := sum_sdiff_sub_sum_sdiff (s₁ := B) (s₂ := B.image (fun x : ℕ => x + 1)) (f := φ)
  linarith

lemma comb (t : ℚ) (b : Fin n → ℕ) (hb : Function.Injective b) (i0 : Fin n) (h0 : b i0 = 0) :
    ∑ i, (if vu b i then (t + b i + 1 - n) else 0)
      = t + ∑ i, (if vdn b i then (t + b i - n) else 0) := by
  have key := comb_finset (univ.image b) (by rw [mem_image]; exact ⟨i0, mem_univ _, h0⟩)
    (fun x => t + (x : ℚ) - n)
  rw [sum_filter, sum_filter, sum_image (fun a _ c _ h => hb h),
    sum_image (fun a _ c _ h => hb h), sum_image (fun a _ c _ h => hb h)] at key
  have hiff1 : ∀ i, (b i + 1 ∉ univ.image b) ↔ vu b i := fun i => by simp [vu]
  have hiff2 : ∀ i, (b i ≠ 0 ∧ ∀ y ∈ univ.image b, y + 1 ≠ b i) ↔ vdn b i := fun i => by
    simp [vdn]
  simp only [hiff1, hiff2, Nat.cast_add, Nat.cast_one, ← add_assoc] at key
  have e3 : ∀ i : Fin n, ((t + (b i : ℚ) + 1 - n) - (t + (b i : ℚ) - n)) = 1 := fun i => by ring
  simp only [e3, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_zero] at key
  linarith

lemma sa_zero (b : Fin n → ℕ) (hb : StrictAnti b) (m : ℕ) (hm : m < n)
    (hsum : ∑ i, b i = m + n.choose 2) : ∃ i0, b i0 = 0 := by
  have hn : 0 < n := by omega
  refine ⟨⟨n - 1, by omega⟩, ?_⟩
  by_contra hne
  have h1 : ∀ i : Fin n, 1 + (n - 1 - (i : ℕ)) ≤ b i := fun i => by
    have hi := i.isLt
    have := sa_gap b hb (n - 1 - i) i ⟨n - 1, by omega⟩ (by simp; omega)
    omega
  have h2 : ∑ i : Fin n, (1 + (n - 1 - (i : ℕ))) ≤ ∑ i, b i := sum_le_sum fun i _ => h1 i
  have h3 : ∑ i : Fin n, (1 + (n - 1 - (i : ℕ))) = n + n.choose 2 := by
    rw [sum_add_distrib]
    have : ∑ i : Fin n, (n - 1 - (i : ℕ)) = n.choose 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n,
        Finset.sum_range_reflect (fun i => i) n, Finset.sum_range_id, Nat.choose_two_right]
    rw [this]; simp
  omega

def T (t : ℚ) (n m : ℕ) : ℚ := ∑ b ∈ S n (m + n.choose 2), gw t b

theorem T_rec (t : ℚ) (n m : ℕ) (h : m + 2 ≤ n) :
    ((m : ℚ) + 2) * T t n (m + 2) = t * T t n (m + 1) + (t ^ 2 + m) * T t n m := by
  have hch : ((n.choose 2 : ℕ) : ℚ) = (n : ℚ) * (n - 1) / 2 := Nat.cast_choose_two ℚ n
  have e : m + 2 + n.choose 2 = (m + 1 + n.choose 2) + 1 := by ring
  have e' : m + 1 + n.choose 2 = (m + n.choose 2) + 1 := by ring
  have s1 : ((m : ℚ) + 2) * T t n (m + 2)
      = ∑ d ∈ S n (m + 1 + n.choose 2),
          ∑ i, (if vu d i then gw t d * (t + d i + 1 - n) else 0) := by
    unfold T
    rw [mul_sum, e]
    have a1 : ∀ c ∈ S n (m + 1 + n.choose 2 + 1), ((m : ℚ) + 2) * gw t c
        = ∑ i, (if vdn c i then (fun c i => gw t (dn c i) * (t + (c i : ℚ) - n)) c i else 0) := by
      intro c hc
      rw [mem_S] at hc
      have hL : ∑ i, rho c i = ∑ i, (c i : ℚ) - (((univ : Finset (Fin n)).card : ℕ) : ℚ)
          * ((((univ : Finset (Fin n)).card : ℕ) : ℚ) - 1) / 2 :=
        lagL univ (fun i => (c i : ℚ))
          (fun a _ b _ hab => hc.1.injective (Nat.cast_injective hab))
      have hsum : ∑ i, (c i : ℚ) = (m : ℚ) + 2 + n.choose 2 := by
        rw [← Nat.cast_sum, hc.2]; push_cast; ring
      rw [hsum, hch, card_univ, Fintype.card_fin] at hL
      have hL2 : ∑ i, rho c i = (m : ℚ) + 2 := by rw [hL]; ring
      rw [← hL2, mul_comm, mul_sum]
      exact sum_congr rfl fun i _ => gw_dn t c hc.1 i
    rw [sum_congr rfl a1, reindex]
    refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_
    have hup : (t + ((up d i i : ℕ) : ℚ) - n) = t + d i + 1 - n := by unfold up; simp; ring
    simp only [dn_up, hup]
  have s2 : ∀ d ∈ S n (m + 1 + n.choose 2),
      ∑ i, (if vu d i then gw t d * (t + d i + 1 - n) else 0)
      = t * gw t d
        + ∑ i, (if vdn d i then (fun c i => gw t c * (t + (c i : ℚ) - n)) d i else 0) := by
    intro d hd
    rw [mem_S] at hd
    obtain ⟨i0, hi0⟩ := sa_zero d hd.1 (m + 1) (by omega) hd.2
    have hc := comb t d hd.1.injective i0 hi0
    have e1 : ∑ i, (if vu d i then gw t d * (t + d i + 1 - n) else 0)
        = gw t d * ∑ i, (if vu d i then (t + d i + 1 - n) else 0) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
    have e2 : ∑ i, (if vdn d i then (fun c i => gw t c * (t + (c i : ℚ) - n)) d i else 0)
        = gw t d * ∑ i, (if vdn d i then (t + d i - n) else 0) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [e1, hc, e2]; ring
  have s3 : ∑ d ∈ S n (m + n.choose 2 + 1),
      ∑ i, (if vdn d i then (fun c i => gw t c * (t + (c i : ℚ) - n)) d i else 0)
      = (t ^ 2 + m) * T t n m := by
    rw [reindex]
    unfold T
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_S] at hb
    obtain ⟨i0, hi0⟩ := sa_zero b hb.1 m (by omega) hb.2
    have hU := lagU univ (fun i => (b i : ℚ))
      (fun a _ c _ hab => hb.1.injective (Nat.cast_injective hab)) i0 (mem_univ _)
      (by simp [hi0]) (fun i _ => by positivity) (t - n)
    have hsum : ∑ i, (b i : ℚ) = (m : ℚ) + n.choose 2 := by
      rw [← Nat.cast_sum, hb.2, Nat.cast_add]
    simp only [card_univ, Fintype.card_fin] at hU
    rw [hsum, hch] at hU
    have hterm : ∀ i ∈ (univ : Finset (Fin n)),
        (if vu b i then (fun c i => gw t c * (t + (c i : ℚ) - n)) (up b i) i else 0)
        = gw t b * ((t - n + b i + 1) ^ 2
            * ((∏ j ∈ univ.erase i, ((b i : ℚ) + 1 - b j)) / ((b i : ℚ) + 1))
            / ∏ j ∈ univ.erase i, ((b i : ℚ) - b j)) := by
      intro i _
      have hup : ((up b i i : ℕ) : ℚ) = (b i : ℚ) + 1 := by unfold up; simp
      split_ifs with hv
      · simp only [hup]
        rw [gw_up' t b hb.1 i]; unfold piw; ring
      · have hz := piw_zero b i hv
        unfold piw at hz
        rw [mul_div_assoc, hz]; ring
    rw [sum_congr rfl hterm, ← mul_sum, hU]
    ring
  rw [s1, sum_congr rfl s2, sum_add_distrib, ← mul_sum, e', s3]
  unfold T
  rw [e']

end Rec

section Bridge

open OMA.S_mo_263680

lemma tele (x : ℚ) (a : ℕ) :
    (∏ j ∈ range a, (x - j + 1)) * (x + 1 - a) = (x + 1) * ∏ j ∈ range a, (x - j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [prod_range_succ, prod_range_succ]
    push_cast
    linear_combination (x - a) * ih

lemma fact_prod (L : ℕ) : ∏ j ∈ range L, ((L : ℚ) - j) = (L.factorial : ℚ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [prod_range_succ', Nat.factorial_succ]
    have : ∏ k ∈ range L, (((L + 1 : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ)) = ∏ k ∈ range L, ((L : ℚ) - k) :=
      prod_congr rfl fun k _ => by push_cast; ring
    rw [this, ih]; push_cast; ring

lemma row_claim (lam : ℕ → ℕ) (hanti : Antitone lam) (i d : ℕ) :
    (∏ j ∈ range (lam i), ((lam i : ℚ) - j
        + (((range d).filter (fun u => j < lam (i + 1 + u))).card : ℚ)))
      * ∏ u ∈ range d, ((lam i : ℚ) - lam (i + 1 + u) + (u + 1))
      = ((lam i + d).factorial : ℚ) := by
  induction d with
  | zero => simp [fact_prod]
  | succ d ih =>
    have hale : lam (i + 1 + d) ≤ lam i := hanti (by omega)
    have hc1 : ∀ j ∈ range (lam (i + 1 + d)),
        ((range d).filter (fun u => j < lam (i + 1 + u))).card = d := by
      intro j hj
      rw [mem_range] at hj
      rw [filter_true_of_mem, card_range]
      intro u hu
      rw [mem_range] at hu
      have : lam (i + 1 + d) ≤ lam (i + 1 + u) := hanti (by omega)
      omega
    have hc2 : ∀ j, ((range (d + 1)).filter (fun u => j < lam (i + 1 + u))).card
        = ((range d).filter (fun u => j < lam (i + 1 + u))).card
          + if j < lam (i + 1 + d) then 1 else 0 := by
      intro j
      rw [range_add_one, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp)]
      · rfl
    have hs1 : ∏ j ∈ range (lam i), ((lam i : ℚ) - j
          + (((range (d + 1)).filter (fun u => j < lam (i + 1 + u))).card : ℚ))
        = (∏ j ∈ range (lam (i + 1 + d)), ((lam i : ℚ) + d - j + 1))
          * ∏ j ∈ Ico (lam (i + 1 + d)) (lam i), ((lam i : ℚ) - j
              + (((range d).filter (fun u => j < lam (i + 1 + u))).card : ℚ)) := by
      rw [← prod_range_mul_prod_Ico _ hale]
      congr 1
      · refine prod_congr rfl fun j hj => ?_
        rw [hc2, hc1 j hj, if_pos (mem_range.mp hj)]; push_cast; ring
      · refine prod_congr rfl fun j hj => ?_
        rw [hc2, if_neg (by have := (mem_Ico.mp hj).1; omega)]; simp
    have hs0 : ∏ j ∈ range (lam i), ((lam i : ℚ) - j
          + (((range d).filter (fun u => j < lam (i + 1 + u))).card : ℚ))
        = (∏ j ∈ range (lam (i + 1 + d)), ((lam i : ℚ) + d - j))
          * ∏ j ∈ Ico (lam (i + 1 + d)) (lam i), ((lam i : ℚ) - j
              + (((range d).filter (fun u => j < lam (i + 1 + u))).card : ℚ)) := by
      rw [← prod_range_mul_prod_Ico _ hale]
      congr 1
      refine prod_congr rfl fun j hj => ?_
      rw [hc1 j hj]; ring
    rw [hs0] at ih
    rw [hs1, prod_range_succ]
    have ht := tele ((lam i : ℚ) + d) (lam (i + 1 + d))
    have hf : (((lam i + (d + 1)).factorial : ℕ) : ℚ)
        = ((lam i : ℚ) + d + 1) * ((lam i + d).factorial : ℚ) := by
      rw [← add_assoc, Nat.factorial_succ]; push_cast; ring
    rw [hf, ← ih]
    linear_combination ((∏ j ∈ Ico (lam (i + 1 + d)) (lam i), ((lam i : ℚ) - j
              + (((range d).filter (fun u => j < lam (i + 1 + u))).card : ℚ)))
        * ∏ u ∈ range d, ((lam i : ℚ) - lam (i + 1 + u) + (u + 1))) * ht

lemma hook_eq (μ : YoungDiagram) (lam : ℕ → ℕ) (hmem : ∀ i j, (i, j) ∈ μ ↔ j < lam i)
    (n : ℕ) (hn : ∀ i, n ≤ i → lam i = 0) (i j : ℕ) (hi : i < n) (hj : j < lam i) :
    (hookLength μ (i, j) : ℚ) = (lam i : ℚ) - j
      + (((range (n - 1 - i)).filter (fun u => j < lam (i + 1 + u))).card : ℚ) := by
  have hrow : μ.rowLen i = lam i := by
    have h1 := (YoungDiagram.mem_iff_lt_rowLen (μ := μ) (i := i) (j := lam i)).symm
    have h2 := (YoungDiagram.mem_iff_lt_rowLen (μ := μ) (i := i) (j := μ.rowLen i)).symm
    rw [hmem] at h1 h2
    omega
  have hcol : ∀ i', i' < μ.colLen j ↔ j < lam i' := fun i' => by
    rw [← YoungDiagram.mem_iff_lt_colLen, hmem]
  have hci : i < μ.colLen j := (hcol i).mpr hj
  have hcn : μ.colLen j ≤ n := by
    by_contra hlt
    have := (hcol n).mp (by omega)
    rw [hn n le_rfl] at this; omega
  have hfil : (range (n - 1 - i)).filter (fun u => j < lam (i + 1 + u))
      = range (μ.colLen j - (i + 1)) := by
    ext u
    simp only [mem_filter, mem_range]
    rw [← hcol]
    omega
  rw [hfil, card_range]
  unfold hookLength
  simp only [hrow]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : j + 1 ≤ lam i)]
  push_cast; ring

lemma weight_eq (μ : YoungDiagram) (lam : ℕ → ℕ) (hmem : ∀ i j, (i, j) ∈ μ ↔ j < lam i)
    (hanti : Antitone lam) (n : ℕ) (hn : ∀ i, n ≤ i → lam i = 0) (t : ℚ) :
    ∏ c ∈ μ.cells, (t + (c.2 : ℚ) - (c.1 : ℚ)) / (hookLength μ c : ℚ)
      = gw t (fun i : Fin n => lam i + (n - 1 - (i : ℕ))) := by
  have hcells : ∀ p : ℕ × ℕ, p ∈ μ.cells ↔ p.1 ∈ range n ∧ p.2 ∈ range (lam p.1) := by
    rintro ⟨i, j⟩
    rw [YoungDiagram.mem_cells, hmem, mem_range, mem_range]
    constructor
    · intro h
      refine ⟨?_, h⟩
      by_contra hni
      rw [hn i (not_lt.mp hni)] at h; omega
    · exact fun h => h.2
  rw [prod_finset_product μ.cells (range n) (fun i => range (lam i)) hcells]
  rw [← Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ range (lam i),
    (t + (j : ℚ) - (i : ℚ)) / (hookLength μ (i, j) : ℚ)) n]
  unfold gw cp vdq fp
  rw [← prod_mul_distrib, ← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hi := i.isLt
  have e0 : lam i + (n - 1 - (i : ℕ)) - (n - 1 - (i : ℕ)) = lam i := by omega
  rw [e0, prod_div_distrib]
  have hV : ∏ k : Fin n, (if i < k then (((lam i + (n - 1 - (i : ℕ)) : ℕ) : ℚ)
        - ((lam k + (n - 1 - (k : ℕ)) : ℕ) : ℚ)) else 1)
      = ∏ u ∈ range (n - 1 - i), ((lam i : ℚ) - lam (i + 1 + u) + (u + 1)) := by
    have h1 : ∏ k : Fin n, (if i < k then (((lam i + (n - 1 - (i : ℕ)) : ℕ) : ℚ)
          - ((lam k + (n - 1 - (k : ℕ)) : ℕ) : ℚ)) else 1)
        = ∏ k : Fin n, (fun k : ℕ => if (i : ℕ) < k then (((lam i + (n - 1 - (i : ℕ)) : ℕ) : ℚ)
          - ((lam k + (n - 1 - k) : ℕ) : ℚ)) else 1) (k : ℕ) :=
      prod_congr rfl fun k _ => by simp only [Fin.lt_def]
    rw [h1, Fin.prod_univ_eq_prod_range (fun k : ℕ => if (i : ℕ) < k then
      (((lam i + (n - 1 - (i : ℕ)) : ℕ) : ℚ) - ((lam k + (n - 1 - k) : ℕ) : ℚ)) else 1) n]
    rw [prod_ite, prod_const_one, mul_one]
    have h2 : (range n).filter (fun k => (i : ℕ) < k) = Ico ((i : ℕ) + 1) n := by
      ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
    have h3 : n - ((i : ℕ) + 1) = n - 1 - i := by omega
    rw [h2, prod_Ico_eq_prod_range, h3]
    refine prod_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    have c1 : (n - 1 - (i : ℕ)) = (n - 1 - ((i : ℕ) + 1 + u)) + (u + 1) := by omega
    rw [c1]
    push_cast; ring
  have hH : ∏ j ∈ range (lam i), (hookLength μ ((i : ℕ), j) : ℚ)
      = ∏ j ∈ range (lam i), ((lam i : ℚ) - j
        + (((range (n - 1 - i)).filter (fun u => j < lam (i + 1 + u))).card : ℚ)) :=
    prod_congr rfl fun j hj => hook_eq μ lam hmem n hn i j hi (mem_range.mp hj)
  have rc := row_claim lam hanti i (n - 1 - i)
  have hF0 : (((lam i + (n - 1 - (i : ℕ))).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hV, hH]
  have hH0 : ∏ j ∈ range (lam i), ((lam i : ℚ) - j
        + (((range (n - 1 - i)).filter (fun u => j < lam (i + 1 + u))).card : ℚ)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at rc
    exact hF0 rc.symm
  rw [div_eq_div_iff hH0 hF0, ← rc]
  ring

def lamOf {m : ℕ} (p : Nat.Partition m) (i : ℕ) : ℕ := (p.parts.sort (· ≥ ·)).getD i 0

lemma lamOf_mem {m : ℕ} (p : Nat.Partition m) (i j : ℕ) :
    (i, j) ∈ diagram p ↔ j < lamOf p i := by
  unfold diagram lamOf
  rw [YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨h, hj⟩
    rw [List.getD_eq_getElem _ _ h]; exact hj
  · intro hj
    by_cases h : i < (p.parts.sort (· ≥ ·)).length
    · exact ⟨h, by rwa [List.getD_eq_getElem _ _ h] at hj⟩
    · rw [List.getD_eq_default _ _ (not_lt.mp h)] at hj; omega

lemma lamOf_anti {m : ℕ} (p : Nat.Partition m) : Antitone (lamOf p) := by
  intro i k hik
  unfold lamOf
  have hs : (p.parts.sort (· ≥ ·)).SortedGE := (Multiset.pairwise_sort _ _).sortedGE
  by_cases hk : k < (p.parts.sort (· ≥ ·)).length
  · have hi : i < (p.parts.sort (· ≥ ·)).length := by omega
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi]
    exact List.sortedGE_iff_getElem_ge_getElem_of_le.mp hs hik
  · rw [List.getD_eq_default _ _ (not_lt.mp hk)]; exact Nat.zero_le _

lemma sort_length_le {m : ℕ} (p : Nat.Partition m) : (p.parts.sort (· ≥ ·)).length ≤ m := by
  rw [Multiset.length_sort]
  have := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun x hx => p.parts_pos hx)
  rw [p.parts_sum] at this
  simpa using this

lemma lamOf_zero {m : ℕ} (p : Nat.Partition m) (n : ℕ) (hmn : m ≤ n) (i : ℕ) (hi : n ≤ i) :
    lamOf p i = 0 :=
  List.getD_eq_default _ _ (by have := sort_length_le p; omega)

lemma sum_getD (L : List ℕ) : ∀ n, L.length ≤ n → ∑ i ∈ range n, L.getD i 0 = L.sum := by
  induction L with
  | nil => intro n _; simp
  | cons a L ih =>
    intro n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
    rw [ih n' (by simpa using hn)]; ring

lemma sum_lamOf {m : ℕ} (p : Nat.Partition m) (n : ℕ) (hmn : m ≤ n) :
    ∑ i ∈ range n, lamOf p i = m := by
  unfold lamOf
  rw [sum_getD _ n (by have := sort_length_le p; omega), ← Multiset.sum_coe, Multiset.sort_eq]
  exact p.parts_sum

def bmap (n : ℕ) {m : ℕ} (p : Nat.Partition m) : Fin n → ℕ :=
  fun i => lamOf p i + (n - 1 - (i : ℕ))

lemma sum_stair (n : ℕ) : ∑ i : Fin n, (n - 1 - (i : ℕ)) = n.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n,
    Finset.sum_range_reflect (fun i => i) n, Finset.sum_range_id, Nat.choose_two_right]

lemma bmap_mem (n : ℕ) {m : ℕ} (p : Nat.Partition m) (hmn : m ≤ n) :
    bmap n p ∈ S n (m + n.choose 2) := by
  rw [mem_S]
  constructor
  · intro i k hik
    have h1 := lamOf_anti p (Fin.lt_def.mp hik).le
    have hk := k.isLt
    have h2 : (i : ℕ) < k := hik
    show lamOf p k + (n - 1 - (k : ℕ)) < lamOf p i + (n - 1 - (i : ℕ))
    omega
  · unfold bmap
    rw [sum_add_distrib, sum_stair, Fin.sum_univ_eq_sum_range (fun i => lamOf p i) n,
      sum_lamOf p n hmn]

lemma bridge_weight (n : ℕ) {m : ℕ} (p : Nat.Partition m) (hmn : m ≤ n) (t : ℚ) :
    ∏ c ∈ (diagram p).cells, (t + (c.2 : ℚ) - (c.1 : ℚ)) / (hookLength (diagram p) c : ℚ)
      = gw t (bmap n p) :=
  weight_eq (diagram p) (lamOf p) (lamOf_mem p) (lamOf_anti p) n (lamOf_zero p n hmn) t

lemma list_len_le (A B : List ℕ) (hA : ∀ x ∈ A, 0 < x)
    (h : ∀ i, A.getD i 0 = B.getD i 0) : A.length ≤ B.length := by
  by_contra hlt
  have hlt' : B.length < A.length := by omega
  have h1 := h B.length
  rw [List.getD_eq_default _ _ le_rfl, List.getD_eq_getElem _ _ hlt'] at h1
  have := hA _ (List.getElem_mem hlt')
  omega

lemma list_eq_of_getD (A B : List ℕ) (hA : ∀ x ∈ A, 0 < x) (hB : ∀ x ∈ B, 0 < x)
    (h : ∀ i, A.getD i 0 = B.getD i 0) : A = B := by
  have hl : A.length = B.length :=
    le_antisymm (list_len_le A B hA h) (list_len_le B A hB fun i => (h i).symm)
  refine List.ext_getElem hl fun i h1 h2 => ?_
  have := h i
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

lemma bmap_inj (n : ℕ) {m : ℕ} (hmn : m ≤ n) (p p' : Nat.Partition m)
    (h : bmap n p = bmap n p') : p = p' := by
  have hlam : ∀ i, lamOf p i = lamOf p' i := by
    intro i
    by_cases hi : i < n
    · have := congrFun h ⟨i, hi⟩
      unfold bmap at this
      simpa using this
    · rw [lamOf_zero p n hmn i (not_lt.mp hi), lamOf_zero p' n hmn i (not_lt.mp hi)]
  have hL : p.parts.sort (· ≥ ·) = p'.parts.sort (· ≥ ·) :=
    list_eq_of_getD _ _ (fun x hx => p.parts_pos (by simpa using hx))
      (fun x hx => p'.parts_pos (by simpa using hx)) hlam
  have hp : p.parts = p'.parts := by
    rw [← Multiset.sort_eq p.parts (· ≥ ·), hL, Multiset.sort_eq]
  exact Nat.Partition.ext hp

def qmap {n : ℕ} (b : Fin n → ℕ) : Multiset ℕ :=
  ((univ : Finset (Fin n)).val.map (fun i => b i - (n - 1 - (i : ℕ)))).filter (0 < ·)

lemma ms_filter_pos_sum (s : Multiset ℕ) : (s.filter (0 < ·)).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : 0 < a
    · rw [Multiset.filter_cons_of_pos _ h, Multiset.sum_cons, Multiset.sum_cons, ih]
    · rw [Multiset.filter_cons_of_neg _ h, Multiset.sum_cons, ih]; omega

lemma qmap_sum {n m : ℕ} (b : Fin n → ℕ) (hb : b ∈ S n (m + n.choose 2)) :
    (qmap b).sum = m := by
  rw [mem_S] at hb
  unfold qmap
  rw [ms_filter_pos_sum]
  have h0 : ((univ : Finset (Fin n)).val.map (fun i => b i - (n - 1 - (i : ℕ)))).sum
      = ∑ i : Fin n, (b i - (n - 1 - (i : ℕ))) := rfl
  rw [h0]
  have h1 : ∑ i : Fin n, (b i - (n - 1 - (i : ℕ))) + ∑ i : Fin n, (n - 1 - (i : ℕ))
      = ∑ i, b i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (sa_ge b hb.1 i)
  rw [sum_stair, hb.2] at h1
  omega

lemma qmap_inj {n m : ℕ} (b b' : Fin n → ℕ) (hb : b ∈ S n (m + n.choose 2))
    (hb' : b' ∈ S n (m + n.choose 2)) (h : qmap b = qmap b') : b = b' := by
  rw [mem_S] at hb hb'
  have full : ∀ c : Fin n → ℕ,
      (univ : Finset (Fin n)).val.map (fun i => c i - (n - 1 - (i : ℕ)))
        = qmap c + Multiset.replicate (n - (qmap c).card) 0 := by
    intro c
    have hc : (Multiset.filter (0 < ·)
          ((univ : Finset (Fin n)).val.map (fun i => c i - (n - 1 - (i : ℕ))))).card
        + (Multiset.filter (fun a => ¬ 0 < a)
          ((univ : Finset (Fin n)).val.map (fun i => c i - (n - 1 - (i : ℕ))))).card = n := by
      rw [← Multiset.card_add, Multiset.filter_add_not]; simp
    have hrep : Multiset.filter (fun a => ¬ 0 < a)
          ((univ : Finset (Fin n)).val.map (fun i => c i - (n - 1 - (i : ℕ))))
        = Multiset.replicate (n - (qmap c).card) 0 := by
      rw [Multiset.eq_replicate]
      refine ⟨by unfold qmap; omega, fun x hx => ?_⟩
      rw [Multiset.mem_filter] at hx; omega
    rw [← hrep]
    unfold qmap
    rw [Multiset.filter_add_not]
  have hfull : (univ : Finset (Fin n)).val.map (fun i => b i - (n - 1 - (i : ℕ)))
      = (univ : Finset (Fin n)).val.map (fun i => b' i - (n - 1 - (i : ℕ))) := by
    rw [full b, full b', h]
  rw [Fin.univ_val_map, Fin.univ_val_map] at hfull
  have hperm : List.Perm (List.ofFn fun i : Fin n => b i - (n - 1 - (i : ℕ)))
      (List.ofFn fun i : Fin n => b' i - (n - 1 - (i : ℕ))) := Multiset.coe_eq_coe.mp hfull
  have anti : ∀ c : Fin n → ℕ, StrictAnti c →
      Antitone (fun i : Fin n => c i - (n - 1 - (i : ℕ))) := by
    intro c hc i k hik
    have h3 : (i : ℕ) ≤ k := hik
    have h1 := sa_gap c hc ((k : ℕ) - i) i k (by omega)
    have h2 := sa_ge c hc k
    have hk := k.isLt
    show c k - (n - 1 - (k : ℕ)) ≤ c i - (n - 1 - (i : ℕ))
    omega
  have heq := List.Perm.eq_of_sortedGE (List.sortedGE_ofFn_iff.mpr (anti b hb.1))
    (List.sortedGE_ofFn_iff.mpr (anti b' hb'.1)) hperm
  have hfun := List.ofFn_injective heq
  funext i
  have h1 := congrFun hfun i
  have h2 := sa_ge b hb.1 i
  have h3 := sa_ge b' hb'.1 i
  omega

theorem bridge (m n : ℕ) (hmn : m ≤ n) (t : ℚ) : hookContentSum m t = T t n m := by
  unfold hookContentSum T
  rw [sum_congr rfl fun p _ => bridge_weight n p hmn t]
  have hcard : (S n (m + n.choose 2)).card ≤ (univ : Finset (Nat.Partition m)).card := by
    have h1 : (S n (m + n.choose 2)).card
        ≤ ((univ : Finset (Nat.Partition m)).image (fun p => p.parts)).card := by
      refine card_le_card_of_injOn qmap (fun b hb => ?_)
        (fun b hb b' hb' h => qmap_inj b b' hb hb' h)
      rw [mem_coe, mem_image]
      exact ⟨⟨qmap b, fun {i} hi => (Multiset.mem_filter.mp hi).2, qmap_sum b hb⟩,
        mem_univ _, rfl⟩
    exact h1.trans card_image_le
  refine sum_bij (fun p _ => bmap n p) (fun p _ => bmap_mem n p hmn)
    (fun p _ p' _ h => bmap_inj n hmn p p' h) ?_ (fun _ _ => rfl)
  intro b hb
  obtain ⟨p, _, hp⟩ := surj_on_of_inj_on_of_card_le (fun p _ => bmap n p)
    (fun p _ => bmap_mem n p hmn) (fun p p' _ _ h => bmap_inj n hmn p p' h) hcard b hb
  exact ⟨p, mem_univ _, hp.symm⟩

end Bridge

section PermSide

def wt (t q : ℚ) (k : ℕ) : ℚ := if Odd k then t else q

def Wt (t q : ℚ) (s : Multiset ℕ) : ℚ := t ^ (s.filter Odd).card * q ^ (s.filter Even).card

def Zn (s : Multiset ℕ) : ℕ := s.prod * ∏ k ∈ s.toFinset, (s.count k).factorial

def valm (t q : ℚ) (s : Multiset ℕ) : ℚ := Wt t q s / (Zn s : ℚ)

def aS (t q : ℚ) (N : ℕ) : ℚ := ∑ p : Nat.Partition N, valm t q p.parts

lemma Wt_cons (t q : ℚ) (j : ℕ) (s : Multiset ℕ) : Wt t q (j ::ₘ s) = wt t q j * Wt t q s := by
  unfold Wt wt
  by_cases h : Odd j
  · have h' : ¬ Even j := Nat.not_even_iff_odd.mpr h
    rw [Multiset.filter_cons_of_pos _ h, Multiset.filter_cons_of_neg _ h', Multiset.card_cons,
      if_pos h, pow_succ]
    ring
  · have h' : Even j := Nat.not_odd_iff_even.mp h
    rw [Multiset.filter_cons_of_neg _ h, Multiset.filter_cons_of_pos _ h', Multiset.card_cons,
      if_neg h, pow_succ]
    ring

lemma cf_ext (s : Multiset ℕ) (F : Finset ℕ) (h : s.toFinset ⊆ F) :
    ∏ k ∈ s.toFinset, (s.count k).factorial = ∏ k ∈ F, (s.count k).factorial := by
  refine prod_subset h fun k _ hk => ?_
  rw [Multiset.mem_toFinset] at hk
  rw [Multiset.count_eq_zero_of_notMem hk]; rfl

lemma Zn_cons (j : ℕ) (s : Multiset ℕ) : Zn (j ::ₘ s) = Zn s * j * (s.count j + 1) := by
  unfold Zn
  have hF1 : (j ::ₘ s).toFinset ⊆ insert j s.toFinset := by rw [Multiset.toFinset_cons]
  have hF2 : s.toFinset ⊆ insert j s.toFinset := subset_insert _ _
  rw [cf_ext _ _ hF1, cf_ext _ _ hF2, Multiset.prod_cons,
    ← mul_prod_erase _ (fun k => ((j ::ₘ s).count k).factorial) (mem_insert_self j s.toFinset),
    ← mul_prod_erase _ (fun k => (s.count k).factorial) (mem_insert_self j s.toFinset)]
  have hrest : ∏ k ∈ (insert j s.toFinset).erase j, ((j ::ₘ s).count k).factorial
      = ∏ k ∈ (insert j s.toFinset).erase j, (s.count k).factorial :=
    prod_congr rfl fun k hk => by rw [Multiset.count_cons_of_ne (ne_of_mem_erase hk)]
  rw [hrest, Multiset.count_cons_self, Nat.factorial_succ]
  ring

lemma valm_cons (t q : ℚ) (j : ℕ) (hj : j ≠ 0) (s : Multiset ℕ) :
    ((s.count j : ℚ) + 1) * j * valm t q (j ::ₘ s) = wt t q j * valm t q s := by
  unfold valm
  rw [Wt_cons, Zn_cons]
  push_cast
  by_cases hZ : (Zn s : ℚ) = 0
  · simp [hZ]
  · have hj' : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    have hc : (s.count j : ℚ) + 1 ≠ 0 := by positivity
    field_simp

def eraseP {N : ℕ} (p : Nat.Partition N) (j : ℕ) (hj : j ∈ p.parts) : Nat.Partition (N - j) where
  parts := p.parts.erase j
  parts_pos := fun {_} hi => p.parts_pos (Multiset.mem_of_mem_erase hi)
  parts_sum := by
    have h := Multiset.sum_erase hj
    rw [p.parts_sum] at h
    omega

def consP {N : ℕ} (j : ℕ) (hj0 : 0 < j) (hjN : j ≤ N) (p : Nat.Partition (N - j)) :
    Nat.Partition N where
  parts := j ::ₘ p.parts
  parts_pos := fun {i} hi => by
    rcases Multiset.mem_cons.mp hi with rfl | h
    · exact hj0
    · exact p.parts_pos h
  parts_sum := by rw [Multiset.sum_cons, p.parts_sum]; omega

lemma sum_part_j (t q : ℚ) (N j : ℕ) (hj0 : 0 < j) (hjN : j ≤ N) :
    ∑ p : Nat.Partition N, ((p.parts.count j : ℚ) * j) * valm t q p.parts
      = wt t q j * aS t q (N - j) := by
  unfold aS
  rw [mul_sum]
  have h1 : ∑ p : Nat.Partition N, ((p.parts.count j : ℚ) * j) * valm t q p.parts
      = ∑ p ∈ univ.filter (fun p : Nat.Partition N => j ∈ p.parts),
          ((p.parts.count j : ℚ) * j) * valm t q p.parts := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · rw [Multiset.count_eq_zero_of_notMem h]; simp
  rw [h1]
  refine sum_bij' (fun p hp => eraseP p j (mem_filter.mp hp).2)
    (fun p' _ => consP j hj0 hjN p') (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
  · intro p' _
    simp [consP]
  · intro p hp
    apply Nat.Partition.ext
    simp [consP, eraseP, Multiset.cons_erase (mem_filter.mp hp).2]
  · intro p' _
    apply Nat.Partition.ext
    simp [consP, eraseP]
  · intro p hp
    have hj := (mem_filter.mp hp).2
    have e : p.parts = j ::ₘ (p.parts.erase j) := (Multiset.cons_erase hj).symm
    have hv := valm_cons t q j (by omega) (p.parts.erase j)
    show ((p.parts.count j : ℚ) * j) * valm t q p.parts = wt t q j * valm t q (p.parts.erase j)
    rw [← hv]
    conv_lhs => rw [e]
    rw [Multiset.count_cons_self]
    push_cast
    rw [← e]

theorem aS_rec1 (t q : ℚ) (N : ℕ) :
    (N : ℚ) * aS t q N = ∑ k ∈ range N, wt t q (k + 1) * aS t q (N - (k + 1)) := by
  have h1 : ∀ p : Nat.Partition N,
      ∑ k ∈ range N, ((p.parts.count (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ)) = (N : ℚ) := by
    intro p
    have hs := Finset.sum_multiset_count_of_subset p.parts (range (N + 1)) (fun x hx => by
      rw [Multiset.mem_toFinset] at hx
      rw [mem_range]
      have h := Multiset.le_sum_of_mem hx
      rw [p.parts_sum] at h
      omega)
    rw [p.parts_sum, sum_range_succ'] at hs
    simp only [smul_eq_mul, mul_zero, add_zero] at hs
    exact_mod_cast hs.symm
  calc (N : ℚ) * aS t q N = ∑ p : Nat.Partition N, (N : ℚ) * valm t q p.parts := by
        unfold aS; rw [mul_sum]
    _ = ∑ p : Nat.Partition N, ∑ k ∈ range N,
          ((p.parts.count (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ)) * valm t q p.parts := by
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_mul, h1 p]
    _ = ∑ k ∈ range N, ∑ p : Nat.Partition N,
          ((p.parts.count (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ)) * valm t q p.parts := sum_comm
    _ = _ := sum_congr rfl fun k hk =>
        sum_part_j t q N (k + 1) (by omega) (by have := mem_range.mp hk; omega)

lemma wt_add_two (t q : ℚ) (k : ℕ) : wt t q (k + 2) = wt t q k := by
  unfold wt
  have : Odd (k + 2) ↔ Odd k := by
    rw [Nat.odd_add]; simp
  simp only [this]

theorem aS_rec (t q : ℚ) (N : ℕ) :
    ((N : ℚ) + 2) * aS t q (N + 2) = t * aS t q (N + 1) + (q + N) * aS t q N := by
  have h2 := aS_rec1 t q (N + 2)
  have h0 := aS_rec1 t q N
  rw [sum_range_succ', sum_range_succ'] at h2
  have e : ∑ k ∈ range N, wt t q (k + 1 + 1 + 1) * aS t q (N + 2 - (k + 1 + 1 + 1))
      = ∑ k ∈ range N, wt t q (k + 1) * aS t q (N - (k + 1)) := by
    refine sum_congr rfl fun k _ => ?_
    have h3 : N + 2 - (k + 1 + 1 + 1) = N - (k + 1) := by omega
    have h4 : wt t q (k + 1 + 1 + 1) = wt t q (k + 1) := wt_add_two t q (k + 1)
    rw [h3, h4]
  rw [e, ← h0] at h2
  have w1 : wt t q (0 + 1) = t := by simp [wt]
  have w2 : wt t q (0 + 1 + 1) = q := by
    unfold wt
    rw [if_neg (by decide)]
  have e1 : N + 2 - (0 + 1) = N + 1 := by omega
  have e2 : N + 2 - (0 + 1 + 1) = N := by omega
  rw [w1, w2, e1, e2] at h2
  push_cast at h2
  linarith

lemma aS_zero (t q : ℚ) : aS t q 0 = 1 := by
  unfold aS
  rw [Fintype.sum_unique, Nat.Partition.partition_zero_parts]
  simp [valm, Wt, Zn]

lemma aS_one (t q : ℚ) : aS t q 1 = t := by
  have h := aS_rec1 t q 1
  simp only [range_one, sum_singleton, Nat.cast_one, one_mul] at h
  rw [h]
  have w1 : wt t q (0 + 1) = t := by simp [wt]
  rw [w1]
  have : (1 : ℕ) - (0 + 1) = 0 := rfl
  rw [this, aS_zero, mul_one]

lemma parts_decomp {N : ℕ} (p : Nat.Partition N) :
    p.parts = p.parts.filter (2 ≤ ·)
      + Multiset.replicate (N - (p.parts.filter (2 ≤ ·)).sum) 1 := by
  have h1 : p.parts.filter (fun a => ¬ 2 ≤ a)
      = Multiset.replicate (p.parts.filter (fun a => ¬ 2 ≤ a)).card 1 := by
    rw [Multiset.eq_replicate]
    refine ⟨rfl, fun x hx => ?_⟩
    rw [Multiset.mem_filter] at hx
    have := p.parts_pos hx.1
    omega
  have h2 := Multiset.filter_add_not (2 ≤ ·) p.parts
  have h3 : (p.parts.filter (2 ≤ ·)).sum + (p.parts.filter (fun a => ¬ 2 ≤ a)).card = N := by
    have h4 := congrArg Multiset.sum h2
    rw [Multiset.sum_add, p.parts_sum, h1, Multiset.sum_replicate] at h4
    simpa using h4
  have h5 : N - (p.parts.filter (2 ≤ ·)).sum = (p.parts.filter (fun a => ¬ 2 ≤ a)).card := by
    omega
  rw [h5, ← h1, h2]

lemma Zn_decomp {N : ℕ} (p : Nat.Partition N) :
    (N - (p.parts.filter (2 ≤ ·)).sum).factorial * (p.parts.filter (2 ≤ ·)).prod
      * ∏ k ∈ (p.parts.filter (2 ≤ ·)).toFinset, ((p.parts.filter (2 ≤ ·)).count k).factorial
    = Zn p.parts := by
  have hd := parts_decomp p
  have hm2 : ∀ a ∈ p.parts.filter (2 ≤ ·), 2 ≤ a := fun a ha => (Multiset.mem_filter.mp ha).2
  have h1n : (1 : ℕ) ∉ (p.parts.filter (2 ≤ ·)).toFinset := by
    rw [Multiset.mem_toFinset]; intro h; have := hm2 1 h; omega
  unfold Zn
  have hsub : p.parts.toFinset ⊆ insert 1 (p.parts.filter (2 ≤ ·)).toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset] at hx
    rw [mem_insert, Multiset.mem_toFinset, Multiset.mem_filter]
    have := p.parts_pos hx
    by_cases h : x = 1
    · exact Or.inl h
    · exact Or.inr ⟨hx, by omega⟩
  rw [cf_ext _ _ hsub, prod_insert h1n]
  have hprod : p.parts.prod = (p.parts.filter (2 ≤ ·)).prod := by
    conv_lhs => rw [hd]
    rw [Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one]
  have hc1 : p.parts.count 1 = N - (p.parts.filter (2 ≤ ·)).sum := by
    conv_lhs => rw [hd]
    rw [Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero_of_notMem (fun h => by have := hm2 1 h; omega), zero_add]
  have hck : ∀ k ∈ (p.parts.filter (2 ≤ ·)).toFinset,
      (p.parts.count k).factorial = ((p.parts.filter (2 ≤ ·)).count k).factorial := by
    intro k hk
    rw [Multiset.mem_toFinset] at hk
    rw [Multiset.count_filter_of_pos (hm2 k hk)]
  rw [hprod, hc1, prod_congr rfl hck]
  ring

lemma class_card (α : Type*) [Fintype α] [DecidableEq α] (p : (Fintype.card α).Partition) :
    (univ.filter (fun σ : Equiv.Perm α => σ.partition = p)).card * Zn p.parts
      = (Fintype.card α).factorial := by
  have hset : univ.filter (fun σ : Equiv.Perm α => σ.partition = p)
      = univ.filter (fun σ : Equiv.Perm α => σ.cycleType = p.parts.filter (2 ≤ ·)) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro rfl
      exact Equiv.Perm.filter_parts_partition_eq_cycleType.symm
    · intro h
      apply Nat.Partition.ext
      rw [Equiv.Perm.parts_partition, parts_decomp p, ← h, Equiv.Perm.sum_cycleType]
  have hm : (p.parts.filter (2 ≤ ·)).sum ≤ Fintype.card α
      ∧ ∀ a ∈ p.parts.filter (2 ≤ ·), 2 ≤ a := by
    refine ⟨?_, fun a ha => (Multiset.mem_filter.mp ha).2⟩
    have h2 := Multiset.filter_add_not (2 ≤ ·) p.parts
    have h4 := congrArg Multiset.sum h2
    rw [Multiset.sum_add, p.parts_sum] at h4
    omega
  have key := Equiv.Perm.card_of_cycleType_mul_eq α (p.parts.filter (2 ≤ ·))
  rw [if_pos hm, Zn_decomp p] at key
  rw [hset]
  exact key

theorem perm_sum (α : Type*) [Fintype α] [DecidableEq α] (t q : ℚ) :
    ∑ σ : Equiv.Perm α, Wt t q σ.partition.parts
      = ((Fintype.card α).factorial : ℚ) * aS t q (Fintype.card α) := by
  rw [← Finset.sum_fiberwise univ (fun σ : Equiv.Perm α => σ.partition)
    (fun σ => Wt t q σ.partition.parts)]
  unfold aS
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have hc : ∑ σ ∈ univ.filter (fun σ : Equiv.Perm α => σ.partition = p),
      Wt t q σ.partition.parts
      = ((univ.filter (fun σ : Equiv.Perm α => σ.partition = p)).card : ℚ) * Wt t q p.parts := by
    rw [sum_congr rfl (fun σ hσ => by rw [(mem_filter.mp hσ).2]), sum_const, nsmul_eq_mul]
  rw [hc]
  have hcard := class_card α p
  have hcard' : ((univ.filter (fun σ : Equiv.Perm α => σ.partition = p)).card : ℚ)
      * (Zn p.parts : ℚ) = ((Fintype.card α).factorial : ℚ) := by exact_mod_cast hcard
  have hZ : (Zn p.parts : ℚ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcard'
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hcard'.symm
  unfold valm
  rw [← hcard']
  field_simp

end PermSide

section Final

open OMA.S_mo_263680

lemma hcs_rec (t : ℚ) (m : ℕ) :
    ((m : ℚ) + 2) * hookContentSum (m + 2) t
      = t * hookContentSum (m + 1) t + (t ^ 2 + m) * hookContentSum m t := by
  rw [bridge (m + 2) (m + 2) le_rfl t, bridge (m + 1) (m + 2) (by omega) t,
    bridge m (m + 2) (by omega) t]
  exact T_rec t (m + 2) m le_rfl

lemma hcs_zero (t : ℚ) : hookContentSum 0 t = 1 := by
  rw [bridge 0 0 le_rfl t]
  simp [T, S, gw, cp, vdq, fp]

lemma hcs_one (t : ℚ) : hookContentSum 1 t = t := by
  rw [bridge 1 1 le_rfl t]
  simp [T, S, gw, cp, vdq, fp, Finset.Nat.antidiagonalTuple_one]

lemma bc_zero (x : ℚ) : binomialCoefficient x 0 = 1 := by
  simp [binomialCoefficient]

lemma bc_succ (x : ℚ) (r : ℕ) :
    ((r : ℚ) + 1) * binomialCoefficient x (r + 1) = (x + r) * binomialCoefficient x r := by
  unfold binomialCoefficient
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  have h : ((r.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma conv_even (c F : ℕ → ℚ) (t q x : ℚ) (hx : 2 * x + t ^ 2 = q)
    (hc : ∀ r : ℕ, ((r : ℚ) + 1) * c (r + 1) = (x + r) * c r)
    (hF : ∀ m : ℕ, ((m : ℚ) + 2) * F (m + 2) = t * F (m + 1) + (t ^ 2 + m) * F m) (k : ℕ) :
    ((2 : ℚ) * k + 2) * ∑ p ∈ antidiagonal (k + 1), c p.1 * F (2 * p.2)
      = t * ∑ p ∈ antidiagonal k, c p.1 * F (2 * p.2 + 1)
        + (q + 2 * k) * ∑ p ∈ antidiagonal k, c p.1 * F (2 * p.2) := by
  have hsplit : ((2 : ℚ) * k + 2) * ∑ p ∈ antidiagonal (k + 1), c p.1 * F (2 * p.2)
      = ∑ p ∈ antidiagonal (k + 1), (2 * (p.1 : ℚ) * c p.1) * F (2 * p.2)
        + ∑ p ∈ antidiagonal (k + 1), c p.1 * ((2 * (p.2 : ℚ)) * F (2 * p.2)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have h : (p.1 : ℚ) + p.2 = k + 1 := by
      have := mem_antidiagonal.mp hp
      exact_mod_cast this
    linear_combination (-2 * c p.1 * F (2 * p.2)) * h
  have e1 : ∑ p ∈ antidiagonal (k + 1), (2 * (p.1 : ℚ) * c p.1) * F (2 * p.2)
      = (2 * ((0 : ℕ) : ℚ) * c 0) * F (2 * (k + 1))
        + ∑ p ∈ antidiagonal k, (2 * ((p.1 + 1 : ℕ) : ℚ) * c (p.1 + 1)) * F (2 * p.2) :=
    Finset.Nat.sum_antidiagonal_succ
  have e2 : ∑ p ∈ antidiagonal (k + 1), c p.1 * ((2 * (p.2 : ℚ)) * F (2 * p.2))
      = c (k + 1) * ((2 * ((0 : ℕ) : ℚ)) * F (2 * 0))
        + ∑ p ∈ antidiagonal k, c p.1 * ((2 * ((p.2 + 1 : ℕ) : ℚ)) * F (2 * (p.2 + 1))) :=
    Finset.Nat.sum_antidiagonal_succ'
  have hmain : ∑ p ∈ antidiagonal k, (2 * ((p.1 + 1 : ℕ) : ℚ) * c (p.1 + 1)) * F (2 * p.2)
      + ∑ p ∈ antidiagonal k, c p.1 * ((2 * ((p.2 + 1 : ℕ) : ℚ)) * F (2 * (p.2 + 1)))
      = t * ∑ p ∈ antidiagonal k, c p.1 * F (2 * p.2 + 1)
        + (q + 2 * k) * ∑ p ∈ antidiagonal k, c p.1 * F (2 * p.2) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have h : (p.1 : ℚ) + p.2 = k := by
      have := mem_antidiagonal.mp hp
      exact_mod_cast this
    have h1 := hc p.1
    have h2 := hF (2 * p.2)
    have e : 2 * (p.2 + 1) = 2 * p.2 + 2 := by ring
    rw [e]
    push_cast at h2 ⊢
    linear_combination (2 * F (2 * p.2)) * h1 + c p.1 * h2
      + (c p.1 * F (2 * p.2)) * hx + (2 * c p.1 * F (2 * p.2)) * h
  rw [hsplit, e1, e2, Nat.cast_zero]
  linear_combination hmain

lemma conv_odd (c F : ℕ → ℚ) (t q x : ℚ) (hx : 2 * x + t ^ 2 = q)
    (hc : ∀ r : ℕ, ((r : ℚ) + 1) * c (r + 1) = (x + r) * c r)
    (hF : ∀ m : ℕ, ((m : ℚ) + 2) * F (m + 2) = t * F (m + 1) + (t ^ 2 + m) * F m)
    (hF0 : F 0 = 1) (hF1 : F 1 = t) (k : ℕ) :
    ((2 : ℚ) * k + 3) * ∑ p ∈ antidiagonal (k + 1), c p.1 * F (2 * p.2 + 1)
      = t * ∑ p ∈ antidiagonal (k + 1), c p.1 * F (2 * p.2)
        + (q + 2 * k + 1) * ∑ p ∈ antidiagonal k, c p.1 * F (2 * p.2 + 1) := by
  have hsplit : ((2 : ℚ) * k + 3) * ∑ p ∈ antidiagonal (k + 1), c p.1 * F (2 * p.2 + 1)
      = ∑ p ∈ antidiagonal (k + 1), (2 * (p.1 : ℚ) * c p.1) * F (2 * p.2 + 1)
        + ∑ p ∈ antidiagonal (k + 1), c p.1 * ((2 * (p.2 : ℚ) + 1) * F (2 * p.2 + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have h : (p.1 : ℚ) + p.2 = k + 1 := by
      have := mem_antidiagonal.mp hp
      exact_mod_cast this
    linear_combination (-2 * c p.1 * F (2 * p.2 + 1)) * h
  have e1 : ∑ p ∈ antidiagonal (k + 1), (2 * (p.1 : ℚ) * c p.1) * F (2 * p.2 + 1)
      = (2 * ((0 : ℕ) : ℚ) * c 0) * F (2 * (k + 1) + 1)
        + ∑ p ∈ antidiagonal k, (2 * ((p.1 + 1 : ℕ) : ℚ) * c (p.1 + 1)) * F (2 * p.2 + 1) :=
    Finset.Nat.sum_antidiagonal_succ
  have e2 : ∑ p ∈ antidiagonal (k + 1), c p.1 * ((2 * (p.2 : ℚ) + 1) * F (2 * p.2 + 1))
      = c (k + 1) * ((2 * ((0 : ℕ) : ℚ) + 1) * F (2 * 0 + 1))
        + ∑ p ∈ antidiagonal k,
            c p.1 * ((2 * ((p.2 + 1 : ℕ) : ℚ) + 1) * F (2 * (p.2 + 1) + 1)) :=
    Finset.Nat.sum_antidiagonal_succ'
  have e3 : ∑ p ∈ antidiagonal (k + 1), c p.1 * F (2 * p.2)
      = c (k + 1) * F (2 * 0) + ∑ p ∈ antidiagonal k, c p.1 * F (2 * (p.2 + 1)) :=
    Finset.Nat.sum_antidiagonal_succ'
  have hmain : ∑ p ∈ antidiagonal k, (2 * ((p.1 + 1 : ℕ) : ℚ) * c (p.1 + 1)) * F (2 * p.2 + 1)
      + ∑ p ∈ antidiagonal k,
          c p.1 * ((2 * ((p.2 + 1 : ℕ) : ℚ) + 1) * F (2 * (p.2 + 1) + 1))
      = t * ∑ p ∈ antidiagonal k, c p.1 * F (2 * (p.2 + 1))
        + (q + 2 * k + 1) * ∑ p ∈ antidiagonal k, c p.1 * F (2 * p.2 + 1) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have h : (p.1 : ℚ) + p.2 = k := by
      have := mem_antidiagonal.mp hp
      exact_mod_cast this
    have h1 := hc p.1
    have h2 := hF (2 * p.2 + 1)
    have ea : 2 * (p.2 + 1) + 1 = 2 * p.2 + 1 + 2 := by ring
    have eb : 2 * (p.2 + 1) = 2 * p.2 + 1 + 1 := by ring
    rw [ea, eb]
    push_cast at h2 ⊢
    linear_combination (2 * F (2 * p.2 + 1)) * h1 + c p.1 * h2
      + (c p.1 * F (2 * p.2 + 1)) * hx + (2 * c p.1 * F (2 * p.2 + 1)) * h
  have f1 : F (2 * 0 + 1) = t := hF1
  have f0 : F (2 * 0) = 1 := hF0
  rw [hsplit, e1, e2, e3, f1, f0, Nat.cast_zero]
  linear_combination hmain

theorem main_thm : ∀ (n : ℕ) (t q : ℚ),
    (∑ σ : Equiv.Perm (Fin n),
      t ^ (σ.partition.parts.filter Odd).card * q ^ (σ.partition.parts.filter Even).card) /
      (n.factorial : ℚ) =
    ∑ r ∈ Finset.range (n / 2 + 1),
      binomialCoefficient ((q - t ^ 2) / 2) r * hookContentSum (n - 2 * r) t := by
  intro n t q
  have hL : (∑ σ : Equiv.Perm (Fin n),
      t ^ (σ.partition.parts.filter Odd).card * q ^ (σ.partition.parts.filter Even).card) /
      (n.factorial : ℚ) = aS t q n := by
    have h := perm_sum (Fin n) t q
    have e : Fintype.card (Fin n) = n := Fintype.card_fin n
    conv_rhs at h => rw [e]
    have hn : ((n.factorial : ℕ) : ℚ) ≠ 0 := by positivity
    have h' : (∑ σ : Equiv.Perm (Fin n),
      t ^ (σ.partition.parts.filter Odd).card * q ^ (σ.partition.parts.filter Even).card)
        = ((n.factorial : ℕ) : ℚ) * aS t q n := h
    rw [h']
    field_simp
  rw [hL]
  have hx : 2 * ((q - t ^ 2) / 2) + t ^ 2 = q := by ring
  have hc := fun r : ℕ => bc_succ ((q - t ^ 2) / 2) r
  have hF := fun m : ℕ => hcs_rec t m
  have key : ∀ k : ℕ,
      aS t q (2 * k) = ∑ p ∈ antidiagonal k,
        binomialCoefficient ((q - t ^ 2) / 2) p.1 * hookContentSum (2 * p.2) t
      ∧ aS t q (2 * k + 1) = ∑ p ∈ antidiagonal k,
        binomialCoefficient ((q - t ^ 2) / 2) p.1 * hookContentSum (2 * p.2 + 1) t := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [aS_zero, bc_zero, hcs_zero]
      · simp [aS_one, bc_zero, hcs_one]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hE := conv_even (binomialCoefficient ((q - t ^ 2) / 2))
        (fun m => hookContentSum m t) t q ((q - t ^ 2) / 2) hx hc hF k
      have hO := conv_odd (binomialCoefficient ((q - t ^ 2) / 2))
        (fun m => hookContentSum m t) t q ((q - t ^ 2) / 2) hx hc hF (hcs_zero t) (hcs_one t) k
      have hA := aS_rec t q (2 * k)
      have hA2 := aS_rec t q (2 * k + 1)
      have e1 : aS t q (2 * k + 2) = ∑ p ∈ antidiagonal (k + 1),
          binomialCoefficient ((q - t ^ 2) / 2) p.1 * hookContentSum (2 * p.2) t := by
        have hpos : ((2 * k : ℕ) : ℚ) + 2 ≠ 0 := by positivity
        apply mul_left_cancel₀ hpos
        rw [hA, ih1, ih2]
        push_cast
        linarith [hE]
      have e2 : aS t q (2 * k + 1 + 2) = ∑ p ∈ antidiagonal (k + 1),
          binomialCoefficient ((q - t ^ 2) / 2) p.1 * hookContentSum (2 * p.2 + 1) t := by
        have hpos : ((2 * k + 1 : ℕ) : ℚ) + 2 ≠ 0 := by positivity
        apply mul_left_cancel₀ hpos
        rw [hA2, e1, ih2]
        push_cast
        linarith [hO]
      exact ⟨e1, e2⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [(key k).1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => binomialCoefficient ((q - t ^ 2) / 2) i * hookContentSum (2 * j) t) k]
    have h1 : 2 * k / 2 + 1 = k + 1 := by omega
    rw [h1]
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.mp hr
    have h2 : 2 * (k - r) = 2 * k - 2 * r := by omega
    rw [h2]
  · rw [(key k).2, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => binomialCoefficient ((q - t ^ 2) / 2) i * hookContentSum (2 * j + 1) t) k]
    have h1 : (2 * k + 1) / 2 + 1 = k + 1 := by omega
    rw [h1]
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.mp hr
    have h2 : 2 * (k - r) + 1 = 2 * k + 1 - 2 * r := by omega
    rw [h2]

end Final

end OMA.Sol263680

theorem OMA.solution : type_of% @OMA.S_mo_263680.main := by
  exact OMA.Sol263680.main_thm
