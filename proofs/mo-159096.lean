import OMAStatements.S_mo_159096
import Mathlib

open OMA.S_mo_159096
variable {d : ℕ}
open AddMonoidAlgebra

private lemma shift (P : Poly d) (j k : ℤ) (a u : Weight d) :
    (X j a * P).coeff (k,u) = P.coeff (k-j,u-a) := by
  rw [mul_comm, X, coeff_mul_single_apply]
  simp [sub_eq_add_neg]

private lemma coeff_delta (r : List (Weight d)) (k : ℤ) (u : Weight d) :
    (delta r).coeff (k,u) = if k = 0 then difference r u else 0 := by
  induction r generalizing u with
  | nil =>
    change (1 : Poly d).coeff (k,u) = _
    change (Finsupp.single (0 : ℤ × Weight d) (1 : ℤ)) (k,u) = _
    by_cases h : k = 0 <;> simp [Finsupp.single_apply, Prod.ext_iff, difference, h, eq_comm]
  | cons a r ih =>
    have h : delta (a :: r) = (1 - X 0 a) * delta r := by simp [delta]
    rw [h, sub_mul, one_mul, coeff_sub, Finsupp.sub_apply, shift, sub_zero, ih, ih, difference]
    split <;> simp

private noncomputable def addFactor (P : Poly d) (a : Weight d) (N : ℕ) :=
  (∑ j ∈ Finset.range (N+1), X 1 a ^ j) * P

private lemma add_succ (P : Poly d) (a : Weight d) (N : ℕ) (k : ℤ) (u : Weight d) :
    (addFactor P a (N+1)).coeff (k,u) =
    P.coeff (k,u) + (addFactor P a N).coeff (k-1,u-a) := by
  unfold addFactor
  rw [geom_sum_succ, add_mul, one_mul, mul_assoc, coeff_add, Finsupp.add_apply, shift, add_comm]

private lemma lowCoeffZero (P : Poly d) (a : Weight d)
    (h : ∀ (k : ℤ) u, k < 0 → P.coeff (k,u) = 0)
    (N : ℕ) (k : ℤ) (u : Weight d) (hk : k < 0) :
    (addFactor P a N).coeff (k,u) = 0 := by
  induction N generalizing k u with
  | zero => simpa [addFactor] using h k u hk
  | succ N ih => rw [add_succ, h _ _ hk, ih _ _ (by omega), add_zero]

private lemma series_spec (w : List (Weight d)) (N : ℕ) :
    (∀ (k : ℤ) u, k < 0 → (series N w).coeff (k,u) = 0) ∧
    ∀ (n : ℕ) u, n ≤ N → (series N w).coeff ((n : ℤ),u) = table w n u := by
  induction w with
  | nil =>
    simp only [series, List.map_nil, List.prod_nil, one_mul, coeff_delta, table]
    exact ⟨fun k u hk => if_neg hk.ne, fun n u _ => by simp⟩
  | cons a w ih =>
    have h : series N (a :: w) = addFactor (series N w) a N := by
      simp [series, addFactor, mul_assoc]
    rw [h]
    refine ⟨lowCoeffZero _ _ ih.1 N, ?_⟩
    suffices ∀ M n : ℕ, ∀ u, n ≤ M → n ≤ N →
        (addFactor (series N w) a M).coeff ((n : ℤ),u) = includeWeight a (table w) n u from
      fun n u hn => this N n u hn hn
    intro M
    induction M with
    | zero =>
      intro n u hn hN
      obtain rfl := Nat.eq_zero_of_le_zero hn
      simpa [addFactor, includeWeight] using ih.2 0 u hN
    | succ M hm =>
      intro n u hn hN
      rw [add_succ, ih.2 _ _ hN]
      cases n with
      | zero =>
        rw [lowCoeffZero _ _ ih.1 _ _ _ (by simp), add_zero, includeWeight]
      | succ n =>
        rw [Int.natCast_succ, add_sub_cancel_right, hm _ _ (by omega) (by omega), includeWeight]

theorem OMA.solution : type_of% @OMA.S_mo_159096.main := by
  intro d n u
  exact (series_spec (cubics d) n).2 n u le_rfl
