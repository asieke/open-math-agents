import OMAStatements.S_oeis_a230000

namespace A230000
open OMA.S_oeis_a230000 Polynomial

def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + (n + 1)

lemma tri_mono : Monotone tri :=
  monotone_nat_of_le_succ fun n => by simp [tri]

lemma degree_bound (n : ℕ) : (u n).natDegree ≤ tri n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [u, tri]
  | one => simpa [u, tri] using
      (natDegree_add_le (1 : ℕ[X]) X)
  | more n ha hb =>
    rw [u]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact hb.trans (tri_mono (by omega))
    · have h := natDegree_mul_le (p := (X : ℕ[X]) ^ (2*n+3)) (q := u n)
      rw [natDegree_X_pow] at h
      simp only [tri]
      omega

lemma row_step (n i : ℕ) :
    (u (n+2)).coeff i = (u (n+1)).coeff i +
      (if 2*n+3 ≤ i then (u n).coeff (i-(2*n+3)) else 0) := by
  rw [u, coeff_add, coeff_X_pow_mul']

def addRows : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x+y) :: addRows a b

lemma read_add (a b : List ℕ) (i : ℕ) :
    (addRows a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  induction a generalizing b i with
  | nil => simp [addRows]
  | cons x a ih =>
    cases b with
    | nil => simp [addRows]
    | cons y b =>
      cases i with
      | zero => rfl
      | succ i => exact ih b i

def rows : ℕ → List ℕ × List ℕ
  | 0 => ([1], [1,1])
  | n+1 =>
    let r := rows n
    (r.2, addRows r.2 (List.replicate (2*n+3) 0 ++ r.1))

lemma read_shift (a : List ℕ) (s i : ℕ) :
    (List.replicate s 0 ++ a).getD i 0 = if s ≤ i then a.getD (i-s) 0 else 0 := by
  split_ifs with h
  · rw [List.getD_append_right _ _ _ _ (by simpa using h), List.length_replicate]
  · rw [List.getD_append _ _ _ _ (by simpa using Nat.lt_of_not_ge h)]
    exact List.getD_replicate _ (by omega)

lemma read_rows (n : ℕ) :
    (∀ i, (rows n).1.getD i 0 = (u n).coeff i) ∧
    (∀ i, (rows n).2.getD i 0 = (u (n+1)).coeff i) := by
  induction n with
  | zero =>
    constructor
    · intro i
      cases i <;> simp [rows, u, coeff_one]
    · intro i
      cases i with
      | zero => simp [rows, u]
      | succ i => cases i <;> simp [rows, u, coeff_one, coeff_X]
  | succ n ih =>
    refine ⟨ih.2, fun i => ?_⟩
    change (addRows _ _).getD i 0 = (u (n+2)).coeff i
    rw [read_add, read_shift, ih.2, ih.1, row_step]

def good (n : ℕ) : Prop :=
  ∀ i, (u n).coeff i ≠ 12 ∧ (35 ≤ i → i+35 ≤ tri n → 13 ≤ (u n).coeff i)

def checkRow (a : List ℕ) (d : ℕ) : Bool :=
  (d < a.length) && a.zipIdx.all (fun p =>
    (p.1 != 12) && (p.2 < 35 || d < p.2+35 || 13 ≤ p.1))

lemma good_of_check (a : List ℕ) (n : ℕ)
    (hr : ∀ i, a.getD i 0 = (u n).coeff i) (hc : checkRow a (tri n) = true) : good n := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.forall_mem_zipIdx', Bool.or_eq_true, bne_iff_ne] at hc
  intro i
  rw [← hr]
  by_cases h : i < a.length
  · rw [List.getD_eq_getElem _ _ h]
    have hh := hc.2 i h
    exact ⟨hh.1, by omega⟩
  · rw [List.getD_eq_default _ _ (by omega)]
    obtain ⟨hl, _⟩ := hc
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma base_check : checkRow (rows 38).1 (tri 38) && checkRow (rows 38).2 (tri 39) := by
  decide +kernel

lemma space_bound (n : ℕ) (hn : 38 ≤ n) : 2*n+73 ≤ tri n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [tri]; omega

lemma good_next (n : ℕ) (hn : 38 ≤ n) (a : good n) (b : good (n+1)) : good (n+2) := by
  intro i
  have ht : tri (n+2) = tri (n+1) + (n+2) := rfl
  have hu : tri (n+1) = tri n + (n+1) := rfl
  have hspace := space_bound n hn
  rw [row_step]
  by_cases hlo : i < 35
  · rw [if_neg (by omega), Nat.add_zero]
    exact ⟨(b i).1, by omega⟩
  by_cases hhi : tri (n+2) < i+35
  · have hz := coeff_eq_zero_of_natDegree_lt (p := u (n+1))
        (lt_of_le_of_lt (degree_bound _) (by omega : tri (n+1) < i))
    rw [hz, Nat.zero_add, if_pos (by omega)]
    exact ⟨(a _).1, by omega⟩
  suffices 13 ≤ (u (n+1)).coeff i + (if 2*n+3 ≤ i then (u n).coeff (i-(2*n+3)) else 0) by
    omega
  by_cases hmid : i+35 ≤ tri (n+1)
  · have := (b i).2 (by omega) hmid
    omega
  · rw [if_pos (by omega)]
    have := (a (i-(2*n+3))).2 (by omega) (by omega)
    omega

lemma good_large (k : ℕ) : good (38+k) := by
  have hbases := base_check
  simp only [Bool.and_eq_true] at hbases
  induction k using Nat.twoStepInduction with
  | zero => exact good_of_check _ _ (read_rows 38).1 hbases.1
  | one => exact good_of_check _ _ (read_rows 38).2 hbases.2
  | more k ha hb => exact good_next (38+k) (by omega) ha hb

end A230000

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a230000.main) := by
  intro h
  apply h 12
  apply ((Set.finite_le_nat 38).prod (Set.finite_le_nat (A230000.tri 38))).subset
  rintro ⟨n, i⟩ ⟨hd, he⟩
  have hn : n ≤ 38 := by
    by_contra! hh
    have hg := A230000.good_large (n-38)
    rw [show 38+(n-38) = n by omega] at hg
    exact (hg i).1 he
  exact ⟨hn, hd.trans ((A230000.degree_bound n).trans (A230000.tri_mono hn))⟩
