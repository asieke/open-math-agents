import OMAStatements.S_mo_474725

namespace OMA.S_mo_474725

open Finset

theorem split_of_coeff_ne_zero {m : ℕ} (h : Fin m → ℕ) (μ ν : ℕ → ℕ)
    (hc : jackZeroCoeff h μ ν ≠ 0) :
    ∃ a : (j : Fin m) → Fin (h j + 1),
      μ = heightSum (fun j => (a j).val) ∧
      ν = heightSum (fun j => h j - (a j).val) := by
  classical
  let indices (j : Fin m) (i : Fin (h j + 1)) :=
    (column i.val, column (h j - i.val))
  change (∏ j, ∑ i : Fin (h j + 1),
    AddMonoidAlgebra.single (indices j i) (1 : ℤ)).coeff (μ, ν) ≠ 0 at hc
  rw [Fintype.prod_sum] at hc
  simp only [AddMonoidAlgebra.prod_single, prod_const_one, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single] at hc
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero hc
  have heq : (μ, ν) = ∑ j, indices j (a j) := by
    by_contra hn
    exact ha (Finsupp.single_eq_of_ne hn)
  refine ⟨a, ?_, ?_⟩
  · funext r
    change μ r = ∑ j, column (a j).val r
    simpa only [Prod.fst_sum, indices, Finset.sum_apply] using
      congrArg (fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.1 r) heq
  · funext r
    change ν r = ∑ j, column (h j - (a j).val) r
    simpa only [Prod.snd_sum, indices, Finset.sum_apply] using
      congrArg (fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.2 r) heq

def columnEntries (i k r t : ℕ) : ℕ :=
  if r = i + t ∧ t < k then 1 else 0

theorem column_row_prefix (i k r T : ℕ) :
    column i r + ∑ t ∈ range T, columnEntries i k r t =
      column (i + min k T) r := by
  have entry (t : ℕ) :
      columnEntries i k r t = if t = r - i then
        (if i ≤ r ∧ r - i < k then 1 else 0) else 0 := by
    unfold columnEntries
    split_ifs <;> omega
  simp_rw [entry]
  simp only [sum_ite_eq', mem_range]
  unfold column
  split_ifs <;> omega

theorem column_label_prefix (i k t R : ℕ) :
    ∑ r ∈ range R, columnEntries i k r t = if i + t < R ∧ t < k then 1 else 0 := by
  by_cases ht : t < k
  · simp [columnEntries, ht, sum_ite_eq']
  · simp [columnEntries, ht]

theorem column_strict (i k r t : ℕ) :
    column i (r + 1) + ∑ s ∈ range (t + 1), columnEntries i k (r + 1) s
      ≤ column i r + ∑ s ∈ range t, columnEntries i k r s := by
  rw [column_row_prefix, column_row_prefix]
  unfold column
  split_ifs <;> omega

theorem column_lattice (i k r t : ℕ) :
    ∑ s ∈ range (r + 1), columnEntries i k s (t + 1) ≤
      ∑ s ∈ range r, columnEntries i k s t := by
  rw [column_label_prefix, column_label_prefix]
  split_ifs <;> omega

theorem certificate_of_splits {m : ℕ} (i k : Fin m → ℕ) :
    Certificate (heightSum (fun j => i j + k j)) (heightSum i) (heightSum k) := by
  let B := ∑ j, (i j + k j)
  have bound (j : Fin m) : i j + k j ≤ B :=
    single_le_sum (fun j _ => Nat.zero_le (i j + k j)) (mem_univ j)
  let A (r t : ℕ) := ∑ j, columnEntries (i j) (k j) r t
  have row_entries (n r : ℕ) :
      ∑ s ∈ range n, A r s =
        ∑ j, ∑ s ∈ range n, columnEntries (i j) (k j) r s := sum_comm
  have label_entries (n t : ℕ) :
      ∑ s ∈ range n, A s t =
        ∑ j, ∑ s ∈ range n, columnEntries (i j) (k j) s t := sum_comm
  refine ⟨B, B, A, ?_, ?_, ?_, ?_, ?_⟩
  · intro r t hrt
    apply sum_eq_zero
    intro j _
    unfold columnEntries
    have hj := bound j
    split_ifs <;> omega
  · intro r
    change (∑ j, column (i j) r) + (∑ s ∈ range B, A r s) =
      ∑ j, column (i j + k j) r
    rw [row_entries, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [column_row_prefix, min_eq_left (by have := bound j; omega)]
  · intro t
    change ∑ s ∈ range B, A s t = ∑ j, column (k j) t
    rw [label_entries]
    apply sum_congr rfl
    intro j _
    rw [column_label_prefix]
    unfold column
    have hj := bound j
    split_ifs <;> omega
  · intro r t
    change (∑ j, column (i j) (r + 1)) + (∑ s ∈ range (t + 1), A (r + 1) s)
      ≤ (∑ j, column (i j) r) + (∑ s ∈ range t, A r s)
    rw [row_entries (t + 1) (r + 1), row_entries t r,
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun j _ => column_strict (i j) (k j) r t
  · intro r t
    rw [label_entries (r + 1) (t + 1), label_entries r t]
    exact sum_le_sum fun j _ => column_lattice (i j) (k j) r t

end OMA.S_mo_474725

theorem OMA.solution : type_of% @OMA.S_mo_474725.main := by
  intro m h μ ν hc
  obtain ⟨a, rfl, rfl⟩ := OMA.S_mo_474725.split_of_coeff_ne_zero h μ ν hc
  have split_height : (fun j => (a j).val + (h j - (a j).val)) = h := by
    funext j
    have hj := (a j).isLt
    omega
  simpa only [split_height] using
    OMA.S_mo_474725.certificate_of_splits (fun j => (a j).val) (fun j => h j - (a j).val)
