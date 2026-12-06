import OMAStatements.S_mo_468146

namespace OMA.S_mo_468146

lemma sum_ind {α : Type*} [DecidableEq α] (S P : Finset (Finset α)) (hP : P ⊆ S)
    (f : Finset α → ℝ) :
    (∑ T ∈ S, if decide (T ∈ P) = true then f T else 0) = ∑ T ∈ P, f T := by
  simp only [decide_eq_true_eq]
  rw [← Finset.sum_filter]
  congr 1
  ext T; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hP h, h⟩⟩

lemma sum_ind_nat {α : Type*} [DecidableEq α] (S P : Finset (Finset α)) (hP : P ⊆ S)
    (q : Finset α → Prop) [DecidablePred q] :
    (∑ T ∈ S, if decide (T ∈ P) = true ∧ q T then (1 : ℕ) else 0) = (P.filter q).card := by
  simp only [decide_eq_true_eq]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext T; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hP h.1, h⟩⟩

lemma sub_cols {α : Type*} [DecidableEq α] (S : Finset α) (P : Finset (Finset α)) :
    P ⊆ columns S ↔ ∀ T ∈ P, T.Nonempty ∧ T ⊆ S := by
  unfold columns
  constructor
  · intro h T hT
    have := h hT
    simp only [Finset.mem_erase, Finset.mem_powerset] at this
    exact ⟨Finset.nonempty_iff_ne_empty.mpr this.1, this.2⟩
  · intro h T hT
    simp only [Finset.mem_erase, Finset.mem_powerset]
    exact ⟨Finset.nonempty_iff_ne_empty.mp (h T hT).1, (h T hT).2⟩

lemma key {α : Type*} [DecidableEq α] (S : Finset α) (g : ℕ)
    (z : Finset α → ℝ) (D : ℝ) (P : Finset (Finset α)) (hP : P ⊆ columns S) :
    BinaryOK S g z D (fun T => decide (T ∈ P)) ↔ PartitionOK S g z D P := by
  unfold BinaryOK PartitionOK
  have h1 : (∀ T, decide (T ∈ P) = true → T ∈ columns S) := fun T h => hP (by simpa using h)
  have h2 := sum_ind (columns S) P hP z
  have h3 : ∀ a, (∑ T ∈ columns S, if decide (T ∈ P) = true ∧ a ∈ T then (1 : ℕ) else 0)
      = (P.filter (fun T => a ∈ T)).card := fun a => sum_ind_nat _ P hP _
  have h4 : (∑ T ∈ columns S, if decide (T ∈ P) = true then (1 : ℕ) else 0) = P.card := by
    have := sum_ind_nat (columns S) P hP (fun _ => True)
    simpa using this
  rw [h2, h4]
  simp only [h3, Finset.card_eq_one_iff_existsUnique, Finset.mem_filter]
  rw [← sub_cols]
  tauto

lemma filt {α : Type*} [DecidableEq α] (S : Finset α) (x : Finset α → Bool)
    (hx : ∀ T, x T = true → T ∈ columns S) :
    (fun T => decide (T ∈ (columns S).filter (fun T => x T = true))) = x := by
  funext T
  by_cases h : x T = true
  · simp [h, hx T h]
  · simp [h]

end OMA.S_mo_468146

open OMA.S_mo_468146

theorem OMA.solution : type_of% @OMA.S_mo_468146.main := by
  intro α _ S g z u D
  refine ⟨{
    toFun := fun P => ⟨fun T => decide (T ∈ P.1), (key S g z D P.1 ((sub_cols S P.1).2 P.2.1)).2 P.2⟩
    invFun := fun x => ⟨(columns S).filter (fun T => x.1 T = true), by
      refine (key S g z D _ (Finset.filter_subset _ _)).1 ?_
      rw [filt S x.1 x.2.1]; exact x.2⟩
    left_inv := ?_
    right_inv := ?_ }, ?_⟩
  · intro P
    apply Subtype.ext
    have hP := (sub_cols S P.1).2 P.2.1
    ext T
    simp only [Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hP h, h⟩⟩
  · intro x
    apply Subtype.ext
    exact filt S x.1 x.2.1
  · intro P
    have hP := (sub_cols S P.1).2 P.2.1
    refine ⟨fun T => by simp, sum_ind _ _ hP z, sum_ind _ _ hP u⟩

