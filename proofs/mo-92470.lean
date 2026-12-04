import OMAStatements.S_mo_92470

namespace OMA.S_mo_92470

open scoped BigOperators

lemma sums_card_bound {m k : ℕ} (A : Fin m → Fin k → ℕ) :
    (sums A).card ≤ 2 ^ k := by
  classical
  unfold sums
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    using (Finset.card_image_le (s := Finset.univ) (f := selectedSum A))

lemma mem_sums_iff {m k : ℕ} (A : Fin m → Fin k → ℕ) (y : Fin m → ℤ) :
    y ∈ sums A ↔ ∃ x : Fin k → Bool, selectedSum A x = y := by
  classical
  simp only [sums, Finset.mem_image, Finset.mem_univ, true_and]

lemma selectedSum_split {m n : ℕ} (A : Fin m → Fin n → ℕ) (x : Fin n → Bool) :
    selectedSum A x =
      selectedSum (fun i j => A i (halfSplit n (Sum.inl j)))
        (fun j => x (halfSplit n (Sum.inl j))) +
      selectedSum (fun i j => A i (halfSplit n (Sum.inr j)))
        (fun j => x (halfSplit n (Sum.inr j))) := by
  funext i
  let term : Fin n → ℤ := fun j => if x j then (A i j : ℤ) else 0
  change (∑ j, term j) = (∑ j, term (halfSplit n (Sum.inl j))) +
    (∑ j, term (halfSplit n (Sum.inr j)))
  exact ((halfSplit n).sum_comp term).symm.trans
    (Fintype.sum_sum_type (fun j => term (halfSplit n j)))

end OMA.S_mo_92470

open OMA.S_mo_92470

theorem OMA.solution : type_of% @OMA.S_mo_92470.main := by
  intro m n B A b _ _ L R target
  refine ⟨sums_card_bound L, sums_card_bound R, ?_⟩
  constructor
  · rintro ⟨x, hx⟩
    let xL : Fin (n / 2) → Bool := fun j => x (halfSplit n (Sum.inl j))
    let xR : Fin (n - n / 2) → Bool := fun j => x (halfSplit n (Sum.inr j))
    have h : selectedSum L xL + selectedSum R xR = target :=
      (selectedSum_split A x).symm.trans hx
    refine ⟨selectedSum L xL, (mem_sums_iff _ _).2 ⟨xL, rfl⟩, ?_⟩
    exact (mem_sums_iff _ _).2 ⟨xR, by rw [← h, add_sub_cancel_left]⟩
  · rintro ⟨y, hyL, hyR⟩
    obtain ⟨xL, hxL⟩ := (mem_sums_iff _ _).1 hyL
    obtain ⟨xR, hxR⟩ := (mem_sums_iff _ _).1 hyR
    let x : Fin n → Bool := fun j => Sum.elim xL xR ((halfSplit n).symm j)
    have restrictL : (fun j => x (halfSplit n (Sum.inl j))) = xL := by
      funext j
      simp [x]
    have restrictR : (fun j => x (halfSplit n (Sum.inr j))) = xR := by
      funext j
      simp [x]
    refine ⟨x, ?_⟩
    calc
      selectedSum A x = selectedSum L xL + selectedSum R xR := by
        rw [selectedSum_split A x, restrictL, restrictR]
      _ = y + (target - y) := by rw [hxL, hxR]
      _ = target := by rw [add_comm, sub_add_cancel]
