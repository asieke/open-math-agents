import OMAStatements.S_mo_455928

open OMA.S_mo_455928
open scoped BigOperators

namespace OMA.Mo455928Proof

theorem leftFiberCard {m k : ℕ} (s : Edges m k) (i : Fin m) :
    (s.filter fun e => e.1 = i).card = leftDeg s i := by
  unfold leftDeg
  refine Finset.card_nbij' Prod.snd (fun j => (i, j)) ?_ ?_ ?_ ?_
  · rintro ⟨a, j⟩ he
    obtain ⟨hs, rfl⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩
  · rintro ⟨a, j⟩ he
    obtain ⟨_, rfl⟩ := Finset.mem_filter.mp he
    rfl
  · intro j hj
    rfl

theorem rightFiberCard {m k : ℕ} (s : Edges m k) (j : Fin (k*m)) :
    (s.filter fun e => e.2 = j).card = rightDeg s j := by
  unfold rightDeg
  refine Finset.card_nbij' Prod.fst (fun i => (i, j)) ?_ ?_ ?_ ?_
  · rintro ⟨i, b⟩ he
    obtain ⟨hs, rfl⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩
  · rintro ⟨i, b⟩ he
    obtain ⟨_, rfl⟩ := Finset.mem_filter.mp he
    rfl
  · intro i hi
    rfl

theorem sumDegrees {α : Type*} [Fintype α] (d : α → ℕ) {r : ℕ}
    (h : ∀ a, d a = 0 ∨ d a = r) :
    (∑ a, d a) = (Finset.univ.filter fun a => 0 < d a).card * r := by
  calc
    (∑ a, d a) = ∑ a ∈ Finset.univ.filter (fun a => 0 < d a), d a :=
      (Finset.sum_filter_of_ne fun _ _ ha => Nat.pos_of_ne_zero ha).symm
    _ = _ := Finset.sum_const_nat fun a ha =>
      (h a).resolve_left (Nat.ne_of_gt (Finset.mem_filter.mp ha).2)

end OMA.Mo455928Proof

open OMA.Mo455928Proof

theorem OMA.solution : type_of% @OMA.S_mo_455928.main := by
  intro m k r hrPos
  constructor
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  · intro s hLeft hRight
    have leftSum : s.card = ∑ i, leftDeg s i := by
      calc
        s.card = ∑ i : Fin m, (s.filter fun e => e.1 = i).card :=
          Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
        _ = _ := Finset.sum_congr rfl fun i _ => leftFiberCard s i
    have rightSum : s.card = ∑ j, rightDeg s j := by
      calc
        s.card = ∑ j : Fin (k*m), (s.filter fun e => e.2 = j).card :=
          Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
        _ = _ := Finset.sum_congr rfl fun j _ => rightFiberCard s j
    have countsEq : (Finset.univ.filter fun i => 0 < leftDeg s i).card =
        (Finset.univ.filter fun j => 0 < rightDeg s j).card :=
      Nat.mul_right_cancel hrPos
        ((leftSum.trans (sumDegrees _ hLeft)).symm.trans (rightSum.trans (sumDegrees _ hRight)))
    have leftBound : (Finset.univ.filter fun i => 0 < leftDeg s i).card ≤ m :=
      card_finset_fin_le _
    rw [← countsEq, two_mul]
    exact Nat.add_le_add leftBound leftBound
