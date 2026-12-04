import OMAStatements.S_mo_64942
import Mathlib.Data.Nat.Cast.Order.Basic

namespace OMA.S_mo_64942

def lowerLabels {n : ℕ} {A : Type} [LinearOrder A] (a : Axis n → A) (i : Axis n) :
    Finset (Axis n) :=
  Finset.univ.filter fun k => a k < a i

def labelRank {n : ℕ} {A : Type} [LinearOrder A] (a : Axis n → A) (i : Axis n) : Axis n :=
  ⟨(lowerLabels a i).card, by
    have hsub : lowerLabels a i ⊆ Finset.univ := Finset.subset_univ _
    have hnot : i ∉ lowerLabels a i := by simp [lowerLabels]
    have hcard := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
      ⟨i, Finset.mem_univ i, hnot⟩)
    simpa using hcard⟩

lemma labelRank_lt {n : ℕ} {A : Type} [LinearOrder A] (a : Axis n → A)
    {i j : Axis n} (h : a i < a j) : labelRank a i < labelRank a j := by
  have hsub : lowerLabels a i ⊆ lowerLabels a j := by
    intro k hk
    simp only [lowerLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans h
  have hi : i ∈ lowerLabels a j := by simp [lowerLabels, h]
  have hnot : i ∉ lowerLabels a i := by simp [lowerLabels]
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨i, hi, hnot⟩)

lemma table_labelRank {n : ℕ} {A : Type} [LinearOrder A] (a : Axis n → A) :
    table (labelRank a) = table a := by
  funext i j
  apply decide_eq_decide.mpr
  constructor
  · intro h
    rcases lt_trichotomy (a i) (a j) with hij | hij | hji
    · exact hij
    · have heq : lowerLabels a i = lowerLabels a j := by simp [lowerLabels, hij]
      change (lowerLabels a i).card < (lowerLabels a j).card at h
      rw [heq] at h
      exact (lt_irrefl _ h).elim
    · exact (lt_asymm h (labelRank_lt a hji)).elim
  · exact labelRank_lt a

lemma exists_rescaledAxis {n : ℕ} (a : Axis n → Axis n) (h : lt (table a) low high) :
    ∃ b : Axis n → ℝ, b low = 0 ∧ b high = 1 ∧ table b = table a := by
  let v : Axis n → ℝ := fun i => (a i).val
  have hlt (i j : Axis n) : v i < v j ↔ a i < a j := Nat.cast_lt
  have hpos : 0 < v high - v low := sub_pos.mpr ((hlt low high).2 (of_decide_eq_true h))
  let b : Axis n → ℝ := fun i => (v i - v low) / (v high - v low)
  refine ⟨b, ?_, div_self (ne_of_gt hpos), ?_⟩
  · simp [b]
  · funext i j
    apply decide_eq_decide.mpr
    simp only [b, div_lt_div_iff_of_pos_right hpos, sub_lt_sub_iff_right, hlt]

end OMA.S_mo_64942

open OMA.S_mo_64942

theorem OMA.solution : type_of% @OMA.S_mo_64942.main := by
  intro n g
  constructor
  · intro p hp hg
    let q : Layout n (Axis n) := (labelRank p.1, labelRank p.2.1, p.2.2)
    have hx : table q.1 = table p.1 := table_labelRank p.1
    have hy : table q.2.1 = table p.2.1 := table_labelRank p.2.1
    refine ⟨q, ?_, hx, hy, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩
    rw [hx, hy]
    exact ⟨hp, hg⟩
  · intro q hq
    unfold enumerate at hq
    obtain ⟨hv, hg⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨x, hx0, hx1, hxt⟩ := exists_rescaledAxis q.1 hv.1
    obtain ⟨y, hy0, hy1, hyt⟩ := exists_rescaledAxis q.2.1 hv.2.1
    refine ⟨(x, y, q.2.2), hx0, hx1, hy0, hy1, ?_, ?_, hxt, hyt, rfl⟩
    · change Valid (table x) (table y) q.2.2
      rw [hxt, hyt]
      exact hv
    · change matchesGraph g (table x) (table y)
      rw [hxt, hyt]
      exact hg
