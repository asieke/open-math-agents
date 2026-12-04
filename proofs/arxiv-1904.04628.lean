import OMAStatements.S_arxiv_1904_04628
import Mathlib.Order.OrderDual

namespace OMA.S_arxiv_1904_04628

lemma eval_prod_pos {S G : Type*} [Group G] [LinearOrder G]
    (eval : FreeGroup S →* G)
    (leftMono : ∀ (a : G) {b c : G}, b < c → a * b < a * c)
    {word : List (FreeGroup S)} (nonempty : word ≠ [])
    (positive : ∀ w ∈ word, 1 < eval w) : 1 < eval word.prod := by
  induction word with
  | nil => exact (nonempty rfl).elim
  | cons w tail ih =>
      have hw := positive w (by simp)
      cases tail with
      | nil => simpa only [List.prod_cons, List.prod_nil, mul_one] using hw
      | cons u tail =>
          have ht := ih (List.cons_ne_nil _ _)
            (fun v hv => positive v (List.mem_cons_of_mem _ hv))
          have hmul : eval w < eval w * eval (u :: tail).prod := by
            simpa only [mul_one] using leftMono (eval w) ht
          rw [List.prod_cons, map_mul]
          exact hw.trans hmul

lemma subtree_false_of_positive {S G : Type*} [Group G] [LinearOrder G]
    {eval : FreeGroup S →* G}
    (leftMono : ∀ (a : G) {b c : G}, b < c → a * b < a * c)
    {path : List (FreeGroup S)} (tree : NonorderingSubtree eval path)
    (positive : ∀ w ∈ path, 1 < eval w) : False := by
  induction tree with
  | leaf word nonempty onPath relation =>
      have hp := eval_prod_pos eval leftMono nonempty (fun w hw => positive w (onPath w hw))
      exact (ne_of_gt hp) relation
  | branch w nontrivial left right ihLeft ihRight =>
      rcases lt_or_gt_of_ne nontrivial with hw | hw
      · apply ihRight
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · have hInv := leftMono (eval w)⁻¹ hw
          simpa only [inv_mul_cancel, mul_one, map_inv] using hInv
        · exact positive v hv
      · apply ihLeft
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hw
        · exact positive v hv

end OMA.S_arxiv_1904_04628

open OMA.S_arxiv_1904_04628

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04628.main := by
  intro S G group eval certificate orderable
  rcases certificate with ⟨w, nontrivial, tree⟩
  rcases orderable with ⟨order, leftMono⟩
  let _ : LinearOrder G := order
  rcases lt_or_gt_of_ne nontrivial with hw | hw
  · let dual : LinearOrder Gᵒᵈ := inferInstance
    apply @subtree_false_of_positive S G group dual eval
      (fun a {b c} h => leftMono a (b := c) (c := b) h) [w] tree
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact hw
  · apply subtree_false_of_positive leftMono tree
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact hw
