import OMAStatements.S_mo_488172

namespace MO488172
open OMA.S_mo_488172 CelticTransfer Polynomial

theorem pairingsAux_length {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (l : List α), l.length < k → (pairingsAux k l).length = matchingCount l.length
  | 0, l, h => absurd h (Nat.not_lt_zero _)
  | k+1, [], _ => rfl
  | k+1, a::xs, h => by
      simp only [pairingsAux, List.length_flatMap, List.length_map]
      have key : ∀ b ∈ xs, (pairingsAux k (xs.erase b)).length = matchingCount (xs.length - 1) := by
        intro b hb
        rw [pairingsAux_length k _ (by rw [List.length_erase_of_mem hb]; simp at h; omega),
          List.length_erase_of_mem hb]
      rw [List.map_congr_left key]
      cases xs with
      | nil => simp [matchingCount]
      | cons b ys => simp [matchingCount]; ring

theorem configurations_length {α : Type*} [DecidableEq α] :
    ∀ ts : List (List α), (configurations ts).length = (ts.map (fun t => matchingCount t.length)).prod
  | [] => rfl
  | t::ts => by
    simp [configurations, List.length_flatMap, configurations_length ts, pairings,
      pairingsAux_length _ _ (Nat.lt_succ_self _)]

theorem transfer_coeff {α : Type*} [DecidableEq α] (b : Finset α) (γ : α → α) :
    ∀ (ts : List (List α)) (w : α → α) (g : ℕ),
    (transfer b γ ts w).coeff g = ((configurations ts).filter (fun ps => score b γ w ps = g)).length
  | [], w, g => by
    simp [transfer, configurations, score, Polynomial.coeff_X_pow, List.filter_cons]
    split_ifs <;> simp_all [eq_comm]
  | t::ts, w, g => by
    simp only [transfer, configurations, List.filter_flatMap, List.length_flatMap,
      coeff_list_sum_map, coeff_X_pow_mul']
    congr 1
    apply List.map_congr_left
    intro p _
    rw [List.filter_map, List.length_map]
    split_ifs with h
    · rw [transfer_coeff b γ ts]
      congr 1
      apply List.filter_congr
      intro ps _
      rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      simp only [score]
      omega
    · symm
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro ps _
      rw [Function.comp_apply, decide_eq_true_iff]
      simp only [score]
      omega

theorem transfer_eval {α : Type*} [DecidableEq α] (b : Finset α) (γ : α → α) :
    ∀ (ts : List (List α)) (w : α → α),
    (transfer b γ ts w).eval 1 = (ts.map (fun t => matchingCount t.length)).prod
  | [], w => by simp [transfer]
  | t::ts, w => by
    simp [transfer, eval_listSum, transfer_eval b γ ts, pairings, Function.comp_def,
      pairingsAux_length _ _ (Nat.lt_succ_self _)]

theorem transfer_coeff_eq (n g : ℕ) :
    ((CelticSquare.distribution n).coeff g : ℚ) =
      (((configurations (CelticSquare.tiles n)).filter (fun ps =>
        score (CelticSquare.boundary n) CelticSquare.outer CelticSquare.initial ps = g)).length : ℚ) := by
  rw [CelticSquare.distribution, transfer_coeff]

theorem tiles_prod (n : ℕ) :
    ((CelticSquare.tiles n).map (fun t => matchingCount t.length)).prod = 3 ^ (n*n) := by
  simp [CelticSquare.tiles, CelticSquare.tile, List.map_flatten, Function.comp_def,
    matchingCount, pow_mul]


section colors
open CelticColors
open scoped Classical

theorem ext_card {B C Q : Type*} [Finite C] [Finite Q] (f : B → C) (c : B → Q) :
    Nat.card (Extension f c) =
      if agrees f c then (Nat.card Q) ^ Nat.card {z : C // z ∉ Set.range f} else 0 := by
  have := Fintype.ofFinite C
  have e : Extension f c ≃ ((z : C) → {q : Q // ∀ b, f b = z → q = c b}) :=
    { toFun := fun h z => ⟨h.1 z, fun b hb => hb ▸ h.2 b⟩
      invFun := fun g => ⟨fun z => (g z).1, fun b => (g (f b)).2 b rfl⟩
      left_inv := fun h => rfl
      right_inv := fun g => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  split_ifs with hag
  · have key : ∀ z, Nat.card {q : Q // ∀ b, f b = z → q = c b} =
        if z ∈ Set.range f then 1 else Nat.card Q := by
      intro z
      split_ifs with hz
      · obtain ⟨b0, rfl⟩ := hz
        rw [Nat.card_eq_one_iff_unique]
        exact ⟨⟨fun x y => Subtype.ext ((x.2 b0 rfl).trans (y.2 b0 rfl).symm)⟩,
          ⟨⟨c b0, fun b hb => (hag b b0 hb).symm⟩⟩⟩
      · apply Nat.card_congr
        exact { toFun := fun q => q.1, invFun := fun q => ⟨q, fun b hb => absurd ⟨b, hb⟩ hz⟩,
                left_inv := fun q => rfl, right_inv := fun q => rfl }
    simp_rw [key]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
      Nat.card_eq_fintype_card (α := {z // _}), Fintype.card_subtype]
  · simp only [agrees, not_forall] at hag
    obtain ⟨i, j, hij, hne⟩ := hag
    apply Finset.prod_eq_zero (Finset.mem_univ (f i))
    rw [Nat.card_eq_zero]
    left
    constructor
    intro q
    exact hne ((q.2 i rfl).symm.trans (q.2 j hij.symm))

theorem part4 {V E B Q : Type} {P : V → Type} [Fintype V] [∀ v, Fintype (P v)] [Fintype E]
      [Fintype Q] (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q) :
      (∑ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v)) =
      ∑ s : Routing P, if agrees (component edge s ∘ bd) c then
        (Nat.card Q)^closedCount edge bd s else 0 := by
  have step1 : ∀ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v) =
      ∑ s : Routing P, if (∀ v, localOK edge χ.val v (s v)) then 1 else 0 := by
    intro χ
    rw [← Nat.card_pi, ← Nat.card_congr (Equiv.subtypePiEquivPi), Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.card_filter]
  simp_rw [step1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  unfold closedCount
  rw [← ext_card]
  apply Nat.card_congr
  have resp : ∀ χ : FixedColor bd c, (∀ v, localOK edge χ.val v (s v)) →
      ∀ a b, Relation.EqvGen (adjacent edge s) a b → χ.val a = χ.val b := by
    intro χ hχ a b hab
    induction hab with
    | rel x y hxy =>
      obtain ⟨v, i, rfl, rfl⟩ := hxy
      exact hχ v i
    | refl => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  exact
    { toFun := fun χ => ⟨Quotient.lift χ.1.1 (resp χ.1 χ.2), fun b => χ.1.2 b⟩
      invFun := fun h => ⟨⟨h.1 ∘ component edge s, fun b => h.2 b⟩,
        fun v i => congrArg h.1 (Quotient.sound (Relation.EqvGen.rel _ _ ⟨v, i, rfl, rfl⟩))⟩
      left_inv := fun χ => rfl
      right_inv := fun h => by
        apply Subtype.ext
        funext z
        induction z using Quotient.inductionOn
        rfl }

end colors

end MO488172

open OMA.S_mo_488172 CelticTransfer MO488172
theorem OMA.solution : type_of% @OMA.S_mo_488172.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n g
    rw [configurations_length, tiles_prod, transfer_coeff_eq]
    push_cast
    rfl
  · intro n
    exact (transfer_eval _ _ _ _).trans (tiles_prod n)
  · intro α _ b γ w ts g
    exact ⟨transfer_coeff b γ ts w g, configurations_length ts⟩
  · intro V E B Q P _ _ _ _ edge bd c
    exact part4 edge bd c
