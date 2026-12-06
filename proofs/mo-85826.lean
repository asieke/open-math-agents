import OMAStatements.S_mo_85826

namespace OMA.P_mo_85826

def circ (n d : ℕ) : SimpleGraph (Sum (ZMod n) (ZMod n)) :=
  SimpleGraph.fromRel fun x y => match x, y with
    | Sum.inl i, Sum.inr j => (j - i).val < d
    | _, _ => False

lemma card_lt (n : ℕ) [NeZero n] (d : ℕ) (hd : d ≤ n) :
    Nat.card {k : ZMod n // k.val < d} = d := by
  have e : {k : ZMod n // k.val < d} ≃ Fin d :=
    { toFun := fun k => ⟨k.1.val, k.2⟩
      invFun := fun m => ⟨(m.1 : ZMod n), by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le m.2 hd)]; exact m.2⟩
      left_inv := fun k => by
        apply Subtype.ext; simp
      right_inv := fun m => by
        apply Fin.ext; simp [ZMod.val_cast_of_lt (lt_of_lt_of_le m.2 hd)] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma deg_circ (n : ℕ) [NeZero n] (d : ℕ) (hd : d ≤ n) (v : Sum (ZMod n) (ZMod n)) :
    OMA.S_mo_85826.degreeOf (circ n d) v = d := by
  unfold OMA.S_mo_85826.degreeOf
  refine Eq.trans ?_ (card_lt n d hd)
  rcases v with i | j
  · apply Nat.card_congr
    exact
      { toFun := fun w => match w with
          | ⟨Sum.inl _, h⟩ => absurd h (by simp [circ, SimpleGraph.fromRel_adj])
          | ⟨Sum.inr j, h⟩ => ⟨j - i, by simpa [circ, SimpleGraph.fromRel_adj] using h⟩
        invFun := fun k => ⟨Sum.inr (k.1 + i), by simpa [circ, SimpleGraph.fromRel_adj] using k.2⟩
        left_inv := by
          rintro ⟨w | w, h⟩
          · exact absurd h (by simp [circ, SimpleGraph.fromRel_adj])
          · simp
        right_inv := by
          rintro ⟨k, hk⟩
          simp }
  · apply Nat.card_congr
    exact
      { toFun := fun w => match w with
          | ⟨Sum.inr _, h⟩ => absurd h (by simp [circ, SimpleGraph.fromRel_adj])
          | ⟨Sum.inl i, h⟩ => ⟨j - i, by simpa [circ, SimpleGraph.fromRel_adj] using h⟩
        invFun := fun k => ⟨Sum.inl (j - k.1), by simpa [circ, SimpleGraph.fromRel_adj] using k.2⟩
        left_inv := by
          rintro ⟨w | w, h⟩
          · simp
          · exact absurd h (by simp [circ, SimpleGraph.fromRel_adj])
        right_inv := by
          rintro ⟨k, hk⟩
          simp }

end OMA.P_mo_85826

theorem OMA.solution : type_of% @OMA.S_mo_85826.main := by
  intro n _ p
  refine ⟨p.bind fun d => PMF.pure (OMA.P_mo_85826.circ n d.val), fun v => ?_⟩
  rw [PMF.map_bind, ← PMF.bind_pure_comp]
  congr 1
  funext d
  rw [PMF.pure_map, Function.comp_apply,
    OMA.P_mo_85826.deg_circ n d.val (Nat.lt_succ_iff.mp d.2) v]
