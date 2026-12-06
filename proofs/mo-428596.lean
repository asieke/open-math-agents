import OMAStatements.S_mo_428596

namespace OMA.S_mo_428596

def col (x y g : QuaternionGroup 2) : Bool :=
  decide (g = 1 ∨ g = x * y ∨ g = (x * y) ^ 2 ∨ g = (x * y) ^ 3)

lemma key_check :
    ∀ x y : QuaternionGroup 2, x ^ 4 = 1 → x ^ 2 ≠ 1 → y ^ 4 = 1 → y ^ 2 ≠ 1 → y ≠ x → y ≠ x⁻¹ →
      (∀ g h : QuaternionGroup 2, (g ≠ h ∧ ((g⁻¹ * h = x ∨ g⁻¹ * h = x⁻¹ ∨ g⁻¹ * h = y ∨ g⁻¹ * h = y⁻¹) ∨ (h⁻¹ * g = x ∨ h⁻¹ * g = x⁻¹ ∨ h⁻¹ * g = y ∨ h⁻¹ * g = y⁻¹))) ↔ col x y g ≠ col x y h) ∧
      (Finset.univ.filter fun g => col x y g = true).card = 4 ∧
      (Finset.univ.filter fun g => ¬ col x y g = true).card = 4 := by
  decide +kernel

lemma iso_of_col {G : Type} [Fintype G] [DecidableEq G] (S : SimpleGraph G) (c : G → Bool)
    (h : ∀ g h, S.Adj g h ↔ c g ≠ c h)
    (h1 : (Finset.univ.filter fun g => c g = true).card = 4)
    (h2 : (Finset.univ.filter fun g => ¬ c g = true).card = 4) :
    Nonempty (S ≃g completeBipartiteGraph (Fin 4) (Fin 4)) := by
  have e1 : Fintype.card {g // c g = true} = 4 := by
    rw [Fintype.card_subtype]; exact h1
  have e2 : Fintype.card {g // ¬ c g = true} = 4 := by
    rw [Fintype.card_subtype]; exact h2
  let e : G ≃ Fin 4 ⊕ Fin 4 :=
    (Equiv.sumCompl (fun g => c g = true)).symm.trans
      (Equiv.sumCongr (Fintype.equivFinOfCardEq e1) (Fintype.equivFinOfCardEq e2))
  have hl : ∀ g, (e g).isLeft = c g := by
    intro g
    by_cases hc : c g = true
    · simp [e, Equiv.sumCompl_symm_apply_of_pos hc, hc]
    · simp [e, Equiv.sumCompl_symm_apply_of_neg hc, hc]
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  rw [h]
  simp only [completeBipartiteGraph_adj]
  rw [← hl a, ← hl b]
  rcases e a with _ | _ <;> rcases e b with _ | _ <;> simp

end OMA.S_mo_428596

theorem OMA.solution : type_of% @OMA.S_mo_428596.main := by
  intro x y hx hy h1 h2
  have a1 := pow_orderOf_eq_one x
  have a2 := pow_ne_one_of_lt_orderOf (x := x) (n := 2) (by norm_num) (by omega)
  have b1 := pow_orderOf_eq_one y
  have b2 := pow_ne_one_of_lt_orderOf (x := y) (n := 2) (by norm_num) (by omega)
  rw [hx] at a1
  rw [hy] at b1
  obtain ⟨k, k1, k2⟩ := OMA.S_mo_428596.key_check x y a1 a2 b1 b2 h1 h2
  have k' : ∀ g h : QuaternionGroup 2, (OMA.S_mo_428596.cayley x y).Adj g h ↔
      OMA.S_mo_428596.col x y g ≠ OMA.S_mo_428596.col x y h := by
    intro g h
    rw [← k g h]
    simp [OMA.S_mo_428596.cayley, SimpleGraph.fromRel_adj]
  exact OMA.S_mo_428596.iso_of_col _ _ k' k1 k2
