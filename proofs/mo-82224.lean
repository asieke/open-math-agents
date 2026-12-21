import OMAStatements.S_mo_82224

namespace OMA.P_mo_82224

open OMA.S_mo_82224

theorem card1 (K : Type) [Field K] (a : K) :
    Nat.card {q : K × K // q.1 = a * q.2 ^ 2} = Nat.card K :=
  Nat.card_congr
    { toFun := fun q => q.1.2
      invFun := fun z => ⟨(a * z ^ 2, z), rfl⟩
      left_inv := by
        rintro ⟨⟨y, z⟩, h⟩
        simp only at h
        subst h
        rfl
      right_inv := fun z => rfl }


end OMA.P_mo_82224

open OMA.S_mo_82224 OMA.P_mo_82224 in
theorem OMA.solution : type_of% @OMA.S_mo_82224.main := by
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨⟨hp0, fun x y z => ?_⟩, ?_, ?_, ?_⟩
  · constructor
    · intro h; rw [← h]; ring
    · intro h
      have : (p : ℂ) * (x * y) = p * z ^ 2 := by rw [← h]; ring
      exact mul_left_cancel₀ hp0 this
  · rintro ⟨x, y, z, hne, -, hy, hx, hz⟩
    have : z = 0 := by
      have h2 : (2 * (p : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hp0
      have : (2 * (p : ℂ)) * z = 0 := hz
      exact (mul_eq_zero.mp this).resolve_left h2
    rcases hne with h | h | h <;> contradiction
  · exact ⟨0, 0, 1, Or.inr (Or.inr one_ne_zero), by ring, rfl, rfl, by ring⟩
  · intro r hr K _ _ _ hK
    have hpK : ((p : ℕ) : K) = 0 := CharP.cast_eq_zero K p
    have hpos : 0 < p ^ r := pow_pos hp.pos r
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold points
      rw [Nat.card_sum, Nat.card_sum, card1, hK]
      have h2 : Nat.card {z : K // (1 : K) * z ^ 2 = 0} = 1 := by
        rw [Nat.card_eq_one_iff_exists]
        refine ⟨⟨0, by simp⟩, ?_⟩
        rintro ⟨z, hz⟩
        simp at hz
        subst hz; rfl
      have h3 : Nat.card {_pt : Unit // (1 : K) = 0} = 0 := by
        rw [Nat.card_eq_zero]; left
        exact ⟨fun ⟨_, h⟩ => one_ne_zero h⟩
      rw [h2, h3, poleSum]; ring
    · unfold points
      rw [Nat.card_sum, Nat.card_sum, card1, hK]
      have h2 : Nat.card {z : K // ((p : ℕ) : K) * z ^ 2 = 0} = p ^ r := by
        rw [← hK]
        exact Nat.card_congr (Equiv.subtypeUnivEquiv (fun z => by simp))
      have h3 : Nat.card {_pt : Unit // ((p : ℕ) : K) = 0} = 1 := by
        rw [Nat.card_eq_one_iff_exists]
        exact ⟨⟨(), hpK⟩, fun ⟨_, _⟩ => rfl⟩
      rw [h2, h3, poleSum]; ring
    · unfold poleSum; omega
    · rw [hpK]
