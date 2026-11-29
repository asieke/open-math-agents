import OMAStatements.S_oeis_a000001

namespace OMA.S_oeis_a000001

lemma gnu_of_pos (n : ℕ) (hn : 0 < n) : gnu n = 1 := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let G : Group (Fin n) := inferInstanceAs (Group (Multiplicative (Fin n)))
  unfold gnu
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩, ⟨Quot.mk _ G⟩⟩
  intro x y
  induction x using Quot.inductionOn with
  | _ A =>
    induction y using Quot.inductionOn with
    | _ B => exact Quot.sound ⟨MulEquiv.refl (Fin n)⟩

lemma gnu_zero : gnu 0 = 0 := by
  let : IsEmpty (Quot (IsoRel 0)) :=
    ⟨fun q => Quot.inductionOn q fun G => Fin.elim0 G.one⟩
  exact Nat.card_of_isEmpty

end OMA.S_oeis_a000001

open OMA.S_oeis_a000001

theorem OMA.solution : type_of% @OMA.S_oeis_a000001.main := by
  constructor
  · intro n hn
    exact ⟨1, by simpa using gnu_of_pos n hn⟩
  · intro i j
    by_cases hi : i = 0
    · simp [hi, gnu_zero]
    by_cases hj : j = 0
    · simp [hj, gnu_zero]
    have hi' := Nat.pos_of_ne_zero hi
    have hj' := Nat.pos_of_ne_zero hj
    simp [gnu_of_pos i hi', gnu_of_pos j hj', gnu_of_pos (i * j) (Nat.mul_pos hi' hj')]
