import OMAStatements.S_mo_190974
import Mathlib

namespace OMA.Disproof190974

open Equiv.Perm

/-- The 3-cycle built from the points 0, 1, 2, as an element of A5. -/
def c1 : OMA.S_mo_190974.S := ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2, by
  rw [mem_alternatingGroup, map_mul, sign_swap (by decide), sign_swap (by decide)]
  rfl⟩

/-- The 3-cycle built from the points 2, 3, 4, as an element of A5. -/
def c2 : OMA.S_mo_190974.S := ⟨Equiv.swap (2 : Fin 5) 3 * Equiv.swap 3 4, by
  rw [mem_alternatingGroup, map_mul, sign_swap (by decide), sign_swap (by decide)]
  rfl⟩

/-- The transposition exchanging 0 and 1. -/
def w : Equiv.Perm (Fin 5) := Equiv.swap 0 1

theorem conj_val (s : Equiv.Perm (Fin 5)) (x : OMA.S_mo_190974.S) :
    ((OMA.S_mo_190974.conj s) x).val = s * x.val * s⁻¹ := rfl

/-- A permutation acting on both 3-cycles like `w` is `w`: the centralizer of A5 is trivial. -/
theorem rigid : ∀ s : Equiv.Perm (Fin 5),
    w * c1.val * w⁻¹ = s * c1.val * s⁻¹ →
    w * c2.val * w⁻¹ = s * c2.val * s⁻¹ → s = w := by
  decide +kernel

theorem w_sq : (OMA.S_mo_190974.conj w) ^ 2 = 1 := by
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  rw [pow_two, MulAut.mul_apply, conj_val, conj_val, MulAut.one_apply]
  simp [w, mul_assoc]

theorem w_ne_one : OMA.S_mo_190974.conj w ≠ 1 := by
  intro h
  have h1 := congrArg (fun f : MulAut OMA.S_mo_190974.S => (f c1).val) h
  simp only [conj_val, MulAut.one_apply] at h1
  revert h1
  decide +kernel

theorem w_ne_field : OMA.S_mo_190974.conj w ≠ OMA.S_mo_190974.conj (Equiv.swap (2 : Fin 5) 3) := by
  intro h
  have h1 := congrArg (fun f : MulAut OMA.S_mo_190974.S => (f c1).val) h
  simp only [conj_val] at h1
  revert h1
  decide +kernel

theorem w_not_inner (s : OMA.S_mo_190974.S) : OMA.S_mo_190974.conj w ≠ OMA.S_mo_190974.conj s.val := by
  intro h
  have h1 := congrArg (fun f : MulAut OMA.S_mo_190974.S => (f c1).val) h
  have h2 := congrArg (fun f : MulAut OMA.S_mo_190974.S => (f c2).val) h
  simp only [conj_val] at h1 h2
  have hs : s.val = w := rigid s.val h1 h2
  have hsign : sign s.val = 1 := mem_alternatingGroup.mp s.property
  rw [hs, w, sign_swap (by decide)] at hsign
  revert hsign
  decide

end OMA.Disproof190974

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_190974.main) := by
  intro h
  have hord : orderOf (OMA.S_mo_190974.conj OMA.Disproof190974.w) = 2 :=
    orderOf_eq_prime OMA.Disproof190974.w_sq OMA.Disproof190974.w_ne_one
  rcases h _ hord with ⟨s, hs⟩ | hf | h1
  · exact OMA.Disproof190974.w_not_inner s hs
  · exact OMA.Disproof190974.w_ne_field hf
  · exact OMA.Disproof190974.w_ne_one h1
