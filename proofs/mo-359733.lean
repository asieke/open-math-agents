import OMAStatements.S_mo_359733

namespace OMA.S_mo_359733.Pf
open MonoidAlgebra OMA.S_mo_359733

@[simp] lemma m1x : T.one * T.x = T.x := rfl
@[simp] lemma m1y : T.one * T.y = T.y := rfl
@[simp] lemma mx1 : T.x * T.one = T.x := rfl
@[simp] lemma my1 : T.y * T.one = T.y := rfl
@[simp] lemma mxx : T.x * T.x = T.x := rfl
@[simp] lemma mxy : T.x * T.y = T.x := rfl
@[simp] lemma myx : T.y * T.x = T.y := rfl
@[simp] lemma myy : T.y * T.y = T.y := rfl
@[simp] lemma m11 : T.one * T.one = T.one := rfl
lemma one_eq : (1 : T) = T.one := rfl

lemma decomp {K : Type} [Field K] (f : MonoidAlgebra K T) :
    f = single T.one (f.coeff T.one) + single T.x (f.coeff T.x) + single T.y (f.coeff T.y) := by
  ext t; cases t <;> simp

end OMA.S_mo_359733.Pf

open MonoidAlgebra OMA.S_mo_359733 OMA.S_mo_359733.Pf

theorem OMA.solution : type_of% @OMA.S_mo_359733.main := by
  intro K _
  have hd : ∀ a : MonoidAlgebra K T,
      (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) * a *
        (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) = 0 := by
    intro a
    rw [decomp a]
    simp only [of_apply, sub_mul, mul_sub, add_mul, mul_add, single_mul_single, mx1, my1,
      mxx, mxy, myx, myy]
    ext t; cases t <;> simp
  have hne : MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y ≠ 0 := by
    intro h
    have := congrArg (fun f : MonoidAlgebra K T => f.coeff T.x) h
    simp at this
  refine ⟨?_, hd, hne, ?_⟩
  · refine le_antisymm ?_ bot_le
    intro a ha
    rw [Subalgebra.mem_center_iff] at ha
    have h1 := ha (MonoidAlgebra.of K T T.x)
    have h2 := ha (MonoidAlgebra.of K T T.y)
    rw [decomp a] at h1 h2
    simp only [of_apply, mul_add, add_mul, single_mul_single, m1x, m1y, mx1, my1,
      mxx, mxy, myx, myy, one_mul, mul_one] at h1 h2
    have e1 := congrArg (fun f : MonoidAlgebra K T => f.coeff T.y) h1
    have e2 := congrArg (fun f : MonoidAlgebra K T => f.coeff T.x) h2
    simp at e1 e2
    rw [Algebra.mem_bot]
    refine ⟨a.coeff T.one, ?_⟩
    rw [coe_algebraMap]
    conv_rhs => rw [decomp a]
    simp [← e1, ← e2, one_eq]
  · intro h
    obtain ⟨b, hb⟩ := h (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y)
    exact hne (hb.trans (hd b))
