import OMAStatements.S_mo_331142

open Matrix
open scoped MatrixGroups
open OMA.S_mo_331142

lemma coe_block {k : Type} [Field k] (A : SL(2, k)) :
    ((block A : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) =
      !![A 0 0, 0, A 0 1; 0, 1, 0; A 1 0, 0, A 1 1] := rfl

lemma coe_root {k : Type} [Field k] (x : k) :
    ((root x : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) = !![1, 0, x; 0, 1, 0; 0, 0, 1] := rfl

lemma coe_upper (k : Type) [Field k] :
    ((upper k : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) = !![1, 1, 0; 0, 1, 1; 0, 0, 1] := rfl

lemma blk_mul {k : Type} [Field k] (A B : SL(2, k)) : block (A * B) = block A * block B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_block, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.SpecialLinearGroup.coe_mul]

lemma blk_one {k : Type} [Field k] : block (1 : SL(2, k)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]

lemma root_add {k : Type} [Field k] (x y : k) : root (x + y) = root x * root y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_root, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.SpecialLinearGroup.coe_mul, add_comm]

lemma root_zero {k : Type} [Field k] : root (0 : k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [root]

def ublk {k : Type} [Field k] (x : k) : SL(2, k) :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

lemma coe_ublk {k : Type} [Field k] (x : k) :
    ((ublk x : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) = !![1, x; 0, 1] := rfl

lemma blk_ublk {k : Type} [Field k] (x : k) : block (ublk x) = root x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_block, coe_ublk, coe_root]

lemma upper_root {k : Type} [Field k] (x : k) : upper k * root x = root x * upper k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_upper, coe_root, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.SpecialLinearGroup.coe_mul]

theorem OMA.solution : type_of% @OMA.S_mo_331142.main := by
  intro k _ _
  let i : SL(2, k) →* SL(3, k) :=
    { toFun := block, map_one' := blk_one, map_mul' := blk_mul }
  let u : Multiplicative k →* SL(3, k) :=
    { toFun := fun x => root (Multiplicative.toAdd x), map_one' := root_zero,
      map_mul' := fun x y => root_add _ _ }
  refine ⟨i, u, fun A => rfl, fun x => rfl, ?_, ?_, ?_⟩
  · intro A B h
    have h' : block A = block B := h
    ext a b
    have e := fun p q => congrArg (fun M : SL(3, k) => (M : Matrix (Fin 3) (Fin 3) k) p q) h'
    fin_cases a <;> fin_cases b
    · simpa [coe_block] using e 0 0
    · simpa [coe_block] using e 0 2
    · simpa [coe_block] using e 2 0
    · simpa [coe_block] using e 2 2
  · intro x y h
    have h' : root (Multiplicative.toAdd x) = root (Multiplicative.toAdd y) := h
    have e := congrArg (fun M : SL(3, k) => (M : Matrix (Fin 3) (Fin 3) k) 0 2) h'
    simpa [coe_root] using e
  · intro M
    constructor
    · rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
      have hA' : block A = M := hA
      have hB' : upper k * block B * (upper k)⁻¹ = M := hB
      have h2 : upper k * block B = block A * upper k := by
        rw [hA', ← hB']; group
      have e := fun p q => congrArg (fun M : SL(3, k) => (M : Matrix (Fin 3) (Fin 3) k) p q) h2
      have e00 := e 0 1
      have e20 := e 2 1
      have e22 := e 1 2
      have e33 := e 2 2
      simp [coe_upper, coe_block, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.SpecialLinearGroup.coe_mul] at e00 e20 e22 e33
      refine ⟨Multiplicative.ofAdd (A 0 1), ?_⟩
      show root (A 0 1) = M
      rw [← hA']
      ext p q
      fin_cases p <;> fin_cases q <;> simp [coe_block, coe_root] <;> first | exact e00 | exact e20 | rw [← e33, e22]
    · rintro ⟨x, rfl⟩
      refine ⟨⟨ublk (Multiplicative.toAdd x), blk_ublk _⟩, ⟨ublk (Multiplicative.toAdd x), ?_⟩⟩
      show upper k * block (ublk _) * (upper k)⁻¹ = root _
      rw [blk_ublk, upper_root]; group
