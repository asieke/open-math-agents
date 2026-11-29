import OMAStatements.S_mo_503465

namespace DihedralExample
open DihedralGroup OMA.S_mo_503465

abbrev D := DihedralGroup 4
abbrev M := Matrix (Fin 2) (Fin 2) GaussianInt

def J : GaussianInt := ⟨0, 1⟩

-- The two rows list the images of the rotations and the reflections, respectively.
def matrices : D → M
  | r k => ![!![1, 0; 0, 1], !![J, 0; 0, -J], !![-1, 0; 0, -1], !![-J, 0; 0, J]] k
  | sr k => ![!![0, -J; J, 0], !![0, -1; -1, 0], !![0, J; -J, 0], !![0, 1; 1, 0]] k

set_option maxHeartbeats 2000000 in
def integralRep : D →* M where
  toFun := matrices
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def H : Subgroup D where
  carrier := {g | g = 1 ∨ g = sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> decide
  inv_mem' := by rintro a (rfl | rfl) <;> decide

instance : DecidablePred (fun g => g ∈ H) :=
  fun g => inferInstanceAs (Decidable (g = 1 ∨ g = sr 0))

def S : Finset D := Finset.univ.filter fun g => g ∉ H

lemma nonnormal : ¬ H.Normal := by
  intro h
  exact (by decide : (r 1 : D) * sr 0 * (r 1)⁻¹ ∉ H)
    (h.conj_mem (sr 0) (by decide) (r 1))

lemma unitaryInt : ∀ (g : D) (i j : Fin 2),
    matrices g⁻¹ j i = star (matrices g i j) := by decide +kernel

lemma charInt : characterNorm matrices = 8 := by decide +kernel

lemma offDiag : (∑ g ∈ S, matrices g) 0 1 = J := by decide +kernel

abbrev PairIdx := Fin 2 × Fin 2

def entryIndex (i : PairIdx) : Fin 4 :=
  ![![0, 1], ![2, 3]] i.1 i.2

-- Order the tensor coordinates as (0,0), (0,1), (1,0), (1,1).
def T : Matrix PairIdx PairIdx GaussianInt :=
  (!![1, J, J, 3; -J, -3, 1, J; -J, 1, -3, J; 3, -J, -J, 1] :
    Matrix (Fin 4) (Fin 4) GaussianInt).submatrix entryIndex entryIndex

set_option maxHeartbeats 2000000 in
lemma totalInt : total S matrices = T := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma cubicInt : T * T * T = (16 : ℕ) • T := by decide +kernel

def rep : D →* Matrix (Fin 2) (Fin 2) ℂ :=
  GaussianInt.toComplex.mapMatrix.toMonoidHom.comp integralRep

lemma rep_entry (g : D) (i j : Fin 2) :
    rep g i j = GaussianInt.toComplex (matrices g i j) := rfl

lemma unitary (g : D) (i j : Fin 2) : rep g⁻¹ j i = star (rep g i j) := by
  rw [rep_entry, rep_entry, unitaryInt]
  exact GaussianInt.toComplex_star _

lemma charComplex : characterNorm rep = (Fintype.card D : ℂ) := by
  calc
    characterNorm rep = GaussianInt.toComplex (characterNorm matrices) := by
      simp [characterNorm, Matrix.trace, Matrix.diag, rep_entry, map_sum]
    _ = _ := by rw [charInt, DihedralGroup.card, map_ofNat]; norm_num

lemma nonscalar (z : ℂ) : (∑ g ∈ S, rep g) ≠ z • 1 := by
  intro h
  have hJ : GaussianInt.toComplex J = 0 := calc
    GaussianInt.toComplex J = (∑ g ∈ S, rep g) 0 1 := by
      rw [← offDiag]
      simp [Matrix.sum_apply, rep_entry, map_sum]
    _ = 0 := by rw [h]; simp
  exact (by decide : J ≠ 0) (GaussianInt.toComplex_eq_zero.mp hJ)

lemma totalComplex : total S rep = GaussianInt.toComplex.mapMatrix T := by
  rw [← totalInt]
  apply Matrix.ext
  rintro ⟨i, k⟩ ⟨j, l⟩
  simp only [total, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.one_apply,
    Matrix.transpose_apply, rep_entry, map_sum, map_add, map_mul]
  split_ifs <;> simp

lemma cubicComplex :
    total S rep * total S rep * total S rep = (16 : ℕ) • total S rep := by
  rw [totalComplex]
  simpa only [map_mul, map_nsmul] using
    congrArg (GaussianInt.toComplex.mapMatrix (m := PairIdx)) cubicInt

lemma rationalEigenvalue {e : ℂ} {v : PairIdx → ℂ}
    (hv : v ≠ 0) (he : (total S rep).mulVec v = e • v) :
    ∃ q : ℚ, e = (q : ℂ) := by
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have h := congrArg (fun A : Matrix PairIdx PairIdx ℂ => A.mulVec v) cubicComplex
  simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, he, Matrix.mulVec_smul] at h
  have hc := congrFun h k
  simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at hc
  have hz : e * (e - 4) * (e + 4) * v k = 0 := by linear_combination hc
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hk) with h4 | hm4
  · rcases mul_eq_zero.mp h4 with h0 | h4
    · exact ⟨0, by simpa using h0⟩
    · exact ⟨4, by simpa using sub_eq_zero.mp h4⟩
  · exact ⟨-4, by push_cast; linear_combination hm4⟩

end DihedralExample

open DihedralExample DihedralGroup in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503465.main) := by
  intro h
  obtain ⟨e, v, hv, he, hirr⟩ := h D H 2 rep
    ⟨r 1, sr 0, by decide⟩ nonnormal (by decide) unitary charComplex nonscalar
  obtain ⟨q, hq⟩ := rationalEigenvalue hv he
  exact hirr q hq
