import OMAStatements.S_mo_266935

open OMA.S_mo_266935
open Matrix MeasureTheory
open scoped ComplexConjugate

namespace OMAPT

variable {n : ℕ}

noncomputable def change (n : ℕ) : Mat n :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then 5/4 else if j = 1 then 3*Complex.I/4 else 0
    else if i = 1 then
      if j = 0 then -3*Complex.I/4 else if j = 1 then 5/4 else 0
    else if i = j then 1 else 0

noncomputable def adjust (n : ℕ) : Mat n :=
  Matrix.diagonal (fun i => if i = 1 then Complex.I else 1)

noncomputable def basis (n : ℕ) : Mat n :=
  change n * adjust n

noncomputable def build (x : Levels n) : Mat n :=
  change n * OMA.S_mo_266935.diag x * (change n)ᵀ

noncomputable def read (H : Mat n) : Levels n := fun i =>
  (((change n)ᵀ * H * change n) i i).re

theorem orth_inv (n : ℕ) : (change n)ᵀ * change n = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  cases i using Fin.cases
  case' succ i => cases i using Fin.cases
  all_goals
    cases j using Fin.cases
    case' succ j => cases j using Fin.cases
  all_goals simp [change, Matrix.one_apply, Fin.succ_succ_ne_one, eq_comm]
  all_goals ring_nf <;> norm_num [Complex.I_sq]

theorem orth_unit (n : ℕ) : IsUnit (basis n) := by
  unfold basis
  refine IsUnit.mul (isUnit_iff_exists_inv'.mpr ⟨_, orth_inv n⟩) ?_
  rw [adjust, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  split <;> simp [isUnit_iff_ne_zero]

lemma symmetry_map_mul (A B : Mat n) :
    (A * B).map star = A.map star * B.map star :=
  Matrix.map_mul (L := A) (M := B) (f := conj)

lemma symmetry_change (n : ℕ) :
    parity n * (change n).map star = change n * parity n := by
  apply Matrix.ext
  intro i j
  rw [parity, diagonal_mul, mul_diagonal, Matrix.map_apply, Complex.star_def]
  simp only [change, Matrix.of_apply]
  split_ifs <;> simp_all [Complex.conj_ofNat, neg_div]

lemma symmetry_transpose (n : ℕ) :
    parity n * (change n)ᵀ.map star = (change n)ᵀ * parity n := by
  have hp : (parity n)ᴴ = parity n := by
    rw [parity, diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : i = 1 <;> simp [hi]
  have h := congrArg Matrix.conjTranspose (symmetry_change n).symm
  rw [conjTranspose_mul, conjTranspose_mul, hp, ← transpose_conjTranspose (change n),
    conjTranspose_conjTranspose] at h
  exact h

lemma symmetry_mul {A B : Mat n}
    (hA : parity n * A.map star = A * parity n)
    (hB : parity n * B.map star = B * parity n) :
    parity n * (A * B).map star = A * B * parity n := by
  rw [symmetry_map_mul, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, Matrix.mul_assoc]

theorem symmetry_basis (n : ℕ) : parity n * (basis n).map star = basis n := by
  have ha : parity n * (adjust n).map star = adjust n := by
    rw [parity, adjust, map_diagonal_star, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i = 1 <;> simp [hi]
  rw [basis, symmetry_map_mul, ← Matrix.mul_assoc, symmetry_change, Matrix.mul_assoc, ha]

theorem symmetry_build (x : Levels n) :
    (build x).IsSymm ∧ parity n * (build x).map star = build x * parity n := by
  constructor
  · simp only [IsSymm, build, OMA.S_mo_266935.diag, transpose_mul, transpose_transpose,
      diagonal_transpose, Matrix.mul_assoc]
  · refine symmetry_mul (symmetry_mul (symmetry_change n) ?_) (symmetry_transpose n)
    rw [parity, OMA.S_mo_266935.diag, map_diagonal_star, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 1
    funext i
    simp [mul_comm]

lemma nonherm_im (x : Levels n) :
    (build x 0 1).im = 15 / 16 * (x 1 - x 0) := by
  rw [build, OMA.S_mo_266935.diag, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  norm_num [Matrix.mul_diagonal, change, Fin.succ_succ_ne_one, Complex.mul_re, Complex.mul_im]
  ring

theorem nonherm (x : Levels n) (hx : StrictMono x) : ¬ (build x).IsHermitian := by
  intro hh
  have hs : (build x).IsSymm := by
    simp only [Matrix.IsSymm, build, OMA.S_mo_266935.diag, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have h := hh.apply 0 1
  rw [hs.apply 0 1, Complex.star_def] at h
  have hi := congrArg Complex.im h
  rw [Complex.conj_im, nonherm_im] at hi
  linarith only [hi, hx (show (0 : Idx n) < 1 from Fin.zero_lt_one)]

theorem spectral_diag (x : Levels n) :
    read (build x) = x ∧
    build x * basis n = basis n * OMA.S_mo_266935.diag x ∧
    (build x).charpoly = (OMA.S_mo_266935.diag x).charpoly := by
  have hmul : build x * change n = change n * OMA.S_mo_266935.diag x := by
    rw [build, Matrix.mul_assoc, orth_inv, Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · funext i
    unfold read
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, orth_inv, Matrix.one_mul,
      OMA.S_mo_266935.diag, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  · have hcomm : Commute (OMA.S_mo_266935.diag x) (adjust n) :=
      Matrix.commute_diagonal _ _
    rw [basis, ← Matrix.mul_assoc, hmul, Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc]
  · rw [build, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, orth_inv, Matrix.one_mul]

theorem spectral_cont (n : ℕ) :
    Continuous (build (n := n)) ∧ Continuous (read (n := n)) := by
  constructor
  · have h : Continuous (fun x : Levels n => fun i => (x i : ℂ)) :=
      continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
    unfold build OMA.S_mo_266935.diag
    exact (continuous_const.matrix_mul h.matrix_diagonal).matrix_mul continuous_const
  · have h : Continuous (fun H : Mat n => (change n)ᵀ * H * change n) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact continuous_pi fun i => Complex.continuous_re.comp (h.matrix_elem i i)

theorem law_transfer
    (f : Levels n → Mat n) (g : Mat n → Levels n) (U : Mat n)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, g (f x) = x ∧
        (f x).IsSymm ∧ parity n * (f x).map star = f x * parity n ∧
        f x * U = U * OMA.S_mo_266935.diag x ∧ (f x).charpoly = (OMA.S_mo_266935.diag x).charpoly ∧
        (StrictMono x → ¬ (f x).IsHermitian)) :
    letI : MeasurableSpace (Mat n) := borel (Mat n)
    ∀ μ : Measure (Levels n), IsProbabilityMeasure μ →
        (∀ᵐ x ∂μ, StrictMono x) →
        (∀ᵐ H ∂(μ.map f), StrictMono (g H) ∧ ¬ H.IsHermitian ∧
          H.IsSymm ∧ parity n * H.map star = H * parity n ∧ H * U = U * OMA.S_mo_266935.diag (g H)) ∧
        (μ.map f).map g = μ ∧
        (μ.map f).map (fun H => gaps (g H)) = μ.map gaps := by
  let : MeasurableSpace (Mat n) := borel (Mat n)
  let : BorelSpace (Mat n) := ⟨rfl⟩
  intro μ _ hμ
  have hgf : Function.LeftInverse g f := fun x => (h x).1
  have he : MeasurableEmbedding f := (hgf.isClosedEmbedding hg hf).measurableEmbedding
  have hmap : (μ.map f).map g = μ := by
    rw [Measure.map_map hg.measurable he.measurable, hgf.comp_eq_id, Measure.map_id]
  refine ⟨he.ae_map_iff.mpr ?_, hmap, ?_⟩
  · filter_upwards [hμ] with x hx
    obtain ⟨hread, hs, hp, hu, _, hnh⟩ := h x
    rw [hread]
    exact ⟨hx, hnh hx, hs, hp, hu⟩
  · have hgap : Continuous (gaps (n := n)) :=
      continuous_pi fun i => (continuous_apply i.succ).sub (continuous_apply i.castSucc)
    change (μ.map f).map (gaps ∘ g) = μ.map gaps
    rw [← Measure.map_map hgap.measurable hg.measurable, hmap]

theorem complete_pointwise (x : Levels n) :
    read (build x) = x ∧
    (build x).IsSymm ∧ parity n * (build x).map star = build x * parity n ∧
    build x * basis n = basis n * OMA.S_mo_266935.diag x ∧
    (build x).charpoly = (OMA.S_mo_266935.diag x).charpoly ∧
    (StrictMono x → ¬ (build x).IsHermitian) := by
  obtain ⟨hread, heigen, hchar⟩ := spectral_diag x
  obtain ⟨hsymm, hpt⟩ := symmetry_build x
  exact ⟨hread, hsymm, hpt, heigen, hchar, nonherm x⟩

end OMAPT

open OMAPT

theorem OMA.solution : type_of% @OMA.S_mo_266935.main := by
  intro n
  obtain ⟨hb, hr⟩ := spectral_cont n
  exact ⟨OMAPT.build, OMAPT.read, basis n, hb, hr, orth_unit n, symmetry_basis n,
    complete_pointwise, law_transfer OMAPT.build OMAPT.read (basis n) hb hr complete_pointwise⟩
