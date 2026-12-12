import OMAStatements.S_mo_269090

/-!
# A six-vector test for primitive root-free sections

Source https://mathoverflow.net/questions/269090

We use classical complementary determinants for unimodular lattices
and the shortest-first idea of Korkine–Zolotarev reduction. Both are
proved below, using integral block operations throughout. This gives
a test in the dual lattice, with an explicit product budget and a
single modulus for detecting primitivity. The root test is joint
coverage by six vectors, so no search through bases of rank 18 is needed.

For context, the rank-six complement viewpoint also occurs for specific
frame lattices in Braun et al., Tadpoles and Gauge Symmetries, arXiv:2304.06751.
Here the input is any one Niemeier lattice and no complement is prescribed.
-/

namespace SixTest
open Matrix OMA.S_mo_269090
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem symm_int {Q : Matrix I I ℤ} (h : Q.PosDef) : Qᵀ = Q := by
  simpa only [IsHermitian,conjTranspose_eq_transpose_of_trivial] using h.isHermitian

theorem cong_pos {Q : Matrix I I ℤ} (h : Q.PosDef) {U : Matrix J I ℤ}
    (hu : Function.Injective (fun v => v ᵥ* U)) : (U * Q * Uᵀ).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.mul_mul_conjTranspose_same hu

theorem exchange {Q : Matrix I I ℤ} (h : Q.PosDef) (a b : I → ℤ) :
    a ⬝ᵥ Q *ᵥ b = b ⬝ᵥ Q *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, symm_int h, dotProduct_comm]

variable {G H : Gram}

theorem unimod (hG : Niemeier G) : IsUnit G.det := hG.unimodular ▸ isUnit_one

theorem dual (hG : Niemeier G) : G⁻¹.PosDef := by
  have h : IsUnit G⁻¹ := isUnit_nonsing_inv_iff.mpr
    ((isUnit_iff_isUnit_det G).mpr (unimod hG))
  have h' := cong_pos hG.positive (vecMul_injective_of_isUnit h)
  rwa [nonsing_inv_mul G (unimod hG),one_mul,transpose_nonsing_inv,symm_int hG.positive] at h'

theorem dual_even (hG : Niemeier G) (x : N → ℤ) : 2 ∣ q G⁻¹ x := by
  have he := hG.even (G⁻¹ *ᵥ x)
  unfold q at he ⊢
  rwa [mulVec_mulVec,mul_nonsing_inv G (unimod hG),one_mulVec,dotProduct_comm] at he

theorem coord {x : N → ℤ} (hG : G.PosDef) (hH : H.PosDef) (he : G*H=1) (i : N) :
    (x i)^2 ≤ q G x * H i i := by
  let y := H *ᵥ Pi.single i 1
  have gy : G *ᵥ y = Pi.single i 1 := by rw [show y = _ from rfl,mulVec_mulVec,he,one_mulVec]
  have hy : y i = H i i := by simp [y,col_def]
  have hk : y ⬝ᵥ G *ᵥ x = x i := by rw [exchange hG,gy,dotProduct_single,mul_one]
  have hb := hG.posSemidef.dotProduct_mulVec_nonneg ((H i i) • x - (x i) • y)
  simp only [star_trivial,mulVec_sub,mulVec_smul,gy,sub_dotProduct,smul_dotProduct,
    dotProduct_sub,dotProduct_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    dotProduct_single,hy,hk] at hb
  apply (mul_le_mul_iff_right₀ (hH.diag_pos (i := i))).mp
  unfold q
  nlinarith only [hb]

theorem in_box {x : N → ℤ} {b : ℤ} (hG : G.PosDef) (hH : H.PosDef) (he : G*H=1)
    (hx : q G x ≤ b) : x ∈ box H b := by
  have h (i : N) : |x i| ≤ (Nat.sqrt (b*H i i).toNat:ℤ) := by
    have h₁ := (coord (x := x) hG hH he i).trans
      (mul_le_mul_of_nonneg_right hx (hH.diag_pos.le))
    have h₂ := (sq_nonneg (x i)).trans h₁
    rw [← Int.natCast_natAbs, Int.ofNat_le, Nat.le_sqrt, Int.le_toNat h₂]
    rw [← sq,Int.natCast_pow,Int.natAbs_sq]
    exact h₁
  exact Finset.mem_Icc.mpr ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩

theorem roots_iff (hG : Niemeier G) (v : N → ℤ) :
    v ∈ roots G ↔ q G v = 2 := by
  rw [roots,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨in_box hG.positive (dual hG)
    (mul_nonsing_inv G (unimod hG)) h.le,h⟩⟩

omit [Fintype J] in
theorem gram_entry (R : Matrix J N ℤ) (i : J) :
    (R * G * Rᵀ) i i = q G (R i) := by
  unfold q
  rw [dotProduct_mulVec]
  rfl

end

/-! ## From one finite congruence to a primitive kernel -/

noncomputable section

variable {G : Gram} {d : ℕ} {R : Matrix Cd N ℤ} {Y : Matrix N Cd ℤ}

theorem reduce_mod (hd : 0 < d) (hr : R*Y=1) : lifts R d := by
  intro j
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  let c (k : N) := Y k j % d
  let w (k : N) := Y k j / d
  have h₁ (k : N) : 0 ≤ c k := Int.emod_nonneg _ hd'.ne'
  have h₂ (k : N) : c k < d := Int.emod_lt_of_pos _ hd'
  let u (k : N) : Fin d := ⟨(c k).toNat,by have := h₂ k; omega⟩
  have he : (fun k => ((u k).val:ℤ)) = Y.col j - (d:ℤ) • w := by
    funext k
    change ((c k).toNat:ℤ) = Y k j - (d:ℤ) * w k
    rw [Int.toNat_of_nonneg (h₁ k),eq_sub_iff_add_eq]
    exact Int.emod_add_mul_ediv _ _
  refine ⟨u,fun i => ?_⟩
  rw [he,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have e : (R *ᵥ Y.col j) i = (1 : Matrix Cd Cd ℤ) i j := congrArg (fun A => A i j) hr
  rw [e]
  exact ⟨-(R *ᵥ w) i,by ring⟩

theorem integral_right (h : (R * G⁻¹ * Rᵀ).det = (d:ℤ)) (hl : lifts R d) :
    ∃ Y : Matrix N Cd ℤ, R*Y=1 := by
  let M := R * G⁻¹ * Rᵀ
  let A := G⁻¹ * Rᵀ * M.adjugate
  have ha : R*A = (d:ℤ) • (1 : Matrix Cd Cd ℤ) := by
    unfold A
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
    change M * M.adjugate = _
    rw [mul_adjugate]
    exact congrArg (fun a : ℤ => a • (1 : Matrix Cd Cd ℤ)) h
  have column (j : Cd) : ∃ v, ∀ i, (R *ᵥ v) i = (1 : Matrix Cd Cd ℤ) i j := by
    obtain ⟨c,hc⟩ := hl j
    choose w hw using hc
    refine ⟨(fun k => ((c k).val:ℤ)) - A *ᵥ w,fun i => ?_⟩
    rw [mulVec_sub,mulVec_mulVec,ha,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm,← hw i,sub_add_cancel])
  choose v hv using column
  refine ⟨Matrix.of (fun i j => v j i),?_⟩
  ext i j
  exact hv j i

theorem extend_ker (hr : R * Y = 1) :
    ∃ W : Matrix N Wd ℤ, IsUnit (fromCols W Y).det ∧ R*W=0 := by
  let K := LinearMap.ker R.mulVecLin
  have hs : Function.Surjective R.mulVecLin :=
    mulVec_surjective_iff_exists_right_inverse.mpr ⟨Y,hr⟩
  have hK : Module.finrank ℤ K = 18 := by
    have he := (R.mulVecLin.quotKerEquivOfSurjective hs).finrank_eq
    have hu := K.finrank_quotient_add_finrank
    unfold K at hu ⊢
    rw [he,Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at hu
    simp only [N,Cd,Wd,Fintype.card_sum,Fintype.card_fin] at hu
    exact Nat.add_left_cancel (hu.trans (Nat.add_comm 18 6))
  let b : Module.Basis Wd ℤ K := (Module.finBasis ℤ K).reindex (finCongr hK)
  let f : (Wd → ℤ) →ₗ[ℤ] (N → ℤ) := K.subtype.comp b.equivFun.symm.toLinearMap
  let W := LinearMap.toMatrix' f
  have hw (x : Wd → ℤ) : W *ᵥ x = (b.equivFun.symm x).val :=
    LinearMap.toMatrix'_mulVec f x
  refine ⟨W,(isUnit_iff_isUnit_det _).mp (mulVec_surjective_iff_isUnit.mp ?_),?_⟩
  · intro v
    let z := v - Y *ᵥ R *ᵥ v
    have hz : z ∈ K := by
      change R *ᵥ (v - Y *ᵥ R *ᵥ v) = 0
      rw [mulVec_sub,mulVec_mulVec,hr,one_mulVec,sub_self]
    let x := b.equivFun ⟨z,hz⟩
    refine ⟨Sum.elim x (R *ᵥ v),?_⟩
    rw [fromCols_mulVec]
    change W *ᵥ x + Y *ᵥ R *ᵥ v = v
    rw [hw]
    simp only [x,LinearEquiv.symm_apply_apply,z,sub_add_cancel]
  · apply mulVec_injective
    funext x
    rw [← mulVec_mulVec,hw,zero_mulVec]
    exact (b.equivFun.symm x).property

end

/-! ## Complementary determinants and the root test -/

noncomputable section

variable {G : Gram} {W : Matrix N Wd ℤ} {Y : Matrix N Cd ℤ} {R : Matrix Cd N ℤ}

theorem annihilator (hu : IsUnit (fromCols W Y).det) :
    ∃ R : Matrix Cd N ℤ, R * W = 0 ∧ R * Y = 1 := by
  let B := fromCols W Y
  let S : Matrix Cd N ℤ := fromCols 0 1
  have e : (S * B⁻¹) * B = S := by
    rw [Matrix.mul_assoc,nonsing_inv_mul B hu,Matrix.mul_one]
  refine ⟨S * B⁻¹,?_,?_⟩
  · ext i j
    exact congrArg (fun A => A i (Sum.inl j)) e
  · ext i j
    exact congrArg (fun A => A i (Sum.inr j)) e

theorem split (hu : IsUnit (fromCols W Y).det) (hz : R * W = 0) (hr : R * Y = 1) :
    ∃ A : Matrix Wd N ℤ, W*A + Y*R = 1 := by
  let B := fromCols W Y
  let P : Matrix Wd N ℤ := fromCols 1 0
  let S : Matrix Cd N ℤ := fromCols 0 1
  have e : R * B = S := by simp only [B,mul_fromCols,hz,hr,S]
  have de : W * P + Y * S = B := by
    rw [← fromCols_mul_fromRows]
    have eq : fromRows P S = 1 := fromBlocks_one
    rw [eq,Matrix.mul_one]
  refine ⟨P * B⁻¹,?_⟩
  have er : S * B⁻¹ = R := by rw [← e,Matrix.mul_assoc,mul_nonsing_inv B hu,Matrix.mul_one]
  rw [← er,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.add_mul,de,mul_nonsing_inv B hu]

theorem complementary (hG : Niemeier G) (hu : IsUnit (fromCols W Y).det)
    (hz : R * W = 0) (hr : R * Y = 1) :
    (Wᵀ * G * W).det = (R * G⁻¹ * Rᵀ).det := by
  let B := fromCols W Y
  let Z := G⁻¹ * Rᵀ
  obtain ⟨A,ha⟩ := split hu hz hr
  have he : fromCols W Z = B * fromBlocks 1 (A*Z) 0 (R*Z) := by
    unfold B
    rw [fromCols_mul_fromBlocks,Matrix.mul_one,Matrix.mul_zero,add_zero,
      ← Matrix.mul_assoc W A Z,← Matrix.mul_assoc Y R Z,← Matrix.add_mul,ha,Matrix.one_mul]
  have hw : Wᵀ * G * Z = 0 := by
    rw [Matrix.mul_assoc,show G * Z = Rᵀ by
      unfold Z; rw [← Matrix.mul_assoc,mul_nonsing_inv G (unimod hG),Matrix.one_mul],
      ← transpose_mul,hz,transpose_zero]
  have hy : Yᵀ * G * Z = 1 := by
    rw [Matrix.mul_assoc,show G * Z = Rᵀ by
      unfold Z; rw [← Matrix.mul_assoc,mul_nonsing_inv G (unimod hG),Matrix.one_mul],
      ← transpose_mul,hr,transpose_one]
  have ht : (Bᵀ * G * fromCols W Z).det = (Wᵀ * G * W).det := by
    unfold B
    rw [transpose_fromCols,fromRows_mul,fromRows_mul_fromCols,hw,hy,
      det_fromBlocks_zero₁₂,det_one,mul_one]
  have hb : B.det * B.det = 1 := by
    rcases Int.isUnit_iff.mp (show IsUnit B.det from hu) with h|h <;> rw [h] <;> norm_num
  rw [← ht,he,det_mul,det_mul,det_transpose,hG.unimodular,det_mul,det_fromBlocks_zero₂₁,
    det_one,mul_one,one_mul,← mul_assoc,hb,one_mul]
  rw [Matrix.mul_assoc]

theorem detects (hG : Niemeier G) (hu : IsUnit (fromCols W Y).det)
    (hz : R * W = 0) (hr : R * Y = 1) :
    (∀ v ∈ roots G, R *ᵥ v ≠ 0) ↔ (∀ x : Wd → ℤ, q G (W *ᵥ x) ≠ 2) := by
  constructor
  · intro h x hx
    apply h _ ((roots_iff hG _).mpr hx)
    rw [mulVec_mulVec,hz,zero_mulVec]
  · intro h v hv he
    obtain ⟨A,ha⟩ := split hu hz hr
    have e : W *ᵥ A *ᵥ v = v := by
      rw [mulVec_mulVec,eq_sub_iff_add_eq.mpr ha, sub_mulVec,one_mulVec,
        ← mulVec_mulVec,he,mulVec_zero,sub_zero]
    exact h (A *ᵥ v) (e.symm ▸ (roots_iff hG _).mp hv)

end

/-! ## Integral projection -/

noncomputable section

abbrev Mat (I : Type) := Matrix I I ℤ
abbrev Col (I : Type) := Matrix I Unit ℤ

variable {I : Type} [Fintype I] [DecidableEq I]

def cg (Q U : Mat I) := U * Q * Uᵀ

omit [DecidableEq I] in
theorem cg_mul (Q U V : Mat I) : cg (cg Q U) V = cg Q (V*U) := by
  simp only [cg,transpose_mul,Matrix.mul_assoc]

theorem cg_det (Q : Mat I) {U : Mat I} (hu : IsUnit U) : (cg Q U).det = Q.det := by
  rw [cg,det_mul,det_mul,det_transpose]
  rcases Int.isUnit_iff.mp ((isUnit_iff_isUnit_det U).mp hu) with h|h <;> rw [h] <;> ring

theorem cg_pos {Q U : Mat I} (hq : Q.PosDef) (hu : IsUnit U) :
    (cg Q U).PosDef := cong_pos hq (vecMul_injective_of_isUnit hu)

def bordered (a : ℤ) (B : Col I) (D : Mat I) : Mat (Unit ⊕ I) :=
  fromBlocks (a • 1) Bᵀ B D

def lower (C : Col I) (V : Mat I) : Mat (Unit ⊕ I) := fromBlocks 1 0 C V

theorem lower_det (C : Col I) (V : Mat I) : (lower C V).det = V.det := by
  rw [lower,det_fromBlocks_zero₁₂,det_one,one_mul]

theorem lower_unit (C : Col I) {V : Mat I} (hv : IsUnit V) : IsUnit (lower C V) := by
  rw [isUnit_iff_isUnit_det,lower_det]
  exact (isUnit_iff_isUnit_det V).mp hv

def sch (a : ℤ) (B : Col I) (D : Mat I) : Mat I := a • D - B * Bᵀ

def tailForm (a : ℤ) (B : Col I) (D : Mat I) (C : Col I) (V : Mat I) :=
  (a • C + V*B) * Cᵀ + (C*Bᵀ + V*D) * Vᵀ

omit [DecidableEq I] in
theorem transform (a : ℤ) (B : Col I) (D : Mat I) (C : Col I) (V : Mat I) :
    cg (bordered a B D) (lower C V) =
      bordered a (a • C + V*B) (tailForm a B D C V) := by
  simp only [cg,bordered,lower,tailForm,fromBlocks_transpose,fromBlocks_multiply,
    transpose_one,transpose_zero,Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
    add_zero,Matrix.smul_mul,Matrix.mul_smul,transpose_add,transpose_smul,transpose_mul]

omit [DecidableEq I] in
theorem project_transform (a : ℤ) (B : Col I) (D : Mat I) (C : Col I) (V : Mat I) :
    sch a (a • C + V*B) (tailForm a B D C V) = cg (sch a B D) V := by
  simp only [sch,tailForm,cg,transpose_add,transpose_smul,transpose_mul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_assoc,smul_add]
  abel

theorem project (a : ℤ) (B : Col I) (D : Mat I) :
    cg (bordered a B D) (lower (-B) (a • 1)) =
      bordered a 0 (a • sch a B D) := by
  rw [transform]
  simp only [tailForm,sch,Matrix.smul_mul,Matrix.one_mul,smul_neg,neg_add_cancel,
    Matrix.zero_mul,zero_add,Matrix.neg_mul,transpose_smul,transpose_one,
    Matrix.mul_smul,Matrix.mul_one,sub_eq_add_neg]
  rw [add_comm (-(B * Bᵀ))]

theorem projection_data {a : ℤ} {B : Col I} {D : Mat I}
    (h : (bordered a B D).PosDef) (ha : 0 < a) :
    (a • sch a B D).PosDef ∧
    a * (a • sch a B D).det = (a^2)^Fintype.card I * (bordered a B D).det := by
  let T := lower (-B) (a • 1)
  have ht : T.det = a ^ Fintype.card I := by rw [show T = _ from rfl,lower_det,det_smul,det_one,mul_one]
  have hi : Function.Injective (fun v => v ᵥ* T) := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply Matrix.eq_zero_of_vecMul_eq_zero (M := T) (by rw [ht]; positivity)
    rw [sub_vecMul,sub_eq_zero]
    exact hxy
  have he : T * bordered a B D * Tᵀ = fromBlocks (a • (1 : Mat Unit)) 0 0 (a • sch a B D) := by
    rw [show T * bordered a B D * Tᵀ = cg (bordered a B D) (lower (-B) (a • 1)) from rfl,
      project,bordered,transpose_zero]
  constructor
  · have hp := cong_pos h hi
    rw [he] at hp
    exact hp.submatrix (Sum.inr_injective)
  · have hd := congrArg Matrix.det he
    rw [det_mul,det_mul,det_transpose,ht,det_fromBlocks_zero₂₁,det_smul,det_one,
      Fintype.card_unit,pow_one,mul_one] at hd
    rw [← hd,← pow_mul,mul_comm 2,pow_mul]
    ring

end

/-! ## A shortest pivot and centered lifts -/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem move_row {U : Mat I} (hu : IsUnit U) (e : Equiv.Perm I) :
    IsUnit (U.submatrix e id) := by
  apply mulVec_surjective_iff_isUnit.mp
  intro v
  obtain ⟨w,hw⟩ := mulVec_surjective_iff_isUnit.mpr hu (v ∘ e.symm)
  refine ⟨w,?_⟩
  change (U *ᵥ w) ∘ e = v
  rw [hw]
  funext i
  simp

theorem pivot {Q : Mat I} (hq : Q.PosDef) (i : I) :
    ∃ U : Mat I, IsUnit U ∧
      ∀ V : Mat I, IsUnit V → ∀ j, (cg Q U) i i ≤ (cg (cg Q U) V) j j := by
  let P (a : ℤ) := ∃ U : Mat I, IsUnit U ∧ ∃ j, (cg Q U) j j = a
  have hb : ∃ b, ∀ a : ℤ, P a → b ≤ a := by
    refine ⟨0,?_⟩
    rintro a ⟨U,hu,j,rfl⟩
    exact (cg_pos hq hu).diag_pos.le
  obtain ⟨a,⟨U,hu,j,rfl⟩,hm⟩ := Int.exists_least_of_bdd (P := P) hb
    ⟨_,1,isUnit_one,i,rfl⟩
  let e := Equiv.swap i j
  let W := U.submatrix e id
  have hw : IsUnit W := move_row hu e
  refine ⟨W,hw,fun V hv l => ?_⟩
  rw [cg_mul]
  have he : (cg Q W) i i = (cg Q U) (e i) (e i) := rfl
  rw [he,show e i = j from Equiv.swap_apply_left i j]
  exact hm _ ⟨V*W,hv.mul hw,l,rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem blocks {Q : Mat (Unit ⊕ I)} (hq : Q.PosDef) :
    Q = bordered (Q (.inl ()) (.inl ())) Q.toBlocks₂₁ Q.toBlocks₂₂ := by
  have h := symm_int hq
  ext (i|i) (j|j)
  · cases i
    cases j
    simp only [bordered,fromBlocks_apply₁₁,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one]
  · exact (congrArg (fun M => M (.inl i) (.inr j)) h).symm
  · rfl
  · rfl

theorem border_start {Q : Mat (Unit ⊕ I)} (hq : Q.PosDef) :
    ∃ (U : Mat (Unit ⊕ I)) (a : ℤ) (B : Col I) (D : Mat I),
      IsUnit U ∧ 0 < a ∧ cg Q U = bordered a B D ∧
      ∀ V : Mat (Unit ⊕ I), IsUnit V → ∀ j, a ≤ (cg (cg Q U) V) j j := by
  obtain ⟨U,hu,hm⟩ := pivot hq (.inl ())
  have h := cg_pos hq hu
  exact ⟨U,_,_,_,hu,h.diag_pos,blocks h,hm⟩

theorem center_int {a : ℤ} (ha : 0 < a) (b : ℤ) : ∃ c : ℤ, 4*(a*c+b)^2 ≤ a^2 := by
  let m := b / a
  let r := b % a
  have hr : 0 ≤ r := Int.emod_nonneg _ ha.ne'
  have hl : r < a := Int.emod_lt_of_pos _ ha
  have he : r + a*m = b := Int.emod_add_mul_ediv _ _
  by_cases h : 2*r ≤ a
  · refine ⟨-m,?_⟩
    rw [show a * -m + b = r by linarith]
    nlinarith
  · refine ⟨-m-1,?_⟩
    rw [show a * (-m-1) + b = r - a by linarith]
    nlinarith

omit [Fintype I] [DecidableEq I] in
theorem bound_one {a : ℤ} {B : Col I} {D : Mat I} (ha : 0 < a) (i : I)
    (h : a ≤ D i i) (hb : 4*(B i ())^2 ≤ a^2) :
    (3*a^2) * D i i ≤ 4 * (a • sch a B D) i i := by
  have hd : (B * Bᵀ) i i = (B i ())^2 := by simp [mul_apply,sq]
  simp only [sch,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,hd]
  have hi : 4*(B i ())^2 ≤ a * D i i := hb.trans (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left hi ha.le]

end

/-! ## The product-of-lengths estimate -/

noncomputable section

def Good (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) : Prop :=
  ∀ Q : Mat I, Q.PosDef → ∃ U : Mat I, IsUnit U ∧
    3^k * (∏ i, (cg Q U) i i) ≤ 4^k * Q.det

theorem single_good : Good Unit 0 := by
  intro Q _
  refine ⟨1,isUnit_one,?_⟩
  simp [cg,det_unique]

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem bound_prod {a : ℤ} {B : Col I} {D : Mat I} (ha : 0 < a)
    (h : ∀ i, a ≤ D i i) (hb : ∀ i, 4*(B i ())^2 ≤ a^2) :
    (3*a^2)^Fintype.card I * (∏ i, D i i) ≤
      4^Fintype.card I * (∏ i, (a • sch a B D) i i) := by
  have he := Finset.prod_le_prod (s := Finset.univ)
    (f := fun i => (3*a^2)*D i i) (g := fun i => 4 * (a • sch a B D) i i)
    (fun i _ => mul_nonneg (by positivity) (ha.le.trans (h i)))
    (fun i _ => bound_one ha i (h i) (hb i))
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,mul_pow] using he

theorem combine {n k : ℕ} {a p r D E : ℤ} (ha : 0 < a)
    (h₁ : (3*a^2)^n * p ≤ 4^n * r) (h₂ : 3^k * r ≤ 4^k * E)
    (he : a * E = (a^2)^n * D) : 3^(k+n) * (a*p) ≤ 4^(k+n) * D := by
  apply (mul_le_mul_iff_right₀ (show 0 < (a^2)^n by positivity)).mp
  calc
    _ = 3^k*a * ((3*a^2)^n*p) := by rw [pow_add,mul_pow]; ring
    _ ≤ 3^k*a * (4^n*r) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = a*4^n * (3^k*r) := by ring
    _ ≤ a*4^n * (4^k*E) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = (a*E)*4^(k+n) := by rw [pow_add]; ring
    _ = _ := by rw [he]; ring

theorem good_more {k : ℕ} (ih : Good I k) : Good (Unit ⊕ I) (k + Fintype.card I) := by
  intro Q hq
  obtain ⟨U,a,B,D,hu,ha,he,hm⟩ := border_start hq
  have hp : (bordered a B D).PosDef := he ▸ cg_pos hq hu
  obtain ⟨hs,hd⟩ := projection_data hp ha
  obtain ⟨V,hv,hbound⟩ := ih _ hs
  choose c hc using (fun i : I => center_int ha ((V*B) i ()))
  let C : Col I := Matrix.of (fun i _ => c i)
  let L := lower C V
  let B' := a • C + V*B
  let D' := tailForm a B D C V
  have hl : IsUnit L := lower_unit C hv
  have he' : cg (cg Q U) L = bordered a B' D' := by rw [he]; exact transform a B D C V
  have hmin (i : I) : a ≤ D' i i := by
    have h := hm L hl (.inr i)
    rw [he'] at h
    exact h
  have hc' (i : I) : 4 * (B' i ())^2 ≤ a^2 := hc i
  have hbp := bound_prod ha hmin hc'
  have hsc : a • sch a B' D' = cg (a • sch a B D) V := by
    unfold B' D'
    rw [project_transform]
    simp only [cg,Matrix.smul_mul,Matrix.mul_smul]
  rw [hsc] at hbp
  rw [← he,cg_det Q hu] at hd
  refine ⟨L*U,hl.mul hu,?_⟩
  rw [← cg_mul,he',Fintype.prod_sum_type,Fintype.prod_unique]
  have he₁ : bordered a B' D' (.inl default) (.inl default) = a := by
    simp only [bordered,fromBlocks_apply₁₁,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one]
  rw [he₁]
  exact combine ha hbp hbound hd

end

/-! ## Specialization to the six dual vectors -/

noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem good_equiv {k : ℕ} (h : Good I k) (e : I ≃ J) : Good J k := by
  intro Q hq
  obtain ⟨U,hu,he⟩ := h _ (hq.submatrix e.injective)
  refine ⟨U.submatrix e.symm e.symm,?_,?_⟩
  · rw [isUnit_iff_isUnit_det,det_submatrix_equiv_self]
    exact (isUnit_iff_isUnit_det _).mp hu
  · have hh : cg Q (U.submatrix e.symm e.symm) =
        (cg (Q.submatrix e e) U).submatrix e.symm e.symm := by
      unfold cg
      rw [submatrix_mul _ _ _ e.symm _ e.symm.bijective,
        submatrix_mul _ _ _ e.symm _ e.symm.bijective,submatrix_submatrix]
      simp only [Equiv.self_comp_symm,submatrix_id_id,transpose_submatrix]
    rw [hh]
    rw [det_submatrix_equiv_self] at he
    rw [← Equiv.prod_comp e.symm (fun i => cg (Q.submatrix e e) U i i)] at he
    exact he

theorem six_good : Good Cd 15 := by
  have h := good_more (good_more (good_more (good_more (good_more single_good))))
  norm_num only [Fintype.card_sum,Fintype.card_unit] at h
  exact good_equiv h (Fintype.equivOfCardEq (by simp [Cd]))

theorem right_inj {R : Matrix Cd N ℤ} {Y : Matrix N Cd ℤ} (hr : R*Y=1) :
    Function.Injective (fun v => v ᵥ* R) := by
  intro u v he
  have e := congrArg (fun w => w ᵥ* Y) he
  simpa only [vecMul_vecMul,hr,vecMul_one] using e

theorem change_rows {G : Gram} (hG : Niemeier G)
    {R : Matrix Cd N ℤ} {Y : Matrix N Cd ℤ} (hr : R*Y=1) :
    ∃ U : Mat Cd, IsUnit U ∧
      ((U*R) * G⁻¹ * (U*R)ᵀ).det = (R * G⁻¹ * Rᵀ).det ∧
      3^15 * (∏ i, q G⁻¹ ((U*R) i)) ≤ 4^15 * (R * G⁻¹ * Rᵀ).det := by
  obtain ⟨U,hu,h⟩ := six_good _ (cong_pos (dual hG) (right_inj hr))
  have he : cg (R * G⁻¹ * Rᵀ) U = U*R * G⁻¹ * (U*R)ᵀ := by
    simp only [cg,transpose_mul,Matrix.mul_assoc]
  refine ⟨U,hu,by rw [← he,cg_det _ hu],?_⟩
  simpa only [he,gram_entry] using h

theorem right_pos {G : Gram} (hG : Niemeier G)
    {R : Matrix Cd N ℤ} {Y : Matrix N Cd ℤ} (hr : R*Y=1) (i : Cd) : 2 ≤ q G⁻¹ (R i) := by
  have h := (cong_pos (dual hG) (right_inj hr)).diag_pos (i := i)
  rw [gram_entry] at h
  have := dual_even hG (R i)
  omega

theorem row_cap {f : Cd → ℤ} (h : ∀ i, 2 ≤ f i) {d : ℕ}
    (hb : 3^15 * (∏ i, f i) ≤ (4:ℤ)^15 * d) (i : Cd) :
    f i ≤ ((4:ℤ)^15 * d) / (3^15 * 2^5) := by
  have he : (2:ℤ)^5 ≤ ∏ j ∈ Finset.univ.erase i, f j := by
    have e := Finset.prod_le_prod (s := Finset.univ.erase i) (f := fun _ => (2:ℤ))
      (g := f) (fun _ _ => by decide) (fun j _ => h j)
    simpa only [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Cd,Fintype.card_fin] using e
  apply (Int.le_ediv_iff_mul_le (by decide)).mpr
  calc
    _ = 3^15 * (f i * 2^5) := by ring
    _ ≤ 3^15 * (f i * ∏ j ∈ Finset.univ.erase i, f j) := by
      have : 0 ≤ f i := by linarith [h i]
      gcongr
    _ ≤ _ := by rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; exact hb

end

/-! ## A shear avoiding all roots -/

noncomputable section

def leftPart (v : N → ℤ) := v ∘ Sum.inl (β := Cd)
def tilt (u : Wd → ℤ) (v : N → ℤ) := u ⬝ᵥ leftPart v + v (.inr 0)

theorem avoid (s : Finset (N → ℤ)) :
    ∃ u : Wd → ℤ, ∀ v ∈ s, leftPart v ≠ 0 → tilt u v ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert v s hv ih =>
    obtain ⟨u,hu⟩ := ih
    by_cases h : leftPart v ≠ 0 ∧ tilt u v = 0
    · obtain ⟨i,hi⟩ : ∃ i, leftPart v i ≠ 0 := Function.ne_iff.mp h.1
      let f (t : ℤ) := u + Pi.single i t
      let bad (w : N → ℤ) : Set ℤ := {t | leftPart w ≠ 0 ∧ tilt (f t) w = 0}
      have e (w : N → ℤ) (t : ℤ) : tilt (f t) w = tilt u w + t * leftPart w i := by
        simp only [tilt,f,add_dotProduct,single_dotProduct]
        ring
      have hf : (⋃ w ∈ (↑(insert v s) : Set (N → ℤ)), bad w).Finite := by
        apply (insert v s : Finset _).finite_toSet.biUnion
        intro w hw
        apply Set.Subsingleton.finite
        rintro a ⟨hw',ha⟩ b ⟨_,hb⟩
        rw [e] at ha hb
        have hi' : leftPart w i ≠ 0 := by
          rcases Finset.mem_insert.mp hw with rfl|hs
          · exact hi
          · intro hz
            rw [hz,mul_zero,add_zero] at ha
            exact hu w hs hw' ha
        exact mul_right_cancel₀ hi' (show a * leftPart w i = b * leftPart w i by linarith)
      obtain ⟨t,ht⟩ := hf.exists_notMem
      exact ⟨f t,fun w hw he hz => ht
        (Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨hw,he,hz⟩⟩)⟩
    · refine ⟨u,?_⟩
      intro w hw he
      rcases Finset.mem_insert.mp hw with rfl|hs
      · exact fun hz => h ⟨he,hz⟩
      · exact hu w hs he

theorem shear (G : Gram) :
    ∃ (R : Matrix Cd N ℤ) (Y : Matrix N Cd ℤ), R*Y=1 ∧ ∀ v ∈ roots G, R *ᵥ v ≠ 0 := by
  obtain ⟨u,hu⟩ := avoid (roots G)
  let X : Matrix Cd Wd ℤ := Matrix.of (fun _ => u)
  refine ⟨fromCols X 1,fromRows 0 1,?_,?_⟩
  · rw [fromCols_mul_fromRows,Matrix.mul_zero,Matrix.one_mul,zero_add]
  intro v hv he
  rw [fromCols_mulVec,one_mulVec] at he
  by_cases h : leftPart v ≠ 0
  · exact hu v hv h (congrFun he 0)
  · have h₁ : v ∘ Sum.inl = 0 := not_not.mp h
    rw [h₁,mulVec_zero,zero_add] at he
    have h0 : v = 0 := by
      funext i
      cases i with
      | inl j => exact congrFun h₁ j
      | inr j => exact congrFun he j
    have hq := (Finset.mem_filter.mp hv).2
    rw [h0,q,mulVec_zero,dotProduct_zero] at hq
    norm_num at hq

end

/-! ## The spectrum and its least member -/

noncomputable section
variable {G : Gram} {R : Matrix Cd N ℤ} {Y : Matrix N Cd ℤ}

theorem candidate (hG : Niemeier G) (hr : R * Y = 1) (hv : ∀ v ∈ roots G, R *ᵥ v ≠ 0) :
    ∃ d : ℕ, (R * G⁻¹ * Rᵀ).det = (d:ℤ) ∧ test G d := by
  obtain ⟨U,hu,he,hp⟩ := change_rows hG hr
  let Z := U * R
  have hz : Z * (Y * U⁻¹) = 1 := by
    rw [← Matrix.mul_assoc,show Z * Y = U by
      unfold Z; rw [Matrix.mul_assoc,hr,Matrix.mul_one]]
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)
  have hs := right_pos hG hz
  have hd : 0 < (R * G⁻¹ * Rᵀ).det := by
    have ha : 0 < ∏ i, q G⁻¹ (Z i) :=
      Finset.prod_pos (fun i _ => lt_of_lt_of_le (by decide) (hs i))
    change 3^15 * (∏ i, q G⁻¹ (Z i)) ≤ _ at hp
    linarith
  let d := (R * G⁻¹ * Rᵀ).det.toNat
  have hde : (R * G⁻¹ * Rᵀ).det = (d:ℤ) := (Int.toNat_of_nonneg hd.le).symm
  rw [hde] at hp he
  have hc (i : Cd) : Z i ∈ short G d := by
    have hb := row_cap hs hp i
    exact Finset.mem_filter.mpr ⟨in_box (dual hG) hG.positive
      (nonsing_inv_mul G (unimod hG)) hb,hs i,hb⟩
  have hd' : 0 < d := by omega
  refine ⟨d,hde,hd',fun i => ⟨Z i,hc i⟩,hp,?_,he,reduce_mod hd' hz⟩
  intro v hv' e
  apply hv v hv'
  apply mulVec_injective_of_isUnit hu
  rw [mulVec_mulVec,mulVec_zero]
  exact e

theorem spectrum (hG : Niemeier G) (d : ℕ) : test G d ↔ realized G d := by
  constructor
  · rintro ⟨_,rows,h⟩
    let R : Matrix Cd N ℤ := Matrix.of (fun i => (rows i).val)
    obtain ⟨_,hv,he,hl⟩ := h
    obtain ⟨Y,hr⟩ := integral_right (G := G) (R := R) he hl
    obtain ⟨W,hu,hz⟩ := extend_ker hr
    exact ⟨W,Y,hu,(detects hG hu hz hr).mp hv,(complementary hG hu hz hr).trans he⟩
  · rintro ⟨W,Y,hu,hw,he⟩
    obtain ⟨R,hz,hr⟩ := annihilator hu
    obtain ⟨m,hm,ht⟩ := candidate hG hr ((detects hG hu hz hr).mpr hw)
    have hmd : m = d := by exact_mod_cast (hm.symm.trans
      ((complementary hG hu hz hr).symm.trans he))
    exact hmd ▸ ht

end
end SixTest

open SixTest OMA.S_mo_269090

theorem OMA.solution : type_of% @OMA.S_mo_269090.main := by
  classical
  intro G hG
  obtain ⟨R,Y,hr,hv⟩ := shear G
  obtain ⟨d,_,hd⟩ := candidate hG hr hv
  have h : ∃ d, test G d := ⟨d,hd⟩
  have hm := Nat.find_spec h
  refine ⟨spectrum hG,Nat.find h,⟨hm,fun _ hn => Nat.find_min' h hn⟩,
    ⟨(spectrum hG _).mp hm,fun _ hn => Nat.find_min' h ((spectrum hG _).mpr hn)⟩,hm.1⟩
