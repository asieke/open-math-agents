import OMAStatements.S_mo_317678

namespace OMAWork317678

open Matrix Matrix.SpecialLinearGroup
open scoped commutatorElement

variable {ι F : Type*} [Field F] [DecidableEq ι] [Fintype ι]

lemma tv_comm {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (c : F) :
    ⁅transvection hik c, transvection hkj (1 : F)⁆ = transvection hij c := by
  rw [commutatorElement_def, transvection_inv, transvection_inv]
  apply Subtype.ext
  simp only [coe_mul, transvection_coe]
  simp [mul_add, add_mul, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij.symm,
    single_mul_single_of_ne _ _ _ _ hik.symm, single_mul_single_of_ne _ _ _ _ hkj.symm,
    add_assoc]
  ext p q
  simp only [Matrix.add_apply, single_apply]
  split_ifs <;> grind

lemma diag2n_eq {i j : ι} (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    diag2n hij a ha = transvection hij a * transvection hij.symm (-a⁻¹) * transvection hij a *
      transvection hij (-1) * transvection hij.symm 1 * transvection hij (-1) := by
  apply Subtype.ext
  simp only [coe_mul, transvection_coe, diag2n_coe]
  simp [mul_add, add_mul, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij.symm,
    single_mul_single_of_ne _ _ _ _ hij, ha]
  ext p q
  simp only [diagonal_apply, Matrix.add_apply, one_apply, single_apply]
  split_ifs <;> grind


lemma tv_induction [Nontrivial ι] (P : SpecialLinearGroup ι F → Prop)
    (htv : ∀ (i j : ι) (hij : i ≠ j) (c : F), P (transvection hij c))
    (hmul : ∀ A B, P A → P B → P (A * B)) (M : SpecialLinearGroup ι F) : P M := by
  refine diagonal_transvection_induction' P M (fun i j hij c hc => ?_) htv hmul
  rw [diag2n_eq hij c hc]
  exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (htv _ _ _ _) (htv _ _ _ _))
    (htv _ _ _ _)) (htv _ _ _ _)) (htv _ _ _ _)) (htv _ _ _ _)

lemma SL_commutator_eq_top (h3 : 3 ≤ Fintype.card ι) :
    commutator (SpecialLinearGroup ι F) = ⊤ := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine le_antisymm le_top (fun A _ => tv_induction _ (fun i j hij c => ?_)
    (fun _ _ => mul_mem) A)
  obtain ⟨k, hki, hkj⟩ : ∃ k, k ≠ i ∧ k ≠ j := by
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset ι) ⊆ {i, j} := fun x _ => by
      by_cases hx : x = i
      · simp [hx]
      · simp [hcon x hx]
    have := Finset.card_le_card this
    have := Finset.card_le_two (a := i) (b := j)
    simp only [Finset.card_univ] at *
    omega
  rw [← tv_comm hij hki.symm hkj c]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

open scoped LinearAlgebra.Projectivization

noncomputable def SLIwasawa [Nontrivial ι] :
    MulAction.IwasawaStructure (SpecialLinearGroup ι F) (ℙ F (ι → F)) where
  T p := lineStab p.submodule
  is_comm p := by
    rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
    exact lineStab_isMulCommutative_of_span p.rep p.rep_nonzero
  is_conj g p := by
    rw [PSL.smul_submodule, lineStab_smul]
  is_generator := by
    refine le_antisymm le_top (fun A _ => tv_induction _ (fun i j hij c => ?_)
      (fun _ _ => mul_mem) A)
    have hv : (Pi.single i (1 : F) : ι → F) ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
    refine Subgroup.mem_iSup_of_mem (Projectivization.mk F _ hv) ?_
    simp only [Projectivization.submodule_mk]
    exact SL2Gen.transvection_mem_lineStab hij c

theorem SL_normal_eq_top (h3 : 3 ≤ Fintype.card ι) (N : Subgroup (SpecialLinearGroup ι F))
    [N.Normal] (x : SpecialLinearGroup ι F) (hxN : x ∈ N)
    (hx : x ∉ Subgroup.center (SpecialLinearGroup ι F)) : N = ⊤ := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [eq_top_iff, ← SL_commutator_eq_top h3]
  apply (SLIwasawa (F := F) (ι := ι)).commutator_le N
  intro hfix
  apply hx
  rw [← Projectivization.SL_mulAction_ker]
  rw [MonoidHom.mem_ker]
  ext p
  have := (Set.eq_univ_iff_forall.mp hfix) p ⟨x, hxN⟩
  simpa using this

open scoped Kronecker

def Idx : ℕ → Type
  | 0 => Unit
  | k + 1 => Idx k × Fin 3

instance instFintypeIdx : (k : ℕ) → Fintype (Idx k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => letI := instFintypeIdx k; inferInstanceAs (Fintype (Idx k × Fin 3))

instance instDecEqIdx : (k : ℕ) → DecidableEq (Idx k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => letI := instDecEqIdx k; inferInstanceAs (DecidableEq (Idx k × Fin 3))

lemma card_Idx (k : ℕ) : Fintype.card (Idx k) = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show Fintype.card (Idx k × Fin 3) = _
    rw [Fintype.card_prod, ih, Fintype.card_fin, pow_succ]

abbrev Pt := ℕ → Fin 3

def sh : Pt ≃ Fin 3 × Pt where
  toFun x := (x 0, fun n => x (n + 1))
  invFun p := fun n => match n with
    | 0 => p.1
    | m + 1 => p.2 m
  left_inv x := by
    funext n
    cases n <;> rfl
  right_inv p := rfl

def ee : (k : ℕ) → Pt ≃ Idx k × Pt
  | 0 => (Equiv.punitProd Pt).symm
  | k + 1 => ((ee k).trans (Equiv.prodCongr (Equiv.refl _) sh)).trans
      (Equiv.prodAssoc (Idx k) (Fin 3) Pt).symm

section amb
variable {F : Type*} [Field F]

def op (k : ℕ) (M : Matrix (Idx k) (Idx k) F) (f : Pt → F) : Pt → F :=
  fun x => ∑ y, M (ee k x).1 y * f ((ee k).symm (y, (ee k x).2))

lemma op_mul (k : ℕ) (M N : Matrix (Idx k) (Idx k) F) (f : Pt → F) :
    op k (M * N) f = op k M (op k N f) := by
  funext x
  simp only [op, Matrix.mul_apply, Equiv.apply_symm_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

lemma op_one (k : ℕ) (f : Pt → F) : op k 1 f = f := by
  funext x
  simp [op, Matrix.one_apply]

lemma op_add (k : ℕ) (M : Matrix (Idx k) (Idx k) F) (f g : Pt → F) :
    op k M (f + g) = op k M f + op k M g := by
  funext x
  simp [op, mul_add, Finset.sum_add_distrib]

lemma op_smul (k : ℕ) (M : Matrix (Idx k) (Idx k) F) (c : F) (f : Pt → F) :
    op k M (c • f) = c • op k M f := by
  funext x
  simp [op, Finset.mul_sum, mul_left_comm]

lemma op_scalar (k : ℕ) (c : F) (f : Pt → F) : op k (scalar (Idx k) c) f = c • f := by
  funext x
  simp [op, diagonal_apply]

lemma ee_succ_apply (k : ℕ) (x : Pt) :
    ee (k + 1) x = (((ee k x).1, (sh (ee k x).2).1), (sh (ee k x).2).2) := rfl

lemma ee_succ_symm (k : ℕ) (y : Idx k) (c : Fin 3) (t : Pt) :
    (ee (k + 1)).symm ((y, c), t) = (ee k).symm (y, sh.symm (c, t)) := rfl

lemma op_kron (k : ℕ) (M : Matrix (Idx k) (Idx k) F) (f : Pt → F) :
    op (k + 1) (M ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) F)) f = op k M f := by
  funext x
  simp only [op]
  show ∑ y : Idx k × Fin 3, _ = _
  rw [Fintype.sum_prod_type]
  simp only [ee_succ_apply, ee_succ_symm, kronecker_apply, one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_eq_single (sh (ee k x).2).1]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma op_inj (k : ℕ) (M N : Matrix (Idx k) (Idx k) F) (h : op k M = op k N) : M = N := by
  classical
  ext y z
  have := congr_fun (congr_fun h (fun x => if x = (ee k).symm (z, fun _ => 0) then 1 else 0))
    ((ee k).symm (y, fun _ => 0))
  simpa [op, (ee k).symm.injective.eq_iff] using this

lemma op_map (k : ℕ) (σ : F →+* F) (M : Matrix (Idx k) (Idx k) F) (f : Pt → F) :
    (fun x => σ (op k M f x)) = op k (M.map σ) (fun x => σ (f x)) := by
  funext x
  simp [op, map_sum, map_mul]


lemma op_inv_mul (k : ℕ) (A : SpecialLinearGroup (Idx k) F) (f : Pt → F) :
    op k ((A⁻¹ : SpecialLinearGroup (Idx k) F) : Matrix (Idx k) (Idx k) F) (op k A f) = f := by
  rw [← op_mul]
  convert op_one k f
  exact congrArg Subtype.val (inv_mul_cancel A)

lemma op_mul_inv (k : ℕ) (A : SpecialLinearGroup (Idx k) F) (f : Pt → F) :
    op k A (op k ((A⁻¹ : SpecialLinearGroup (Idx k) F) : Matrix (Idx k) (Idx k) F) f) = f := by
  rw [← op_mul]
  convert op_one k f
  exact congrArg Subtype.val (mul_inv_cancel A)

def phi (k : ℕ) : SpecialLinearGroup (Idx k) F →* Equiv.Perm (Pt → F) where
  toFun A :=
    { toFun := op k A
      invFun := op k ((A⁻¹ : SpecialLinearGroup (Idx k) F) : Matrix (Idx k) (Idx k) F)
      left_inv := op_inv_mul k A
      right_inv := op_mul_inv k A }
  map_one' := Equiv.ext (fun f => op_one k f)
  map_mul' _ _ := Equiv.ext (fun f => op_mul k _ _ f)

lemma phi_apply (k : ℕ) (A : SpecialLinearGroup (Idx k) F) (f : Pt → F) :
    phi k A f = op k A f := rfl

lemma phi_injective (k : ℕ) : Function.Injective (phi (F := F) k) := by
  intro A B h
  apply Subtype.ext
  apply op_inj
  funext f
  exact congr_arg (fun g : Equiv.Perm (Pt → F) => g f) h

def kronL (k : ℕ) (A : SpecialLinearGroup (Idx k) F) : SpecialLinearGroup (Idx (k + 1)) F :=
  ⟨(A : Matrix (Idx k) (Idx k) F) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) F), by
    show det ((A : Matrix (Idx k) (Idx k) F) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) F)) = 1
    rw [det_kronecker]
    simp⟩

lemma phi_kronL (k : ℕ) (A : SpecialLinearGroup (Idx k) F) : phi (k + 1) (kronL k A) = phi k A :=
  Equiv.ext (fun f => op_kron k (A : Matrix (Idx k) (Idx k) F) f)

lemma range_phi_mono : Monotone (fun k => (phi (F := F) k).range) := by
  refine monotone_nat_of_le_succ (fun k => ?_)
  rintro _ ⟨A, rfl⟩
  exact ⟨kronL k A, phi_kronL k A⟩

def GG (F : Type*) [Field F] : Subgroup (Equiv.Perm (Pt → F)) := ⨆ k, (phi (F := F) k).range

lemma mem_GG_iff (g : Equiv.Perm (Pt → F)) : g ∈ GG F ↔ ∃ k A, phi k A = g := by
  rw [GG, Subgroup.mem_iSup_of_directed range_phi_mono.directed_le]
  simp [MonoidHom.mem_range]

lemma phi_mem (k : ℕ) (A : SpecialLinearGroup (Idx k) F) : phi k A ∈ GG F :=
  (mem_GG_iff _).2 ⟨k, A, rfl⟩

lemma exists_level (g : Equiv.Perm (Pt → F)) (hg : g ∈ GG F) (j₀ : ℕ) :
    ∃ j, j₀ ≤ j ∧ ∃ A, phi j A = g := by
  obtain ⟨k, A, rfl⟩ := (mem_GG_iff g).1 hg
  have : phi k A ∈ (phi (F := F) (max k j₀)).range :=
    range_phi_mono (le_max_left k j₀) ⟨A, rfl⟩
  obtain ⟨B, hB⟩ := this
  exact ⟨max k j₀, le_max_right _ _, B, hB⟩

def psi (k : ℕ) : SpecialLinearGroup (Idx k) F →* GG F :=
  (phi k).codRestrict (GG F) (phi_mem k)

lemma psi_coe (k : ℕ) (A : SpecialLinearGroup (Idx k) F) : (psi k A : Equiv.Perm (Pt → F)) = phi k A :=
  rfl

lemma psi_injective (k : ℕ) : Function.Injective (psi (F := F) k) := by
  intro A B h
  exact phi_injective k (congr_arg Subtype.val h)

lemma exists_psi (g : GG F) (j₀ : ℕ) : ∃ j, j₀ ≤ j ∧ ∃ A, psi j A = g := by
  obtain ⟨j, hj, A, hA⟩ := exists_level g.1 g.2 j₀
  exact ⟨j, hj, A, Subtype.ext hA⟩


/-- central characterization -/
lemma psi_mem_center_iff (k : ℕ) (A : SpecialLinearGroup (Idx k) F) :
    psi k A ∈ Subgroup.center (GG F) ↔ A ∈ Subgroup.center (SpecialLinearGroup (Idx k) F) := by
  constructor
  · intro h
    rw [Subgroup.mem_center_iff] at h ⊢
    intro B
    apply psi_injective k
    rw [map_mul, map_mul]
    exact h (psi k B)
  · intro h
    obtain ⟨r, -, hr⟩ := (Matrix.SpecialLinearGroup.mem_center_iff).1 h
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨j, -, B, rfl⟩ := exists_psi g 0
    apply Subtype.ext
    refine Equiv.ext (fun f => ?_)
    simp only [Subgroup.coe_mul, psi_coe, Equiv.Perm.mul_apply, phi_apply, ← hr, op_scalar, op_smul]


lemma psi_mono {k j : ℕ} (hkj : k ≤ j) (A : SpecialLinearGroup (Idx k) F) :
    ∃ B, psi j B = psi k A := by
  obtain ⟨B, hB⟩ := range_phi_mono (F := F) hkj ⟨A, rfl⟩
  exact ⟨B, Subtype.ext hB⟩

lemma three_le_card {j : ℕ} (hj : 1 ≤ j) : 3 ≤ Fintype.card (Idx j) := by
  rw [card_Idx]
  calc 3 = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj

theorem GG_perfect : commutator (GG F) = ⊤ := by
  refine eq_top_iff.2 (fun g _ => ?_)
  obtain ⟨j, hj, A, rfl⟩ := exists_psi g 1
  have hA : psi j A ∈ (commutator (SpecialLinearGroup (Idx j) F)).map (psi j) :=
    ⟨A, by rw [SL_commutator_eq_top (three_le_card hj)]; trivial, rfl⟩
  rw [commutator_def, Subgroup.map_commutator] at hA
  rw [commutator_def]
  exact Subgroup.commutator_mono le_top le_top hA

theorem GG_key (M : Subgroup (GG F)) [M.Normal] (g : GG F) (hgM : g ∈ M)
    (hg : g ∉ Subgroup.center (GG F)) : M = ⊤ := by
  refine eq_top_iff.2 (fun h _ => ?_)
  obtain ⟨k, -, A, rfl⟩ := exists_psi g 0
  obtain ⟨j, hj, B, rfl⟩ := exists_psi h (max k 1)
  obtain ⟨A', hA'⟩ := psi_mono (le_trans (le_max_left k 1) hj) A
  have hMj : M.comap (psi j) = ⊤ := by
    refine SL_normal_eq_top (three_le_card (le_trans (le_max_right k 1) hj)) _ A' ?_ ?_
    · simp [hA', hgM]
    · intro hc
      apply hg
      rw [← hA']
      exact (psi_mem_center_iff j A').2 hc
  have : B ∈ M.comap (psi j) := by rw [hMj]; trivial
  exact this

theorem GG_simple_quot [Nontrivial (GG F ⧸ Subgroup.center (GG F))] :
    IsSimpleGroup (GG F ⧸ Subgroup.center (GG F)) := by
  refine ⟨fun N hN => ?_⟩
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨⟨x, hxN⟩, hx1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hbot
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hM : (N.comap (QuotientGroup.mk' (Subgroup.center (GG F)))) = ⊤ := by
    refine GG_key _ g (by simpa using hxN) ?_
    intro hc
    apply hx1
    ext
    simpa [QuotientGroup.eq_one_iff] using hc
  refine eq_top_iff.2 (fun y _ => ?_)
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
  have : h ∈ N.comap (QuotientGroup.mk' (Subgroup.center (GG F))) := by rw [hM]; trivial
  simpa using this

def i0 : Idx 1 := ((), 0)
def i1 : Idx 1 := ((), 1)
lemma i01 : i0 ≠ i1 := by decide

theorem GG_quot_infinite [Infinite F] : Infinite (GG F ⧸ Subgroup.center (GG F)) := by
  refine Infinite.of_injective (fun c : F => (QuotientGroup.mk (psi 1 (transvection i01 c)) :
    GG F ⧸ Subgroup.center (GG F))) (fun a b hab => ?_)
  simp only [QuotientGroup.eq] at hab
  rw [← map_inv, ← map_mul, transvection_inv, ← transvection_add, psi_mem_center_iff,
    transvection_mem_center_iff] at hab
  linear_combination -hab

end amb



abbrev KK := AlgebraicClosure (ZMod 2)

lemma exists_omega : ∃ w : KK, w ^ 2 + w + 1 = 0 := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial KK).degree ≠ 0 := by
    rw [show (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial KK).degree = 2 by compute_degree!]
    decide
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨w, by simpa using hw⟩

noncomputable def omg : KK := Classical.choose exists_omega

lemma omega_spec : omg ^ 2 + omg + 1 = 0 := Classical.choose_spec exists_omega

lemma two_eq_zero_KK : (2 : KK) = 0 := CharP.cast_eq_zero KK 2

lemma omega_cube : omg ^ 3 = 1 := by
  have h := omega_spec
  linear_combination (omg - 1) * h

lemma omega_ne_one : omg ≠ 1 := by
  intro h
  have := omega_spec
  rw [h] at this
  have h2 := two_eq_zero_KK
  have : (1 : KK) = 0 := by linear_combination this - h2
  exact one_ne_zero this

noncomputable def eta : ℕ → KK
  | 0 => omg
  | n + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (eta n) (by norm_num : 0 < 3))

lemma eta_succ_cube (n : ℕ) : eta (n + 1) ^ 3 = eta n :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (eta n) (by norm_num : 0 < 3))

lemma eta_pow (n : ℕ) : eta n ^ (3 ^ n) = omg := by
  induction n with
  | zero => simp [eta]
  | succ n ih => rw [pow_succ', pow_mul, eta_succ_cube, ih]

lemma eta_ne_zero (n : ℕ) : eta n ≠ 0 := by
  intro h
  have := eta_pow n
  rw [h, zero_pow (by positivity)] at this
  have h3 := omega_cube
  rw [← this] at h3
  simp at h3

noncomputable def uu (n : ℕ) : KKˣ := Units.mk0 (eta n) (eta_ne_zero n)

lemma uu_succ_cube (n : ℕ) : uu (n + 1) ^ 3 = uu n := by
  ext; simp [uu, eta_succ_cube]

lemma uu_pow_three_pow (n d : ℕ) : uu (n + d) ^ (3 ^ d) = uu n := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, uu_succ_cube, ih]

lemma orderOf_uu (n : ℕ) : orderOf (uu n) = 3 ^ (n + 1) := by
  apply orderOf_eq_prime_pow
  · intro h
    apply omega_ne_one
    have := congr_arg Units.val h
    simpa [uu, eta_pow] using this
  · have h3 := omega_cube
    ext
    simp [uu, pow_succ, pow_mul, eta_pow]
    linear_combination h3

noncomputable def gg (n : ℕ) (a : ℤ) : KKˣ := uu n ^ a

lemma gg_lift (n d : ℕ) (a : ℤ) : gg (n + d) (3 ^ d * a) = gg n a := by
  simp only [gg, _root_.zpow_mul]
  rw [show ((3 : ℤ) ^ d) = ((3 ^ d : ℕ) : ℤ) by simp, zpow_natCast, uu_pow_three_pow]

lemma gg_eq_one_iff (n : ℕ) (a : ℤ) : gg n a = 1 ↔ ((3 : ℤ) ^ (n + 1)) ∣ a := by
  rw [gg, ← orderOf_dvd_iff_zpow_eq_one, orderOf_uu]
  simp

lemma gg_add (n : ℕ) (a b : ℤ) : gg n (a + b) = gg n a * gg n b := by
  simp [gg, _root_.zpow_add]

def rep (n : ℕ) (a : ℤ) : AddCircle (1 : ℚ) := (((a : ℚ) / 3 ^ (n + 1) : ℚ) : AddCircle (1 : ℚ))

lemma rep_lift (n d : ℕ) (a : ℤ) : rep (n + d) (3 ^ d * a) = rep n a := by
  simp only [rep]
  congr 1
  push_cast
  rw [show n + d + 1 = (n + 1) + d by omega, pow_add]
  field_simp

lemma rep_eq_zero_iff (n : ℕ) (a : ℤ) : rep n a = 0 ↔ ((3 : ℤ) ^ (n + 1)) ∣ a := by
  rw [rep, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have : (a : ℚ) = 3 ^ (n + 1) * z := by
      rw [zsmul_eq_mul, mul_one] at hz
      rw [hz]
      field_simp
    exact_mod_cast this
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    push_cast
    field_simp
    simp

lemma rep_add (n : ℕ) (a b : ℤ) : rep n (a + b) = rep n a + rep n b := by
  simp only [rep, ← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma rep_mem (n : ℕ) (a : ℤ) : rep n a ∈ (OMA.S_mo_317678.pruefer 3) := by
  refine ⟨n + 1, ?_⟩
  rw [rep, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
  refine ⟨a, ?_⟩
  rw [nsmul_eq_mul]
  push_cast
  field_simp
  simp

lemma exists_rep (x : AddCircle (1 : ℚ)) (hx : x ∈ (OMA.S_mo_317678.pruefer 3)) : ∃ n a, rep n a = x := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hm' : ((3 ^ m • q : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    rw [AddCircle.coe_nsmul]; exact hm
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff _).1 hm'
  refine ⟨m, 3 * z, ?_⟩
  rw [rep]
  congr 1
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hz
  push_cast at hz ⊢
  rw [pow_succ]
  field_simp
  rw [hz]

lemma gg_well (n m : ℕ) (a b : ℤ) (h : rep n a = rep m b) : gg n a = gg m b := by
  wlog hnm : n ≤ m generalizing n m a b
  · exact (this m n b a h.symm (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [← rep_lift n d a] at h
  rw [← gg_lift n d a]
  have h2 : rep (n + d) (b - 3 ^ d * a) = 0 := by
    rw [sub_eq_add_neg, rep_add, ← h, ← rep_add]
    simp [rep]
  rw [rep_eq_zero_iff, ← gg_eq_one_iff, sub_eq_add_neg, gg_add] at h2
  have h3 : gg (n + d) (-(3 ^ d * a)) = (gg (n + d) (3 ^ d * a))⁻¹ := by simp [gg, _root_.zpow_neg]
  rw [h3, mul_inv_eq_one] at h2
  exact h2.symm

noncomputable def chiF (x : (OMA.S_mo_317678.pruefer 3)) : KKˣ :=
  gg (Classical.choose (exists_rep x.1 x.2))
    (Classical.choose (Classical.choose_spec (exists_rep x.1 x.2)))

lemma chiF_rep (x : (OMA.S_mo_317678.pruefer 3)) (n : ℕ) (a : ℤ) (h : rep n a = x.1) : chiF x = gg n a :=
  gg_well _ _ _ _ ((Classical.choose_spec (Classical.choose_spec (exists_rep x.1 x.2))).trans h.symm)

noncomputable def chi : Multiplicative (OMA.S_mo_317678.pruefer 3) →* KKˣ where
  toFun x := chiF x.toAdd
  map_one' := by
    rw [chiF_rep _ 0 0 (by simp [rep])]
    simp [gg]
  map_mul' x y := by
    obtain ⟨n, a, ha⟩ := exists_rep x.toAdd.1 x.toAdd.2
    obtain ⟨m, b, hb⟩ := exists_rep y.toAdd.1 y.toAdd.2
    rw [chiF_rep x.toAdd n a ha, chiF_rep y.toAdd m b hb]
    rw [← rep_lift n m a] at ha
    rw [← rep_lift m n b, Nat.add_comm m n] at hb
    rw [chiF_rep (x * y).toAdd (n + m) (3 ^ m * a + 3 ^ n * b)]
    · rw [gg_add, gg_lift, ← gg_lift m n b, Nat.add_comm m n]
    · rw [rep_add, ha, hb]
      rfl

lemma chi_rep (n : ℕ) (a : ℤ) : chi (Multiplicative.ofAdd ⟨rep n a, rep_mem n a⟩) = gg n a :=
  chiF_rep _ n a rfl

lemma chi_injective : Function.Injective chi := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨n, a, ha⟩ := exists_rep x.toAdd.1 x.toAdd.2
  have : chi x = gg n a := chiF_rep x.toAdd n a ha
  rw [this, gg_eq_one_iff, ← rep_eq_zero_iff, ha] at hx
  apply Multiplicative.toAdd.injective
  exact Subtype.ext hx

lemma chi_pow (x : Multiplicative (OMA.S_mo_317678.pruefer 3)) : ∃ j, (chi x) ^ (3 ^ j) = 1 := by
  obtain ⟨n, a, ha⟩ := exists_rep x.toAdd.1 x.toAdd.2
  refine ⟨n + 1, ?_⟩
  rw [show chi x = gg n a from chiF_rep x.toAdd n a ha]
  rw [gg, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, ← orderOf_uu,
    pow_orderOf_eq_one, _root_.one_zpow]

lemma chi_surj (c : KK) (j : ℕ) (hc : c ^ (3 ^ j) = 1) : ∃ x, ((chi x : KKˣ) : KK) = c := by
  cases j with
  | zero =>
    refine ⟨1, ?_⟩
    simpa using hc.symm
  | succ n =>
    have hprim : IsPrimitiveRoot (eta n) (3 ^ (n + 1)) := by
      have := IsPrimitiveRoot.orderOf (uu n)
      rw [orderOf_uu] at this
      exact (IsPrimitiveRoot.coe_units_iff).2 this
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hc
    refine ⟨Multiplicative.ofAdd ⟨rep n i, rep_mem n i⟩, ?_⟩
    rw [chi_rep, gg]
    simp [uu, hi]



section fin

open OMA.S_mo_317678

lemma det_scalar_Idx {F : Type*} [Field F] (j : ℕ) (c : F) :
    det (scalar (Idx j) c) = c ^ (3 ^ j) := by
  rw [scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ, card_Idx]

def scalarSL {F : Type*} [Field F] (j : ℕ) (c : F) (hc : c ^ (3 ^ j) = 1) :
    SpecialLinearGroup (Idx j) F :=
  ⟨scalar (Idx j) c, by rw [det_scalar_Idx, hc]⟩

lemma phi_scalarSL {F : Type*} [Field F] (j : ℕ) (c : Fˣ) (hc : (c : F) ^ (3 ^ j) = 1) :
    phi j (scalarSL j (c : F) hc) = MulAction.toPerm c := by
  refine Equiv.ext (fun f => ?_)
  rw [phi_apply]
  show op j (scalar (Idx j) (c : F)) f = c • f
  rw [op_scalar]
  rfl

lemma toPerm_mem_GG {F : Type*} [Field F] (j : ℕ) (c : Fˣ) (hc : (c : F) ^ (3 ^ j) = 1) :
    MulAction.toPerm c ∈ GG F := by
  rw [← phi_scalarSL j c hc]
  exact phi_mem _ _

lemma toPerm_mem_center {F : Type*} [Field F] (j : ℕ) (c : Fˣ) (hc : (c : F) ^ (3 ^ j) = 1) :
    (⟨MulAction.toPerm c, toPerm_mem_GG j c hc⟩ : GG F) ∈ Subgroup.center (GG F) := by
  have : (⟨MulAction.toPerm c, toPerm_mem_GG j c hc⟩ : GG F) = psi j (scalarSL j (c : F) hc) :=
    Subtype.ext (phi_scalarSL j c hc).symm
  rw [this, psi_mem_center_iff]
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  exact ⟨c, by rw [card_Idx]; exact hc, rfl⟩

noncomputable def rho : Multiplicative (pruefer 3) →* Equiv.Perm (Pt → KK) :=
  (MulAction.toPermHom KKˣ (Pt → KK)).comp chi

lemma chi_pow' (x : Multiplicative (pruefer 3)) : ∃ j, ((chi x : KKˣ) : KK) ^ (3 ^ j) = 1 := by
  obtain ⟨j, hj⟩ := chi_pow x
  exact ⟨j, by rw [← Units.val_pow_eq_pow_val, hj, Units.val_one]⟩

lemma rho_mem (x : Multiplicative (pruefer 3)) : rho x ∈ GG KK :=
  toPerm_mem_GG _ _ (Classical.choose_spec (chi_pow' x))

noncomputable def rho' : Multiplicative (pruefer 3) →* GG KK := rho.codRestrict (GG KK) rho_mem

lemma rho'_mem (x : Multiplicative (pruefer 3)) : rho' x ∈ Subgroup.center (GG KK) :=
  toPerm_mem_center _ _ (Classical.choose_spec (chi_pow' x))

noncomputable def PhiC : Multiplicative (pruefer 3) →* Subgroup.center (GG KK) :=
  rho'.codRestrict (Subgroup.center (GG KK)) rho'_mem

lemma PhiC_val (x : Multiplicative (pruefer 3)) :
    (((PhiC x : Subgroup.center (GG KK)) : GG KK) : Equiv.Perm (Pt → KK)) =
      MulAction.toPerm (chi x) := rfl

lemma toPerm_inj {c d : KKˣ} (h : (MulAction.toPerm c : Equiv.Perm (Pt → KK)) = MulAction.toPerm d) :
    c = d := by
  have := congr_fun (congr_arg (fun g : Equiv.Perm (Pt → KK) => g (fun _ => 1)) h) (fun _ => 0)
  simp only [MulAction.toPerm_apply] at this
  ext
  simpa [Units.smul_def] using this

lemma PhiC_bij : Function.Bijective PhiC := by
  constructor
  · intro x y hxy
    apply chi_injective
    apply toPerm_inj
    rw [← PhiC_val, ← PhiC_val, hxy]
  · intro z
    obtain ⟨j, -, A, hA⟩ := exists_psi (z : GG KK) 0
    have hAc : A ∈ Subgroup.center (SpecialLinearGroup (Idx j) KK) := by
      rw [← psi_mem_center_iff, hA]; exact z.2
    obtain ⟨r, hr, hrA⟩ := (Matrix.SpecialLinearGroup.mem_center_iff).1 hAc
    rw [card_Idx] at hr
    obtain ⟨x, hx⟩ := chi_surj r j hr
    subst hx
    refine ⟨x, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [PhiC_val, ← hA, psi_coe]
    have hA' : A = scalarSL j ((chi x : KKˣ) : KK) hr := Subtype.ext hrA.symm
    rw [hA', phi_scalarSL]

noncomputable def sig : KK ≃+* KK := frobeniusEquiv KK 2

lemma sig_apply (c : KK) : sig c = c ^ 2 := by
  simp [sig, frobeniusEquiv_apply, frobenius_def]

noncomputable def SS : Equiv.Perm (Pt → KK) where
  toFun f := fun x => sig (f x)
  invFun f := fun x => sig.symm (f x)
  left_inv f := by funext x; simp
  right_inv f := by funext x; simp

lemma SS_conj (k : ℕ) (A : SpecialLinearGroup (Idx k) KK) :
    SS * phi k A * SS⁻¹ = phi k (Matrix.SpecialLinearGroup.map sig.toRingHom A) := by
  refine Equiv.ext (fun f => ?_)
  simp only [Equiv.Perm.mul_apply, phi_apply]
  show (fun x => sig (op k A (fun y => sig.symm (f y)) x)) =
    op k ((A : Matrix (Idx k) (Idx k) KK).map sig.toRingHom) f
  have h := op_map k sig.toRingHom (A : Matrix (Idx k) (Idx k) KK) (fun y => sig.symm (f y))
  refine (Eq.trans rfl h).trans ?_
  congr 1
  funext x
  exact sig.apply_symm_apply (f x)

lemma SS_conj' (k : ℕ) (A : SpecialLinearGroup (Idx k) KK) :
    SS⁻¹ * phi k A * SS = phi k (Matrix.SpecialLinearGroup.map sig.symm.toRingHom A) := by
  refine Equiv.ext (fun f => ?_)
  simp only [Equiv.Perm.mul_apply, phi_apply]
  show (fun x => sig.symm (op k A (fun y => sig (f y)) x)) =
    op k ((A : Matrix (Idx k) (Idx k) KK).map sig.symm.toRingHom) f
  have h := op_map k sig.symm.toRingHom (A : Matrix (Idx k) (Idx k) KK) (fun y => sig (f y))
  refine (Eq.trans rfl h).trans ?_
  congr 1
  funext x
  exact sig.symm_apply_apply (f x)

lemma SS_mem (g : Equiv.Perm (Pt → KK)) (hg : g ∈ GG KK) : SS * g * SS⁻¹ ∈ GG KK := by
  obtain ⟨k, A, rfl⟩ := (mem_GG_iff g).1 hg
  rw [SS_conj]
  exact phi_mem _ _

lemma SS_mem' (g : Equiv.Perm (Pt → KK)) (hg : g ∈ GG KK) : SS⁻¹ * g * SS ∈ GG KK := by
  obtain ⟨k, A, rfl⟩ := (mem_GG_iff g).1 hg
  rw [SS_conj']
  exact phi_mem _ _

noncomputable def alpha : MulAut (GG KK) where
  toFun g := ⟨SS * g * SS⁻¹, SS_mem g g.2⟩
  invFun g := ⟨SS⁻¹ * g * SS, SS_mem' g g.2⟩
  left_inv g := Subtype.ext (by simp [mul_assoc])
  right_inv g := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

lemma alpha_scalar (g : GG KK) (c : KKˣ) (hg : (g : Equiv.Perm (Pt → KK)) = MulAction.toPerm c) :
    ((alpha g : GG KK) : Equiv.Perm (Pt → KK)) = MulAction.toPerm (c ^ 2) := by
  show SS * (g : Equiv.Perm (Pt → KK)) * SS⁻¹ = _
  rw [hg]
  refine Equiv.ext (fun f => ?_)
  funext x
  simp only [Equiv.Perm.mul_apply, MulAction.toPerm_apply]
  show sig (((c • fun y => sig.symm (f y)) : Pt → KK) x) = ((c ^ 2) • f) x
  simp [Units.smul_def, sig_apply]
  rw [← sig_apply, map_mul]
  simp [sig_apply]

lemma alpha_pow_scalar (m : ℕ) (g : GG KK) (c : KKˣ)
    (hg : (g : Equiv.Perm (Pt → KK)) = MulAction.toPerm c) :
    (((alpha ^ m) g : GG KK) : Equiv.Perm (Pt → KK)) = MulAction.toPerm (c ^ (2 ^ m)) := by
  induction m with
  | zero => simpa using hg
  | succ m ih =>
    rw [pow_succ', MulAut.mul_apply, alpha_scalar _ _ ih, ← pow_mul, pow_succ]

lemma uu_pow_ne (m : ℕ) (hm : 0 < m) : uu m ^ (2 ^ m) ≠ uu m := by
  intro h
  have h1 : uu m ^ (2 ^ m - 1) = 1 := by
    have : uu m ^ (2 ^ m - 1) * uu m = 1 * uu m := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow), h, one_mul]
    exact mul_right_cancel this
  have h2 := orderOf_dvd_of_pow_eq_one h1
  rw [orderOf_uu] at h2
  have hpos : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have h3 := Nat.le_of_dvd hpos h2
  have h4 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by norm_num) m
  have h5 : 3 ^ m < 3 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

end fin

end OMAWork317678

theorem OMA.solution : type_of% @OMA.S_mo_317678.main := by
  have := OMAWork317678.GG_quot_infinite (F := OMAWork317678.KK)
  refine ⟨OMAWork317678.GG OMAWork317678.KK, inferInstance, OMAWork317678.GG_perfect,
    ⟨3, Nat.prime_three, ⟨(MulEquiv.ofBijective _ OMAWork317678.PhiC_bij).symm⟩⟩,
    Or.inl ⟨inferInstance, OMAWork317678.GG_simple_quot⟩, OMAWork317678.alpha, ?_⟩
  intro m hm
  refine ⟨OMAWork317678.PhiC (Multiplicative.ofAdd ⟨OMAWork317678.rep m 1,
    OMAWork317678.rep_mem m 1⟩), ?_⟩
  intro h
  have hc : OMAWork317678.chi (Multiplicative.ofAdd ⟨OMAWork317678.rep m 1,
      OMAWork317678.rep_mem m 1⟩) = OMAWork317678.uu m := by
    rw [OMAWork317678.chi_rep, OMAWork317678.gg, zpow_one]
  have h2 := congr_arg Subtype.val h
  rw [OMAWork317678.alpha_pow_scalar m _ (OMAWork317678.uu m)
    (by rw [OMAWork317678.PhiC_val, hc]), OMAWork317678.PhiC_val, hc] at h2
  exact OMAWork317678.uu_pow_ne m hm (OMAWork317678.toPerm_inj h2)
