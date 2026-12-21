import OMAStatements.S_mo_347468
import Mathlib

namespace OMA.P_mo_347468

open OMA.S_mo_347468 CliffordAlgebra

lemma negDefQ_apply (n : ℕ) (v : Fin n → ℝ) : negDefQ n v = -∑ i, v i * v i := by
  simp [negDefQ, QuadraticMap.weightedSumSquares_apply]

lemma negDefQ_add (n : ℕ) (x y : Fin n → ℝ) :
    negDefQ n (x + y) = negDefQ n x + negDefQ n y - 2 * ∑ i, x i * y i := by
  simp only [negDefQ_apply, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma isOrtho_of (n : ℕ) (x y : Fin n → ℝ) (h : ∑ i, x i * y i = 0) :
    (negDefQ n).IsOrtho x y := by
  rw [QuadraticMap.isOrtho_def, negDefQ_add, h]; ring

/-- generators -/
noncomputable def gen (n : ℕ) (k : Fin n) : CliffordAlgebra (negDefQ n) :=
  ι (negDefQ n) (Pi.single k 1)

lemma gen_sq (n : ℕ) (k : Fin n) : gen n k * gen n k = -1 := by
  rw [gen, ι_sq_scalar, negDefQ_apply]
  simp [Pi.single_apply]

lemma gen_anti (n : ℕ) (j k : Fin n) (h : j ≠ k) : gen n j * gen n k = -(gen n k * gen n j) := by
  apply ι_mul_ι_comm_of_isOrtho
  apply isOrtho_of
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = j
  · subst hi; simp [h]
  · simp [Pi.single_apply, hi]

section signs
variable {A : Type*} [Ring A]

lemma comm_sign {ι : Type*} (g : ι → A) (y : A) (s : ι → ℤ) :
    ∀ l : List ι, (∀ i ∈ l, y * g i = s i • (g i * y)) →
      y * (l.map g).prod = (l.map s).prod • ((l.map g).prod * y)
  | [], _ => by simp
  | i :: l, h => by
    have hi := h i (by simp)
    have hl := comm_sign g y s l (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, hi, smul_mul_assoc, mul_assoc, hl, mul_smul_comm, smul_smul, mul_assoc]

/-- recursive sign for squares of products -/
def eps : ℕ → ℤ
  | 0 => 1
  | m + 1 => -((-1) ^ m * eps m)

lemma sq_prod {ι : Type*} (g : ι → A) (hsq : ∀ i, g i * g i = -1)
    (hanti : ∀ i j, i ≠ j → g i * g j = -(g j * g i)) :
    ∀ l : List ι, l.Nodup → (l.map g).prod * (l.map g).prod = eps l.length • (1 : A)
  | [], _ => by simp [eps]
  | i :: l, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := sq_prod g hsq hanti l hnd.2
    have hc := comm_sign g (g i) (fun _ => -1) l (fun j hj => by
      rw [hanti i j (fun h => hnd.1 (h ▸ hj))]; simp)
    simp only [List.map_const', List.prod_replicate] at hc
    set P := (l.map g).prod
    have hPg : P * g i = (-1 : ℤ) ^ l.length • (g i * P) := by
      rw [hc, smul_smul, ← mul_pow]; simp
    simp only [List.map_cons, List.prod_cons, List.length_cons, eps]
    calc g i * P * (g i * P) = g i * (P * g i) * P := by simp only [mul_assoc]
      _ = (-1 : ℤ) ^ l.length • ((g i * g i) * (P * P)) := by
          rw [hPg, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
      _ = _ := by rw [hsq, ih, neg_one_mul, smul_neg, smul_smul, neg_smul]

end signs

/-- volume element of Cl_8 -/
noncomputable def ω : CliffordAlgebra (negDefQ 8) := ((List.finRange 8).map (gen 8)).prod

lemma ω_sq : ω * ω = 1 := by
  rw [ω, sq_prod (gen 8) (gen_sq 8) (gen_anti 8) _ (List.nodup_finRange 8)]
  simp [eps]

lemma gen_ω (j : Fin 8) : gen 8 j * ω = -(ω * gen 8 j) := by
  rw [ω, comm_sign (gen 8) (gen 8 j) (fun k => if k = j then 1 else -1)]
  · have : ((List.finRange 8).map (fun k => if k = j then (1:ℤ) else -1)).prod = -1 := by
      revert j; decide
    rw [this]; simp
  · intro k _
    by_cases hk : k = j
    · subst hk; simp
    · rw [gen_anti 8 j k (Ne.symm hk)]; simp [hk]

lemma ι_ω (b : Fin 8 → ℝ) : ι (negDefQ 8) b * ω = -(ω * ι (negDefQ 8) b) := by
  have hb : b = ∑ j, b j • Pi.single j (1:ℝ) := by
    ext k; simp [Pi.single_apply]
  rw [hb, map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_mul_assoc, mul_smul_comm, ← gen, gen_ω, smul_neg]

section main
variable (n : ℕ)

open TensorProduct

noncomputable def L1 : (Fin (n + 8) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.castAdd 8)
noncomputable def L2 : (Fin (n + 8) → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.natAdd n)

noncomputable def J1 : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 8) → ℝ) where
  toFun a := Fin.append a 0
  map_add' a a' := by
    ext k; refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp
  map_smul' c a := by
    ext k; refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp

noncomputable def J2 : (Fin 8 → ℝ) →ₗ[ℝ] (Fin (n + 8) → ℝ) where
  toFun b := Fin.append 0 b
  map_add' b b' := by
    ext k; refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp
  map_smul' c b := by
    ext k; refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp

lemma L1J1 (a) : L1 n (J1 n a) = a := by ext i; simp [L1, J1, LinearMap.funLeft_apply]
lemma L2J1 (a) : L2 n (J1 n a) = 0 := by ext i; simp [L2, J1, LinearMap.funLeft_apply]
lemma L1J2 (b) : L1 n (J2 n b) = 0 := by ext i; simp [L1, J2, LinearMap.funLeft_apply]
lemma L2J2 (b) : L2 n (J2 n b) = b := by ext i; simp [L2, J2, LinearMap.funLeft_apply]
lemma JL (v) : J1 n (L1 n v) + J2 n (L2 n v) = v := by
  ext k; refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
    simp [L1, L2, J1, J2, LinearMap.funLeft_apply]

lemma Q_split (v) : negDefQ (n + 8) v = negDefQ n (L1 n v) + negDefQ 8 (L2 n v) := by
  simp only [negDefQ_apply, Fin.sum_univ_add, L1, L2, LinearMap.funLeft_apply, neg_add]

lemma Q_J1 (a) : negDefQ (n + 8) (J1 n a) = negDefQ n a := by
  rw [Q_split, L1J1, L2J1, map_zero, add_zero]
lemma Q_J2 (b) : negDefQ (n + 8) (J2 n b) = negDefQ 8 b := by
  rw [Q_split, L1J2, L2J2, map_zero, zero_add]

lemma ortho_J (a b) : (negDefQ (n + 8)).IsOrtho (J1 n a) (J2 n b) := by
  apply isOrtho_of
  simp [Fin.sum_univ_add, J1, J2]

abbrev Cn := CliffordAlgebra (negDefQ n)
abbrev C8 := CliffordAlgebra (negDefQ 8)
abbrev CN := CliffordAlgebra (negDefQ (n + 8))

noncomputable def F : (Fin (n + 8) → ℝ) →ₗ[ℝ] Cn n ⊗[ℝ] C8 :=
  (TensorProduct.mk ℝ (Cn n) C8).flip ω ∘ₗ ι (negDefQ n) ∘ₗ L1 n +
    (TensorProduct.mk ℝ (Cn n) C8 1) ∘ₗ ι (negDefQ 8) ∘ₗ L2 n

lemma F_apply (v) : F n v = ι (negDefQ n) (L1 n v) ⊗ₜ ω + 1 ⊗ₜ ι (negDefQ 8) (L2 n v) := rfl

lemma F_sq (v) : F n v * F n v = algebraMap ℝ _ (negDefQ (n + 8) v) := by
  rw [F_apply]
  set a := L1 n v
  set b := L2 n v
  have e1 : (ι (negDefQ n) a ⊗ₜ[ℝ] ω) * (ι (negDefQ n) a ⊗ₜ[ℝ] ω) =
      negDefQ n a • ((1 : Cn n) ⊗ₜ[ℝ] (1 : C8)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ι_sq_scalar, ω_sq, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul']
  have e2 : (ι (negDefQ n) a ⊗ₜ[ℝ] ω) * ((1 : Cn n) ⊗ₜ[ℝ] ι (negDefQ 8) b) +
      ((1 : Cn n) ⊗ₜ[ℝ] ι (negDefQ 8) b) * (ι (negDefQ n) a ⊗ₜ[ℝ] ω) = 0 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      ι_ω, ← TensorProduct.tmul_add, add_neg_cancel, TensorProduct.tmul_zero]
  have e3 : ((1 : Cn n) ⊗ₜ[ℝ] ι (negDefQ 8) b) * ((1 : Cn n) ⊗ₜ[ℝ] ι (negDefQ 8) b) =
      negDefQ 8 b • ((1 : Cn n) ⊗ₜ[ℝ] (1 : C8)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ι_sq_scalar, Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul]
  have hexp : ∀ x y : Cn n ⊗[ℝ] C8, (x + y) * (x + y) = x * x + (x * y + y * x) + y * y := by
    intro x y; noncomm_ring
  rw [hexp, e1, e2, e3, add_zero, Q_split n v, Algebra.algebraMap_eq_smul_one,
    Algebra.TensorProduct.one_def, add_smul]

noncomputable def φ : CN n →ₐ[ℝ] Cn n ⊗[ℝ] C8 := lift _ ⟨F n, F_sq n⟩

lemma φ_ι (v) : φ n (ι _ v) = F n v := by rw [φ, lift_ι_apply]

noncomputable def f2 : C8 →ₐ[ℝ] CN n :=
  CliffordAlgebra.map { toLinearMap := J2 n, map_app' := Q_J2 n }

lemma f2_ι (b) : f2 n (ι _ b) = ι _ (J2 n b) := by rw [f2, map_apply_ι]; rfl

noncomputable def Ω : CN n := f2 n ω

lemma Ω_sq : Ω n * Ω n = 1 := by rw [Ω, ← map_mul, ω_sq, map_one]

lemma ιJ2_Ω (b) : ι _ (J2 n b) * Ω n = -(Ω n * ι _ (J2 n b)) := by
  rw [← f2_ι, Ω, ← map_mul, ι_ω, map_neg, map_mul]

lemma ιJ1_Ω (a) : ι _ (J1 n a) * Ω n = Ω n * ι _ (J1 n a) := by
  have hΩ : Ω n = ((List.finRange 8).map (fun j => f2 n (gen 8 j))).prod := by
    rw [Ω, ω, map_list_prod, List.map_map]; rfl
  rw [hΩ, comm_sign (fun j => f2 n (gen 8 j)) _ (fun _ => -1)]
  · simp
  · intro j _
    simp only [gen, f2_ι]
    rw [ι_mul_ι_comm_of_isOrtho (ortho_J n a _)]
    simp

noncomputable def G : (Fin n → ℝ) →ₗ[ℝ] CN n :=
  LinearMap.mulRight ℝ (Ω n) ∘ₗ ι _ ∘ₗ J1 n

lemma G_apply (a) : G n a = ι _ (J1 n a) * Ω n := rfl

lemma G_sq (a) : G n a * G n a = algebraMap ℝ _ (negDefQ n a) := by
  rw [G_apply, ← Q_J1 n a, ← ι_sq_scalar]
  calc ι _ (J1 n a) * Ω n * (ι _ (J1 n a) * Ω n)
      = ι _ (J1 n a) * (Ω n * ι _ (J1 n a)) * Ω n := by simp only [mul_assoc]
    _ = ι _ (J1 n a) * ι _ (J1 n a) * (Ω n * Ω n) := by rw [← ιJ1_Ω]; simp only [mul_assoc]
    _ = _ := by rw [Ω_sq, mul_one]

noncomputable def f1 : Cn n →ₐ[ℝ] CN n := lift _ ⟨G n, G_sq n⟩

lemma f1_ι (a) : f1 n (ι _ a) = G n a := by rw [f1, lift_ι_apply]

lemma comm_gen (a b) : Commute (G n a) (ι _ (J2 n b)) := by
  have h1 : Ω n * ι _ (J2 n b) = -(ι _ (J2 n b) * Ω n) := by rw [ιJ2_Ω, neg_neg]
  have h2 := ι_mul_ι_comm_of_isOrtho (ortho_J n a b)
  show ι _ (J1 n a) * Ω n * ι _ (J2 n b) = ι _ (J2 n b) * (ι _ (J1 n a) * Ω n)
  rw [mul_assoc, h1, mul_neg, ← mul_assoc, h2, neg_mul, neg_neg, mul_assoc]

lemma comm_all (x : Cn n) (y : C8) : Commute (f1 n x) (f2 n y) := by
  have hy : ∀ a, ∀ y : C8, Commute (G n a) (f2 n y) := by
    intro a y
    induction y using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
    | ι b => rw [f2_ι]; exact comm_gen n a b
    | mul p q hp hq => rw [map_mul]; exact hp.mul_right hq
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | ι a => rw [f1_ι]; exact hy a y
  | mul p q hp hq => rw [map_mul]; exact hp.mul_left hq
  | add p q hp hq => rw [map_add]; exact hp.add_left hq

noncomputable def ψ : Cn n ⊗[ℝ] C8 →ₐ[ℝ] CN n :=
  Algebra.TensorProduct.lift (f1 n) (f2 n) (comm_all n)

lemma φ_f2 : (φ n).comp (f2 n) = Algebra.TensorProduct.includeRight := by
  apply CliffordAlgebra.hom_ext
  refine LinearMap.ext fun b => ?_
  simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, f2_ι, φ_ι, F_apply, L1J2, L2J2, map_zero,
    TensorProduct.zero_tmul, zero_add, Algebra.TensorProduct.includeRight_apply]

lemma φψ : (φ n).comp (ψ n) = AlgHom.id ℝ _ := by
  apply Algebra.TensorProduct.ext
  · apply CliffordAlgebra.hom_ext
    refine LinearMap.ext fun a => ?_
    have hΩ : φ n (Ω n) = (1 : Cn n) ⊗ₜ ω := by
      rw [Ω, ← AlgHom.comp_apply, φ_f2]; rfl
    simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeLeft_apply,
      AlgHom.id_apply, ψ, Algebra.TensorProduct.lift_tmul, map_one, mul_one, f1_ι, G_apply,
      map_mul, φ_ι, F_apply, L1J1, L2J1, map_zero, TensorProduct.tmul_zero, add_zero, hΩ,
      Algebra.TensorProduct.tmul_mul_tmul, ω_sq]
  · apply CliffordAlgebra.hom_ext
    refine LinearMap.ext fun b => ?_
    show φ n (ψ n (1 ⊗ₜ ι _ b)) = 1 ⊗ₜ ι _ b
    rw [ψ, Algebra.TensorProduct.lift_tmul, map_one, one_mul, f2_ι, φ_ι, F_apply, L1J2, L2J2,
      map_zero, TensorProduct.zero_tmul, zero_add]

lemma ψφ : (ψ n).comp (φ n) = AlgHom.id ℝ _ := by
  apply CliffordAlgebra.hom_ext
  refine LinearMap.ext fun v => ?_
  simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.id_apply, φ_ι, F_apply, map_add, ψ,
    Algebra.TensorProduct.lift_tmul, map_one, mul_one, one_mul, f1_ι, G_apply, f2_ι]
  rw [show f2 n ω = Ω n from rfl, mul_assoc, Ω_sq, mul_one, ← map_add, JL]

end main

theorem main_proof :
    ∀ n : ℕ, Nonempty
      (CliffordAlgebra (negDefQ (n + 8)) ≃ₐ[ℝ]
        TensorProduct ℝ (CliffordAlgebra (negDefQ n)) (CliffordAlgebra (negDefQ 8))) :=
  fun n => ⟨AlgEquiv.ofAlgHom (φ n) (ψ n) (φψ n) (ψφ n)⟩

end OMA.P_mo_347468

theorem OMA.solution : type_of% @OMA.S_mo_347468.main := OMA.P_mo_347468.main_proof
