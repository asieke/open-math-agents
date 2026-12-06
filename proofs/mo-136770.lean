import OMAStatements.S_mo_136770

open Matrix
open scoped ComplexOrder

namespace OMAProof136770

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def Umat (β : Mat n ≃⋆ₐ[ℂ] Mat n) (x v : Fin n → ℂ) : Mat n :=
  Matrix.of fun i j => (β (vecMulVec (Pi.single j 1) (star x)) *ᵥ v) i

lemma vecMulVec_decomp (w y : Fin n → ℂ) :
    vecMulVec w y = ∑ j, w j • vecMulVec (Pi.single j 1) y := by
  ext a b
  simp [vecMulVec, Matrix.sum_apply, Pi.single_apply]

lemma Umat_mulVec (β : Mat n ≃⋆ₐ[ℂ] Mat n) (x v w : Fin n → ℂ) :
    Umat β x v *ᵥ w = β (vecMulVec w (star x)) *ᵥ v := by
  conv_rhs => rw [vecMulVec_decomp w (star x)]
  rw [map_sum, Matrix.sum_mulVec]
  ext i
  simp [Umat, mulVec, dotProduct, Finset.sum_apply, Matrix.smul_mulVec, mul_comm]

lemma mat_ext_mulVec {A B : Mat n} (h : ∀ w, A *ᵥ w = B *ᵥ w) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

lemma Umat_intertwine (β : Mat n ≃⋆ₐ[ℂ] Mat n) (x v : Fin n → ℂ) (A : Mat n) :
    β A * Umat β x v = Umat β x v * A := by
  apply mat_ext_mulVec
  intro w
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Umat_mulVec, Umat_mulVec,
    Matrix.mulVec_mulVec, ← map_mul, Matrix.mul_vecMulVec]

lemma vecMulVec_conj_mul (a b c d : Fin n → ℂ) :
    (vecMulVec a b)ᴴ * vecMulVec c d = (star a ⬝ᵥ c) • vecMulVec (star b) d := by
  ext i j
  simp [vecMulVec, mul_apply, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma Umat_unitary (β : Mat n ≃⋆ₐ[ℂ] Mat n) (x v : Fin n → ℂ) (_hx : star x ⬝ᵥ x = 1)
    (hv : star v ⬝ᵥ v = 1) (hfix : β (vecMulVec x (star x)) *ᵥ v = v) :
    star (Umat β x v) * Umat β x v = 1 := by
  have key : ∀ w w' : Fin n → ℂ,
      star (Umat β x v *ᵥ w') ⬝ᵥ (Umat β x v *ᵥ w) = star w' ⬝ᵥ w := by
    intro w w'
    rw [Umat_mulVec, Umat_mulVec, star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← star_eq_conjTranspose, ← map_star, ← map_mul, star_eq_conjTranspose, vecMulVec_conj_mul, map_smul,
      Matrix.smul_mulVec, star_star, hfix, dotProduct_smul, hv, smul_eq_mul, mul_one]
  apply mat_ext_mulVec
  intro w
  rw [one_mulVec]
  ext i
  have := key w (Pi.single i 1)
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose] at this
  simpa [Pi.star_single] using this

lemma Umat_inner (β : Mat n ≃⋆ₐ[ℂ] Mat n) (x v : Fin n → ℂ) (hx : star x ⬝ᵥ x = 1)
    (hv : star v ⬝ᵥ v = 1) (hfix : β (vecMulVec x (star x)) *ᵥ v = v) (A : Mat n) :
    β A = Umat β x v * A * star (Umat β x v) := by
  have h1 := Umat_unitary β x v hx hv hfix
  have h2 : Umat β x v * star (Umat β x v) = 1 := mul_eq_one_comm.mp h1
  rw [← Umat_intertwine, Matrix.mul_assoc, h2, Matrix.mul_one]

lemma vmv_mulVec (a b c : Fin n → ℂ) : vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  ext i
  simp only [vecMulVec, mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma vmv_mul (a b c d : Fin n → ℂ) :
    vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext i j
  simp only [vecMulVec, mul_apply, dotProduct, of_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma Umat_fix (β : Mat n ≃⋆ₐ[ℂ] Mat n) (v : Fin n → ℂ) (hv : star v ⬝ᵥ v = 1)
    (hP : β (vecMulVec v (star v)) = vecMulVec v (star v)) :
    Umat β v v *ᵥ v = v := by
  rw [Umat_mulVec, hP, vmv_mulVec, hv, one_smul]

lemma Umat_comp (β γ δ : Mat n ≃⋆ₐ[ℂ] Mat n) (hδ : ∀ A, δ A = β (γ A)) (v : Fin n → ℂ)
    (hv : star v ⬝ᵥ v = 1) (hP : γ (vecMulVec v (star v)) = vecMulVec v (star v)) :
    Umat β v v * Umat γ v v = Umat δ v v := by
  apply mat_ext_mulVec
  intro w
  rw [← Matrix.mulVec_mulVec, Umat_mulVec, Umat_mulVec, Umat_mulVec, hδ, ← Matrix.mul_vecMulVec]
  congr 2
  conv_lhs => rw [← hP, ← map_mul, vmv_mul, hv, one_smul]

lemma Umat_one (β : Mat n ≃⋆ₐ[ℂ] Mat n) (hβ : ∀ A, β A = A) (v : Fin n → ℂ)
    (hv : star v ⬝ᵥ v = 1) : Umat β v v = 1 := by
  apply mat_ext_mulVec
  intro w
  rw [Umat_mulVec, hβ, vmv_mulVec, hv, one_smul, one_mulVec]

lemma Umat_cont {X : Type*} [TopologicalSpace X] (α : X → (Mat n ≃⋆ₐ[ℂ] Mat n))
    (hα : ∀ A, Continuous fun x => α x A) (v : Fin n → ℂ) :
    Continuous fun x => Umat (α x) v v := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Umat, of_apply]
  exact (continuous_apply i).comp ((hα _).matrix_mulVec continuous_const)

lemma normalize (y : Fin n → ℂ) (hy : y ≠ 0) : ∃ c : ℂ, star (c • y) ⬝ᵥ (c • y) = 1 := by
  have hs0 : star y ⬝ᵥ y ≠ 0 := mt dotProduct_star_self_eq_zero.mp hy
  have hs : star y ⬝ᵥ y = ((∑ i, Complex.normSq (y i) : ℝ) : ℂ) := by
    simp only [dotProduct, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
    rfl
  set r := ∑ i, Complex.normSq (y i) with hr_def
  have hr : 0 ≤ r := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  have hr0 : r ≠ 0 := by intro h; apply hs0; rw [hs, h]; simp
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr
  have hsq0 : Real.sqrt r ≠ 0 := by intro h; apply hr0; rw [← hsq, h, zero_mul]
  refine ⟨(((Real.sqrt r)⁻¹ : ℝ) : ℂ), ?_⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, hs]
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_eq_one, ← mul_assoc,
    ← mul_inv, hsq, inv_mul_cancel₀ hr0]

lemma scalar_of_conj (a b : Mat n) (ha : star a * a = 1) (hb : star b * b = 1)
    (h : ∀ B, a * B * star a = b * B * star b) : ∃ c : ℂ, a = c • b := by
  have hb' : b * star b = 1 := mul_eq_one_comm.mp hb
  have hZ : ∀ B, Commute B (star b * a) := by
    intro B
    have e := h B
    show B * (star b * a) = star b * a * B
    calc B * (star b * a) = star b * (b * B * star b) * a := by
          simp only [← Matrix.mul_assoc, hb, Matrix.one_mul]
      _ = star b * (a * B * star a) * a := by rw [h]
      _ = star b * a * B := by simp only [Matrix.mul_assoc, ha, Matrix.mul_one]
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := star b * a)
    (fun i j _ => hZ _)
  refine ⟨c, ?_⟩
  calc a = b * (star b * a) := by rw [← Matrix.mul_assoc, hb', Matrix.one_mul]
    _ = c • b := by
        rw [← hc]; ext i j; simp [Matrix.scalar_apply, mul_diagonal, mul_comm]

lemma exists_inner (β : Mat n ≃⋆ₐ[ℂ] Mat n) (i0 : Fin n) :
    ∃ U : Mat n, star U * U = 1 ∧ ∀ A, β A = U * A * star U := by
  set x : Fin n → ℂ := Pi.single i0 1 with hx_def
  have hx : star x ⬝ᵥ x = 1 := by simp [hx_def, Pi.star_single]
  set Q := β (vecMulVec x (star x)) with hQ_def
  have hQQ : Q * Q = Q := by
    rw [hQ_def, ← map_mul, vmv_mul, hx, one_smul]
  have hQ0 : Q ≠ 0 := by
    intro h
    have h1 : vecMulVec x (star x) = 0 := by
      apply β.injective; rw [map_zero]; exact h
    have := congrFun (congrFun h1 i0) i0
    simp [hx_def, vecMulVec] at this
  have hj : ∃ j, Q *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hQ0
    ext i j
    have := congrFun (hcon j) i
    simpa [mulVec_single_one] using this
  obtain ⟨j, hj⟩ := hj
  obtain ⟨c, hc⟩ := normalize _ hj
  set v := c • (Q *ᵥ Pi.single j 1) with hv_def
  have hfix : Q *ᵥ v = v := by
    rw [hv_def, mulVec_smul, mulVec_mulVec, hQQ]
  exact ⟨Umat β x v, Umat_unitary β x v hx hc hfix, Umat_inner β x v hx hc hfix⟩

lemma common_eigvec (S : Set (Mat n)) (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) (i0 : Fin n) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ a ∈ S, ∃ μ : ℂ, a *ᵥ v = μ • v := by
  classical
  have hnt : Nontrivial (Fin n → ℂ) := ⟨⟨0, Pi.single i0 1, by
    intro h; have := congrFun h i0; simp at this⟩⟩
  let P : ℕ → Prop := fun k => ∃ W : Submodule ℂ (Fin n → ℂ), W ≠ ⊥ ∧
    (∀ a ∈ S, ∀ w ∈ W, a *ᵥ w ∈ W) ∧ Module.finrank ℂ W = k
  have hP : ∃ k, P k := ⟨_, ⊤, top_ne_bot, fun _ _ _ _ => Submodule.mem_top, rfl⟩
  obtain ⟨W, hW0, hWinv, hWk⟩ := Nat.find_spec hP
  have hmin : ∀ W' : Submodule ℂ (Fin n → ℂ), W' ≠ ⊥ → (∀ a ∈ S, ∀ w ∈ W', a *ᵥ w ∈ W') →
      W' ≤ W → W' = W := by
    intro W' h0 hinv hle
    have := Nat.find_min' hP ⟨W', h0, hinv, rfl⟩
    exact Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hscalar : ∀ a ∈ S, ∃ μ : ℂ, ∀ w ∈ W, a *ᵥ w = μ • w := by
    intro a ha
    have hntW : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW0
    let f : Module.End ℂ W := (Matrix.toLin' a).restrict (fun w hw => hWinv a ha w hw)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hfx : f x = μ • x := hx.apply_eq_smul
    have hx0 : (x : Fin n → ℂ) ≠ 0 := by
      intro h; exact hx.2 (Subtype.ext h)
    let W' : Submodule ℂ (Fin n → ℂ) :=
      { carrier := {w | w ∈ W ∧ a *ᵥ w = μ • w}
        add_mem' := fun {u w} hu hw => ⟨W.add_mem hu.1 hw.1, by
          rw [mulVec_add, hu.2, hw.2, smul_add]⟩
        zero_mem' := ⟨W.zero_mem, by simp⟩
        smul_mem' := fun c w hw => ⟨W.smul_mem c hw.1, by
          rw [mulVec_smul, hw.2, smul_comm]⟩ }
    have hxW' : (x : Fin n → ℂ) ∈ W' := ⟨x.2, by
      have := congrArg Subtype.val hfx
      exact this⟩
    have hW'0 : W' ≠ ⊥ := by
      intro h; rw [h] at hxW'; exact hx0 ((Submodule.mem_bot ℂ).mp hxW')
    have hW'inv : ∀ b ∈ S, ∀ w ∈ W', b *ᵥ w ∈ W' := by
      intro b hb w hw
      refine ⟨hWinv b hb w hw.1, ?_⟩
      rw [mulVec_mulVec, hS a ha b hb, ← mulVec_mulVec, hw.2, mulVec_smul]
    have heq := hmin W' hW'0 hW'inv (fun w hw => hw.1)
    refine ⟨μ, fun w hw => ?_⟩
    rw [← heq] at hw
    exact hw.2
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  refine ⟨w, hw0, fun a ha => ?_⟩
  obtain ⟨μ, hμ⟩ := hscalar a ha
  exact ⟨μ, hμ w hwW⟩

lemma commute_of_circle (α : Circle →* (Mat n ≃⋆ₐ[ℂ] Mat n))
    (hα : ∀ A : Mat n, Continuous fun ζ : Circle => α ζ A) (i0 : Fin n) (u : Circle → Mat n)
    (hu1 : ∀ ζ, star (u ζ) * u ζ = 1) (hu2 : ∀ ζ A, α ζ A = u ζ * A * star (u ζ)) :
    ∀ ζ η, u ζ * u η = u η * u ζ := by
  intro ζ η
  set b := u η with hb_def
  have hb : star b * b = 1 := hu1 η
  have hb' : b * star b = 1 := mul_eq_one_comm.mp hb
  have hn : 0 < n := i0.pos
  have hc : ∀ ζ, ∃ c : ℂ, α ζ b = c • b ∧ c ^ n = 1 := by
    intro ζ
    have ha : star (α ζ b) * α ζ b = 1 := by rw [← map_star, ← map_mul, hb, map_one]
    have hcomm : ∀ B, α ζ b * B * star (α ζ b) = b * B * star b := by
      intro B
      set A := (α ζ).symm B
      have hA : α ζ A = B := StarAlgEquiv.apply_symm_apply _ _
      have h : α ζ (α η A) = α η (α ζ A) := congrArg (fun f => f A)
        (show α ζ * α η = α η * α ζ by rw [← map_mul, ← map_mul, mul_comm])
      rw [← hA, ← hu2 η (α ζ A), ← h, hu2 η A, map_mul, map_mul, map_star]
    obtain ⟨c, hc⟩ := scalar_of_conj _ _ ha hb hcomm
    refine ⟨c, hc, ?_⟩
    have hu' : det (u ζ) * det (star (u ζ)) = 1 := by
      rw [← det_mul, mul_eq_one_comm.mp (hu1 ζ), det_one]
    have hdet : det (α ζ b) = det b := by
      rw [hu2, det_mul, det_mul]
      linear_combination (det b) * hu'
    have hdb : det b ≠ 0 := by
      intro h
      have := congrArg det hb
      rw [det_mul, h, mul_zero, det_one] at this
      exact zero_ne_one this
    rw [hc, det_smul, Fintype.card_fin] at hdet
    exact mul_right_cancel₀ hdb (by rw [one_mul]; exact hdet)
  choose c hc using hc
  have hval : ∀ ζ, (α ζ b * star b) i0 i0 = c ζ := by
    intro ζ
    rw [(hc ζ).1, smul_mul_assoc, hb', Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
  have hcont : Continuous c := by
    have : Continuous fun ζ => (α ζ b * star b) i0 i0 :=
      ((hα b).matrix_mul continuous_const).matrix_elem i0 i0
    simpa [hval] using this
  have hT : {z : ℂ | z ^ n = 1}.Finite :=
    (Polynomial.nthRootsFinset n (1:ℂ)).finite_toSet.subset
      (fun z hz => (Polynomial.mem_nthRootsFinset hn 1).mpr hz)
  have hconst : ∀ ζ, c ζ = c 1 := fun ζ =>
    IsPreconnected.constant_of_mapsTo isPreconnected_univ hT.isDiscrete hcont.continuousOn
      (fun z _ => (hc z).2) (Set.mem_univ ζ) (Set.mem_univ 1)
  have key : α ζ b = b := by
    rw [(hc ζ).1, hconst ζ, ← (hc 1).1, map_one]
    rfl
  rw [hu2] at key
  calc u ζ * b = u ζ * b * (star (u ζ) * u ζ) := by rw [hu1, Matrix.mul_one]
    _ = (u ζ * b * star (u ζ)) * u ζ := by simp only [Matrix.mul_assoc]
    _ = b * u ζ := by rw [key]

end OMAProof136770

open OMAProof136770

theorem OMA.solution : type_of% @OMA.S_mo_136770.main := by
  intro n α hα
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, continuous_const, fun ζ A => Subsingleton.elim _ _⟩
  set i0 : Fin n := ⟨0, hn⟩
  choose u hu1 hu2 using fun ζ => exists_inner (α ζ) i0
  have hcomm := commute_of_circle α hα i0 u hu1 hu2
  obtain ⟨y, hy0, hy⟩ := common_eigvec (Set.range u)
    (by rintro _ ⟨ζ, rfl⟩ _ ⟨η, rfl⟩; exact hcomm ζ η) i0
  obtain ⟨c, hc⟩ := normalize y hy0
  set v := c • y with hv_def
  have hv : star v ⬝ᵥ v = 1 := hc
  have hP : ∀ ζ, α ζ (vecMulVec v (star v)) = vecMulVec v (star v) := by
    intro ζ
    obtain ⟨μ, hμ⟩ := hy (u ζ) ⟨ζ, rfl⟩
    have hμv : u ζ *ᵥ v = μ • v := by rw [hv_def, mulVec_smul, hμ, smul_comm]
    have hμμ : star μ * μ = 1 := by
      have h1 : star (u ζ *ᵥ v) ⬝ᵥ (u ζ *ᵥ v) = 1 := by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, hu1,
          one_mulVec, hv]
      rw [hμv, star_smul, smul_dotProduct, dotProduct_smul, hv] at h1
      simpa using h1
    rw [hu2, Matrix.mul_vecMulVec, hμv, Matrix.vecMulVec_mul, star_eq_conjTranspose,
      ← star_mulVec, hμv]
    ext i j
    simp only [vecMulVec, of_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
    linear_combination (v i * star (v j)) * hμμ
  have hfix : ∀ ζ, α ζ (vecMulVec v (star v)) *ᵥ v = v := by
    intro ζ; rw [hP, vmv_mulVec, hv, one_smul]
  refine ⟨{ toFun := fun ζ => ⟨Umat (α ζ) v v,
              (Matrix.mem_unitaryGroup_iff').mpr (Umat_unitary _ v v hv hv (hfix ζ))⟩
            map_one' := ?_
            map_mul' := ?_ }, ?_, ?_⟩
  · apply Subtype.ext
    exact Umat_one _ (fun A => by rw [map_one]; rfl) v hv
  · intro ζ η
    apply Subtype.ext
    exact (Umat_comp (α ζ) (α η) (α (ζ * η)) (fun A => by rw [map_mul]; rfl) v hv (hP η)).symm
  · exact (Umat_cont (fun ζ => α ζ) hα v).subtype_mk _
  · intro ζ A
    exact Umat_inner _ v v hv hv (hfix ζ) A
