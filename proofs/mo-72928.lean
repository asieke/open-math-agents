import OMAStatements.S_mo_72928

/-!
Augmentation ideal modulo its square is the abelianization.

Write `I` for the augmentation ideal of `ℤ[G]`.

* `phi : ℤ[G] →+ Additive (G^ab)` is the additive extension of `g ↦ [g]`.  It satisfies
  `phi (a * b) = ε a • phi b + ε b • phi a`, hence kills `I * I` and descends to `phiBar` on `I / I²`.
* `psi : Additive (G^ab) →+ I / I²` comes from `g ↦ [g - 1]`, which is multiplicative because
  `gh - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1)`.
* `theta : ℤ[G] →+ I` is the additive extension of `g ↦ g - 1`; it is `a ↦ a - ε a • 1`, so it is the
  identity on `I`, and `psi ∘ phi = mkQ ∘ theta`.  This gives `psi ∘ phiBar = id`.
-/

namespace OMA.Sol72928

open OMA.S_mo_72928 MonoidAlgebra

variable (G : Type) [Group G]

/-- The additive extension of `g ↦ [g]` to the integral group ring. -/
noncomputable def phi : MonoidAlgebra ℤ G →+ Additive (Abelianization G) :=
  (Finsupp.liftAddHom fun g : G =>
    zmultiplesHom (Additive (Abelianization G)) (Additive.ofMul (Abelianization.of g))).comp
    coeffAddEquiv.toAddMonoidHom

theorem phi_single (g : G) (n : ℤ) :
    phi G (single g n) = n • Additive.ofMul (Abelianization.of g) := by
  simp [phi]

theorem aug_single (g : G) (n : ℤ) : augmentation G (single g n) = n := by
  simp [augmentation]

/-- `phi` is a derivation with respect to the augmentation. -/
theorem phi_mul (a b : MonoidAlgebra ℤ G) :
    phi G (a * b) = augmentation G a • phi G b + augmentation G b • phi G a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [add_mul, map_add, hx, hy, map_add, map_add, add_smul, smul_add]; abel
  | single g m =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, map_add, add_smul, smul_add]; abel
    | single h n =>
      rw [single_mul_single, phi_single, phi_single, phi_single, aug_single, aug_single]
      simp only [map_mul, ofMul_mul, smul_add, mul_smul]
      rw [smul_comm n m, add_comm]

/-- The additive extension of `g ↦ g - 1`, landing in the augmentation ideal. -/
noncomputable def theta : MonoidAlgebra ℤ G →+ AugIdeal G :=
  (Finsupp.liftAddHom fun g : G =>
    zmultiplesHom (AugIdeal G) (delta G g)).comp
    coeffAddEquiv.toAddMonoidHom

theorem theta_single (g : G) (n : ℤ) : theta G (single g n) = n • delta G g := by
  simp [theta]

theorem theta_coe (a : MonoidAlgebra ℤ G) :
    (theta G a : MonoidAlgebra ℤ G) = a - augmentation G a • (1 : MonoidAlgebra ℤ G) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Submodule.coe_add, hx, hy, map_add, add_smul]; abel
  | single g n =>
    rw [theta_single, aug_single]
    simp [delta, one_def, smul_sub, of_apply]

theorem theta_of_mem (a : AugIdeal G) : theta G (a : MonoidAlgebra ℤ G) = a := by
  apply Subtype.ext
  rw [theta_coe]
  have h : augmentation G (a : MonoidAlgebra ℤ G) = 0 := a.2
  rw [h]; simp

/-- `g ↦ [g - 1]` is additive modulo the square of the augmentation ideal. -/
theorem delta_mul (g h : G) :
    (augSquare G).mkQ (delta G (g * h)) =
      (augSquare G).mkQ (delta G g) + (augSquare G).mkQ (delta G h) := by
  rw [← map_add, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  apply Submodule.subset_span
  refine ⟨delta G g, delta G h, ?_⟩
  show (of ℤ G (g * h) - 1) - ((of ℤ G g - 1) + (of ℤ G h - 1)) =
    (of ℤ G g - 1) * (of ℤ G h - 1)
  rw [map_mul]
  noncomm_ring

noncomputable def psiMul : G →* Multiplicative (AugIdeal G ⧸ augSquare G) where
  toFun g := Multiplicative.ofAdd ((augSquare G).mkQ (delta G g))
  map_one' := by
    have : delta G 1 = 0 := by
      apply Subtype.ext; simp [delta, one_def]
    rw [this]; simp
  map_mul' g h := by
    rw [delta_mul]; rfl

/-- The map from the abelianization induced by `g ↦ [g - 1]`. -/
noncomputable def psi : Additive (Abelianization G) →+ (AugIdeal G ⧸ augSquare G) :=
  MonoidHom.toAdditiveLeft (Abelianization.lift (psiMul G))

theorem psi_of (g : G) :
    psi G (Additive.ofMul (Abelianization.of g)) = (augSquare G).mkQ (delta G g) := by
  simp [psi, psiMul]

theorem psi_phi (a : MonoidAlgebra ℤ G) : psi G (phi G a) = (augSquare G).mkQ (theta G a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single g n =>
    rw [phi_single, theta_single, map_zsmul, psi_of, map_zsmul]

theorem phi_delta (g : G) :
    phi G (delta G g : MonoidAlgebra ℤ G) = Additive.ofMul (Abelianization.of g) := by
  simp only [delta, of_apply, one_def, map_sub, phi_single]
  simp

noncomputable def phiLin : AugIdeal G →ₗ[ℤ] Additive (Abelianization G) :=
  ((phi G).comp (AugIdeal G).subtype.toAddMonoidHom).toIntLinearMap

theorem phiLin_apply (a : AugIdeal G) : phiLin G a = phi G (a : MonoidAlgebra ℤ G) := rfl

/-- `phi` kills the square of the augmentation ideal. -/
theorem augSquare_le : augSquare G ≤ LinearMap.ker (phiLin G) := by
  apply Submodule.span_le.mpr
  rintro z ⟨a, b, hz⟩
  have ha : augmentation G (a : MonoidAlgebra ℤ G) = 0 := a.2
  have hb : augmentation G (b : MonoidAlgebra ℤ G) = 0 := b.2
  show phiLin G z = 0
  rw [phiLin_apply, hz, phi_mul, ha, hb]; simp

noncomputable def phiBar : (AugIdeal G ⧸ augSquare G) →ₗ[ℤ] Additive (Abelianization G) :=
  (augSquare G).liftQ (phiLin G) (augSquare_le G)

theorem phiBar_mk (a : AugIdeal G) :
    phiBar G ((augSquare G).mkQ a) = phi G (a : MonoidAlgebra ℤ G) := rfl

theorem result : ∀ (G : Type) [Group G],
    ∃ e : (AugIdeal G ⧸ augSquare G) ≃+ Additive (Abelianization G),
      ∀ g, e ((augSquare G).mkQ (delta G g)) = Additive.ofMul (Abelianization.of g) := by
  intro G _
  refine ⟨AddMonoidHom.toAddEquiv (phiBar G).toAddMonoidHom (psi G) ?_ ?_, ?_⟩
  · refine AddMonoidHom.ext fun x => ?_
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
    show psi G (phiBar G ((augSquare G).mkQ a)) = (augSquare G).mkQ a
    rw [phiBar_mk, psi_phi, theta_of_mem]
  · refine AddMonoidHom.ext fun y => ?_
    obtain ⟨g, rfl⟩ : ∃ g : G, Additive.ofMul (Abelianization.of g) = y :=
      QuotientGroup.mk_surjective (s := commutator G) y
    show phiBar G (psi G (Additive.ofMul (Abelianization.of g))) =
      Additive.ofMul (Abelianization.of g)
    rw [psi_of, phiBar_mk, phi_delta]
  · intro g
    show phiBar G ((augSquare G).mkQ (delta G g)) = _
    rw [phiBar_mk, phi_delta]

end OMA.Sol72928

theorem OMA.solution : type_of% @OMA.S_mo_72928.main := by
  exact OMA.Sol72928.result
