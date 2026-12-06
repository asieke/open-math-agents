import OMAStatements.S_mo_49333

open TensorProduct

namespace OMA.Mo49333Proof

open OMA.S_mo_49333

abbrev G : Type := ZMod 3
def H : Type := G → ℚ

noncomputable instance instCommRingH : CommRing H := inferInstanceAs (CommRing (G → ℚ))
noncomputable instance instAlgebraH : Algebra ℚ H := inferInstanceAs (Algebra ℚ (G → ℚ))

section general

variable {A B C A' B' : Type} [Ring A] [Ring B] [Ring C] [Ring A'] [Ring B']
  [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ C] [Algebra ℚ A'] [Algebra ℚ B']

/-- Scalar-valued product of two characters. -/
noncomputable def tl (f : A →ₐ[ℚ] ℚ) (g : B →ₐ[ℚ] ℚ) : A ⊗[ℚ] B →ₐ[ℚ] ℚ :=
  Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)

@[simp] theorem tl_tmul (f : A →ₐ[ℚ] ℚ) (g : B →ₐ[ℚ] ℚ) (a : A) (b : B) :
    tl f g (a ⊗ₜ[ℚ] b) = f a * g b := rfl

theorem tl_assoc_symm (f : A →ₐ[ℚ] ℚ) (g : B →ₐ[ℚ] ℚ) (h : C →ₐ[ℚ] ℚ)
    (x : A ⊗[ℚ] (B ⊗[ℚ] C)) :
    tl (tl f g) h ((Algebra.TensorProduct.assoc ℚ ℚ ℚ A B C).symm x) = tl f (tl g h) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [mul_assoc]
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tl_assoc (f : A →ₐ[ℚ] ℚ) (g : B →ₐ[ℚ] ℚ) (h : C →ₐ[ℚ] ℚ)
    (x : (A ⊗[ℚ] B) ⊗[ℚ] C) :
    tl f (tl g h) (Algebra.TensorProduct.assoc ℚ ℚ ℚ A B C x) = tl (tl f g) h x := by
  rw [← tl_assoc_symm]; simp

theorem tl_map (f : A' →ₐ[ℚ] ℚ) (g : B' →ₐ[ℚ] ℚ) (u : A →ₐ[ℚ] A') (v : B →ₐ[ℚ] B')
    (x : A ⊗[ℚ] B) :
    tl f g (Algebra.TensorProduct.map u v x) = tl (f.comp u) (g.comp v) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tl_comm (f : A →ₐ[ℚ] ℚ) (g : B →ₐ[ℚ] ℚ) (x : A ⊗[ℚ] B) :
    tl g f (Algebra.TensorProduct.comm ℚ A B x) = tl f g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- evaluation at a point -/
noncomputable def ev1 (a : G) : H →ₐ[ℚ] ℚ := Pi.evalAlgHom ℚ (fun _ => ℚ) a

@[simp] theorem ev1_apply (a : G) (h : H) : ev1 a h = h a := rfl

/-- `A ⊗ H` is `G → A`. -/
noncomputable def P (A : Type) [Ring A] [Algebra ℚ A] : A ⊗[ℚ] H ≃ₐ[ℚ] (G → A) :=
  Algebra.TensorProduct.piScalarRight ℚ ℚ A G

theorem P_tmul (a : A) (h : H) (b : G) : P A (a ⊗ₜ[ℚ] h) b = h b • a := rfl

theorem tl_P (φ : A →ₐ[ℚ] ℚ) (b : G) (z : A ⊗[ℚ] H) :
    φ (P A z b) = tl φ (ev1 b) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a h => simp [P_tmul, mul_comm]
  | add z w hz hw => simp only [map_add, Pi.add_apply, hz, hw]

theorem tl_mk (φ : A →ₐ[ℚ] ℚ) (b : G) (F : G → A) :
    tl φ (ev1 b) ((P A).symm F) = φ (F b) := by
  rw [← tl_P]; simp

theorem tl_inj {I : Type} (φ : I → (A →ₐ[ℚ] ℚ))
    (hφ : ∀ x y : A, (∀ i, φ i x = φ i y) → x = y) (x y : A ⊗[ℚ] H)
    (hxy : ∀ i b, tl (φ i) (ev1 b) x = tl (φ i) (ev1 b) y) : x = y := by
  apply (P A).injective
  funext b
  apply hφ
  intro i
  rw [tl_P, tl_P]
  exact hxy i b

end general

noncomputable def ev2 (a b : G) : H ⊗[ℚ] H →ₐ[ℚ] ℚ := tl (ev1 a) (ev1 b)
noncomputable def ev3 (a b c : G) : (H ⊗[ℚ] H) ⊗[ℚ] H →ₐ[ℚ] ℚ := tl (ev2 a b) (ev1 c)
noncomputable def ev4 (a b c d : G) : ((H ⊗[ℚ] H) ⊗[ℚ] H) ⊗[ℚ] H →ₐ[ℚ] ℚ :=
  tl (ev3 a b c) (ev1 d)

theorem ev2_inj (x y : H ⊗[ℚ] H) (h : ∀ a b, ev2 a b x = ev2 a b y) : x = y :=
  tl_inj (fun a => ev1 a) (fun _ _ hh => funext hh) x y h

theorem ev3_inj (x y : (H ⊗[ℚ] H) ⊗[ℚ] H) (h : ∀ a b c, ev3 a b c x = ev3 a b c y) : x = y :=
  tl_inj (fun p : G × G => ev2 p.1 p.2) (fun u v hh => ev2_inj u v (fun a b => hh (a, b))) x y
    (fun p c => h p.1 p.2 c)

theorem ev4_inj (x y : ((H ⊗[ℚ] H) ⊗[ℚ] H) ⊗[ℚ] H)
    (h : ∀ a b c d, ev4 a b c d x = ev4 a b c d y) : x = y :=
  tl_inj (fun p : G × G × G => ev3 p.1 p.2.1 p.2.2)
    (fun u v hh => ev3_inj u v (fun a b c => hh (a, b, c))) x y
    (fun p d => h p.1 p.2.1 p.2.2 d)

/-! ### The Hopf structure -/

/-- `h ↦ (b ↦ (a ↦ h (a + b)))` -/
noncomputable def Dfun : H →ₐ[ℚ] (G → H) where
  toFun h := fun b a => h (a + b)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

noncomputable def Δ : H →ₐ[ℚ] H ⊗[ℚ] H := (P H).symm.toAlgHom.comp Dfun

theorem ev2_Δ (a b : G) (h : H) : ev2 a b (Δ h) = h (a + b) := by
  have := tl_mk (ev1 a) b (Dfun h)
  exact this

theorem ev2_comp_Δ (a b : G) : (ev2 a b).comp Δ = ev1 (a + b) :=
  AlgHom.ext (fun h => ev2_Δ a b h)

noncomputable def Sant : H →ₐ[ℚ] Hᵐᵒᵖ where
  toFun h := MulOpposite.op (fun a => h (-a))
  map_one' := rfl
  map_mul' x y := by
    apply MulOpposite.unop_injective
    funext a
    exact mul_comm _ _
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem Sant_apply (h : H) (a : G) : MulOpposite.unop (Sant h) a = h (-a) := rfl

theorem one_apply (a : G) : (1 : H) a = 1 := rfl
theorem mul_apply (x y : H) (a : G) : (x * y) a = x a * y a := rfl
theorem add_apply (x y : H) (a : G) : (x + y) a = x a + y a := rfl
theorem zero_apply (a : G) : (0 : H) a = 0 := rfl
theorem smul_apply (r : ℚ) (x : H) (a : G) : (r • x) a = r * x a := rfl

/-! ### Evaluation of the structure maps -/

theorem ev3_assoc_symm_map_id_Δ (a b c : G) (x : H ⊗[ℚ] H) :
    ev3 a b c ((Algebra.TensorProduct.assoc ℚ ℚ ℚ H H H).symm
      (Algebra.TensorProduct.map (AlgHom.id ℚ H) Δ x)) = ev2 a (b + c) x := by
  unfold ev3 ev2
  rw [tl_assoc_symm, tl_map]
  rw [show (tl (ev1 b) (ev1 c)).comp Δ = ev1 (b + c) from ev2_comp_Δ b c, AlgHom.comp_id]

theorem ev3_map_Δ_id (a b c : G) (x : H ⊗[ℚ] H) :
    ev3 a b c (Algebra.TensorProduct.map Δ (AlgHom.id ℚ H) x) = ev2 (a + b) c x := by
  unfold ev3
  rw [tl_map, ev2_comp_Δ, AlgHom.comp_id]
  rfl

theorem ev2_comm (a b : G) (x : H ⊗[ℚ] H) :
    ev2 a b (Algebra.TensorProduct.comm ℚ H H x) = ev2 b a x := tl_comm _ _ x

theorem lid_eval (c : G) (x : H ⊗[ℚ] H) :
    (Algebra.TensorProduct.lid ℚ H
      (Algebra.TensorProduct.map (ev1 0) (AlgHom.id ℚ H) x)) c = ev2 0 c x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [zero_apply]
  | tmul u v => simp [ev2, smul_apply]
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]

theorem rid_eval (c : G) (x : H ⊗[ℚ] H) :
    (Algebra.TensorProduct.rid ℚ ℚ H
      (Algebra.TensorProduct.map (AlgHom.id ℚ H) (ev1 0) x)) c = ev2 c 0 x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [zero_apply]
  | tmul u v => simp [ev2, smul_apply, mul_comm]
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]

theorem ev2_idEpsId (a c : G) (x : (H ⊗[ℚ] H) ⊗[ℚ] H) :
    ev2 a c (idEpsId ℚ H (ev1 0) x) = ev3 a 0 c x := by
  unfold idEpsId ev2 ev3
  rw [tl_map, AlgHom.comp_id]
  congr 2
  apply AlgHom.ext
  intro y
  exact rid_eval a y

theorem ev4_oneTensor3 (a b c d : G) (x : (H ⊗[ℚ] H) ⊗[ℚ] H) :
    ev4 a b c d (oneTensor3 ℚ H x) = ev3 b c d x := by
  unfold oneTensor3 ev4
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  rw [tl_map, AlgHom.comp_id]
  rw [show (ev3 a b c).comp ((Algebra.TensorProduct.assoc ℚ ℚ ℚ H H H).symm : _ →ₐ[ℚ] _)
      = tl (ev1 a) (tl (ev1 b) (ev1 c)) from AlgHom.ext (fun y => tl_assoc_symm _ _ _ y)]
  rw [tl_assoc_symm]
  simp [ev3, ev2, one_apply]

theorem ev4_tensorOne3 (a b c d : G) (x : (H ⊗[ℚ] H) ⊗[ℚ] H) :
    ev4 a b c d (tensorOne3 ℚ H x) = ev3 a b c x := by
  unfold tensorOne3 ev4
  simp [one_apply]

theorem ev4_idDeltaId (a b c d : G) (x : (H ⊗[ℚ] H) ⊗[ℚ] H) :
    ev4 a b c d (idDeltaId ℚ H Δ x) = ev3 a (b + c) d x := by
  unfold idDeltaId ev4
  rw [tl_map, AlgHom.comp_id]
  conv_rhs => unfold ev3
  congr 2
  apply AlgHom.ext
  intro y
  exact ev3_assoc_symm_map_id_Δ a b c y

theorem ev4_idIdDelta (a b c d : G) (x : (H ⊗[ℚ] H) ⊗[ℚ] H) :
    ev4 a b c d (idIdDelta ℚ H Δ x) = ev3 a b (c + d) x := by
  unfold idIdDelta ev4
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  conv_lhs => unfold ev3
  rw [tl_assoc_symm, tl_map, AlgHom.comp_id]
  rw [show (tl (ev1 c) (ev1 d)).comp Δ = ev1 (c + d) from ev2_comp_Δ c d]
  rfl

theorem ev4_deltaIdId (a b c d : G) (x : (H ⊗[ℚ] H) ⊗[ℚ] H) :
    ev4 a b c d (deltaIdId ℚ H Δ x) = ev3 (a + b) c d x := by
  unfold deltaIdId ev4
  rw [tl_map, AlgHom.comp_id]
  conv_rhs => unfold ev3
  congr 2
  apply AlgHom.ext
  intro y
  exact ev3_map_Δ_id a b c y

theorem ev3_perm312 (a b c : G) (x : (H ⊗[ℚ] H) ⊗[ℚ] H) :
    ev3 a b c (perm312 ℚ H x) = ev3 c a b x := by
  unfold perm312 ev3 ev2
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  rw [tl_comm, tl_assoc]

theorem ev3_perm132 (a b c : G) (x : (H ⊗[ℚ] H) ⊗[ℚ] H) :
    ev3 a b c (perm132 ℚ H x) = ev3 a c b x := by
  unfold perm132 ev3 ev2
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  rw [tl_assoc_symm, tl_map, AlgHom.comp_id]
  rw [show (tl (ev1 b) (ev1 c)).comp (Algebra.TensorProduct.comm ℚ H H : _ →ₐ[ℚ] _)
      = tl (ev1 c) (ev1 b) from AlgHom.ext (fun y => tl_comm _ _ y)]
  rw [tl_assoc]

theorem ev3_perm231 (a b c : G) (x : (H ⊗[ℚ] H) ⊗[ℚ] H) :
    ev3 a b c (perm231 ℚ H x) = ev3 b c a x := by
  unfold perm231 ev3 ev2
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  rw [tl_assoc_symm, tl_comm]

theorem ev3_perm213 (a b c : G) (x : (H ⊗[ℚ] H) ⊗[ℚ] H) :
    ev3 a b c (perm213 ℚ H x) = ev3 b a c x := by
  unfold perm213 ev3 ev2
  rw [tl_map, AlgHom.comp_id]
  rw [show (tl (ev1 a) (ev1 b)).comp (Algebra.TensorProduct.comm ℚ H H).toAlgHom
      = tl (ev1 b) (ev1 a) from AlgHom.ext (fun y => tl_comm _ _ y)]

/-! ### Antipode maps -/

theorem antipodeLeft_eval (c : G) (x : H ⊗[ℚ] H) :
    antipodeLeftMap ℚ H Sant 1 x c = ev2 (-c) c x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [zero_apply]
  | tmul u v => simp [antipodeLeftMap, ev2, mul_apply, Sant_apply]
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]

theorem antipodeRight_eval (c : G) (x : H ⊗[ℚ] H) :
    antipodeRightMap ℚ H Sant 1 x c = ev2 c (-c) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [zero_apply]
  | tmul u v => simp [antipodeRightMap, ev2, mul_apply, Sant_apply]
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]

theorem antipodePhi_eval (c : G) (x : (H ⊗[ℚ] H) ⊗[ℚ] H) :
    antipodePhiMap ℚ H Sant 1 1 x c = ev3 c (-c) c x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [zero_apply]
  | tmul u v => simp [antipodePhiMap, ev3, mul_apply, antipodeRight_eval]
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]

theorem antipodePhiInv_eval (c : G) (x : (H ⊗[ℚ] H) ⊗[ℚ] H) :
    antipodePhiInvMap ℚ H Sant 1 1 x c = ev3 (-c) c (-c) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [zero_apply]
  | tmul u v => simp [antipodePhiInvMap, ev3, mul_apply, antipodeLeft_eval, Sant_apply]
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]

theorem H_ext (x y : H) (h : ∀ c, x c = y c) : x = y := funext h

/-! ### The twist and the associator -/

/-- The symmetric normalized twist. -/
def f (a b : G) : ℚ := if a = 1 ∧ b = 1 then 2 else 1

theorem f_ne (a b : G) : f a b ≠ 0 := by
  unfold f; split_ifs <;> norm_num

theorem f_symm (a b : G) : f a b = f b a := by
  unfold f; simp [and_comm]

theorem f_zero_left (b : G) : f 0 b = 1 := by
  have h : ¬ ((0 : G) = 1) := by decide
  unfold f; simp [h]

theorem f_zero_right (a : G) : f a 0 = 1 := by rw [f_symm, f_zero_left]

/-- The coboundary of the twist. -/
def φ (a b c : G) : ℚ := f b c * f a (b + c) / (f (a + b) c * f a b)

theorem φ_ne (a b c : G) : φ a b c ≠ 0 := by
  unfold φ
  exact div_ne_zero (mul_ne_zero (f_ne _ _) (f_ne _ _)) (mul_ne_zero (f_ne _ _) (f_ne _ _))

theorem φ_mid (a c : G) : φ a 0 c = 1 := by
  unfold φ
  rw [zero_add, add_zero, f_zero_left, f_zero_right, one_mul, mul_one]
  exact div_self (f_ne a c)

theorem φ_pentagon (a b c d : G) :
    φ b c d * φ a (b + c) d * φ a b c = φ a b (c + d) * φ (a + b) c d := by
  unfold φ
  simp only [add_assoc]
  have h1 := f_ne c d
  have h2 := f_ne b (c + d)
  have h3 := f_ne (b + c) d
  have h4 := f_ne b c
  have h5 := f_ne a (b + (c + d))
  have h6 := f_ne (a + (b + c)) d
  have h7 := f_ne a (b + c)
  have h8 := f_ne (a + b) c
  have h9 := f_ne a b
  have h10 := f_ne (a + b) (c + d)
  field_simp

theorem φ_hex1 (a b c : G) : φ c a b * φ a b c = φ a c b := by
  unfold φ
  rw [f_symm c (a + b), add_comm c a, f_symm c a, f_symm b c, add_comm b c]
  have h1 := f_ne a b
  have h2 := f_ne (a + b) c
  have h3 := f_ne (a + c) b
  have h4 := f_ne a c
  have h5 := f_ne c b
  have h6 := f_ne a (c + b)
  field_simp

theorem φ_hex2 (a b c : G) : φ b a c = φ b c a * φ a b c := by
  unfold φ
  rw [f_symm c a, add_comm c a, f_symm (b + c) a, add_comm b a, f_symm b a]
  have h1 := f_ne a b
  have h2 := f_ne (a + b) c
  have h3 := f_ne a c
  have h4 := f_ne b c
  have h5 := f_ne b (a + c)
  have h6 := f_ne a (b + c)
  field_simp

theorem φ_anti1 (c : G) : φ c (-c) c = 1 := by
  unfold φ
  rw [neg_add_cancel, add_neg_cancel, f_zero_left, f_zero_right, f_symm (-c) c, mul_one, one_mul]
  exact div_self (f_ne _ _)

theorem φ_anti2 (c : G) : φ (-c) c (-c) = 1 := by
  unfold φ
  rw [neg_add_cancel, add_neg_cancel, f_zero_left, f_zero_right, f_symm (-c) c, mul_one, one_mul]
  exact div_self (f_ne _ _)

theorem φ_112 : φ 1 1 2 = 1 / 2 := by
  have h0 : ¬ ((2 : G) = 1) := by decide
  have h1 : ((1 : G) + 2) = 0 := by decide
  have h2 : ¬ ((1 : G) + 1 = 1) := by decide
  unfold φ
  rw [h1, f_zero_right]
  unfold f
  simp [h0, h2]

/-- Element of the triple tensor power with prescribed values. -/
def ofFun (g : G → ℚ) : H := g

theorem ofFun_apply (g : G → ℚ) (a : G) : ofFun g a = g a := rfl

noncomputable def mk3 (ψ : G → G → G → ℚ) : (H ⊗[ℚ] H) ⊗[ℚ] H :=
  (P (H ⊗[ℚ] H)).symm (fun c => (P H).symm (fun b => ofFun (fun a => ψ a b c)))

theorem ev3_mk3 (ψ : G → G → G → ℚ) (a b c : G) : ev3 a b c (mk3 ψ) = ψ a b c := by
  unfold ev3 mk3 ev2
  rw [tl_mk, tl_mk, ev1_apply, ofFun_apply]

noncomputable def Φu : ((H ⊗[ℚ] H) ⊗[ℚ] H)ˣ where
  val := mk3 φ
  inv := mk3 (fun a b c => (φ a b c)⁻¹)
  val_inv := by
    apply ev3_inj; intro a b c
    rw [map_mul, ev3_mk3, ev3_mk3, map_one]
    exact mul_inv_cancel₀ (φ_ne a b c)
  inv_val := by
    apply ev3_inj; intro a b c
    rw [map_mul, ev3_mk3, ev3_mk3, map_one]
    exact inv_mul_cancel₀ (φ_ne a b c)

theorem ev3_Φu_val (a b c : G) : ev3 a b c Φu.val = φ a b c := ev3_mk3 _ a b c
theorem ev3_Φu_inv (a b c : G) : ev3 a b c Φu.inv = (φ a b c)⁻¹ := ev3_mk3 _ a b c

/-- The triangular quasi-Hopf algebra. -/
noncomputable def Q : TriangularQuasiHopfAlgebra ℚ H where
  Δ := Δ
  ε := ev1 0
  Φ := Φu
  S := Sant
  α := 1
  β := 1
  R := 1
  counit_left h := by
    apply H_ext; intro c
    rw [lid_eval, ev2_Δ, zero_add]
  counit_right h := by
    apply H_ext; intro c
    rw [rid_eval, ev2_Δ, add_zero]
  quasi_coassoc h := by
    apply ev3_inj; intro a b c
    rw [map_mul, map_mul, ev3_assoc_symm_map_id_Δ, ev3_map_Δ_id, ev2_Δ, ev2_Δ, add_assoc,
      mul_comm]
  phi_counit := by
    apply ev2_inj; intro a c
    rw [ev2_idEpsId, map_one, ev3_Φu_val, φ_mid]
  pentagon := by
    apply ev4_inj; intro a b c d
    simp only [map_mul, ev4_oneTensor3, ev4_idDeltaId, ev4_tensorOne3, ev4_idIdDelta,
      ev4_deltaIdId, ev3_Φu_val]
    exact φ_pentagon a b c d
  antipode_left h := by
    apply H_ext; intro c
    rw [antipodeLeft_eval, ev2_Δ, neg_add_cancel, smul_apply, one_apply, mul_one]
    rfl
  antipode_right h := by
    apply H_ext; intro c
    rw [antipodeRight_eval, ev2_Δ, add_neg_cancel, smul_apply, one_apply, mul_one]
    rfl
  antipode_phi := by
    apply H_ext; intro c
    rw [antipodePhi_eval, ev3_Φu_val, φ_anti1, one_apply]
  antipode_phi_inv := by
    apply H_ext; intro c
    rw [antipodePhiInv_eval, ev3_Φu_inv, φ_anti2, one_apply, inv_one]
  quasi_cocomm h := by
    rw [Units.val_one, mul_one, one_mul]
    apply ev2_inj; intro a b
    rw [ev2_comm, ev2_Δ, ev2_Δ, add_comm]
  hexagon_left := by
    apply ev3_inj; intro a b c
    simp only [Units.val_one, map_one, map_mul, mul_one, ev3_perm312, ev3_perm132, ev3_Φu_val,
      ev3_Φu_inv]
    rw [mul_right_comm, φ_hex1]
    exact (mul_inv_cancel₀ (φ_ne a c b)).symm
  hexagon_right := by
    apply ev3_inj; intro a b c
    simp only [Units.val_one, map_one, map_mul, mul_one, ev3_perm231, ev3_perm213, ev3_Φu_val,
      ev3_Φu_inv]
    rw [φ_hex2 a b c]
    have h1 := φ_ne b c a
    have h2 := φ_ne a b c
    field_simp
  triangular := by
    rw [Units.val_one, map_one, mul_one]

end OMA.Mo49333Proof

theorem OMA.solution : type_of% @OMA.S_mo_49333.main := by
  refine ⟨OMA.Mo49333Proof.H, inferInstance, inferInstance, OMA.Mo49333Proof.Q, ?_, ?_, rfl⟩
  · have h : Module.finrank ℚ (OMA.Mo49333Proof.G → ℚ) = 3 := by
      rw [Module.finrank_fintype_fun_eq_card, ZMod.card]
    exact h
  · intro h
    have h2 := congrArg (OMA.Mo49333Proof.ev3 1 1 2) h
    rw [map_one] at h2
    have h3 : OMA.Mo49333Proof.ev3 1 1 2 OMA.Mo49333Proof.Q.Φ.val = 1 / 2 := by
      rw [← OMA.Mo49333Proof.φ_112]
      exact OMA.Mo49333Proof.ev3_Φu_val 1 1 2
    rw [h3] at h2
    norm_num at h2
