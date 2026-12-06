import OMAStatements.S_mo_463226

open OMA.S_mo_463226

/-- automorphisms that send `G × 1` into `G × 1`, in both directions. -/
def PSub (G H : Type) [Group G] [Group H] : Subgroup (MulAut (G × H)) where
  carrier := {φ | (∀ g, (φ (g, 1)).2 = 1) ∧ ∀ g, (φ⁻¹ (g, 1)).2 = 1}
  one_mem' := by
    refine ⟨fun g => rfl, fun g => rfl⟩
  mul_mem' := by
    rintro φ ψ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun g => ?_, fun g => ?_⟩
    · have e : ψ (g, 1) = ((ψ (g, 1)).1, 1) := Prod.ext rfl (h3 g)
      show (φ (ψ (g, 1))).2 = 1
      rw [e]; exact h1 _
    · have e : φ⁻¹ (g, 1) = ((φ⁻¹ (g, 1)).1, 1) := Prod.ext rfl (h2 g)
      show (ψ⁻¹ (φ⁻¹ (g, 1))).2 = 1
      rw [e]; exact h4 _
  inv_mem' := by
    rintro φ ⟨h1, h2⟩
    exact ⟨h2, by simpa using h1⟩

lemma conj_mem_PSub (G H : Type) [Group G] [Group H] (c : G × H) :
    (MulAut.conj c : MulAut (G × H)) ∈ PSub G H := by
  have key : ∀ c : G × H, ∀ g : G, ((MulAut.conj c : MulAut (G × H)) (g, 1)).2 = 1 := by
    intro c g
    simp [MulAut.conj_apply]
  refine ⟨key c, ?_⟩
  intro g
  have : (MulAut.conj c : MulAut (G × H))⁻¹ = MulAut.conj c⁻¹ := by
    simp
  rw [this]; exact key _ _

lemma prod_mem_PSub (G H : Type) [Group G] [Group H] (p : MulAut G × MulAut H) :
    prodAut G H p ∈ PSub G H := by
  refine ⟨fun g => ?_, fun g => ?_⟩
  · show (MulEquiv.prodCongr p.1 p.2 (g, 1)).2 = 1
    simp [MulEquiv.prodCongr]
  · have : (prodAut G H p)⁻¹ = prodAut G H p⁻¹ := (map_inv _ _).symm
    rw [this]
    show (MulEquiv.prodCongr p⁻¹.1 p⁻¹.2 (g, 1)).2 = 1
    simp [MulEquiv.prodCongr]

lemma inn_le_PSub (G H : Type) [Group G] [Group H] : Inn (G × H) ≤ PSub G H := by
  have hn : (MulAut.conj : G × H →* MulAut (G × H)).range.Normal := by
    refine ⟨?_⟩
    rintro _ ⟨c, rfl⟩ φ
    refine ⟨φ c, ?_⟩
    apply MulEquiv.ext
    intro x
    simp [MulAut.conj_apply, MulAut.mul_apply]
  have h1 : Inn (G × H) ≤ (MulAut.conj : G × H →* MulAut (G × H)).range :=
    Subgroup.normalClosure_le_normal (by rintro _ ⟨c, rfl⟩; exact ⟨c, rfl⟩)
  refine h1.trans ?_
  rintro _ ⟨c, rfl⟩
  exact conj_mem_PSub G H c

/-- the shear -/
def shearAut (k a : ℕ) :
    MulAut (FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)) where
  toFun x := (x.1, x.2 * FreeGroup.lift (fun _ : Fin k =>
      (Multiplicative.ofAdd (fun _ : Fin a => (1 : ℤ)))) x.1)
  invFun x := (x.1, x.2 * (FreeGroup.lift (fun _ : Fin k =>
      (Multiplicative.ofAdd (fun _ : Fin a => (1 : ℤ)))) x.1)⁻¹)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by
    refine Prod.ext rfl ?_
    simp only [Prod.snd_mul, Prod.fst_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _

lemma shearAut_pow (k a n : ℕ) (g : FreeGroup (Fin k)) (z : Multiplicative (Fin a → ℤ)) :
    ((shearAut k a ^ n) (g, z)) = (g, z * (FreeGroup.lift (fun _ : Fin k =>
      (Multiplicative.ofAdd (fun _ : Fin a => (1 : ℤ)))) g) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    refine Prod.ext rfl ?_
    show _ * _ = _
    rw [pow_succ]
    exact mul_assoc _ _ _

theorem OMA.solution : type_of% @OMA.S_mo_463226.main := by
  intro k a hk ha hfin
  have hidx := hfin.index_ne_zero
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hidx
    (QuotientGroup.mk (s := Inn (FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)))
      (shearAut k a))
  rw [← QuotientGroup.mk_pow] at hmem
  obtain ⟨p, ⟨q, rfl⟩, hp⟩ := hmem
  have hq : (prodAut _ _ q)⁻¹ * shearAut k a ^ n ∈ Inn _ := by
    rw [← QuotientGroup.eq]
    exact hp
  have hP : shearAut k a ^ n ∈ PSub (FreeGroup (Fin k)) (Multiplicative (Fin a → ℤ)) := by
    have h1 := (PSub (FreeGroup (Fin k)) (Multiplicative (Fin a → ℤ))).mul_mem
      (prod_mem_PSub _ _ q) (inn_le_PSub _ _ hq)
    simpa using h1
  have h2 := hP.1 (FreeGroup.of ⟨0, hk⟩)
  rw [shearAut_pow] at h2
  have h3 : (1 : Multiplicative (Fin a → ℤ)) * (FreeGroup.lift (fun _ : Fin k =>
      (Multiplicative.ofAdd (fun _ : Fin a => (1 : ℤ)))) (FreeGroup.of ⟨0, hk⟩)) ^ n = 1 :=
    h2
  rw [one_mul, FreeGroup.lift_apply_of, ← ofAdd_nsmul] at h3
  have h4 := congrFun (Multiplicative.ofAdd.injective (h3.trans rfl)) ⟨0, ha⟩
  simp at h4
  omega
