import OMAStatements.S_mo_67009

open OMA.S_mo_67009

lemma OMA_act_id {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (h : MonoidAlgebra k G) :
    MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id =
      (MonoidAlgebra.lift k k G (1 : G →* k) h) • LinearMap.id := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [map_add, add_smul, ih₁, ih₂]
  | single g c =>
    simp only [endActionAlgHom, MonoidAlgebra.lift_single, conjMonoidHom, MonoidHom.coe_mk,
      OneHom.coe_mk, MonoidHom.one_apply, MulOpposite.unop_smul, MulOpposite.unop_op,
      LinearMap.smul_apply, smul_eq_mul, mul_one]
    congr 1
    ext v
    simp [conjLinearMap]

lemma OMA_mem_annI {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (h : MonoidAlgebra k G) :
    (annEnd ρ).ringCon.mk' h ∈ annI ρ ↔
      MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id = 0 := by
  have hlift : ∀ h₁ h₂ : MonoidAlgebra k G,
      (annEnd ρ).ringCon.mk' h₁ = (annEnd ρ).ringCon.mk' h₂ →
      endActionAlgHom ρ h₁ = endActionAlgHom ρ h₂ := by
    intro h₁ h₂ hh
    have hrel : (annEnd ρ).ringCon h₁ h₂ := Quotient.exact hh
    have hmem : h₁ - h₂ ∈ annEnd ρ := ((annEnd ρ).rel_iff h₁ h₂).mp hrel
    rw [annEnd, TwoSidedIdeal.mem_ker] at hmem
    exact sub_eq_zero.mp (by simpa [map_sub] using hmem)
  unfold annI
  rw [TwoSidedIdeal.mem_mk']
  constructor
  · intro H
    exact H h rfl
  · intro H h' hh
    rw [hlift h' h hh]
    exact H

lemma OMA_mul_s {k G : Type} [Field k] [Group G] [Fintype G] (h : MonoidAlgebra k G) :
    h * (∑ g : G, MonoidAlgebra.single g (1 : k)) =
      (MonoidAlgebra.lift k k G (1 : G →* k) h) • (∑ g : G, MonoidAlgebra.single g (1 : k)) ∧
    (∑ g : G, MonoidAlgebra.single g (1 : k)) * h =
      (MonoidAlgebra.lift k k G (1 : G →* k) h) • (∑ g : G, MonoidAlgebra.single g (1 : k)) := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ =>
    constructor
    · rw [add_mul, ih₁.1, ih₂.1, map_add, add_smul]
    · rw [mul_add, ih₁.2, ih₂.2, map_add, add_smul]
  | single g c =>
    simp only [MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]
    constructor
    · rw [Finset.mul_sum]
      simp only [MonoidAlgebra.single_mul_single, mul_one]
      have hh := Equiv.sum_comp (Equiv.mulLeft g) (fun x => MonoidAlgebra.single x c)
      simp only [Equiv.coe_mulLeft] at hh
      rw [hh]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
    · rw [Finset.sum_mul]
      simp only [MonoidAlgebra.single_mul_single, one_mul]
      have hh := Equiv.sum_comp (Equiv.mulRight g) (fun x => MonoidAlgebra.single x c)
      simp only [Equiv.coe_mulRight] at hh
      rw [hh]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp

theorem OMA.solution : type_of% @OMA.S_mo_67009.main := by
  intro k G V _ _ _ _ _ _ ρ hcard
  classical
  set s : MonoidAlgebra k G := ∑ g : G, MonoidAlgebra.single g (1 : k) with hs
  set e : MonoidAlgebra k G := (Fintype.card G : k)⁻¹ • s with he
  have hεs : MonoidAlgebra.lift k k G (1 : G →* k) s = (Fintype.card G : k) := by
    rw [hs, map_sum]
    simp
  have hεe : MonoidAlgebra.lift k k G (1 : G →* k) e = 1 := by
    rw [he, map_smul, hεs, smul_eq_mul, inv_mul_cancel₀ hcard]
  have hmul : ∀ h : MonoidAlgebra k G,
      h * e = (MonoidAlgebra.lift k k G (1 : G →* k) h) • e ∧
      e * h = (MonoidAlgebra.lift k k G (1 : G →* k) h) • e := by
    intro h
    obtain ⟨h1, h2⟩ := OMA_mul_s (k := k) h
    rw [he]
    constructor
    · rw [mul_smul_comm, h1, smul_comm]
    · rw [smul_mul_assoc, h2, smul_comm]
  let q := (annEnd ρ).ringCon.mk'
  refine ⟨TwoSidedIdeal.mk' {x | ∃ c : k, x = q (c • e)} ?_ ?_ ?_ ?_ ?_, ?_⟩
  · exact ⟨0, by simp [q]⟩
  · rintro x y ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c + d, by simp [q, add_smul]⟩
  · rintro x ⟨c, rfl⟩
    exact ⟨-c, by simp [q, neg_smul]⟩
  · rintro x y ⟨c, rfl⟩
    obtain ⟨h, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
    refine ⟨(MonoidAlgebra.lift k k G (1 : G →* k) h) * c, ?_⟩
    show q h * q (c • e) = q (_ • e)
    rw [← map_mul, mul_smul_comm, (hmul h).1, smul_smul, mul_comm]
  · rintro x y ⟨c, rfl⟩
    obtain ⟨h, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective y
    refine ⟨c * (MonoidAlgebra.lift k k G (1 : G →* k) h), ?_⟩
    show q (c • e) * q h = q (_ • e)
    rw [← map_mul, smul_mul_assoc, (hmul h).2, smul_smul]
  · constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro x hx
      rw [TwoSidedIdeal.mem_inf] at hx
      obtain ⟨hx1, hx2⟩ := hx
      rw [TwoSidedIdeal.mem_mk'] at hx1
      obtain ⟨c, rfl⟩ := hx1
      rw [TwoSidedIdeal.mem_bot]
      have h2 : MulOpposite.unop (endActionAlgHom ρ (c • e)) LinearMap.id = 0 :=
        (OMA_mem_annI ρ (c • e)).mp hx2
      rw [OMA_act_id, map_smul, hεe, smul_eq_mul, mul_one] at h2
      rcases smul_eq_zero.mp h2 with hc | hid
      · simp [q, hc]
      · have hV : Subsingleton V := by
          refine ⟨fun a b => ?_⟩
          have ha := LinearMap.congr_fun hid a
          have hb := LinearMap.congr_fun hid b
          simp only [LinearMap.id_apply, LinearMap.zero_apply] at ha hb
          rw [ha, hb]
        have hmem : c • e ∈ annEnd ρ := by
          rw [annEnd, TwoSidedIdeal.mem_ker]
          exact Subsingleton.elim _ _
        have := (TwoSidedIdeal.mem_iff _ _).mp hmem
        exact Quotient.sound this
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨h, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
      have : q h = q ((MonoidAlgebra.lift k k G (1 : G →* k) h) • e) +
          q (h - (MonoidAlgebra.lift k k G (1 : G →* k) h) • e) := by
        rw [← map_add]; congr 1; abel
      show q h ∈ _
      rw [this]
      refine add_mem (TwoSidedIdeal.mem_sup_left ?_) (TwoSidedIdeal.mem_sup_right ?_)
      · rw [TwoSidedIdeal.mem_mk']
        exact ⟨_, rfl⟩
      · rw [OMA_mem_annI, OMA_act_id, map_sub, map_smul, hεe]
        simp
