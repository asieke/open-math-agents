import OMAStatements.S_mo_31689

open nonZeroDivisors

namespace OMA.Mo31689

lemma lift_aux {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (P Q : Submodule R K) (β c : R) (hc0 : c ≠ 0) (i0 : K)
    (hi0 : i0 ∈ P) (hi0' : i0 ≠ 0) (hc : ∀ i ∈ P, ∃ r : R, c • i = r • i0)
    (φ : (↥P ⧸ (Ideal.span {c * β} • ⊤ : Submodule R ↥P)) ≃ₗ[R]
      (↥Q ⧸ (Ideal.span {c * β} • ⊤ : Submodule R ↥Q))) :
    ∃ h : K, ∀ (i : ↥P) (j : ↥Q), Submodule.Quotient.mk j = φ (Submodule.Quotient.mk i) →
      ∃ y ∈ Q, h * (i : K) = (j : K) + β • y := by
  obtain ⟨j0, hj0⟩ := Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk ⟨i0, hi0⟩))
  refine ⟨(j0 : K) / i0, ?_⟩
  intro i j hij
  obtain ⟨r, hr⟩ := hc i i.2
  have key : Submodule.Quotient.mk (p := (Ideal.span {c * β} • ⊤ : Submodule R ↥Q))
      (c • j - r • j0) = 0 := by
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, hij,
      hj0, ← map_smul, ← map_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      sub_eq_zero]
    congr 2
    ext
    simp [hr]
  rw [Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at key
  obtain ⟨y, -, hy⟩ := key
  refine ⟨-(y : K), neg_mem y.2, ?_⟩
  have hy' := congrArg Subtype.val hy
  simp only [Submodule.coe_smul, Submodule.coe_sub, Algebra.smul_def, map_mul] at hy' hr ⊢
  have hC : algebraMap R K c ≠ 0 := by
    rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
  field_simp
  apply mul_left_cancel₀ hC
  linear_combination (j0 : K) * hr + i0 * hy'

lemma exists_c {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (B : FractionalIdeal R⁰ K) (w : K) (hw : w ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ ∀ y ∈ B, ∃ r : R, c • y = r • w := by
  obtain ⟨a, ha, hint⟩ := B.isFractional
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := R) w
  have hq0 : algebraMap R K q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hw
  refine ⟨a * p, mul_ne_zero (nonZeroDivisors.ne_zero ha) hp0, ?_⟩
  intro y hy
  obtain ⟨s, hs⟩ := hint y hy
  refine ⟨s * q, ?_⟩
  rw [Algebra.smul_def] at hs
  simp only [Algebra.smul_def, map_mul]
  field_simp
  linear_combination (-(algebraMap R K p)) * hs

lemma c_mul {R K : Type} [CommRing R] [Field K] [Algebra R K] (B : Submodule R K) (w : K)
    (c d : R) (hc : ∀ y ∈ B, ∃ r : R, c • y = r • w) :
    ∀ y ∈ B, ∃ r : R, (d * c) • y = r • w := by
  intro y hy
  obtain ⟨r, hr⟩ := hc y hy
  exact ⟨d * r, by rw [mul_smul, hr, mul_smul]⟩

lemma half {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (I J : FractionalIdeal R⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0)
    (H : ∀ α : R, α ≠ 0 →
      Nonempty ((↥(I : Submodule R K) ⧸
          (Ideal.span {α} • ⊤ : Submodule R ↥(I : Submodule R K))) ≃ₗ[R]
        (↥(J : Submodule R K) ⧸ (Ideal.span {α} • ⊤ : Submodule R ↥(J : Submodule R K))))) :
    I * (J / I) = J := by
  obtain ⟨xi, hxi0, hxi⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hI
  obtain ⟨xj, hxj0, hxj⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hJ
  have hm : ∀ x : R, x ≠ 0 → algebraMap R K x ≠ 0 := fun x hx => by
    rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
  set i0 := algebraMap R K xi
  set j0 := algebraMap R K xj
  obtain ⟨c1, hc1, hc1'⟩ := exists_c I i0 (hm _ hxi0)
  obtain ⟨c2, hc2, hc2'⟩ := exists_c J j0 (hm _ hxj0)
  -- a nonzero element of J / I
  obtain ⟨a, ha, ha'⟩ := exists_c I 1 one_ne_zero
  have hk : algebraMap R K a * j0 ∈ J / I := by
    rw [FractionalIdeal.mem_div_iff_of_ne_zero hI]
    intro y hy
    obtain ⟨r, hr⟩ := ha' y hy
    have : algebraMap R K a * j0 * y = r • j0 := by
      simp only [Algebra.smul_def, mul_one] at hr ⊢
      linear_combination j0 * hr
    rw [this]
    exact Submodule.smul_mem _ r hxj
  have hw : i0 * (algebraMap R K a * j0) ∈ I * (J / I) := FractionalIdeal.mul_mem_mul hxi hk
  have hw0 : i0 * (algebraMap R K a * j0) ≠ 0 :=
    mul_ne_zero (hm _ hxi0) (mul_ne_zero (hm _ ha) (hm _ hxj0))
  obtain ⟨β, hβ0, hβ'⟩ := exists_c J _ hw0
  have hβ : ∀ y ∈ J, β • y ∈ I * (J / I) := by
    intro y hy
    obtain ⟨r, hr⟩ := hβ' y hy
    rw [hr]
    exact Submodule.smul_mem _ r hw
  have hcI : ∀ i ∈ (I : Submodule R K), ∃ r : R, (c2 * c1) • i = r • i0 :=
    c_mul (I : Submodule R K) i0 c1 c2 hc1'
  have hcJ : ∀ i ∈ (J : Submodule R K), ∃ r : R, (c2 * c1) • i = r • j0 := by
    rw [mul_comm]
    exact c_mul (J : Submodule R K) j0 c2 c1 hc2'
  have hc0 : c2 * c1 ≠ 0 := mul_ne_zero hc2 hc1
  obtain ⟨φ⟩ := H _ (mul_ne_zero hc0 hβ0)
  obtain ⟨h, hh⟩ := lift_aux (I : Submodule R K) (J : Submodule R K) β _ hc0 i0 hxi
    (hm _ hxi0) hcI φ
  obtain ⟨g, hg⟩ := lift_aux (J : Submodule R K) (I : Submodule R K) β _ hc0 j0 hxj
    (hm _ hxj0) hcJ φ.symm
  have hhmem : h ∈ J / I := by
    rw [FractionalIdeal.mem_div_iff_of_ne_zero hI]
    intro y hy
    obtain ⟨j, hj⟩ := Submodule.Quotient.mk_surjective _
      (φ (Submodule.Quotient.mk ⟨y, hy⟩))
    obtain ⟨y', hy', e⟩ := hh ⟨y, hy⟩ j hj
    rw [show h * y = h * ((⟨y, hy⟩ : ↥(I : Submodule R K)) : K) from rfl, e]
    exact Submodule.add_mem (J : Submodule R K) j.2 (Submodule.smul_mem _ β hy')
  apply le_antisymm
  · rw [mul_comm]
    exact (FractionalIdeal.le_div_iff_mul_le hI).mp le_rfl
  · intro j hj
    obtain ⟨i, hi⟩ := Submodule.Quotient.mk_surjective _
      (φ.symm (Submodule.Quotient.mk ⟨j, hj⟩))
    obtain ⟨y1, hy1, e1⟩ := hg ⟨j, hj⟩ i hi
    obtain ⟨y2, hy2, e2⟩ := hh i ⟨j, hj⟩ (by rw [hi, LinearEquiv.apply_symm_apply])
    simp only at e1 e2
    have hgj : g * j ∈ I := by
      rw [e1]
      exact Submodule.add_mem (I : Submodule R K) i.2 (Submodule.smul_mem _ β hy1)
    have hsum : y2 + h * y1 ∈ J := by
      refine Submodule.add_mem (J : Submodule R K) hy2 ?_
      rw [FractionalIdeal.mem_div_iff_of_ne_zero hI] at hhmem
      exact hhmem y1 hy1
    have eq : j = g * j * h - β • (y2 + h * y1) := by
      rw [Algebra.smul_def] at e1 e2 ⊢
      linear_combination (-h) * e1 - e2
    rw [eq]
    exact Submodule.sub_mem ((I * (J / I) : FractionalIdeal R⁰ K) : Submodule R K)
      (FractionalIdeal.mul_mem_mul hgj hhmem) (hβ _ hsum)

end OMA.Mo31689

theorem OMA.solution : type_of% @OMA.S_mo_31689.main := by
  intro R K _ _ _ _ _ _ _ I J hI hJ H
  refine ⟨J / I, I / J, OMA.Mo31689.half I J hI hJ H, OMA.Mo31689.half J I hJ hI ?_⟩
  intro α hα
  obtain ⟨φ⟩ := H α hα
  exact ⟨φ.symm⟩
