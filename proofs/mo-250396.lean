import OMAStatements.S_mo_250396

namespace OMA.P250396

open TrivSqZeroExt DualNumber

abbrev A := DualNumber ℚ

theorem der_fst (d : Derivation ℚ A A) (a : A) : (d a).fst = 0 := by
  have h : d ((ε : A) * ε) = 0 := by rw [eps_mul_eps]; exact map_zero d
  rw [Derivation.leibniz] at h
  have h1 : (d (ε : A)).fst = 0 := by
    have := congrArg snd h
    simp at this
    linarith
  have ha : a = algebraMap ℚ A a.fst + a.snd • (ε : A) := by
    ext <;> simp [algebraMap_eq_inl]
  rw [ha, map_add, d.map_algebraMap, d.map_smul]
  simp [h1]

def D0 : Derivation ℚ A A :=
  Derivation.mk' ((inrHom ℚ ℚ).comp (sndHom ℚ ℚ)) (by
    intro a b
    ext <;> simp
    ring)

theorem D0_ne : D0 ≠ 0 := by
  intro h
  have := congrArg (fun d : Derivation ℚ A A => (d (ε : A)).snd) h
  simp [D0] at this

theorem baer : Module.Baer A A := by
  intro I g
  by_cases hI : ∃ x ∈ I, x.fst ≠ 0
  · obtain ⟨x, hx, hx0⟩ := hI
    have hu : IsUnit x := by
      rw [isUnit_iff_isUnit_fst]; exact hx0.isUnit
    have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem _ hx hu
    subst htop
    exact ⟨g ∘ₗ (LinearMap.id.codRestrict ⊤ (fun _ => trivial)), fun x mem => rfl⟩
  · have hI : ∀ x ∈ I, x.fst = 0 := fun x hx => by
      by_contra h
      exact hI ⟨x, hx, h⟩
    by_cases he : (ε : A) ∈ I
    · have h0 : (ε : A) • (⟨ε, he⟩ : I) = 0 := by
        apply Subtype.ext; simp
      have h1 : (ε : A) * g ⟨ε, he⟩ = 0 := by
        rw [← smul_eq_mul, ← map_smul, h0, map_zero]
      have h2 : (g ⟨ε, he⟩).fst = 0 := by
        have := congrArg snd h1
        simpa using this
      refine ⟨LinearMap.toSpanSingleton A A (inl (g ⟨ε, he⟩).snd), fun x mem => ?_⟩
      have hx : (⟨x, mem⟩ : I) = (inl x.snd : A) • (⟨ε, he⟩ : I) := by
        apply Subtype.ext; ext <;> simp [hI x mem]
      rw [hx, map_smul]
      ext <;> simp [h2, hI x mem]
    · refine ⟨0, fun x mem => ?_⟩
      have hx0 : x = 0 := by
        by_contra hne
        apply he
        have hs : x.snd ≠ 0 := by
          intro hs; apply hne; ext <;> simp [hI x mem, hs]
        have : (ε : A) = (inl (x.snd)⁻¹ : A) * x := by ext <;> simp [hI x mem, hs]
        rw [this]; exact I.mul_mem_left _ mem
      subst hx0
      exact (map_zero g).symm

theorem not_ss : ¬ IsSemisimpleRing A := by
  intro hss
  obtain ⟨J, hJ⟩ := exists_isCompl (Ideal.span {(ε : A)} : Ideal A)
  have h1 : (1 : A) ∈ Ideal.span {(ε : A)} ⊔ J := by rw [hJ.sup_eq_top]; trivial
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  have hy' : (ε : A) * y ∈ J := J.mul_mem_left _ hy
  have he : (ε : A) * y = ε := by
    have : y = 1 - c * ε := by rw [← hxy]; ring
    rw [this]; ext <;> simp
  rw [he] at hy'
  have : (ε : A) ∈ Ideal.span {(ε : A)} ⊓ J := ⟨Ideal.subset_span rfl, hy'⟩
  rw [hJ.inf_eq_bot] at this
  have h0 : (ε : A) = 0 := this
  have := congrArg snd h0
  simp at this

theorem fin_Q : letI : Algebra A ℚ := TrivSqZeroExt.algebraBase ℚ ℚ; Module.Finite A ℚ := by
  let _ : Algebra A ℚ := TrivSqZeroExt.algebraBase ℚ ℚ
  refine Module.Finite.of_surjective (Algebra.linearMap A ℚ) ?_
  intro q
  exact ⟨inl q, rfl⟩

theorem not_proj : letI : Algebra A ℚ := TrivSqZeroExt.algebraBase ℚ ℚ; ¬ Module.Projective A ℚ := by
  let _ : Algebra A ℚ := TrivSqZeroExt.algebraBase ℚ ℚ
  intro hP
  have surj : Function.Surjective (Algebra.linearMap A ℚ) := fun q => ⟨inl q, rfl⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property (Algebra.linearMap A ℚ)
    (LinearMap.id : ℚ →ₗ[A] ℚ) surj
  have h1 : (h 1).fst = 1 := by
    have := LinearMap.congr_fun hh 1
    exact this
  have h2 : (ε : A) • (1 : ℚ) = 0 := by
    show (ε : A).fst * 1 = 0
    simp
  have h3 : (ε : A) * h 1 = 0 := by
    rw [← smul_eq_mul, ← map_smul, h2, map_zero]
  have := congrArg snd h3
  simp [h1] at this

end OMA.P250396

theorem OMA.solution : type_of% @OMA.S_mo_250396.main := by
  refine ⟨inferInstance, (inferInstance : Module.Finite ℚ (ℚ × ℚ)), Module.Baer.injective OMA.P250396.baer,
    OMA.P250396.not_ss, OMA.P250396.fin_Q, OMA.P250396.not_proj,
    ⟨OMA.P250396.D0, OMA.P250396.D0_ne⟩, OMA.P250396.der_fst⟩
