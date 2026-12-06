import OMAStatements.S_mo_19025

open Real

theorem hom_real {X : Type} [TopologicalSpace X] (f g : C(X, ℝ)) : f.Homotopic g := by
  refine ⟨{ toFun := fun p => (1 - (p.1 : ℝ)) * f p.2 + (p.1 : ℝ) * g p.2
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_ }⟩ <;> intro x <;> simp

theorem hom_nn {X : Type} [TopologicalSpace X] (f g : C(X, NNReal)) : f.Homotopic g := by
  refine ⟨{ toFun := fun p => Real.toNNReal ((1 - (p.1 : ℝ)) * (f p.2 : ℝ) + (p.1 : ℝ) * (g p.2 : ℝ))
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_ }⟩ <;> intro x <;> simp

noncomputable def gfun (y : ℝ) : ℝ := y * Real.cos (π * y)

theorem gfun_cont : Continuous gfun := by unfold gfun; fun_prop

theorem gfun_surj_Ici : ∀ z : ℝ, ∃ x : ℝ, 0 ≤ x ∧ gfun x = z := by
  intro z
  obtain ⟨n, hn⟩ := exists_nat_ge |z|
  have h2 : ∀ k : ℕ, gfun (2 * k) = 2 * k := by
    intro k
    unfold gfun
    have : Real.cos (π * (2 * k)) = 1 := by
      have := Real.cos_nat_mul_two_pi k
      rw [show π * (2 * (k:ℝ)) = k * (2 * π) by ring]; exact this
    rw [this]; ring
  have h1 : ∀ k : ℕ, gfun (2 * k + 1) = -(2 * k + 1) := by
    intro k
    unfold gfun
    have : Real.cos (π * (2 * k + 1)) = -1 := by
      rw [show π * (2 * (k:ℝ) + 1) = π + k * (2 * π) by ring, Real.cos_add_nat_mul_two_pi]; simp
    rw [this]; ring
  have hn0 : (n:ℝ) ≥ 0 := Nat.cast_nonneg n
  have hA : gfun (2 * n + 1) ≤ z := by
    rw [h1]; linarith [neg_abs_le z]
  have hB : z ≤ gfun (2 * n) := by
    rw [h2]; linarith [le_abs_self z]
  have hc : ContinuousOn gfun (Set.uIcc (2 * n) (2 * n + 1)) := gfun_cont.continuousOn
  have := intermediate_value_uIcc (a := (2 * n : ℝ)) (b := 2 * n + 1) hc
  have hz : z ∈ Set.uIcc (gfun (2 * n)) (gfun (2 * n + 1)) := by
    rw [Set.mem_uIcc]; right; exact ⟨hA, hB⟩
  obtain ⟨x, hx, hxz⟩ := this hz
  refine ⟨x, ?_, hxz⟩
  rw [Set.mem_uIcc] at hx
  rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

theorem not_homeo : ¬ Nonempty (ℝ ≃ₜ NNReal) := by
  rintro ⟨e⟩
  have hconn : IsPreconnected (({0}ᶜ : Set NNReal)) := by
    have : ({0}ᶜ : Set NNReal) = Set.Ioi 0 := by
      ext y; simp [pos_iff_ne_zero]
    rw [this]; exact isPreconnected_Ioi
  have h2 : IsPreconnected (e.symm '' ({0}ᶜ : Set NNReal)) :=
    hconn.image _ e.symm.continuous.continuousOn
  have h3 : e.symm '' ({0}ᶜ : Set NNReal) = {e.symm 0}ᶜ := by
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ h
      exact hy (e.symm.injective h)
    · intro hx
      refine ⟨e x, ?_, by simp⟩
      intro h
      apply hx
      rw [← h]; simp
  rw [h3, isPreconnected_iff_ordConnected] at h2
  set p := e.symm 0
  have a : p - 1 ∈ ({p}ᶜ : Set ℝ) := by simp
  have b : p + 1 ∈ ({p}ᶜ : Set ℝ) := by simp
  have := h2.out a b ⟨by linarith, by linarith⟩
  exact this rfl

theorem OMA.solution : type_of% @OMA.S_mo_19025.main := by
  let f : C(ℝ, NNReal) := ⟨Real.nnabs, Continuous.subtype_mk continuous_abs _⟩
  let g : C(NNReal, ℝ) := ⟨fun y => gfun (y : ℝ), gfun_cont.comp NNReal.continuous_coe⟩
  have hfx : ∀ x : ℝ, ((f x : NNReal) : ℝ) = |x| := fun x => rfl
  have hf : Function.Surjective f := by
    intro y; exact ⟨(y : ℝ), by show Real.nnabs (y:ℝ) = y; ext; simp⟩
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨x, hx, hxz⟩ := gfun_surj_Ici z
    exact ⟨⟨x, hx⟩, hxz⟩
  have hgf : Function.Surjective (⇑g ∘ ⇑f) := by
    intro z
    obtain ⟨x, hx, hxz⟩ := gfun_surj_Ici z
    refine ⟨x, ?_⟩
    simp only [Function.comp, g, f, ContinuousMap.coe_mk]
    rw [← hxz]; congr 1
    exact (hfx x).trans (abs_of_nonneg hx)
  have hfg : Function.Surjective (⇑f ∘ ⇑g) := hf.comp hg
  have hr1 : ∀ n : ℕ, Set.range ((⇑g ∘ ⇑f)^[n]) = Set.univ := fun n =>
    (hgf.iterate n).range_eq
  have hr2 : ∀ n : ℕ, Set.range ((⇑f ∘ ⇑g)^[n]) = Set.univ := fun n =>
    (hfg.iterate n).range_eq
  refine ⟨ℝ, NNReal, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, f, g, hom_real _ _, hom_nn _ _, ?_, ?_⟩
  · rintro ⟨N, N', h1, -⟩
    have := h1 1 (by rw [hr1]; trivial)
    simp only [g, f, ContinuousMap.coe_mk, gfun] at this
    rw [hfx] at this
    norm_num at this
  · rintro ⟨e⟩
    have s1 : (⋂ n : ℕ, Set.range ((⇑g ∘ ⇑f)^[n + 1])) = Set.univ := by
      exact Set.iInter_eq_univ.2 fun n => hr1 (n+1)
    have s2 : (⋂ n : ℕ, Set.range ((⇑f ∘ ⇑g)^[n + 1])) = Set.univ := by
      exact Set.iInter_eq_univ.2 fun n => hr2 (n+1)
    apply not_homeo
    exact ⟨((Homeomorph.setCongr s1).trans (Homeomorph.Set.univ ℝ)).symm.trans
      (e.trans ((Homeomorph.setCongr s2).trans (Homeomorph.Set.univ NNReal)))⟩
