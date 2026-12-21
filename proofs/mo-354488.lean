import OMAStatements.S_mo_354488
import Mathlib

open OMA.S_mo_354488

theorem OMA.solution : type_of% @OMA.S_mo_354488.main := by
  intro K _ _ V U W _ _ _ _ _ _ _ _ D E pull push a b t s attached hV hW hD hpp hpp' hE1 hE2
    hab hta hsb hws
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let φ : W →ₗ[K] V ⧸ D := D.mkQ ∘ₗ (LinearMap.fst K V U ∘ₗ pull)
  have hφ : ∀ w, φ w = D.mkQ (pull w).1 := fun w => rfl
  have hker : LinearMap.ker φ = E := by
    ext w
    rw [LinearMap.mem_ker, hφ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h
      have h' : push (pull w) ∈ E := hE2 _ h
      rw [hpp] at h'
      have := E.smul_mem (2 : K)⁻¹ h'
      rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
    · exact hE1 w
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨v, rfl⟩ := D.mkQ_surjective x
    refine ⟨(2 : K)⁻¹ • push (v, 0), ?_⟩
    rw [hφ, map_smul, hpp', smul_smul, inv_mul_cancel₀ h2, one_smul]
  let i : (W ⧸ E) ≃ₗ[K] (V ⧸ D) :=
    (Submodule.quotEquivOfEq E (LinearMap.ker φ) hker.symm).trans
      (φ.quotKerEquivOfSurjective hsurj)
  have hi : ∀ w, i (E.mkQ w) = D.mkQ (pull w).1 := fun w => rfl
  have hVD : Module.finrank K (V ⧸ D) = 2 := by
    have := Submodule.finrank_quotient_add_finrank D
    omega
  have hE : Module.finrank K E = 20 := by
    have h1 := Submodule.finrank_quotient_add_finrank E
    have h3 := i.finrank_eq
    omega
  have hequiv : ∀ g x, i (s g x) = t g (i x) := by
    intro g x
    obtain ⟨w, rfl⟩ := E.mkQ_surjective x
    rw [hsb, hi, hi, hab, hta]
  refine ⟨hE, hVD, ⟨i, hi, hequiv⟩, ?_⟩
  obtain ⟨N, f, ρ, hN, hf, hatt, e, he⟩ := hws hE
  refine ⟨N, f, ρ, hN, hf, hatt, e.trans i, fun g x => ?_⟩
  simp only [LinearEquiv.trans_apply]
  rw [he, hequiv]
