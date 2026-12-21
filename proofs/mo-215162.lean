import OMAStatements.S_mo_215162
import Mathlib

namespace OMA.S_mo_215162

variable {X T : Type}


theorem part1 {X T : Type} [TopologicalSpace X] (D : Operations X T) {n : ℕ} (s : Fin n → T)
    (hc : ∀ i, IsCompact (D.supp (s i))) (hf : Full D s) : IsCompact (Set.univ : Set X) := by
  have hK : IsCompact (⋃ i, D.supp (s i)) := isCompact_iUnion hc
  have hall : ∀ E, D.supp E ⊆ ⋃ i, D.supp (s i) := by
    refine hf (fun E => D.supp E ⊆ ⋃ i, D.supp (s i)) ?_ ?_ ?_ ?_
    · intro i; exact Set.subset_iUnion (fun i => D.supp (s i)) i
    · intro E i hE; exact (D.shiftSupp E i).trans hE
    · intro E F h hF; exact (D.retractSupp E F h).trans hF
    · intro A B C h hA hC; exact (D.triangleSupp A B C h).trans (Set.union_subset hA hC)
  have : (Set.univ : Set X) = ⋃ i, D.supp (s i) := by
    ext x
    simp only [Set.mem_univ, true_iff]
    obtain ⟨E, hE⟩ := D.point x
    exact hall E hE
  rw [this]; exact hK

theorem fin_of_exact {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℂ A] [Module ℂ B] [Module ℂ C] (f : C →ₗ[ℂ] B) (g : B →ₗ[ℂ] A)
    (hfg : Function.Exact f g) [FiniteDimensional ℂ A] [FiniteDimensional ℂ C] :
    FiniteDimensional ℂ B := by
  have h1 : ((⊤ : Submodule ℂ B).map g).FG := IsNoetherian.noetherian _
  have h2 : ((⊤ : Submodule ℂ B) ⊓ LinearMap.ker g).FG := by
    rw [top_inf_eq, LinearMap.exact_iff.1 hfg, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map f
  exact ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g h1 h2⟩

theorem fin_prop {X T : Type} [TopologicalSpace X] {D : Operations X T} (H : ExtData D)
    {n : ℕ} (s : Fin n → T) (hf : Full D s) (F : T)
    (hb : ∀ i, FiniteDimensional ℂ (H.H (s i) F)) : ∀ E, FiniteDimensional ℂ (H.H E F) := by
  refine hf (fun E => FiniteDimensional ℂ (H.H E F)) hb ?_ ?_ ?_
  · intro E i hE
    obtain ⟨e⟩ := H.shift E F i
    exact LinearEquiv.finiteDimensional e.symm
  · intro E G h hG
    obtain ⟨f, hf⟩ := H.retract E G F h
    exact Module.Finite.of_injective f hf
  · intro A B C h hA hC
    obtain ⟨f, g, hfg⟩ := H.triangle A B C F h
    exact fin_of_exact f g hfg

theorem no_curve (V : ExtSpace) [FiniteDimensional ℂ V] (u : Module.End ℂ V)
    (W : ℂ → ExtSpace) (hW : ∀ a : ℂ, Nontrivial (W a))
    (hfs : ∀ a : ℂ, FiberSequence V (W a) (u - a • (1 : Module.End ℂ V))) : False := by
  obtain ⟨a, ha⟩ := (u.finite_hasEigenvalue).infinite_compl.nonempty
  have hinj : Function.Injective (u - a • (1 : Module.End ℂ V)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    apply ha
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    refine ⟨?_, hx0⟩
    rw [Module.End.mem_eigenspace_iff]
    have := LinearMap.mem_ker.1 hx
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at this
    exact sub_eq_zero.1 this
  have hsurj : Function.Surjective (u - a • (1 : Module.End ℂ V)) := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨g, h, e1, e2, e3⟩ := hfs a
  have hW' := hW a
  have hg : ∀ y, g y = 0 := fun y => (e1 y).2 (hsurj y)
  have hh : Function.Injective h := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    obtain ⟨y, hy⟩ := (e2 w).1 (LinearMap.mem_ker.1 hw)
    rw [← hy, hg]
  have hh0 : ∀ w, h w = 0 := by
    intro w
    have : (u - a • (1 : Module.End ℂ V)) (h w) = 0 := (e3 _).2 ⟨w, rfl⟩
    exact hinj (by rw [this, map_zero])
  obtain ⟨w, hw⟩ := exists_ne (0 : W a)
  exact hw (hh (by rw [hh0, map_zero]))

theorem main_proof : ∀ (X T : Type) [TopologicalSpace X] (D : Operations X T)
    (n : ℕ) (s : Fin n → T),
    ((∀ i, IsCompact (D.supp (s i))) → Full D s → IsCompact (Set.univ : Set X)) ∧
    (∀ H : ExtData D,
      (∀ i, Nonempty (H.H (s i) (s i) ≃ₗ[ℂ] ℂ)) →
      (∀ i j, i < j → Subsingleton (H.H (s j) (s i))) →
      Full D s → (∀ i, IsCompact (D.supp (s i))) ∧ IsCompact (Set.univ : Set X)) := by
  intro X T _ D n s
  refine ⟨fun hc hf => part1 D s hc hf, ?_⟩
  intro H hdiag hsub hf
  have hc : ∀ i, IsCompact (D.supp (s i)) := by
    by_contra hne
    push Not at hne
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min wellFounded_lt
      {i : Fin n | ¬ IsCompact (D.supp (s i))} hne
    have hb : ∀ j, FiniteDimensional ℂ (H.H (s j) (s i)) := by
      intro j
      rcases lt_trichotomy j i with hji | rfl | hij
      · have : IsCompact (D.supp (s j)) := by
          by_contra hj; exact hmin j hj hji
        exact H.proper _ _ this
      · obtain ⟨e⟩ := hdiag j
        exact LinearEquiv.finiteDimensional e.symm
      · have := hsub i j hij
        infer_instance
    have hall := fin_prop H s hf (s i) hb
    obtain ⟨C, Z, p, hCsub, hp, hF⟩ := H.curve (s i) hi
    obtain ⟨u, hu⟩ := hF (s i)
    exact no_curve (H.H C (s i)) u (fun a => H.H (Z a) (s i))
      (fun a => H.overlap (Z a) (s i) (p a) (hp a).2.2 (hp a).2.1 (hCsub (hp a).1)) hu
  exact ⟨hc, part1 D s hc hf⟩

end OMA.S_mo_215162

theorem OMA.solution : type_of% @OMA.S_mo_215162.main := OMA.S_mo_215162.main_proof
