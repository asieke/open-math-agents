import OMAStatements.S_mo_23734

open Set
open scoped Function

namespace OMA.S_mo_23734

lemma mem_homeomorph_image {X : Type} [TopologicalSpace X]
    (h : X ≃ₜ X) (S : Set X) (x : X) : h x ∈ h '' S ↔ x ∈ S := by
  change x ∈ h ⁻¹' (h '' S) ↔ x ∈ S
  rw [h.preimage_image]

lemma mem_prod_homeomorph_image {X : Type} [TopologicalSpace X]
    (h : X ≃ₜ X) (E : Set (X × X)) (x y : X) :
    (h x, h y) ∈ (h.prodCongr h) '' E ↔ (x, y) ∈ E :=
  mem_homeomorph_image (h.prodCongr h) E (x, y)

lemma mem_transported_plaque {X : Type} [TopologicalSpace X]
    {T U h : X ≃ₜ X} (conj : Function.Semiconj h T U)
    (E : Set (X × X)) (S : Set X) (x y : X) :
    h y ∈ plaque U ((h.prodCongr h) '' E) (h '' S) (h x) ↔ y ∈ plaque T E S x := by
  simp only [plaque, mem_ofPred_eq, mem_homeomorph_image]
  refine and_congr Iff.rfl (forall_congr' fun n ↦ ?_)
  rw [← conj.iterate_right n x, ← conj.iterate_right n y]
  exact mem_prod_homeomorph_image h E _ _

end OMA.S_mo_23734

open OMA.S_mo_23734

theorem OMA.solution : type_of% @OMA.S_mo_23734.main := by
  intro X _ T U h conj k E R scale partition
  have inverseConj : Function.Semiconj h T.symm U.symm := by
    intro x
    apply U.injective
    rw [U.apply_symm_apply, ← conj (T.symm x), T.apply_symm_apply]
  have forward := mem_transported_plaque conj E
  have backward := mem_transported_plaque inverseConj E
  have imageUniv : h '' (univ : Set X) = univ := image_univ_of_surjective h.surjective
  rcases scale with ⟨opened, diagonal, symmetric, expansive⟩
  rcases partition with ⟨cover, regular, disjoint, product, markov⟩
  refine ⟨⟨(h.prodCongr h).isOpenMap E opened, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨x, rfl⟩ := h.surjective x
    exact (mem_prod_homeomorph_image h E x x).mpr (diagonal x)
  · intro x y
    obtain ⟨x, rfl⟩ := h.surjective x
    obtain ⟨y, rfl⟩ := h.surjective y
    intro hxy
    exact (mem_prod_homeomorph_image h E y x).mpr
      (symmetric x y ((mem_prod_homeomorph_image h E x y).mp hxy))
  · intro x y
    obtain ⟨x, rfl⟩ := h.surjective x
    obtain ⟨y, rfl⟩ := h.surjective y
    intro hyForward hyBackward
    rw [← imageUniv] at hyForward hyBackward
    exact congrArg h (expansive x y
      ((forward univ x y).mp hyForward) ((backward univ x y).mp hyBackward))
  · intro x
    obtain ⟨x, rfl⟩ := h.surjective x
    obtain ⟨i, hxi⟩ := cover x
    exact ⟨i, mem_image_of_mem h hxi⟩
  · intro i
    obtain ⟨hne, hregular⟩ := regular i
    refine ⟨hne.image h, ?_⟩
    rw [← h.image_interior, ← h.image_closure, hregular]
  · intro i j hij
    rw [← h.image_interior, ← h.image_interior]
    exact disjoint_image_of_injective h.injective (disjoint i j hij)
  · intro i x hx y hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    obtain ⟨hxy, hex⟩ := product i x hx y hy
    refine ⟨(mem_prod_homeomorph_image h E x y).mpr hxy, ?_⟩
    exact (h.toEquiv.existsUnique_congr fun z ↦
      and_congr (forward (R i) x z).symm (backward (R i) y z).symm).mp hex
  · intro i j x
    obtain ⟨x, rfl⟩ := h.surjective x
    simp only [← conj x, ← h.image_interior, mem_homeomorph_image]
    intro hx hTx
    obtain ⟨forwardMarkov, backwardMarkov⟩ := markov i j x hx hTx
    constructor
    · intro y
      obtain ⟨y, rfl⟩ := h.surjective y
      rw [← conj y]
      intro hy
      exact (forward (R j) (T x) (T y)).mpr
        (forwardMarkov y ((forward (R i) x y).mp hy))
    · intro y
      obtain ⟨y, rfl⟩ := h.surjective y
      rw [← inverseConj y]
      intro hy
      exact (backward (R i) x (T.symm y)).mpr
        (backwardMarkov y ((backward (R j) (T x) y).mp hy))
  · intro δ hδ bound i
    apply Metric.hausdorffDist_le_of_mem_dist hδ
    · intro x hx
      exact ⟨h x, mem_image_of_mem h hx, bound x⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, (dist_comm (h x) x).le.trans (bound x)⟩
