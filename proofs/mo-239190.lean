import OMAStatements.S_mo_239190

open OMA.S_mo_239190 OMA.S_mo_239190.GroupoidData

lemma free_aux {G : Type} [Group G] (g : G) (x : Gᵐᵒᵖ) (h : MulOpposite.op g • x = x) :
    g = 1 := by
  have h3 : MulOpposite.op g * x = 1 * x := by rw [one_mul]; exact h
  exact (MulOpposite.op_eq_one_iff _).mp (mul_right_cancel h3)

theorem OMA.solution : type_of% @OMA.S_mo_239190.main := by
  refine ⟨?_, ?_⟩
  · let G := Multiplicative (ZMod 2)
    let X := Gᵐᵒᵖ
    let 𝒢 : GroupoidData X X :=
      { r := id, s := id, unit := id, mul := fun a _ => a, inv := id }
    let : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    refine ⟨X, X, G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      𝒢, ?_, ?_, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨Multiplicative.ofAdd 1, 1, ?_⟩⟩
      decide
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun x => rfl, fun x => rfl, ?_, ?_, fun a => rfl, fun a => rfl, ?_, ?_, ?_⟩
        · intro a b h; exact ⟨rfl, h⟩
        · intros; rfl
        · intro a; exact ⟨rfl, rfl⟩
        · intro a; rfl
        · intro a; rfl
      · exact continuous_of_discreteTopology
      · exact continuous_of_discreteTopology
      · exact continuous_of_discreteTopology
      · exact Topology.IsEmbedding.id
      · exact continuous_of_discreteTopology.continuousOn
      · exact Topology.IsOpenEmbedding.isLocalHomeomorph Topology.IsOpenEmbedding.id
    · intro a _; rfl
    · intro g x h
      exact free_aux g x h
    · intro g
      refine ⟨continuous_of_discreteTopology, continuous_of_discreteTopology, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun a b _ => rfl⟩
    · rintro ⟨a, g⟩ h
      have h' : a = MulOpposite.op g • a := h
      have hg : g = 1 := free_aux g a h'.symm
      subst hg
      rfl
    · intro F _ _ x hx
      apply subset_closure
      refine ⟨hx, ?_⟩
      rintro ⟨a, g⟩ h1 h2
      have h1' : a = x := h1
      have h2' : MulOpposite.op g • a = x := h2
      subst h1'
      have hg : g = 1 := free_aux g a h2'
      subst hg
      rfl
  · intro X A G _ _ _ _ _ 𝒢 _ _ hpr _ _
    constructor
    · intro hs g hg γ hγ
      have := hs (γ, g) (by simpa [semidirect] using hγ)
      simp [semidirect] at this
      exact hg this.2
    · intro h p hp
      obtain ⟨γ, g⟩ := p
      have hp' : 𝒢.r γ = MulOpposite.op g • 𝒢.s γ := hp
      by_cases hg : g = 1
      · subst hg
        simp at hp'
        have := hpr γ hp'
        exact Prod.ext this rfl
      · exact absurd hp' (h g hg γ)
