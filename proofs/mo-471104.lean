import OMAStatements.S_mo_471104

namespace OMA.P_mo_471104

open Filter OMA.S_mo_471104
open scoped SetRel Uniformity

universe u v w

def chainFilter {X : Type u} {I : Type v} {Y : I → Type w}
    (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) : Filter (X × X) where
  sets := {R | ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R}
  univ_sets := by
    refine ⟨fun _ => Set.univ, ⟨fun _ _ => trivial, fun _ _ _ _ => trivial,
      fun _ => Set.subset_univ _, fun n i => ?_⟩, Set.subset_univ _⟩
    simp
  sets_of_superset := by
    rintro R S ⟨E, hE, h0⟩ hRS
    exact ⟨E, hE, h0.trans hRS⟩
  inter_sets := by
    rintro R S ⟨E, ⟨h1, h2, h3, h4⟩, h0⟩ ⟨F, ⟨k1, k2, k3, k4⟩, k0⟩
    refine ⟨fun n => E n ∩ F n, ⟨fun n x => ⟨h1 n x, k1 n x⟩,
      fun n x y h => ⟨h2 n x y h.1, k2 n x y h.2⟩, fun n => ?_, fun n i => ?_⟩,
      Set.inter_subset_inter h0 k0⟩
    · rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
      exact ⟨h3 n ⟨y, hxy.1, hyz.1⟩, k3 n ⟨y, hxy.2, hyz.2⟩⟩
    · exact @Filter.inter_mem _ (@uniformity (Y i) (U i)) _ _ (h4 n i) (k4 n i)

def chainCore {X : Type u} {I : Type v} {Y : I → Type w}
    (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) : UniformSpace.Core X :=
  UniformSpace.Core.mk' (chainFilter U f)
    (by
      rintro R ⟨E, ⟨h1, -, -, -⟩, h0⟩ x
      exact h0 (h1 0 x))
    (by
      rintro R ⟨E, ⟨h1, h2, h3, h4⟩, h0⟩
      exact ⟨E, ⟨h1, h2, h3, h4⟩, fun p hp => h0 (h2 0 p.1 p.2 hp)⟩)
    (by
      rintro R ⟨E, ⟨h1, h2, h3, h4⟩, h0⟩
      refine ⟨E 1, ⟨fun n => E (n + 1), ⟨fun n x => h1 _ x, fun n x y h => h2 _ x y h,
        fun n => h3 (n + 1), fun n i => h4 (n + 1) i⟩, subset_rfl⟩, (h3 0).trans h0⟩)

end OMA.P_mo_471104

open scoped SetRel Uniformity
open OMA.P_mo_471104

theorem OMA.solution : type_of% @OMA.S_mo_471104.main := by
  intro X I Y U f
  refine ⟨UniformSpace.ofCore (chainCore U f), ?_, ?_, ?_⟩
  · intro i R hR
    obtain ⟨E, ⟨h1, h2, h3, h4⟩, h0⟩ := hR
    exact @Filter.mem_of_superset _ (@uniformity (Y i) (U i)) _ _ (h4 0 i)
      (fun p hp => h0 hp)
  · intro W hW R hR
    let _ := W
    have key : ∀ s : SetRel X X, ∃ t : SetRel X X, s ∈ 𝓤 X →
        (t ∈ 𝓤 X ∧ SetRel.IsSymm t ∧ t ○ t ⊆ s) := by
      intro s
      by_cases hs : s ∈ 𝓤 X
      · obtain ⟨t, ht, ht2, ht3⟩ := comp_symm_mem_uniformity_sets hs
        exact ⟨t, fun _ => ⟨ht, ht2, ht3⟩⟩
      · exact ⟨s, fun h => absurd h hs⟩
    choose step hstep using key
    have hmem : ∀ n, step^[n] R ∈ 𝓤 X := by
      intro n
      induction n with
      | zero => exact hR
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (hstep _ ih).1
    have hE : ∀ n, step^[n+1] R = step (step^[n] R) := fun n =>
      Function.iterate_succ_apply' _ _ _
    refine ⟨fun n => step^[n+1] R, ⟨fun n x => refl_mem_uniformity (hmem (n+1)),
      fun n x y h => ?_, fun n => ?_, fun n i => ?_⟩, ?_⟩
    · have := (hstep _ (hmem n)).2.1
      change (x, y) ∈ step^[n+1] R at h
      change (y, x) ∈ step^[n+1] R
      rw [hE] at h ⊢
      exact SetRel.symm _ h
    · show step^[n+2] R ○ step^[n+2] R ⊆ step^[n+1] R
      rw [hE (n+1)]
      exact (hstep _ (hmem (n+1))).2.2
    · exact hW i (hmem (n+1))
    · show step^[1] R ⊆ R
      intro p hp
      have h3 := (hstep _ hR).2.2
      exact h3 ⟨p.2, hp, refl_mem_uniformity (hmem 1)⟩
  · intro R
    rfl
