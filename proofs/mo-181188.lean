import OMAStatements.S_mo_181188

namespace OMA.Mo181188
open CategoryTheory OMA.S_mo_181188

structure Z where
  val : ℕ

def zle (i j : Z) : Prop :=
  i.val = j.val ∨ (i.val % 2 = 0 ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1))

instance : Preorder Z where
  le := zle
  le_refl i := Or.inl rfl
  le_trans i j k h1 h2 := by unfold zle at *; omega

lemma le_bound (i j : Z) (h : i ≤ j) : i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
  change zle i j at h
  unfold zle at h
  omega

abbrev XX : ℕ → SSet.{0} := fun _ => nerve Z

lemma key (a b : (degreewiseProduct XX).obj (Opposite.op (SimplexCategory.mk 0)))
    (h : ConnectedByEdges _ a b) :
    ∃ N : ℕ, ∀ n, ((a n).obj 0).val ≤ ((b n).obj 0).val + N ∧
      ((b n).obj 0).val ≤ ((a n).obj 0).val + N := by
  induction h with
  | rel x y hxy =>
    obtain ⟨e, rfl, rfl⟩ := hxy
    refine ⟨1, fun n => ?_⟩
    exact le_bound _ _ ((e n).hom.le)
  | refl x => exact ⟨0, fun n => by omega⟩
  | symm x y _ ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨N, fun n => (hN n).symm⟩
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨N, hN⟩ := ih1
    obtain ⟨M, hM⟩ := ih2
    exact ⟨N + M, fun n => by have := hN n; have := hM n; omega⟩

lemma step (k : ℕ) : ConnectedByEdges (nerve Z) (ComposableArrows.mk₀ (⟨k⟩ : Z))
    (ComposableArrows.mk₀ (⟨k + 1⟩ : Z)) := by
  rcases Nat.even_or_odd k with hk | hk
  · have h : (⟨k⟩ : Z) ≤ ⟨k + 1⟩ := by
      show k = k + 1 ∨ (k % 2 = 0 ∧ (k + 1 = k + 1 ∨ k = k + 1 + 1))
      obtain ⟨m, hm⟩ := hk; omega
    refine Relation.EqvGen.rel _ _ ⟨ComposableArrows.mk₁ (homOfLE h), ?_, ?_⟩
    · exact ComposableArrows.ext₀ rfl
    · exact ComposableArrows.ext₀ rfl
  · have h : (⟨k + 1⟩ : Z) ≤ ⟨k⟩ := by
      show k + 1 = k ∨ ((k + 1) % 2 = 0 ∧ (k = k + 1 + 1 ∨ k + 1 = k + 1))
      obtain ⟨m, hm⟩ := hk; omega
    refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨ComposableArrows.mk₁ (homOfLE h), ?_, ?_⟩)
    · exact ComposableArrows.ext₀ rfl
    · exact ComposableArrows.ext₀ rfl

lemma conn (n : ℕ) : ConnectedByEdges (nerve Z) (ComposableArrows.mk₀ (⟨0⟩ : Z))
    (ComposableArrows.mk₀ (⟨n⟩ : Z)) := by
  induction n with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih => exact Relation.EqvGen.trans _ _ _ ih (step k)

end OMA.Mo181188

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181188.main) := by
  intro h
  obtain ⟨N, hN⟩ := OMA.Mo181188.key (fun _ => CategoryTheory.ComposableArrows.mk₀ (⟨0⟩ : OMA.Mo181188.Z))
    (fun n => CategoryTheory.ComposableArrows.mk₀ (⟨n⟩ : OMA.Mo181188.Z))
    (h _ _ _ (fun n => OMA.Mo181188.conn n))
  have := (hN (N + 1)).2
  change N + 1 ≤ 0 + N at this
  omega
