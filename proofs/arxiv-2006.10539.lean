import OMAStatements.S_arxiv_2006_10539

namespace OMA.S_arxiv_2006_10539

theorem truth_substitution {W α κ : Type*} (R : W → W → Prop)
    (M : κ → W → Prop) (σ : α → Formula κ) (A : Formula α) (w : W) :
    (A.subst σ).truth R M w ↔ A.truth R (fun p x => (σ p).truth R M x) w := by
  induction A generalizing w with
  | atom p => rfl
  | bot => rfl
  | imp A B ihA ihB => simp only [Formula.subst, Formula.truth, ihA, ihB]
  | box A ih => simp only [Formula.subst, Formula.truth, ih]

theorem truth_on_closed_set {W α : Type*} (R : W → W → Prop)
    (V U : α → W → Prop) (s : Finset W)
    (closed : ∀ x y, x ∈ s → R x y → y ∈ s)
    (agreeOn : ∀ p x, x ∈ s → (V p x ↔ U p x))
    (A : Formula α) (w : W) (hw : w ∈ s) : A.truth R V w ↔ A.truth R U w := by
  induction A generalizing w with
  | atom p => exact agreeOn p w hw
  | bot => rfl
  | imp A B ihA ihB => simp only [Formula.truth, ihA w hw, ihB w hw]
  | box A ih =>
      change (∀ v, R w v → A.truth R V v) ↔ (∀ v, R w v → A.truth R U v)
      constructor
      · intro h v hv
        exact (ih v (closed w v hw hv)).mp (h v hv)
      · intro h v hv
        exact (ih v (closed w v hw hv)).mpr (h v hv)

def pointDisjunction {W κ : Type*} (D : W → Formula κ) : List W → Formula κ
  | [] => .bot
  | x :: xs => .imp (.imp (D x) .bot) (pointDisjunction D xs)

theorem truth_pointDisjunction {W κ : Type*} (R : W → W → Prop)
    (M : κ → W → Prop) (D : W → Formula κ) (xs : List W) (w : W) :
    (pointDisjunction D xs).truth R M w ↔ ∃ x ∈ xs, (D x).truth R M w := by
  classical
  induction xs with
  | nil => simp [pointDisjunction, Formula.truth]
  | cons x xs ih =>
      simp only [pointDisjunction, Formula.truth, ih, List.mem_cons]
      constructor
      · intro h
        by_cases hx : (D x).truth R M w
        · exact ⟨x, Or.inl rfl, hx⟩
        · obtain ⟨y, hy, hDy⟩ := h hx
          exact ⟨y, Or.inr hy, hDy⟩
      · rintro ⟨y, rfl | hy, hDy⟩ hnx
        · exact (hnx hDy).elim
        · exact ⟨y, hy, hDy⟩

end OMA.S_arxiv_2006_10539

open OMA.S_arxiv_2006_10539

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10539.main := by
  intro W α κ R trans M T agree finiteSuccessors definable
  ext A
  change (∀ σ : α → Formula κ, T (A.subst σ)) ↔
    ∀ V : α → W → Prop, ∀ w, A.truth R V w
  constructor
  · intro h V w
    classical
    choose D hD using definable
    let s := insert w (finiteSuccessors w).toFinset
    have hs (x : W) : x ∈ s ↔ x = w ∨ R w x := by
      change x ∈ insert w (finiteSuccessors w).toFinset ↔ _
      simp only [Finset.mem_insert, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have closed (x y : W) (hx : x ∈ s) (hxy : R x y) : y ∈ s := by
      rcases (hs x).mp hx with rfl | hwx
      · exact (hs y).mpr (Or.inr hxy)
      · exact (hs y).mpr (Or.inr (trans hwx hxy))
    let σ (p : α) := pointDisjunction D (s.filter (V p)).toList
    have hσ (p : α) (x : W) (hx : x ∈ s) : (σ p).truth R M x ↔ V p x := by
      change (pointDisjunction D (s.filter (V p)).toList).truth R M x ↔ _
      rw [truth_pointDisjunction]
      simp only [hD, Finset.mem_toList, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨_, hpy⟩, rfl⟩
        exact hpy
      · intro hpx
        exact ⟨x, ⟨hx, hpx⟩, rfl⟩
    have hw : w ∈ s := (hs w).mpr (Or.inl rfl)
    exact (truth_on_closed_set R _ V s closed hσ A w hw).mp
      ((truth_substitution R M σ A w).mp ((agree _).mp (h σ) w))
  · intro h σ
    exact (agree _).mpr fun w => (truth_substitution R M σ A w).mpr (h _ w)
