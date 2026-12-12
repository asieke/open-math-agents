import OMAStatements.S_mo_491312

open Set

namespace OMA.S_mo_491312

section

lemma descent_iff {A B : Type} [Group A] [Group B] (S : Subgroup (A × B)) :
    Descends (S : Set (A × B)) ↔ ∀ b, (1,b) ∈ S → b = 1 := by
  classical
  constructor
  · rintro ⟨f,hf⟩ b hb
    exact (hf _ hb).symm.trans (hf 1 S.one_mem)
  · intro h
    let f : A → B := fun a =>
      if p : ∃ b, (a,b) ∈ S then Classical.choose p else 1
    refine ⟨f,?_⟩
    rintro ⟨a,b⟩ hab
    have hp : ∃ v, (a,v) ∈ S := ⟨b,hab⟩
    have h1 := S.mul_mem (Classical.choose_spec hp) (S.inv_mem hab)
    change (a*a⁻¹,Classical.choose hp * b⁻¹) ∈ S at h1
    rw [mul_inv_cancel] at h1
    change f a = b
    unfold f
    rw [dif_pos hp]
    exact mul_inv_eq_one.mp (h _ h1)

lemma strips {i j : ℕ} {p : Pt} (hi : bridge i p) (hj : bridge j p) : i = j := by
  rw [bridge,abs_lt] at hi hj
  rcases lt_trichotomy i j with h|h|h
  · have ha : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith
  · exact h
  · have ha : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith

lemma overlap (p : Pt) : zone false p ∧ zone true p ↔ ∃ i, bridge i p := by
  simp only [zone,Bool.false_eq_true,if_false,if_true]
  constructor
  · rintro ⟨h|h,k|k⟩
    · linarith
    · exact k
    · exact h
    · exact h
  · exact fun h => ⟨Or.inr h,Or.inr h⟩

end

section

variable {G : Type} [Group G] {g : ℕ → G}

noncomputable def foot (i : ℕ) : Pt := (3*(i:ℝ),0)
noncomputable def top (i : ℕ) (b : Bool) : Pt := (3*(i:ℝ),if b then 1 else -1)

lemma walk (g : ℕ → G) (i : ℕ) (b : Bool) :
    Track g b 0 b (foot i) 1 := by
  have h1 : Line b 0 (top 0 b) := by
    intro t _
    right
    exact ⟨0,by simp [bridge,top]⟩
  have h2 : Line b (top 0 b) (top i b) := by
    intro t _
    left
    cases b <;> simp [top]
  have h3 : Line b (top i b) (foot i) := by
    intro t _
    right
    refine ⟨i,?_⟩
    simp [bridge,top,foot,abs_lt]
    constructor <;> linarith
  have h := Track.join (g:=g) (Track.join (Track.segment h1) (Track.segment h2)) (Track.segment h3)
  simpa using h

lemma generator (g : ℕ → G) (n : ℕ) : g n ∈ Hol g := by
  have h1 : Track g false 0 true (foot (n+1)) (g n) := by
    have h := Track.join (walk g (n+1) false)
      (Track.changeChart (i:=n+1) (by simp [bridge,foot]))
    simpa [seam] using h
  have h2 : Track g false 0 true (foot (n+1)) 1 := by
    have h := Track.join (Track.changeChart (i:=0) (by simp [bridge])) (walk g (n+1) true)
    simpa [seam] using h
  change Track g false 0 false 0 (g n)
  simpa using Track.join h1 h2.reverse

lemma trace_mem {b c : Bool} {p q : Pt} {x : G}
    (h : Track g b p c q x) : x ∈ Subgroup.closure (range g) := by
  induction h with
  | segment => exact Subgroup.one_mem _
  | @changeChart p i hi =>
    cases i with
    | zero => exact Subgroup.one_mem _
    | succ n => exact Subgroup.subset_closure (mem_range_self n)
  | reverse _ ih => exact Subgroup.inv_mem _ ih
  | join _ _ ih ik => exact Subgroup.mul_mem _ ik ih

end

section

variable {G : Type} [Group G] {g : ℕ → G}

def loopGroup (g : ℕ → G) : Subgroup G where
  carrier := Hol g
  one_mem' := by
    apply Track.segment
    intro t _
    exact Or.inr ⟨0,by simp [bridge]⟩
  mul_mem' := fun ha hb => Track.join hb ha
  inv_mem' := fun ha => Track.reverse ha

lemma realize (g : ℕ → G) : Hol g = (Subgroup.closure (range g) : Set G) := by
  have h : Subgroup.closure (range g) ≤ loopGroup g := by
    rw [Subgroup.closure_le]
    rintro _ ⟨n,rfl⟩
    exact generator g n
  exact Subset.antisymm (fun _ hx => trace_mem hx) (fun _ hx => h hx)

lemma obstruction {A B : Type} [Group A] [Group B] (b : B) (hb : b ≠ 1) :
    ¬ Descends (Hol (fun _ => ((1:A),b))) := by
  let g := fun _ : ℕ => ((1:A),b)
  intro h
  have h' := (descent_iff (loopGroup g)).mp h
  exact hb (h' b (generator g 0))

end

end OMA.S_mo_491312

open OMA.S_mo_491312

theorem OMA.solution : type_of% @OMA.S_mo_491312.main :=
  ⟨fun _ _ _ _ S => descent_iff S,fun _ _ _ => strips,overlap,
    fun _ _ g => realize g,fun _ _ _ _ => obstruction⟩
