import OMAStatements.S_mo_423203
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_423203
open scoped ZeroObject

theorem OMA.solution : type_of% @OMA.S_mo_423203.main := by
  intro C _ _ D _ n G Lines direct hdir
  have vmono : ∀ (V V' : C → Prop), (∀ Z, V Z → V' Z) → ∀ {Z : C} (p : Row C Z),
      valid V p → valid V' p := by
    intro V V' h Z p
    induction p with
    | nil => intro _; trivial
    | snoc p d ih =>
      rintro ⟨h1, h2, h3⟩
      exact ⟨ih h1, h _ h2, h3⟩
  have key : ∀ m i, i + m = n → ∀ (X : C) (p : Row C X), length p = m + 1 →
      valid (G.V i) p → ∃ K, G.V n K ∧ Nonempty (G.R p ≅ G.R (single K)) := by
    intro m
    induction m with
    | zero =>
      intro i hi X p hl hv
      cases p with
      | nil => simp [length] at hl
      | snoc q d =>
        cases q with
        | nil =>
          have hd : d = 0 := (isZero_zero C).eq_of_src _ _
          subst hd
          simp only [add_zero] at hi
          subst hi
          exact ⟨X, hv.2.1, ⟨Iso.refl _⟩⟩
        | snoc q' d' => simp [length] at hl
    | succ m ih =>
      intro i hi X p hl hv
      cases p with
      | nil => simp [length] at hl
      | snoc q e =>
        cases q with
        | nil => simp [length] at hl
        | snoc q d =>
          obtain ⟨⟨hq, hA, hqd⟩, hX, hde⟩ := hv
          obtain ⟨T, hT, hdead, u, hu⟩ := G.coordinates i (by omega) X hX
          have he' : Epi (biprod.desc e u) := by
            have : biprod.inr ≫ biprod.desc e u = u := biprod.inr_desc _ _
            exact epi_of_epi_fac this
          have hvalidT : valid (fun _ => True) ((q.snoc d).snoc e) :=
            vmono _ _ (fun _ _ => trivial) _ ⟨⟨hq, hA, hqd⟩, hX, hde⟩
          obtain ⟨iso1⟩ := G.add q d e u hdead hvalidT
          have hcomp : (d ≫ biprod.inl) ≫ biprod.desc e u = 0 := by
            rw [Category.assoc, biprod.inl_desc]
            exact hde
          have hk : kernel.lift (biprod.desc e u) (d ≫ biprod.inl) hcomp ≫
              kernel.ι (biprod.desc e u) = d ≫ biprod.inl := kernel.lift_ι _ _ _
          have hvalid2 : valid (fun _ => True)
              ((q.snoc (d ≫ biprod.inl)).snoc (biprod.desc e u)) := by
            refine ⟨⟨vmono _ _ (fun _ _ => trivial) _ hq, trivial, ?_⟩, trivial, hcomp⟩
            cases q with
            | nil => trivial
            | snoc q0 a =>
              show a ≫ d ≫ biprod.inl = 0
              rw [← Category.assoc]
              rw [show a ≫ d = 0 from hqd, zero_comp]
          obtain ⟨iso2⟩ := G.truncate q (d ≫ biprod.inl) (biprod.desc e u) _ he' hvalid2 hk
          have hVi1 : ∀ Z, G.V i Z → G.V (i+1) Z := G.next i
          have hker : G.V (i+1) (kernel (biprod.desc e u)) :=
            G.ker (i+1) _ _ _ (G.sum (i+1) _ _ (hVi1 _ hA) hT) (hVi1 _ hX) he'
          have hvq : valid (G.V (i+1))
              (q.snoc (kernel.lift (biprod.desc e u) (d ≫ biprod.inl) hcomp)) := by
            refine ⟨vmono _ _ hVi1 _ hq, hker, ?_⟩
            cases q with
            | nil => trivial
            | snoc q0 a =>
              show a ≫ kernel.lift (biprod.desc e u) (d ≫ biprod.inl) hcomp = 0
              rw [← cancel_mono (kernel.ι (biprod.desc e u)), Category.assoc, hk,
                ← Category.assoc, show a ≫ d = 0 from hqd, zero_comp, zero_comp]
          obtain ⟨K, hK, ⟨iso3⟩⟩ := ih (i+1) (by omega) _ _ (by simp [length] at hl ⊢; omega) hvq
          exact ⟨K, hK, ⟨iso1 ≪≫ iso2 ≪≫ iso3⟩⟩
  intro X p hl hv
  obtain ⟨K, hK, ⟨iso⟩⟩ := key n 0 (by omega) X p hl hv
  obtain ⟨l, ⟨iso'⟩⟩ := hdir K hK
  exact ⟨K, l, hK, ⟨iso⟩, ⟨iso ≪≫ iso'⟩⟩
