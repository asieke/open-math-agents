import OMAStatements.S_mo_512584
import Mathlib.Order.Fin.Basic

open CategoryTheory

namespace OMA.Aux512584

abbrev Cc : Type := {p : ℕ × ℕ // 0 < p.1 + p.2}

def inc (a : Fin 2) (m : ℕ) : ℕ := if 0 < m then a.val else 0

def Phi (a : Fin 2) (c : Cc) : Cc :=
  ⟨(c.1.1 + inc a c.1.2, c.1.2), by
    have := c.2
    unfold inc
    split_ifs <;> simp only <;> omega⟩

lemma Phi_mono {a a' : Fin 2} {c c' : Cc} (ha : a ≤ a') (hc : c ≤ c') :
    Phi a c ≤ Phi a' c' := by
  obtain ⟨⟨n, m⟩, hp⟩ := c
  obtain ⟨⟨n', m'⟩, hp'⟩ := c'
  have h1 : n ≤ n' ∧ m ≤ m' := hc
  have h2 : a.val ≤ a'.val := ha
  show (n + inc a m, m) ≤ (n' + inc a' m', m')
  refine ⟨?_, h1.2⟩
  show n + inc a m ≤ n' + inc a' m'
  unfold inc
  have := h1.1
  have := h1.2
  split_ifs <;> omega

def F : Fin 2 × Cc ⥤ Cc where
  obj x := Phi x.1 x.2
  map f := homOfLE (Phi_mono (leOfHom f.1) (leOfHom f.2))
  map_id _ := rfl
  map_comp _ _ := rfl

def X0 : Cc := ⟨(1, 0), by decide⟩
def Y0 : Cc := ⟨(0, 1), by decide⟩

lemma Phi_X0 (a : Fin 2) : Phi a X0 = X0 := by
  simp [Phi, X0, inc]

lemma Phi_Y0 : Phi 0 Y0 = Y0 := by
  simp [Phi, Y0, inc]

lemma fixed_one (y : Cc) (hs : Phi 1 y ≤ y) : y.1.2 = 0 ∧ 0 < y.1.1 := by
  obtain ⟨⟨n, m⟩, hp⟩ := y
  have h : n + inc 1 m ≤ n ∧ m ≤ m := hs
  have h1 := h.1
  unfold inc at h1
  have hp' : 0 < n + m := hp
  show m = 0 ∧ 0 < n
  split_ifs at h1 <;> omega

lemma aux (y0 y1 : Cc) (hmap : y0 ≤ y1) (hs : Phi 1 y1 ≤ y1) : X0 ≤ y0 ∧ X0 ≤ y1 := by
  obtain ⟨h1, h2⟩ := fixed_one _ hs
  obtain ⟨⟨k, l⟩, hp⟩ := y0
  obtain ⟨⟨n, m⟩, hq⟩ := y1
  have h3 : k ≤ n ∧ l ≤ m := hmap
  have h1' : m = 0 := h1
  have h2' : 0 < n := h2
  have hp' : 0 < k + l := hp
  refine ⟨?_, ?_⟩
  · show (1, 0) ≤ (k, l)
    exact ⟨by omega, by omega⟩
  · show (1, 0) ≤ (n, m)
    exact ⟨by omega, by omega⟩

lemma X0_le (Y : Endofunctor.Algebra (OMA.S_mo_512584.globalEndofunctor F))
    (a : Fin 2) : X0 ≤ Y.a.obj a := by
  have hs : Phi 1 (Y.a.obj 1) ≤ Y.a.obj 1 := leOfHom (Y.str.app 1)
  have hmap : Y.a.obj 0 ≤ Y.a.obj 1 :=
    leOfHom (Y.a.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  have := aux _ _ hmap hs
  match a with
  | ⟨0, _⟩ => exact this.1
  | ⟨1, _⟩ => exact this.2

def Mal : Endofunctor.Algebra (OMA.S_mo_512584.globalEndofunctor F) where
  a := (Functor.const (Fin 2)).obj X0
  str :=
    { app := fun a => homOfLE (le_of_eq (Phi_X0 a))
      naturality := fun _ _ _ => Subsingleton.elim _ _ }

lemma Mal_init : Nonempty (Limits.IsInitial Mal) := by
  refine ⟨Limits.IsInitial.ofUniqueHom (fun Y => ?_) (fun Y f => ?_)⟩
  · exact
      { f :=
          { app := fun a => homOfLE (X0_le Y a)
            naturality := fun _ _ _ => Subsingleton.elim _ _ }
        h := by
          ext a
          exact Subsingleton.elim _ _ }
  · ext a
    exact Subsingleton.elim _ _

end OMA.Aux512584

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512584.main) := by
  intro h
  have h1 := (@h (Fin 2) OMA.Aux512584.Cc _ _ OMA.Aux512584.F OMA.Aux512584.Mal).mp
    OMA.Aux512584.Mal_init 0
  obtain ⟨hi⟩ := h1
  let Y : Endofunctor.Algebra (OMA.S_mo_512584.pointwiseEndofunctor OMA.Aux512584.F 0) :=
    { a := OMA.Aux512584.Y0
      str := homOfLE (le_of_eq OMA.Aux512584.Phi_Y0) }
  have h2 : OMA.Aux512584.X0 ≤ OMA.Aux512584.Y0 := leOfHom (hi.to Y).f
  have h3 : 1 ≤ 0 ∧ 0 ≤ 1 := h2
  exact absurd h3.1 (by decide)
