import OMAStatements.S_mo_512703

namespace OMA.S_mo_512703.Aux
open OMA.S_mo_512703

theorem phi_wd {G : Type} [Group G] (A B : Subgroup G) :
    ∀ g h : G × G, (doubleCosetSetoid (A.prod A) (B.prod B)) g h →
      ((Quotient.mk (doubleCosetSetoid A B) g.1, Quotient.mk (doubleCosetSetoid A B) g.2) :
        DoubleCoset A B × DoubleCoset A B) =
      (Quotient.mk _ h.1, Quotient.mk _ h.2) := by
  rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, ⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, h⟩
  simp only [Prod.mk_mul_mk, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact Prod.ext (Quotient.sound ⟨a₁, ha₁, b₁, hb₁, rfl⟩) (Quotient.sound ⟨a₂, ha₂, b₂, hb₂, rfl⟩)

def phi {G : Type} [Group G] (A B : Subgroup G) :
    DoubleCoset (A.prod A) (B.prod B) → DoubleCoset A B × DoubleCoset A B :=
  Quotient.lift (fun g : G × G => ((Quotient.mk _ g.1, Quotient.mk _ g.2) :
    DoubleCoset A B × DoubleCoset A B)) (phi_wd A B)

theorem phi_bij {G : Type} [Group G] (A B : Subgroup G) : Function.Bijective (phi A B) := by
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn with | h g => ?_
    induction y using Quotient.inductionOn with | h h => ?_
    obtain ⟨g₁, g₂⟩ := g
    obtain ⟨h₁, h₂⟩ := h
    simp only [phi, Quotient.lift_mk, Prod.mk.injEq] at hxy
    obtain ⟨e1, e2⟩ := hxy
    obtain ⟨a₁, ha₁, b₁, hb₁, h1⟩ := Quotient.exact e1
    obtain ⟨a₂, ha₂, b₂, hb₂, h2⟩ := Quotient.exact e2
    apply Quotient.sound
    exact ⟨(a₁, a₂), ⟨ha₁, ha₂⟩, (b₁, b₂), ⟨hb₁, hb₂⟩, by simp [h1, h2]⟩
  · rintro ⟨x, y⟩
    induction x using Quotient.inductionOn with | h g => ?_
    induction y using Quotient.inductionOn with | h h => ?_
    exact ⟨Quotient.mk _ (g, h), rfl⟩

theorem phi_swap {G : Type} [Group G] (A B : Subgroup G) (x : DoubleCoset (A.prod A) (B.prod B)) :
    phi A B (swapDoubleCoset A B x) = (phi A B x).swap := by
  induction x using Quotient.inductionOn with | h g => ?_
  rfl

def psi {G : Type} [Group G] (A B : Subgroup G) : SwapOrbit A B → Sym2 (DoubleCoset A B) :=
  Quotient.lift (fun x => s((phi A B x).1, (phi A B x).2)) (by
    rintro x y (rfl | rfl)
    · rfl
    · show s((phi A B (swapDoubleCoset A B y)).1, (phi A B (swapDoubleCoset A B y)).2) =
        s((phi A B y).1, (phi A B y).2)
      rw [phi_swap]
      exact Sym2.eq_swap)

theorem psi_bij {G : Type} [Group G] (A B : Subgroup G) : Function.Bijective (psi A B) := by
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn with | h x => ?_
    induction y using Quotient.inductionOn with | h y => ?_
    change s((phi A B x).1, (phi A B x).2) = s((phi A B y).1, (phi A B y).2) at hxy
    apply Quotient.sound
    rcases Sym2.mk_eq_mk_iff.1 hxy with h | h
    · exact Or.inl ((phi_bij A B).1 h)
    · right
      apply (phi_bij A B).1
      rw [phi_swap, h]
  · intro z
    induction z using Sym2.ind with | h a b => ?_
    obtain ⟨x, hx⟩ := (phi_bij A B).2 (a, b)
    refine ⟨Quotient.mk _ x, ?_⟩
    change s((phi A B x).1, (phi A B x).2) = s(a, b)
    rw [hx]

end OMA.S_mo_512703.Aux

open OMA.S_mo_512703 OMA.S_mo_512703.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_512703.main := by
  intro G _ A B h2
  have hfin : Finite (DoubleCoset A B) := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (DoubleCoset A B)
  have hc : Fintype.card (DoubleCoset A B) = 2 := by rw [← Nat.card_eq_fintype_card, h2]
  constructor
  · rw [Nat.card_congr (Equiv.ofBijective _ (phi_bij A B)), Nat.card_prod, h2]
  · rw [Nat.card_congr (Equiv.ofBijective _ (psi_bij A B)), Nat.card_eq_fintype_card,
      Sym2.card, hc]
    rfl
