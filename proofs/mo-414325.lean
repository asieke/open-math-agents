import OMAStatements.S_mo_414325
import Mathlib

namespace OMA.S_mo_414325.Pf
open OMA.S_mo_414325 SetRel

theorem p1 (X Y U V : Type*) (R : SetRel X Y) (S : SetRel U V) :
    par R S ○ Function.graph Prod.swap = Function.graph Prod.swap ○ par S R := by
  ext ⟨⟨x, u⟩, ⟨v, y⟩⟩
  simp only [SetRel.mem_comp, Function.mem_graph, par]
  constructor
  · rintro ⟨⟨y', v'⟩, ⟨h1, h2⟩, h3⟩
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨(u, x), rfl, h2, h1⟩
  · rintro ⟨⟨u', x'⟩, h3, ⟨h1, h2⟩⟩
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨(y, v), ⟨h2, h1⟩, rfl⟩

theorem p2 (X Y Z W : Type*) (R : SetRel (X × Y) Z) (T : SetRel W X) :
    Function.Bijective (bend (X := X) (Y := Y) (Z := Z)) ∧
      bend (par T SetRel.id ○ R) = T ○ bend R := by
  refine ⟨⟨fun R R' h => ?_, fun T' => ⟨{p | (p.1.1, (p.1.2, p.2)) ∈ T'}, rfl⟩⟩, ?_⟩
  · ext ⟨⟨x, y⟩, z⟩
    have := congrArg (fun S : SetRel X (Y × Z) => (x, (y, z)) ∈ S) h
    exact Iff.of_eq this
  · ext ⟨w, ⟨y, z⟩⟩
    simp only [bend, par, SetRel.mem_comp, SetRel.mem_id]
    constructor
    · rintro ⟨⟨x, y'⟩, ⟨h1, h2⟩, h3⟩
      exact ⟨x, h1, by simp only at h2; subst h2; exact h3⟩
    · rintro ⟨x, h1, h3⟩
      exact ⟨(x, y), ⟨h1, rfl⟩, h3⟩

theorem p3 (X Y : Type*) (R : SetRel X Y) (S : SetRel Y X) :
    Snakes R S ↔ ∃ e : X ≃ Y, R = Function.graph e ∧ S = Function.graph e.symm := by
  constructor
  · rintro ⟨h1, h2⟩
    choose f hf using fun x => (h1 x x).2 rfl
    choose g hg using fun y => (h2 y y).2 rfl
    have hR : ∀ x y, x ~[R] y ↔ f x = y := by
      intro x y
      constructor
      · intro h; exact (h2 (f x) y).1 ⟨x, (hf x).2, h⟩
      · rintro rfl; exact (hf x).1
    have hS : ∀ y x, y ~[S] x ↔ g y = x := by
      intro y x
      constructor
      · intro h; exact (h1 (g y) x).1 ⟨y, (hg y).2, h⟩
      · rintro rfl; exact (hg y).1
    let e : X ≃ Y := ⟨f, g, fun x => (hS (f x) x).1 (hf x).2, fun y => (hR (g y) y).1 (hg y).2⟩
    refine ⟨e, ?_, ?_⟩
    · ext ⟨x, y⟩; exact (hR x y)
    · ext ⟨y, x⟩; exact (hS y x)
  · rintro ⟨e, rfl, rfl⟩
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · simp only [Function.mem_graph]
      constructor
      · rintro ⟨y, rfl, rfl⟩; simp
      · rintro rfl; exact ⟨e a, rfl, by simp⟩
    · simp only [Function.mem_graph]
      constructor
      · rintro ⟨y, rfl, rfl⟩; simp
      · rintro rfl; exact ⟨e.symm a, rfl, by simp⟩

theorem p4 (X Y : Type*) (cup : Unit → X × Y) (cap : Y × X → Unit)
    (h : ∀ x, ((cup ()).1, cap ((cup ()).2, x)) = (x, ())) : Subsingleton X :=
  ⟨fun a b => by
    have ha := congrArg Prod.fst (h a)
    have hb := congrArg Prod.fst (h b)
    simp only at ha hb
    rw [← ha, ← hb]⟩

theorem p5a (X : Type*) (m : SetRel (X × X) X) : Copies m ↔ ∃! f : X × X → X, Function.graph f = m := by
  constructor
  · rintro ⟨htot, hfun⟩
    choose f hf using htot
    have uniq : ∀ p u v, p ~[m] u → p ~[m] v → u = v := fun p u v hu hv =>
      ((hfun p u v).2 ⟨hu, hv⟩).2
    have hg : Function.graph f = m := by
      ext ⟨p, x⟩
      simp only [Function.mem_graph]
      constructor
      · rintro rfl; exact hf p
      · intro h; exact uniq p _ _ (hf p) h
    refine ⟨f, hg, fun g hg' => funext fun p => ?_⟩
    have : p ~[m] g p := by rw [← hg']; rfl
    exact uniq p _ _ this (hf p)
  · rintro ⟨f, rfl, -⟩
    refine ⟨fun p => ⟨f p, rfl⟩, fun p u v => ?_⟩
    simp only [Function.mem_graph]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩

theorem p5b (X : Type*) (m : SetRel (X × X) X) (e : Set X) :
    Frobenius m e ↔ m = matchRel X ∧ e = Set.univ := by
  constructor
  · rintro ⟨ha, hb, hc⟩
    have sub1 : ∀ x y u, (x, y) ~[m] u → x = u := fun x y u h => ((hc x y u u).2.1 ⟨h, rfl⟩).1
    have sub2 : ∀ x y u, (x, y) ~[m] u → u = y := fun x y u h => ((hc x y u u).1.1 ⟨h, rfl⟩).2
    have diag : ∀ x, (x, x) ~[m] x ∧ x ∈ e := by
      intro x
      obtain ⟨a, hae, ha'⟩ := (ha x x).2 rfl
      have := sub1 _ _ _ ha'
      subst this
      exact ⟨ha', hae⟩
    refine ⟨?_, Set.eq_univ_of_forall fun x => (diag x).2⟩
    ext ⟨⟨x, y⟩, u⟩
    simp only [matchRel, Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨sub1 _ _ _ h, (sub2 _ _ _ h).symm⟩
    · rintro ⟨h1, h2⟩
      subst h1; subst h2
      exact (diag _).1
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y u v => ?_⟩
    · simp only [matchRel, Set.mem_setOf_eq, Set.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl, rfl⟩; rfl
      · rintro rfl; exact ⟨x, rfl, rfl⟩
    · simp only [matchRel, Set.mem_setOf_eq, Set.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl, rfl⟩; rfl
      · rintro rfl; exact ⟨x, rfl, rfl⟩
    · simp only [matchRel, Set.mem_setOf_eq]
      constructor <;> constructor
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨rfl, ⟨rfl, rfl⟩⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩

theorem p5 (X : Type*) (m : SetRel (X × X) X) :
    (Copies m ↔ ∃! f : X × X → X, Function.graph f = m) ∧
      (∀ e, Frobenius m e ↔ m = matchRel X ∧ e = Set.univ) ∧
      (Copies m → ∀ e, Frobenius m e → Subsingleton X) := by
  refine ⟨p5a X m, p5b X m, fun hc e hf => ?_⟩
  obtain ⟨rfl, -⟩ := (p5b X m e).1 hf
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, hx⟩ := hc.1 (a, b)
  simp only [matchRel, Set.mem_setOf_eq] at hx
  rw [hx.1, hx.2]

theorem p6 (X : Type*) : Copies (meetRel X) ∧
      (∀ A B C : Set X, (A ∩ B) ∩ C = A ∩ (B ∩ C) ∧ Set.univ ∩ A = A ∧ A ∩ Set.univ = A) ∧
      (∀ Q : Set X → Set X → Prop, Conservative Q ↔ ∀ A B, Q A B ↔ Q A (A ∩ B)) ∧
      Conservative (fun A B : Set X => A ⊆ B) ∧
      Conservative (fun A B : Set X => (A ∩ B).Nonempty) ∧
      (∀ (A B : Set X) (R : SetRel X X) (z : X),
        (∃ x ∈ A, ∃ y, (∃ b ∈ B, y ~[R] b) ∧ (x,y) ~[matchRel X] z) ↔
          z ∈ A ∧ ∃ b ∈ B, z ~[R] b) := by
  refine ⟨(p5a _ _).2 ⟨_, rfl, fun g hg => Function.graph_injective hg⟩, fun A B C => ⟨Set.inter_assoc _ _ _, Set.univ_inter _, Set.inter_univ _⟩, fun Q => ⟨fun h A B => h A B (A ∩ B) (by rw [← Set.inter_assoc, Set.inter_self]), fun h A B C hBC => by rw [h A B, h A C, hBC]⟩, fun A B C h => ?_, fun A B C h => ?_, fun A B R z => ?_⟩
  · simp only
    rw [← Set.inter_eq_left, h, Set.inter_eq_left]
  · simp only
    rw [h]
  · simp only [matchRel, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, y, hy, rfl, rfl⟩; exact ⟨hx, hy⟩
    · rintro ⟨hz, hb⟩; exact ⟨z, hz, z, hb, rfl, rfl⟩

theorem keyF (X : Type*) (F : Set X → Set X) : Filters F ↔ ∃! C : Set X, ∀ A, F A = A ∩ C := by
  constructor
  · rintro ⟨hsub, hun⟩
    refine ⟨F Set.univ, fun A => ?_, fun C hC => by rw [hC, Set.univ_inter]⟩
    apply Set.Subset.antisymm
    · exact Set.subset_inter (hsub A) (by
        have := hun {A, Set.univ}
        rw [Set.sUnion_pair, Set.union_univ] at this
        rw [this, Set.image_pair, Set.sUnion_pair]
        exact Set.subset_union_left)
    · rintro x ⟨hxA, hxC⟩
      have h1 := hun ((fun a => ({a} : Set X)) '' Set.univ)
      have hU : ⋃₀ ((fun a => ({a} : Set X)) '' Set.univ) = Set.univ := by
        ext y; simp
      rw [hU] at h1
      rw [h1] at hxC
      obtain ⟨s, ⟨t, ⟨a, -, rfl⟩, rfl⟩, hxs⟩ := hxC
      have hxa : x ∈ ({a} : Set X) := hsub _ hxs
      rw [Set.mem_singleton_iff] at hxa
      subst hxa
      simp only at hxs
      have h2 := hun {{x}, A}
      have hxA' : {x} ∪ A = A := by simp [hxA]
      rw [Set.sUnion_pair, hxA', Set.image_pair, Set.sUnion_pair] at h2
      rw [h2]; exact Or.inl hxs
  · rintro ⟨C, hC, -⟩
    refine ⟨fun A => by rw [hC]; exact Set.inter_subset_left, fun U => ?_⟩
    ext x
    simp only [hC, Set.mem_inter_iff, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]
    aesop

theorem p7 (X : Type*) (F G : Set X → Set X) :
    (Filters F ↔ ∃! C : Set X, ∀ A, F A = A ∩ C) ∧
      (Filters F → Filters G → ∀ A, F (F A) = F A ∧ F (G A) = G (F A)) := by
  refine ⟨keyF X F, fun hF hG A => ?_⟩
  obtain ⟨C, hC, -⟩ := (keyF X F).1 hF
  obtain ⟨D, hD, -⟩ := (keyF X G).1 hG
  refine ⟨by rw [hC, hC, Set.inter_assoc, Set.inter_self], by rw [hC, hD, hD, hC]; ext; simp [and_assoc, and_comm, and_left_comm]⟩

end OMA.S_mo_414325.Pf

open OMA.S_mo_414325.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_414325.main :=
  ⟨p1, p2, p3, p4, p5, p6, p7⟩
