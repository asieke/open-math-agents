import OMAStatements.S_mo_318966
import Mathlib

namespace OMA.S_mo_318966

open CategoryTheory CategoryTheory.Limits


theorem delta_pow {R : Type} [CommRing R] (I : Ideal R) (f : R →+* R)
    (hf : ∀ a, f a - a ∈ I^2) : ∀ n : ℕ, ∀ x ∈ I^n, f x - x ∈ I^(n+1) := by
  intro n
  induction n with
  | zero =>
    intro x _
    rw [zero_add, pow_one]
    exact Ideal.pow_le_self two_ne_zero (hf x)
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have e : f (a*b) - a*b = (f a - a) * f b + a * (f b - b) := by rw [map_mul]; ring
      rw [e]
      apply Ideal.add_mem
      · have hfb : f b ∈ I := by
          have := I.add_mem hb (Ideal.pow_le_self two_ne_zero (hf b))
          rwa [add_sub_cancel] at this
        rw [pow_succ]; exact Ideal.mul_mem_mul (ih a ha) hfb
      · have e2 : I^n * I^2 = I^(n+1+1) := by rw [← pow_add]
        rw [← e2]; exact Ideal.mul_mem_mul ha (hf b)
    · intro x y hx hy
      have e : f (x+y) - (x+y) = (f x - x) + (f y - y) := by rw [map_add]; ring
      rw [e]; exact Ideal.add_mem _ hx hy

theorem part1 (R : Type) [CommRing R] (I : Ideal R) (hc : complete R I)
    (f : R →+* R) (hf : ∀ a, f a - a ∈ I^2) : Function.Bijective f := by
  constructor
  · intro x y hxy
    have hz : ∀ n, x - y ∈ I^n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := delta_pow I f hf n (x - y) ih
        rw [map_sub, hxy, sub_self, zero_sub, neg_mem_iff] at this
        exact this
    exact sub_eq_zero.1 (hc.1 _ hz)
  · intro y
    let u : ℕ → R := fun k => Nat.rec y (fun _ xk => y - (f xk - xk)) k
    have hu_succ : ∀ k, u (k+1) = y - (f (u k) - u k) := fun k => rfl
    have hu0 : u 0 = y := rfl
    clear_value u
    have hdiff : ∀ k, u (k+1) - u k ∈ I^(k+1) := by
      intro k
      induction k with
      | zero =>
        rw [hu_succ, hu0]
        have e : y - (f y - y) - y = -(f y - y) := by ring
        rw [e]; exact neg_mem (Ideal.pow_le_pow_right (by norm_num) (hf y))
      | succ k ih =>
        have e : u (k+1+1) - u (k+1) = -(f (u (k+1) - u k) - (u (k+1) - u k)) := by
          rw [hu_succ (k+1), map_sub]; linear_combination -(hu_succ k)
        rw [e]; exact neg_mem (delta_pow I f hf _ _ ih)
    have hcauchy : ∀ m n : ℕ, m ≤ n → u n - u m ∈ I^m := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => simp
      | succ n hmn ih =>
        have e : u (n+1) - u m = (u (n+1) - u n) + (u n - u m) := by ring
        rw [e]; exact Ideal.add_mem _ (Ideal.pow_le_pow_right (by omega) (hdiff n)) ih
    obtain ⟨x, hx⟩ := hc.2 u hcauchy
    refine ⟨x, ?_⟩
    have hz : ∀ m, f x - y ∈ I^m := by
      intro m
      cases m with
      | zero => simp
      | succ k =>
        have e : f x - y = (x - u (k+1)) + (f (x - u k) - (x - u k)) := by
          rw [hu_succ k, map_sub]; ring
        rw [e]; exact Ideal.add_mem _ (hx (k+1)) (delta_pow I f hf k _ (hx k))
    exact sub_eq_zero.1 (hc.1 _ hz)

theorem main_proof :
    (∀ (R : Type) [CommRing R] (I : Ideal R), complete R I →
      ∀ f : R →+* R, (∀ a, f a - a ∈ I^2) → Function.Bijective f) ∧
    (∀ (C D E : Type) [Category C] [Category D] [Category E]
      [Abelian C] [Abelian D] [Abelian E]
      (F : C ⥤ E) (G : D ⥤ E) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
      [PreservesFiniteLimits G] [PreservesFiniteColimits G]
      (U V : C) (X Y : D) (a : U ⟶ V) (b : X ⟶ Y)
      (L : F.obj U ≅ G.obj X) (M : F.obj V ≅ G.obj Y),
      L.hom ≫ G.map b = F.map a ≫ M.hom →
      ∃ e : F.obj (image a) ≅ G.obj (image b),
        ∀ (W : Type) [Category W] (stalk : E ⥤ W) (φ : stalk ⟶ stalk),
          φ.app (F.obj (image a)) ≫ (stalk.mapIso e).hom =
            (stalk.mapIso e).hom ≫ φ.app (G.obj (image b))) := by
  refine ⟨part1, ?_⟩
  intro C D E _ _ _ _ _ _ F G _ _ _ _ U V X Y a b L M h
  refine ⟨(PreservesImage.iso F a).symm ≪≫
    Limits.im.mapIso (Arrow.isoMk (f := Arrow.mk (F.map a)) (g := Arrow.mk (G.map b)) L M h) ≪≫
    PreservesImage.iso G b, ?_⟩
  intro W _ stalk φ
  exact (φ.naturality _).symm

end OMA.S_mo_318966

theorem OMA.solution : type_of% @OMA.S_mo_318966.main := OMA.S_mo_318966.main_proof
