import OMAStatements.S_mo_262815
import Mathlib

open OMA.S_mo_262815

theorem OMA.solution : type_of% @OMA.S_mo_262815.main := by
  have hdiff : ∀ (T : Window) (z : Raw T), differential T z = 0 ↔
      (T.b₀ z.1 = T.b₁ z.1 + T.e z.2 ∧ T.a₀ z.2 = T.a₁ z.2) := by
    intro T z
    simp only [differential, Prod.mk_eq_zero, AddMonoidHom.sub_apply]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, sub_eq_zero.mp h2⟩
      rw [sub_sub, sub_eq_zero] at h1
      exact h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, sub_eq_zero.mpr h2⟩
      rw [sub_sub, sub_eq_zero]
      exact h1
  let mk : ∀ (T : Window) (z : Raw T), differential T z = 0 → Descent T := fun T z hz =>
    { obj := z.1
      iso := ⟨z.2, ((hdiff T z).mp hz).1.symm⟩
      coherence := ((hdiff T z).mp hz).2 }
  have hfd : ∀ (T : Window) (x : Descent T), differential T (forgetData x) = 0 := by
    intro T x
    rw [hdiff]
    exact ⟨x.iso.target.symm, x.coherence⟩
  have hchange : ∀ (T : Window) (x y : Raw T),
      Nonempty (Change T x y) ↔ ∃ t, y - x = boundary T t := by
    intro T x y
    constructor
    · rintro ⟨⟨u, ⟨v, hv⟩, hc⟩⟩
      dsimp only at hc
      refine ⟨(u, v), Prod.ext ?_ ?_⟩
      · show y.1 - x.1 = (T.u₀ - T.u₁) u + T.d v
        rw [AddMonoidHom.sub_apply, ← sub_eq_zero,
          show y.1 - x.1 - (T.u₀ u - T.u₁ u + T.d v) = (y.1 + T.u₁ u) - (x.1 + T.u₀ u + T.d v) by
            abel, ← hv, sub_self]
      · show y.2 - x.2 = (T.v₀ - T.v₁) v
        rw [AddMonoidHom.sub_apply, ← sub_eq_zero,
          show y.2 - x.2 - (T.v₀ v - T.v₁ v) = (y.2 + T.v₁ v) - (x.2 + T.v₀ v) by abel, ← hc,
          sub_self]
    · rintro ⟨⟨u, v⟩, h⟩
      have h1 : y.1 - x.1 = T.u₀ u - T.u₁ u + T.d v := congrArg Prod.fst h
      have h2 : y.2 - x.2 = T.v₀ v - T.v₁ v := congrArg Prod.snd h
      refine ⟨⟨u, ⟨v, ?_⟩, ?_⟩⟩
      · rw [← sub_eq_zero,
          show x.1 + T.u₀ u + T.d v - (y.1 + T.u₁ u) = (T.u₀ u - T.u₁ u + T.d v) - (y.1 - x.1) by
            abel, ← h1, sub_self]
      · show x.2 + T.v₀ v = y.2 + T.v₁ v
        rw [← sub_eq_zero,
          show x.2 + T.v₀ v - (y.2 + T.v₁ v) = (T.v₀ v - T.v₁ v) - (y.2 - x.2) by abel, ← h2,
          sub_self]
  refine ⟨fun T => ⟨fun t => ?_, fun z => ⟨?_, fun hz => ⟨mk T z hz, rfl⟩⟩, hchange T⟩, ?_⟩
  · obtain ⟨u, v⟩ := t
    refine Prod.ext ?_ ?_
    · show (T.b₀ - T.b₁) ((T.u₀ - T.u₁) u + T.d v) - T.e ((T.v₀ - T.v₁) v) = 0
      rw [map_add, T.squareB u, zero_add, T.naturality v, sub_self]
    · exact T.squareA v
  · rintro ⟨x, rfl⟩
    exact hfd T x
  · intro J T r
    let f : (Σ i, Descent (T i)) → Σ i, Cycles (T i) := fun x =>
      ⟨x.1, ⟨forgetData x.2, hfd _ x.2⟩⟩
    let g : (Σ i, Cycles (T i)) → Σ i, Descent (T i) := fun z =>
      ⟨z.1, mk _ z.2.val z.2.property⟩
    have hf : ∀ x y, descRel T r x y → cohomRel T r (f x) (f y) := by
      rintro x y ⟨k, f', g', hf', hg', hc⟩
      exact ⟨k, f', g', hf', hg', (hchange _ _ _).mp hc⟩
    have hg : ∀ a b, cohomRel T r a b → descRel T r (g a) (g b) := by
      rintro a b ⟨k, f', g', hf', hg', hc⟩
      exact ⟨k, f', g', hf', hg', (hchange _ _ _).mpr hc⟩
    have hgf : ∀ x, g (f x) = x := by
      rintro ⟨i, ⟨obj, ⟨l, ht⟩, hco⟩⟩
      rfl
    have hfg : ∀ z, f (g z) = z := by
      rintro ⟨i, ⟨⟨z1, z2⟩, hz⟩⟩
      rfl
    let F : Quot (descRel T r) ≃ Quot (cohomRel T r) :=
      { toFun := Quot.map f hf
        invFun := Quot.map g hg
        left_inv := fun q => by
          induction q using Quot.ind with
          | mk x => exact congrArg (Quot.mk _) (hgf x)
        right_inv := fun q => by
          induction q using Quot.ind with
          | mk z => exact congrArg (Quot.mk _) (hfg z) }
    exact ⟨F, fun i x => ⟨hfd _ x, rfl⟩⟩
