import OMAStatements.S_mo_371724
import Mathlib

namespace OMA.S_mo_371724

theorem trivExt_ext {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]
    {u w : TrivExt K B} (h1 : u.fst = w.fst) (h2 : u.snd = w.snd) : u = w := by
  cases u; cases w; cases h1; cases h2; rfl

@[simp] theorem dualLeftAct_apply {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]
    (a : B) (q : Module.Dual K B) (x : B) : dualLeftAct a q x = q (x * a) := rfl

@[simp] theorem dualRightAct_apply {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]
    (q : Module.Dual K B) (a : B) (x : B) : dualRightAct q a x = q (a * x) := rfl

theorem part1 (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B] :
    (∀ u v w : TrivExt K B,
        trivExtMul (trivExtMul u v) w = trivExtMul u (trivExtMul v w)) ∧
      (∀ u : TrivExt K B, trivExtMul ⟨1, 0⟩ u = u ∧ trivExtMul u ⟨1, 0⟩ = u) ∧
      (∀ q q' : Module.Dual K B, trivExtMul ⟨0, q⟩ ⟨0, q'⟩ = ⟨0, 0⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v w
    refine trivExt_ext ?_ ?_
    · simp [trivExtMul, mul_assoc]
    · apply LinearMap.ext
      intro x
      simp only [trivExtMul, LinearMap.add_apply, dualLeftAct_apply, dualRightAct_apply,
        mul_assoc]
      abel
  · intro u
    constructor
    · refine trivExt_ext ?_ ?_
      · simp [trivExtMul]
      · apply LinearMap.ext; intro x; simp [trivExtMul]
    · refine trivExt_ext ?_ ?_
      · simp [trivExtMul]
      · apply LinearMap.ext; intro x; simp [trivExtMul]
  · intro q q'
    refine trivExt_ext ?_ ?_
    · simp [trivExtMul]
    · apply LinearMap.ext; intro x; simp [trivExtMul]

theorem part2 (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B] :
    (∀ u v : TrivExt K B,
        trivExtTrace (trivExtMul u v) = trivExtTrace (trivExtMul v u)) ∧
      (∀ u : TrivExt K B,
        (∀ v : TrivExt K B, trivExtTrace (trivExtMul u v) = 0) → u = ⟨0, 0⟩) := by
  refine ⟨?_, ?_⟩
  · intro u v
    simp [trivExtTrace, trivExtMul, add_comm]
  · intro u h
    have hq : u.snd = 0 := by
      apply LinearMap.ext; intro x
      have := h ⟨x, 0⟩
      simpa [trivExtTrace, trivExtMul] using this
    have ha : u.fst = 0 := by
      rw [← Module.forall_dual_apply_eq_zero_iff K]
      intro φ
      have := h ⟨0, φ⟩
      simpa [trivExtTrace, trivExtMul, hq] using this
    exact trivExt_ext ha hq

theorem part3 (K : Type u) [Field K] :
    ∃ (f : DualNumbers K → TrivExt K K) (g : TrivExt K K → DualNumbers K),
      IsDualNumTrivExtIso K f g := by
  refine ⟨fun x => ⟨x.a0, x.a1 • LinearMap.id⟩, fun y => ⟨y.fst, y.snd 1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; cases x; simp
  · intro y
    refine trivExt_ext rfl ?_
    apply LinearMap.ext; intro z
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have : y.snd z = y.snd (z • (1 : K)) := by simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
  · intro x y
    refine trivExt_ext rfl ?_
    apply LinearMap.ext; intro z
    simp [trivExtMul, dualNumMul]
    ring
  · intro c x
    refine trivExt_ext rfl ?_
    simp [smul_smul]
  · intro x y
    refine trivExt_ext rfl ?_
    simp [add_smul]

theorem noEquiv (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B]
    (f : TruncPoly3 K → TrivExt K B) (g : TrivExt K B → TruncPoly3 K) :
    ¬ IsTruncPoly3LinearEquiv f g := by
  rintro ⟨hgf, hfg, hadd, hsmul⟩
  let e : (Fin 3 → K) ≃ₗ[K] (B × Module.Dual K B) :=
    { toFun := fun v => ((f ⟨v 0, v 1, v 2⟩).fst, (f ⟨v 0, v 1, v 2⟩).snd)
      map_add' := by
        intro v w
        have := hadd ⟨v 0, v 1, v 2⟩ ⟨w 0, w 1, w 2⟩
        simp only [Pi.add_apply]
        rw [this]; rfl
      map_smul' := by
        intro c v
        have := hsmul c ⟨v 0, v 1, v 2⟩
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [this]; rfl
      invFun := fun p => ![(g ⟨p.1, p.2⟩).a0, (g ⟨p.1, p.2⟩).a1, (g ⟨p.1, p.2⟩).a2]
      left_inv := by
        intro v
        have h : g ⟨(f ⟨v 0, v 1, v 2⟩).fst, (f ⟨v 0, v 1, v 2⟩).snd⟩ = ⟨v 0, v 1, v 2⟩ := by
          exact hgf ⟨v 0, v 1, v 2⟩
        simp only [h]
        ext i; fin_cases i <;> rfl
      right_inv := by
        intro p
        have h : f ⟨(g ⟨p.1, p.2⟩).a0, (g ⟨p.1, p.2⟩).a1, (g ⟨p.1, p.2⟩).a2⟩ = ⟨p.1, p.2⟩ := by
          exact hfg ⟨p.1, p.2⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [h] }
  have : FiniteDimensional K (B × Module.Dual K B) := LinearEquiv.finiteDimensional e
  have : FiniteDimensional K B :=
    Module.Finite.of_surjective (LinearMap.fst K B (Module.Dual K B))
      (fun b => ⟨(b, 0), rfl⟩)
  have h1 := e.finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_prod, Subspace.dual_finrank_eq] at h1
  omega

theorem part5 (r : ℕ) (C : Fin r → Fin r → ℤ) (v : Fin r → ℤ) :
    Even (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) ∧
      (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) ≠ 3 := by
  have key : (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) =
      (∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j) +
        (∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j) := by
    have e2 : (∑ i : Fin r, ∑ j : Fin r, v i * C j i * v j) =
        (∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    have e1 : (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) =
        (∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j) +
          (∑ i : Fin r, ∑ j : Fin r, v i * C j i * v j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [e1, e2]
  have hev : Even (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) := ⟨_, key⟩
  refine ⟨hev, ?_⟩
  intro h3
  rw [h3] at hev
  obtain ⟨k, hk⟩ := hev
  omega

theorem main_aux :
    (∀ (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B],
      (∀ u v w : TrivExt K B,
        trivExtMul (trivExtMul u v) w = trivExtMul u (trivExtMul v w)) ∧
      (∀ u : TrivExt K B, trivExtMul ⟨1, 0⟩ u = u ∧ trivExtMul u ⟨1, 0⟩ = u) ∧
      (∀ q q' : Module.Dual K B, trivExtMul ⟨0, q⟩ ⟨0, q'⟩ = ⟨0, 0⟩)) ∧
    (∀ (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B],
      (∀ u v : TrivExt K B,
        trivExtTrace (trivExtMul u v) = trivExtTrace (trivExtMul v u)) ∧
      (∀ u : TrivExt K B,
        (∀ v : TrivExt K B, trivExtTrace (trivExtMul u v) = 0) → u = ⟨0, 0⟩)) ∧
    (∀ (K : Type u) [Field K],
      ∃ (f : DualNumbers K → TrivExt K K) (g : TrivExt K K → DualNumbers K),
        IsDualNumTrivExtIso K f g) ∧
    (∀ (K : Type u) [Field K],
      (∀ u v : TruncPoly3 K, (truncPoly3Mul u v).a2 = (truncPoly3Mul v u).a2) ∧
      (∀ u : TruncPoly3 K, (∀ v : TruncPoly3 K, (truncPoly3Mul u v).a2 = 0) → u = ⟨0, 0, 0⟩) ∧
      (∀ (B : Type u) [Ring B] [Algebra K B]
        (f : TruncPoly3 K → TrivExt K B) (g : TrivExt K B → TruncPoly3 K),
        ¬ IsTruncPoly3LinearEquiv f g)) ∧
    (∀ (r : ℕ) (C : Fin r → Fin r → ℤ) (v : Fin r → ℤ),
      Even (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) ∧
      (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) ≠ 3) := by
  refine ⟨part1, part2, part3, ?_, part5⟩
  intro K _
  refine ⟨?_, ?_, fun B _ _ f g => noEquiv K B f g⟩
  · intro u v; simp [truncPoly3Mul]; ring
  · intro u h
    have h0 := h ⟨0, 0, 1⟩
    have h1 := h ⟨0, 1, 0⟩
    have h2 := h ⟨1, 0, 0⟩
    simp [truncPoly3Mul] at h0 h1 h2
    cases u; simp_all

end OMA.S_mo_371724

theorem OMA.solution : type_of% @OMA.S_mo_371724.main := by
  exact OMA.S_mo_371724.main_aux
