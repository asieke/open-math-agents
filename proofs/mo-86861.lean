import OMAStatements.S_mo_86861

namespace OMA.S_mo_86861

lemma val_rename' {V V' : Type} (k : V → V') (p : RPoly V) (x : V' → ℚ) :
    val (MvPolynomial.rename k p) x = val p (x ∘ k) := by
  simp [val, MvPolynomial.eval₂_rename]

lemma cond_normal {V : Type} (c : Cond V) :
    ∃ (W : Type) (_ : Fintype W) (P : RPoly (V ⊕ W)),
      ∀ x, holds c x ↔ ∃ w, val P (Sum.elim x w) = 0 := by
  induction c with
  | zero p =>
    refine ⟨Empty, inferInstance, MvPolynomial.rename Sum.inl p, fun x => ?_⟩
    simp only [val_rename', Sum.elim_comp_inl, holds]
    exact ⟨fun h => ⟨fun e => e.elim, h⟩, fun ⟨_, h⟩ => h⟩
  | nonzero p =>
    refine ⟨Unit, inferInstance,
      MvPolynomial.rename Sum.inl p * MvPolynomial.X (Sum.inr ()) - 1, fun x => ?_⟩
    have hv : ∀ w : Unit → ℚ, val (MvPolynomial.rename Sum.inl p * MvPolynomial.X (Sum.inr ()) - 1)
        (Sum.elim x w) = val p x * w () - 1 := by
      intro w
      rw [val, map_sub, map_mul, map_one, ← val, val_rename', Sum.elim_comp_inl]
      simp [val]
    simp only [hv, holds]
    constructor
    · intro h
      exact ⟨fun _ => (val p x)⁻¹, by field_simp; ring⟩
    · rintro ⟨w, hw⟩ h0
      rw [h0] at hw
      norm_num at hw
  | conj a b iha ihb =>
    obtain ⟨Wa, ia, Pa, ha⟩ := iha
    obtain ⟨Wb, ib, Pb, hb⟩ := ihb
    refine ⟨Wa ⊕ Wb, inferInstance,
      (MvPolynomial.rename (Sum.map id Sum.inl) Pa) ^ 2 +
      (MvPolynomial.rename (Sum.map id Sum.inr) Pb) ^ 2, fun x => ?_⟩
    have hv : ∀ w : Wa ⊕ Wb → ℚ, val ((MvPolynomial.rename (Sum.map id Sum.inl) Pa) ^ 2 +
      (MvPolynomial.rename (Sum.map id Sum.inr) Pb) ^ 2) (Sum.elim x w) =
        val Pa (Sum.elim x (w ∘ Sum.inl)) ^ 2 + val Pb (Sum.elim x (w ∘ Sum.inr)) ^ 2 := by
      intro w
      rw [val, map_add, map_pow, map_pow, ← val, ← val, val_rename', val_rename',
        Sum.elim_comp_map, Sum.elim_comp_map]
      rfl
    simp only [hv, holds, ha, hb]
    constructor
    · rintro ⟨⟨wa, h1⟩, ⟨wb, h2⟩⟩
      refine ⟨Sum.elim wa wb, ?_⟩
      simp [h1, h2]
    · rintro ⟨w, hw⟩
      have h1 : val Pa (Sum.elim x (w ∘ Sum.inl)) = 0 := by nlinarith [sq_nonneg (val Pa (Sum.elim x (w ∘ Sum.inl))), sq_nonneg (val Pb (Sum.elim x (w ∘ Sum.inr)))]
      have h2 : val Pb (Sum.elim x (w ∘ Sum.inr)) = 0 := by nlinarith [sq_nonneg (val Pa (Sum.elim x (w ∘ Sum.inl))), sq_nonneg (val Pb (Sum.elim x (w ∘ Sum.inr)))]
      exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  | disj a b iha ihb =>
    obtain ⟨Wa, ia, Pa, ha⟩ := iha
    obtain ⟨Wb, ib, Pb, hb⟩ := ihb
    refine ⟨Wa ⊕ Wb, inferInstance,
      (MvPolynomial.rename (Sum.map id Sum.inl) Pa) *
      (MvPolynomial.rename (Sum.map id Sum.inr) Pb), fun x => ?_⟩
    have hv : ∀ w : Wa ⊕ Wb → ℚ, val ((MvPolynomial.rename (Sum.map id Sum.inl) Pa) *
      (MvPolynomial.rename (Sum.map id Sum.inr) Pb)) (Sum.elim x w) =
        val Pa (Sum.elim x (w ∘ Sum.inl)) * val Pb (Sum.elim x (w ∘ Sum.inr)) := by
      intro w
      rw [val, map_mul, ← val, ← val, val_rename', val_rename',
        Sum.elim_comp_map, Sum.elim_comp_map]
      rfl
    simp only [hv, holds, ha, hb, mul_eq_zero]
    constructor
    · rintro (⟨wa, h1⟩ | ⟨wb, h2⟩)
      · refine ⟨Sum.elim wa (fun _ => 0), Or.inl ?_⟩
        simpa using h1
      · refine ⟨Sum.elim (fun _ => 0) wb, Or.inr ?_⟩
        simpa using h2
    · rintro ⟨w, h | h⟩
      · exact Or.inl ⟨_, h⟩
      · exact Or.inr ⟨_, h⟩

end OMA.S_mo_86861

theorem OMA.solution : type_of% @OMA.S_mo_86861.main := by
  constructor
  · intro n c hc
    obtain ⟨W, iW, P, hP⟩ := OMA.S_mo_86861.cond_normal c
    refine ⟨W, iW, P, fun t => ?_⟩
    rw [hc t, not_not]
    simp only [hP]
  · intro n m c hc
    obtain ⟨W, iW, P, hP⟩ := OMA.S_mo_86861.cond_normal c
    refine ⟨W, iW, P, fun t => ?_⟩
    rw [hc t]
    simp only [hP]
