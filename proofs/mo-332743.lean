import OMAStatements.S_mo_332743

lemma rat_not_fg_aux : ¬ (⊤ : Submodule ℤ ℚ).FG := by
  rintro ⟨s, hs⟩
  set D : ℕ := ∏ q ∈ s, q.den with hD
  have hDpos : 0 < D := Finset.prod_pos (fun q _ => q.den_pos)
  have key : ∀ x ∈ Submodule.span ℤ (s : Set ℚ), ∃ z : ℤ, (D : ℚ) * x = z := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem q hq =>
      have hdvd : q.den ∣ D := Finset.dvd_prod_of_mem _ hq
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨k * q.num, ?_⟩
      have h1 : (q.den : ℚ) * q = q.num := Rat.den_mul_eq_num q
      rw [hk]; push_cast
      calc (q.den : ℚ) * k * q = k * ((q.den : ℚ) * q) := by ring
        _ = _ := by rw [h1]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by push_cast; rw [mul_add, ha, hb]⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c * a, by push_cast; rw [zsmul_eq_mul]; rw [← ha]; ring⟩
  have hmem : (1 / (2 * (D : ℚ))) ∈ Submodule.span ℤ (s : Set ℚ) := by
    rw [hs]; trivial
  obtain ⟨z, hz⟩ := key _ hmem
  have hD0 : (D : ℚ) ≠ 0 := by positivity
  have h2 : (2 : ℚ) * z = 1 := by
    have : (D : ℚ) * (1 / (2 * (D : ℚ))) = 1 / 2 := by field_simp
    rw [this] at hz
    linarith
  have h3 : (2 : ℤ) * z = 1 := by exact_mod_cast h2
  omega

theorem OMA.solution : type_of% @OMA.S_mo_332743.main := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro M
    rw [eq_top_iff]
    intro x _
    have : Submodule.span ℤ {x} ≤ sSup {N : Submodule ℤ M | N.FG} :=
      le_sSup ⟨{x}, by simp⟩
    exact this (Submodule.mem_span_singleton_self x)
  · refine ⟨ModuleCat.of ℤ ℚ, fun P hP _ f hf => ?_⟩
    have hsurj : Function.Surjective (f.hom) := (ModuleCat.epi_iff_surjective f).1 hf
    have hfin : (LinearMap.range f.hom).FG := by
      have : Module.Finite ℤ (LinearMap.range f.hom) := inferInstance
      exact Module.Finite.iff_fg.1 this
    rw [LinearMap.range_eq_top.2 hsurj] at hfin
    exact rat_not_fg_aux hfin
