import OMAStatements.S_arxiv_2104_01251

open OMA.S_arxiv_2104_01251 (SL2 peripheralEigenpair)
open Monoid.PushoutI (of of_apply_eq_base lift lift_of lift_base)

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_01251.main := by
  intro C _ μ hμ G _ a longitude ρ L M h
  constructor
  · rintro ⟨R, hR, _⟩
    have meridian_image (i : Bool) : R (Monoid.PushoutI.base a μ) = ρ i (a i μ) := by
      rw [← of_apply_eq_base a i μ]
      exact DFunLike.congr_fun (hR i) (a i μ)
    exact (meridian_image false).symm.trans (meridian_image true)
  · intro hmeridian
    have hagree (i : Bool) : (ρ i).comp (a i) = (ρ false).comp (a false) := by
      cases i with
      | false => rfl
      | true =>
        apply MonoidHom.ext
        intro c
        obtain ⟨k, rfl⟩ := hμ c
        simp only [MonoidHom.comp_apply, map_zpow, hmeridian]
    let R : Monoid.PushoutI a →* SL2 := lift ρ ((ρ false).comp (a false)) hagree
    refine ⟨R, ?_, ?_⟩
    · intro i
      apply MonoidHom.ext
      intro g
      exact lift_of ρ ((ρ false).comp (a false)) hagree g
    · have hfalse := h false
      have htrue := h true
      rcases hfalse with ⟨hfalse₁₀, hμ₁₀, hfalse₀₀, hμ₀₀⟩
      rcases htrue with ⟨htrue₁₀, _, htrue₀₀, _⟩
      change peripheralEigenpair
        (lift ρ ((ρ false).comp (a false)) hagree
          (of false (longitude false) * of true (longitude true)))
        (lift ρ ((ρ false).comp (a false)) hagree (Monoid.PushoutI.base a μ))
        (L false * L true) M
      rw [map_mul, lift_of, lift_of, lift_base, MonoidHom.comp_apply]
      have hmul := Matrix.two_mul_expl (ρ false (longitude false)).1 (ρ true (longitude true)).1
      refine ⟨?_, hμ₁₀, ?_, hμ₀₀⟩
      · change ((ρ false (longitude false)).1 * (ρ true (longitude true)).1) 1 0 = 0
        simp only [hmul.2.2.1, hfalse₁₀, htrue₁₀, zero_mul, mul_zero, add_zero]
      · change ((ρ false (longitude false)).1 * (ρ true (longitude true)).1) 0 0 =
          L false * L true
        simp only [hmul.1, hfalse₀₀, htrue₀₀, htrue₁₀, mul_zero, add_zero]
