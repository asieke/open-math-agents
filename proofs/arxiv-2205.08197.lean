import OMAStatements.S_arxiv_2205_08197

open OMA.S_arxiv_2205_08197

theorem OMA.arxiv_2205_08197_pell_identity (u v e₃ e₄ e₅ e₆ : ℤ)
    (h₃ : e₃^2 = 1) (h₄ : e₄^2 = 1) (h₅ : e₅^2 = 1) (h₆ : e₆^2 = 1) :
    3 * (10 * v - 5 * e₅ - 2 * e₆)^2 -
        (-390 * u + 300 * v + shift e₃ e₄ e₅ e₆)^2 =
      390 * linking u v e₃ e₄ e₅ e₆ - 364 := by
  calc
    _ = 390 * linking u v e₃ e₄ e₅ e₆ -
          130 * e₃^2 + 39 * e₄^2 - 195 * e₅^2 - 78 * e₆^2 := by
      unfold linking shift
      ring
    _ = _ := by
      rw [h₃, h₄, h₅, h₆]
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_08197.main := by
  intro n ξ₁ ξ₂ e₃ e₄ e₅ e₆ X Y h₃ h₄ h₅ h₆ _ _
  let v := (X + 5 * e₅ + 2 * e₆) / 10
  let numerator := 300 * v + shift e₃ e₄ e₅ e₆ - Y
  let u := numerator / 390
  change _ ↔
    3 * X^2 - Y^2 = 26 - 1560 * n ∧
    (10 ∣ X + 5 * e₅ + 2 * e₆) ∧ (390 ∣ numerator) ∧ chamber ξ₁ ξ₂ u v
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hc, hl, hX, hY⟩, _⟩
    have hxd : X + 5 * e₅ + 2 * e₆ = 10 * b := by
      linarith only [hX]
    have hv : v = b := by
      dsimp only [v]
      rw [hxd, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hyd : numerator = 390 * a := by
      dsimp only [numerator]
      rw [hv]
      linarith only [hY]
    have hu : u = a := by
      dsimp only [u]
      rw [hyd, Int.mul_ediv_cancel_left _ (by norm_num)]
    refine ⟨?_, ⟨b, hxd⟩, ⟨a, hyd⟩, ?_⟩
    · rw [hX, hY, OMA.arxiv_2205_08197_pell_identity _ _ _ _ _ _ h₃ h₄ h₅ h₆, hl]
      ring
    · rw [hu, hv]
      exact hc
  · rintro ⟨hpell, hxd, hyd, hc⟩
    have hv : v * 10 = X + 5 * e₅ + 2 * e₆ := Int.ediv_mul_cancel hxd
    have hu : u * 390 = numerator := Int.ediv_mul_cancel hyd
    have hX : X = 10 * v - 5 * e₅ - 2 * e₆ := by
      linarith only [hv]
    have hY : Y = -390 * u + 300 * v + shift e₃ e₄ e₅ e₆ := by
      dsimp only [numerator] at hu
      linarith only [hu]
    have hid := OMA.arxiv_2205_08197_pell_identity u v e₃ e₄ e₅ e₆ h₃ h₄ h₅ h₆
    rw [← hX, ← hY] at hid
    have hl : linking u v e₃ e₄ e₅ e₆ = 1 - 4 * n := by
      linarith only [hid, hpell]
    refine ⟨(u, v), ⟨hc, hl, hX, hY⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨_, _, haX, haY⟩
    change X = 10 * b - 5 * e₅ - 2 * e₆ at haX
    change Y = -390 * a + 300 * b + shift e₃ e₄ e₅ e₆ at haY
    have hb : b = v := by
      linarith only [haX, hX]
    rw [hb] at haY
    have ha : a = u := by
      linarith only [haY, hY]
    exact Prod.ext ha hb
