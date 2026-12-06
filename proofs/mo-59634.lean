import OMAStatements.S_mo_59634

open OMA.S_mo_59634 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59634.main) := by
  intro h
  have hbal : ∀ x : Fin 3 → ℝ, balanced (id : Fin 3 → Fin 3) x ↔ ∀ t, x (t - 1) = x t := by
    intro x
    unfold balanced
    simp
  have hconst : ∀ x : Fin 3 → ℝ, balanced (id : Fin 3 → Fin 3) x → ∀ t, x t = x 0 := by
    intro x hx t
    rw [hbal] at hx
    have h1 := hx 1
    have h2 := hx 2
    have h0 : (1 : Fin 3) - 1 = 0 := by decide
    have h3 : (2 : Fin 3) - 1 = 1 := by decide
    rw [h0] at h1
    rw [h3] at h2
    fin_cases t
    · rfl
    · simpa using h1.symm
    · simp at h2 ⊢; linarith
  have hs : Subsingleton (Fin (3 + 1 - 3)) := inferInstanceAs (Subsingleton (Fin 1))
  have hc : ∀ y : ℝ, balanced (id : Fin 3 → Fin 3) (fun _ => y) := by
    intro y; rw [hbal]; intros; rfl
  have hfc : freeCoordinates (id : Fin 3 → Fin 3) (fun _ : Fin (3 + 1 - 3) => (0 : Fin 3)) := by
    refine ⟨fun a b _ => Subsingleton.elim a b, fun y => ?_⟩
    refine ⟨fun _ => y 0, ⟨hc _, fun i => ?_⟩, ?_⟩
    · have : i = 0 := Subsingleton.elim _ _
      subst this; rfl
    · rintro x ⟨hx, hy⟩
      funext t
      rw [hconst x hx t, hy 0]
  have hreg : region (id : Fin 3 → Fin 3) (fun _ : Fin (3 + 1 - 3) => (0 : Fin 3)) =
      Set.Icc (0 : Fin 1 → ℝ) 1 := by
    ext y
    simp only [region, Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, ⟨h0, h1⟩, hb, hy⟩
      have : ∀ i : Fin 1, y i = x 0 := by intro i; rw [← hy i]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [this i]; exact h0 0
      · rw [this i]; exact h1 0
    · rintro ⟨h0, h1⟩
      refine ⟨fun _ => y 0, ⟨fun _ => h0 0, fun _ => h1 0⟩, hc _, fun i => ?_⟩
      have : i = 0 := Subsingleton.elim _ _
      subst this; rfl
  have := h 3 3 id Function.surjective_id _ hfc
  rw [hreg] at this
  simp only [Measure.real, Real.volume_Icc_pi] at this
  simp at this
  have hpi := Real.pi_lt_four
  have hp := Real.pi_pos
  push_cast at this
  have he : (((3:ℝ) - 1) / 2) = 1 := by norm_num
  rw [he, Real.rpow_one] at this
  rw [div_le_iff₀ (by positivity)] at this
  nlinarith
