import OMAStatements.S_mo_428037
import Mathlib.Analysis.Subadditive

open OMA.S_mo_428037

lemma f_pos (σ : ℕ → Bool) (k : ℕ) : 1 ≤ f σ k := by
  have hfin : {w : Fin k → Bool | ∃ n : ℕ, ∀ i : Fin k, w i = σ (n + i)}.Finite :=
    Set.toFinite _
  have hne : {w : Fin k → Bool | ∃ n : ℕ, ∀ i : Fin k, w i = σ (n + i)}.Nonempty :=
    ⟨fun i => σ (0 + i), 0, fun i => rfl⟩
  unfold f
  exact (Set.ncard_pos hfin).2 hne

lemma f_sub (σ : ℕ → Bool) (m n : ℕ) : f σ (m + n) ≤ f σ m * f σ n := by
  unfold f
  rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn
    (fun w => ((fun i : Fin m => w (Fin.castAdd n i)), (fun j : Fin n => w (Fin.natAdd m j))))
    ?_ ?_ (Set.toFinite _)
  · rintro w ⟨N, hN⟩
    refine ⟨⟨N, fun i => ?_⟩, ⟨N + m, fun j => ?_⟩⟩
    · simpa using hN (Fin.castAdd n i)
    · have := hN (Fin.natAdd m j)
      simp only [Fin.natAdd, Nat.add_assoc] at this ⊢
      exact this
  · intro w1 _ w2 _ h
    simp only [Prod.mk.injEq] at h
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · exact congrFun h.1 i
    · exact congrFun h.2 j

theorem OMA.solution : type_of% @OMA.S_mo_428037.main := by
  intro σ
  have hu : Subadditive (fun k : ℕ => Real.logb 2 (f σ k)) := by
    intro m n
    have h1 : (0:ℝ) < f σ m := by exact_mod_cast f_pos σ m
    have h2 : (0:ℝ) < f σ n := by exact_mod_cast f_pos σ n
    rw [← Real.logb_mul h1.ne' h2.ne']
    apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast f_pos σ (m+n))
    exact_mod_cast f_sub σ m n
  refine ⟨hu.lim, hu.tendsto_lim ?_⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  apply div_nonneg
  · apply Real.logb_nonneg (by norm_num)
    exact_mod_cast f_pos σ k
  · positivity
