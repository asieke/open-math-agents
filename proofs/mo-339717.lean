import OMAStatements.S_mo_339717

namespace OMA.P_mo_339717

open OMA.S_mo_339717


end OMA.P_mo_339717

open OMA.S_mo_339717 OMA.P_mo_339717 in
theorem OMA.solution : type_of% @OMA.S_mo_339717.main := by
  intro S _ Q _ forget hcl n D p q ⟨x, hxp, hxq⟩
  obtain ⟨hpD, hpmono, hpbound, -⟩ := hxp
  have hne : (stratum forget n D q).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hxq
    exact hxq
  obtain ⟨y, hqD, hqmono, -, -⟩ := hne
  have hbreak : ∀ i, i+1 < n → q (i+1) < q i → height q (i+1) ≤ height p (i+1) := by
    intro i hi hlt
    have hsub : stratum forget n D q ⊆ Set.range (forget (i+1) (height q (i+1))) :=
      fun z hz => hz.2.2.2 i hi hlt
    have hx : x ∈ Set.range (forget (i+1) (height q (i+1))) :=
      (hcl _ _).isClosed_range.closure_subset (closure_mono hsub hxq)
    exact hpbound (i+1) hi.le _ hx
  have hsucc : ∀ (r : ℕ → ℚ) k, height r (k+1) = height r k + r k :=
    fun r k => Finset.sum_range_succ _ _
  have h0 : ∀ (r : ℕ → ℚ), height r 0 = 0 := fun r => Finset.sum_range_zero _
  have T : ∀ k, k ≤ n → 0 < height q k - height p k → 0 < k ∧ 0 < q (k-1) - p (k-1) := by
    intro k
    induction k with
    | zero => intro _ h; simp [h0] at h
    | succ k ih =>
      intro hk hf
      refine ⟨Nat.succ_pos _, ?_⟩
      simp only [Nat.add_sub_cancel]
      by_contra hg
      push Not at hg
      rw [hsucc, hsucc] at hf
      have hfk : 0 < height q k - height p k := by linarith
      obtain ⟨hkpos, hg'⟩ := ih (by omega) hfk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
      simp only [Nat.add_sub_cancel] at hg'
      have hnb : ¬ q (j+1) < q j := fun hlt => by
        have := hbreak j (by omega) hlt; linarith
      have hpm := hpmono j (by omega)
      push Not at hnb
      linarith
  have U : ∀ k, k ≤ n → 0 < height q k - height p k →
      ∀ m, k + m ≤ n → 0 < height q (k+m) - height p (k+m) := by
    intro k hk hf m
    induction m with
    | zero => intro _; simpa using hf
    | succ m ih =>
      intro hm
      have hfm := ih (by omega)
      obtain ⟨hpos, hg⟩ := T (k+m) (by omega) hfm
      obtain ⟨j, hj⟩ : ∃ j, k + m = j + 1 := ⟨k+m-1, by omega⟩
      rw [hj] at hfm hg
      simp only [Nat.add_sub_cancel] at hg
      have hnb : ¬ q (j+1) < q j := fun hlt => by
        have := hbreak j (by omega) hlt; linarith
      push Not at hnb
      have hpm := hpmono j (by omega)
      rw [show k + (m+1) = (j+1) + 1 by omega, hsucc q (j+1), hsucc p (j+1)]
      linarith
  have main_ineq : ∀ k, k ≤ n → height q k ≤ height p k := by
    intro k hk
    by_contra h
    push Not at h
    have := U k hk (by linarith) (n - k) (by omega)
    rw [show k + (n-k) = n by omega, hpD, hqD] at this
    simp at this
  refine ⟨by rw [hpD, hqD], fun k hk => ⟨main_ineq k hk, ?_⟩⟩
  linarith [main_ineq k hk]
