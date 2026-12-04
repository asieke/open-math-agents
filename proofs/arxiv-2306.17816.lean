import OMAStatements.S_arxiv_2306_17816

namespace OMA.S_arxiv_2306_17816

theorem quarterSquare_add_two (n : ℤ) :
    quarterSquare (n + 2) = quarterSquare n + n + 1 := by
  unfold quarterSquare
  rw [show (n + 2) ^ 2 = n ^ 2 + (n + 1) * 4 by ring,
    Int.add_mul_ediv_right _ _ (by decide), ← add_assoc]

theorem halfSquare_add_two (n : ℤ) :
    halfSquare (n + 2) = halfSquare n + 2 * n + 2 := by
  unfold halfSquare
  rw [show (n + 2) ^ 2 = n ^ 2 + (2 * n + 2) * 2 by ring,
    Int.add_mul_ediv_right _ _ (by decide), ← add_assoc]

theorem sRegion_zero_of_tRegion {n : ℕ} {h q : ℤ} (hn : 0 < n)
    (ht : tRegion n (↑(n - 1 : ℕ)) h q) : sRegion n 0 h q := by
  have hSquares : 2 * quarterSquare n ≤ halfSquare n := by
    unfold quarterSquare halfSquare
    omega
  unfold tRegion at ht
  rcases ht with ⟨hNonneg, hUpper, hLower⟩
  unfold sRegion
  exact ⟨hNonneg, by omega, by omega, by omega⟩

theorem support_small {T S : Support} (H : SkeinSupports T S) (n : ℕ)
    (hn : n ≤ 2) (i : ℕ) (hi : i < n) (h q : ℤ) :
    (T n i h q → tRegion n i h q) ∧ (S n i h q → sRegion n i h q) := by
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · omega
  · have : i = 0 := by omega
    subst i
    constructor
    · intro ht
      rcases H.tOne h q ht with ⟨rfl, rfl | rfl⟩ <;> unfold tRegion <;> decide +kernel
    · intro hs
      rcases H.sOne h q hs with ⟨rfl, rfl | rfl⟩ <;> unfold sRegion <;> decide +kernel
  · have tTwoOne : T 2 1 h q → tRegion 2 1 h q := by
      intro ht
      have point := H.tTwoOne h q ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at point
      rcases point with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold tRegion <;> decide +kernel
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · constructor
      · intro ht
        rcases H.tTwoZero h q ht with ⟨rfl, rfl | rfl⟩ <;> unfold tRegion <;> decide +kernel
      · intro hs
        exact sRegion_zero_of_tRegion (n := 2) (by decide) (tTwoOne (H.sZero 1 h q hs))
    · refine ⟨tTwoOne, ?_⟩
      intro hs
      have point := H.sTwoOne h q hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at point
      rcases point with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold sRegion <;> decide +kernel

end OMA.S_arxiv_2306_17816

open OMA.S_arxiv_2306_17816

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_17816.main := by
  intro T S H n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · exact support_small H n hn
    obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 0 < m ∧ n = m + 2 :=
      ⟨n - 2, by omega, by omega⟩
    have prev := ih m (by omega)
    have quarterShift : quarterSquare ↑(m + 2 : ℕ) = quarterSquare m + m + 1 := by
      rw [Int.natCast_add]
      exact quarterSquare_add_two m
    have halfShift : halfSquare ↑(m + 2 : ℕ) = halfSquare m + 2 * m + 2 := by
      rw [Int.natCast_add]
      exact halfSquare_add_two m
    have tBound : ∀ i : ℕ, i < m + 2 → ∀ h q : ℤ,
        T (m + 2) i h q → tRegion (↑(m + 2 : ℕ)) i h q := by
      intro i
      induction i with
      | zero =>
        intro _ h q ht
        have hs := (prev (m - 1) (by omega) h q).2 (H.tZero m h q hm ht)
        unfold sRegion at hs
        rcases hs with ⟨hNonneg, hUpper, hLower, _⟩
        unfold tRegion
        rw [quarterShift, halfShift]
        exact ⟨hNonneg, by omega, by omega⟩
      | succ i ihT =>
        intro hi h q ht
        unfold tRegion
        rcases H.tStep m i h q hm (by omega) ht with hSame | ⟨hi', hShift⟩ |
          ⟨hiEq, e, he, hShift⟩
        · have hs := ihT (by omega) h (q - 1) hSame
          unfold tRegion at hs
          rcases hs with ⟨hNonneg, hUpper, hLower⟩
          exact ⟨hNonneg, hUpper, by omega⟩
        · have hs := (prev i hi' _ _).1 hShift
          unfold tRegion at hs
          rcases hs with ⟨hNonneg, hUpper, hLower⟩
          rw [quarterShift, halfShift]
          exact ⟨by omega, by omega, by omega⟩
        · have hs := (prev (m - 1) (by omega) _ _).1 hShift
          unfold tRegion at hs
          rcases hs with ⟨hNonneg, hUpper, hLower⟩
          rw [quarterShift, halfShift]
          exact ⟨by omega, by omega, by omega⟩
    have sBound : ∀ i : ℕ, i < m + 2 → ∀ h q : ℤ,
        S (m + 2) i h q → sRegion (↑(m + 2 : ℕ)) i h q := by
      intro i
      induction i with
      | zero =>
        intro _ h q hs
        apply sRegion_zero_of_tRegion (n := m + 2) (by omega)
        exact tBound (m + 1) (by omega) h q (H.sZero (m + 1) h q hs)
      | succ i ihS =>
        intro hi h q hs
        unfold sRegion
        rcases H.sStep m i h q hm (by omega) hs with hSame | ⟨hi', hShift⟩ |
          ⟨rfl, e, he, hShift⟩
        · have hr := ihS (by omega) h (q - 1) hSame
          unfold sRegion at hr
          rcases hr with ⟨hNonneg, hUpper, hLower, hLowerTwo⟩
          exact ⟨hNonneg, by omega, by omega, by omega⟩
        · have hr := (prev (i - 1) (by omega) _ _).2 hShift
          unfold sRegion at hr
          rcases hr with ⟨hNonneg, hUpper, hLower, hLowerTwo⟩
          rw [quarterShift, halfShift]
          exact ⟨by omega, by omega, by omega, by omega⟩
        · have hr := (prev 0 hm _ _).2 hShift
          unfold sRegion at hr
          rcases hr with ⟨hNonneg, hUpper, hLower, hLowerTwo⟩
          rw [quarterShift, halfShift]
          exact ⟨by omega, by omega, by omega, by omega⟩
    intro i hi h q
    exact ⟨tBound i hi h q, sBound i hi h q⟩
