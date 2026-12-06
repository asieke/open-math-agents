import OMAStatements.S_mo_128672

lemma OMA.term_anti (y a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    y * Real.exp (y / b) ≤ y * Real.exp (y / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hinv : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha hab
  rcases le_total 0 y with hy | hy
  · have : y / b ≤ y / a := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv hy
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr this) hy
  · have : y / a ≤ y / b := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonpos_left hinv hy
    exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr this) hy

lemma OMA.term_strict (y a b : ℝ) (ha : 0 < a) (hab : a < b) (hy : y ≠ 0) :
    y * Real.exp (y / b) < y * Real.exp (y / a) := by
  have hb : 0 < b := lt_trans ha hab
  have hinv : b⁻¹ < a⁻¹ := inv_strictAnti₀ ha hab
  rcases lt_or_gt_of_ne hy with hy | hy
  · have : y / a < y / b := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_lt_mul_of_neg_left hinv hy
    exact mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr this) hy
  · have : y / b < y / a := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_lt_mul_of_pos_left hinv hy
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr this) hy

lemma OMA.F_anti (x : ℕ → ℝ) (n : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∑ i ∈ Finset.range n, x i * Real.exp (x i / b) ≤
      ∑ i ∈ Finset.range n, x i * Real.exp (x i / a) :=
  Finset.sum_le_sum fun i _ => OMA.term_anti (x i) a b ha hab

lemma OMA.F_strict (x : ℕ → ℝ) (n : ℕ) (hx : ∃ i < n, x i ≠ 0) (a b : ℝ) (ha : 0 < a)
    (hab : a < b) :
    ∑ i ∈ Finset.range n, x i * Real.exp (x i / b) <
      ∑ i ∈ Finset.range n, x i * Real.exp (x i / a) := by
  obtain ⟨i, hi, hxi⟩ := hx
  exact Finset.sum_lt_sum (fun i _ => OMA.term_anti (x i) a b ha hab.le)
    ⟨i, Finset.mem_range.mpr hi, OMA.term_strict (x i) a b ha hab hxi⟩

lemma OMA.F_cont (x : ℕ → ℝ) (n : ℕ) :
    ContinuousOn (fun T : ℝ => ∑ i ∈ Finset.range n, x i * Real.exp (x i / T)) (Set.Ioi 0) := by
  apply continuousOn_finsetSum
  intro i _
  apply ContinuousOn.mul continuousOn_const
  apply Real.continuous_exp.comp_continuousOn
  apply ContinuousOn.div continuousOn_const continuousOn_id
  intro T hT
  exact ne_of_gt hT

lemma OMA.discrete_ivt (a : ℕ → ℝ) (C : ℝ) :
    ∀ N : ℕ, a (N + 1) ≤ C → C ≤ a 0 → ∃ j ≤ N, a (j + 1) ≤ C ∧ C ≤ a j := by
  intro N
  induction N with
  | zero => intro h1 h2; exact ⟨0, le_refl _, h1, h2⟩
  | succ N ih =>
    intro h1 h2
    by_cases h : C ≤ a (N + 1)
    · exact ⟨N + 1, le_refl _, h1, h⟩
    · have h := not_le.mp h
      obtain ⟨j, hj, h3, h4⟩ := ih h.le h2
      exact ⟨j, by omega, h3, h4⟩

theorem OMA.solution : type_of% @OMA.S_mo_128672.main := by
  intro m grid hpos hmono
  refine ⟨fun _ => 0, fun s y k => s k + y * Real.exp (y / grid k), ?_⟩
  intro x n C
  have hstate : ∀ n k, OMA.S_mo_128672.streamState (fun _ : Fin (m + 2) => (0:ℝ))
      (fun (s : Fin (m + 2) → ℝ) (y : ℝ) k => s k + y * Real.exp (y / grid k)) x n k =
      ∑ i ∈ Finset.range n, x i * Real.exp (x i / grid k) := by
    intro n k
    induction n with
    | zero => simp [OMA.S_mo_128672.streamState]
    | succ n ih =>
      simp only [OMA.S_mo_128672.streamState, ih, Finset.sum_range_succ]
  simp only []
  refine ⟨hstate n, ?_, ?_, ?_⟩
  · intro ⟨hlast, h0⟩
    rw [hstate] at hlast h0
    set F : ℝ → ℝ := fun T => ∑ i ∈ Finset.range n, x i * Real.exp (x i / T) with hF
    let s : Fin (m + 2) → ℝ := fun k => F (grid k)
    let a : ℕ → ℝ := fun k => s ⟨min k (m + 1), by omega⟩
    have hlast' : a (m + 1) ≤ C := by
      have : (⟨min (m + 1) (m + 1), by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
        Fin.ext (by simp)
      simp only [a, this]; exact hlast
    have h0' : C ≤ a 0 := by
      have : (⟨min 0 (m + 1), by omega⟩ : Fin (m + 2)) = 0 := Fin.ext (by simp)
      simp only [a, this]; exact h0
    obtain ⟨j, hj, h3, h4⟩ := OMA.discrete_ivt a C m hlast' h0'
    have hj' : j < m + 1 := by omega
    have e1 : (⟨min (j + 1) (m + 1), by omega⟩ : Fin (m + 2)) = (⟨j, hj'⟩ : Fin (m + 1)).succ :=
      Fin.ext (by simp; omega)
    have e2 : (⟨min j (m + 1), by omega⟩ : Fin (m + 2)) = (⟨j, hj'⟩ : Fin (m + 1)).castSucc :=
      Fin.ext (by simp; omega)
    simp only [a, e1, e2, s] at h3 h4
    refine ⟨⟨j, hj'⟩, ?_, ?_, ?_⟩
    · rw [hstate]; exact h3
    · rw [hstate]; exact h4
    · have hlt : grid (⟨j, hj'⟩ : Fin (m + 1)).castSucc < grid (⟨j, hj'⟩ : Fin (m + 1)).succ :=
        hmono (Fin.castSucc_lt_succ)
      set p := grid (⟨j, hj'⟩ : Fin (m + 1)).castSucc with hp
      set q := grid (⟨j, hj'⟩ : Fin (m + 1)).succ with hq
      have hp0 : 0 < p := hpos _
      have hcont : ContinuousOn F (Set.Icc p q) :=
        (OMA.F_cont x n).mono fun t ht => lt_of_lt_of_le hp0 ht.1
      obtain ⟨T, hT, hTC⟩ := intermediate_value_Icc' hlt.le hcont ⟨h3, h4⟩
      refine ⟨T, hT, hTC, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith [hT.1, hT.2]
      · intro hx T' hT' hT'C
        have hTpos : 0 < T := lt_of_lt_of_le hp0 hT.1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt2 | hlt2
        · have h5 : F T < F T' := OMA.F_strict x n hx T' T hT' hlt2
          have : F T' = C := hT'C
          have h6 : F T = C := hTC
          linarith
        · have h5 : F T' < F T := OMA.F_strict x n hx T T' hTpos hlt2
          have : F T' = C := hT'C
          have h6 : F T = C := hTC
          linarith
  · intro hC T hT
    rw [hstate] at hC
    have := OMA.F_anti x n (grid 0) T (hpos 0) hT
    intro heq
    linarith
  · intro hC T hT hTle
    rw [hstate] at hC
    have := OMA.F_anti x n T (grid (Fin.last (m + 1))) hT hTle
    intro heq
    linarith
