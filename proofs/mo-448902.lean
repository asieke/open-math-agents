import OMAStatements.S_mo_448902

namespace OMA.S_mo_448902

lemma norm_le_of_close {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b : K} {M : ℝ} (hab : ‖a - b‖ ≤ M) (hb : ‖b‖ ≤ M) : ‖a‖ ≤ M := by
  calc
    ‖a‖ = ‖(a - b) + b‖ := by rw [sub_add_cancel]
    _ ≤ max ‖a - b‖ ‖b‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ M := max_le hab hb

lemma norm_sub_powers_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b : K} {M : ℝ} (hM : 1 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ M ^ n * ‖a - b‖ := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  induction n with
  | zero => simp
  | succ n ih =>
    have ha_pow : ‖a ^ n‖ ≤ M ^ n := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ha _
    have hMn : M ^ n ≤ M ^ (n + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hM₀ _) hM
    rw [show a ^ (n + 1) - b ^ (n + 1) =
      a ^ n * (a - b) + (a ^ n - b ^ n) * b by
        rw [pow_succ, pow_succ]
        ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ha_pow.trans hMn) (norm_nonneg _)
    · rw [norm_mul, pow_succ]
      calc
        ‖a ^ n - b ^ n‖ * ‖b‖ ≤ (M ^ n * ‖a - b‖) * M :=
          mul_le_mul ih hb (norm_nonneg _) (mul_nonneg (pow_nonneg hM₀ _) (norm_nonneg _))
        _ = M ^ n * M * ‖a - b‖ := by ring

end OMA.S_mo_448902

theorem OMA.solution : type_of% @OMA.S_mo_448902.main := by
  intro K _ _ D f n _ hf
  obtain ⟨p₀, q₀, _, ⟨C, hC⟩, h₀⟩ := hf 1 zero_lt_one
  let M : ℝ := max 1 C
  have hM : 1 ≤ M := le_max_left _ _
  have hfM (x : K) (hx : x ∈ D) : ‖f x‖ ≤ M :=
    S_mo_448902.norm_le_of_close ((h₀ x hx).le.trans hM) ((hC x hx).trans (le_max_right _ _))
  have hMn : 0 < M ^ n := pow_pos (zero_lt_one.trans_le hM) _
  intro ε hε
  let δ : ℝ := min 1 (ε / M ^ n)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hMn)
  obtain ⟨p, q, hq, _, happ⟩ := hf δ hδ
  have haM (x : K) (hx : x ∈ D) : ‖p.eval x / q.eval x‖ ≤ M := by
    refine S_mo_448902.norm_le_of_close ?_ (hfM x hx)
    rw [norm_sub_rev]
    exact ((happ x hx).le.trans (min_le_left _ _)).trans hM
  have hrat (x : K) : (p ^ n).eval x / (q ^ n).eval x = (p.eval x / q.eval x) ^ n := by
    rw [Polynomial.eval_pow, Polynomial.eval_pow, div_pow]
  refine ⟨p ^ n, q ^ n, ?_, ⟨M ^ n, ?_⟩, ?_⟩
  · intro x hx
    rw [Polynomial.eval_pow]
    exact pow_ne_zero _ (hq x hx)
  · intro x hx
    change ‖(p ^ n).eval x / (q ^ n).eval x‖ ≤ M ^ n
    rw [hrat, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (haM x hx) _
  · intro x hx
    dsimp only
    rw [hrat]
    calc
      ‖f x ^ n - (p.eval x / q.eval x) ^ n‖ ≤ M ^ n * ‖f x - p.eval x / q.eval x‖ :=
        S_mo_448902.norm_sub_powers_le hM (hfM x hx) (haM x hx) n
      _ < ε := by
        rw [mul_comm]
        exact (lt_div_iff₀ hMn).mp ((happ x hx).trans_le (min_le_right _ _))
