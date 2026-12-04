import OMAStatements.S_arxiv_2206_05779

open scoped Topology
open OMA.S_arxiv_2206_05779

lemma OMA.exists_floor_oracle {k : ℕ} (x : Fin k → ℝ) :
    ∃ oracle, IsOracle x oracle := by
  refine ⟨fun n i => (⌊(2 : ℝ) ^ n * x i⌋, n), ?_⟩
  intro n
  have herr : 0 < error n := pow_pos (by norm_num) n
  apply (dist_pi_lt_iff herr).2
  intro i
  let p : ℝ := (2 : ℝ) ^ n
  have hp : 0 < p := by
    dsimp [p]
    positivity
  have hlo : (↑⌊p * x i⌋ : ℝ) / p ≤ x i :=
    (div_le_iff₀ hp).2 (by simpa only [mul_comm] using Int.floor_le (p * x i))
  have hhi : x i < ((↑⌊p * x i⌋ : ℝ) + 1) / p :=
    (lt_div_iff₀ hp).2 (by simpa only [mul_comm] using Int.lt_floor_add_one (p * x i))
  change dist ((↑⌊p * x i⌋ : ℝ) / p) (x i) < (1 / 2 : ℝ) ^ n
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub, div_pow, one_pow]
  change x i - (↑⌊p * x i⌋ : ℝ) / p < 1 / p
  rw [sub_lt_iff_lt_add, ← add_div, add_comm 1]
  exact hhi

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05779.main := by
  intro k S f run hfinite hcorrect
  refine Metric.continuous_iff'.2 fun x ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨oracle, horacle⟩ := OMA.exists_floor_oracle x.val
  obtain ⟨q, hrun, hx⟩ := hcorrect x oracle horacle n
  obtain ⟨N, hfixed⟩ := hfinite n oracle q hrun
  have hnear : ∀ᶠ y : S in 𝓝 x, ∀ j ∈ Finset.range N,
      dist (value (oracle j)) y.val < error j := by
    apply (Finset.eventually_all (Finset.range N)).2
    intro j _
    exact (isOpen_lt (continuous_const.dist continuous_subtype_val)
      continuous_const).mem_nhds (horacle j)
  filter_upwards [hnear] with y hy
  obtain ⟨fresh, hfresh⟩ := OMA.exists_floor_oracle y.val
  let other : ℕ → Fin k → Dyad := fun j => if j < N then oracle j else fresh j
  have hother : IsOracle y.val other := by
    intro j
    by_cases hj : j < N
    · simpa only [other, if_pos hj] using hy j (Finset.mem_range.mpr hj)
    · simpa only [other, if_neg hj] using hfresh j
  have hrunOther : run n other = some q := hfixed other fun j hj => by
    simp only [other, if_pos hj]
  obtain ⟨r, hr, hy'⟩ := hcorrect y other hother n
  have heq : r = q := Option.some.inj (hr.symm.trans hrunOther)
  subst r
  change error n < ε / 2 at hn
  calc
    dist (f y) (f x) ≤ dist (f y) (value q) + dist (value q) (f x) :=
      dist_triangle _ _ _
    _ = dist (value q) (f y) + dist (value q) (f x) := by rw [dist_comm (f y)]
    _ < ε := by linarith
