import OMAStatements.S_arxiv_2203_05234

open Filter Topology

lemma OMA.aux_sum_shift (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ i ∈ Finset.range N, f (i + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05234.main := by
  intro a b L ha hb hbL hL hS
  set g : ℕ → ℝ := fun i => a (i + 1) with hg
  set e : ℕ → ℝ := fun i => b (i + 1) - L with he
  have he0 : Tendsto e atTop (𝓝 0) := by
    have := (hbL.comp (tendsto_add_atTop_nat 1)).sub_const L
    simpa [e] using this
  have hlo : (fun i => g i * e i) =o[atTop] g := by
    have h1 : e =o[atTop] (fun _ => (1:ℝ)) := (Asymptotics.isLittleO_one_iff ℝ).mpr he0
    have := (Asymptotics.isBigO_refl g atTop).mul_isLittleO h1
    simpa using this
  have hg0 : 0 ≤ g := fun i => ha (i+1) (by omega)
  have hS' : Tendsto (fun N => ∑ i ∈ Finset.range N, g i) atTop atTop := by
    have : (fun N => ∑ k ∈ Finset.Icc 1 N, a k) = (fun N => ∑ i ∈ Finset.range N, g i) := by
      funext N; exact OMA.aux_sum_shift a N
    rw [← this]; exact hS
  have hsum := hlo.sum_range hg0 hS'
  have hdiv := hsum.tendsto_div_nhds_zero
  have hfinal : Tendsto (fun N => 1 + (∑ i ∈ Finset.range N, g i * e i) /
      (∑ i ∈ Finset.range N, g i) / L) atTop (𝓝 1) := by
    have := (hdiv.div_const L).const_add 1
    simpa using this
  refine hfinal.congr' ?_
  filter_upwards [hS'.eventually_gt_atTop 0] with N hN
  rw [OMA.aux_sum_shift, OMA.aux_sum_shift, ← Finset.sum_mul]
  have key : ∑ i ∈ Finset.range N, a (i+1) * b (i+1) =
      L * ∑ i ∈ Finset.range N, g i + ∑ i ∈ Finset.range N, g i * e i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [g, e]; ring
  have hden : ∑ i ∈ Finset.range N, a (i + 1) = ∑ i ∈ Finset.range N, g i := rfl
  rw [key, hden]
  have hne : (∑ i ∈ Finset.range N, g i) ≠ 0 := ne_of_gt hN
  have hL' : L ≠ 0 := ne_of_gt hL
  generalize (∑ i ∈ Finset.range N, g i) = S at hne ⊢
  generalize (∑ i ∈ Finset.range N, g i * e i) = E
  field_simp
