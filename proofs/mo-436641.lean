import OMAStatements.S_mo_436641

open Filter Topology

lemma OMA.mo436641_term (σ : ℝ) (hσ : 1 < σ) (t : ℝ) (m : ℕ) :
    |‖1 - ((Nat.nth Nat.Prime m : ℕ) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖ - 1|
      ≤ (((m : ℝ) + 2)) ^ (-σ) := by
  have hp : m + 2 ≤ Nat.nth Nat.Prime m := Nat.add_two_le_nth_prime m
  have hpos : 0 < Nat.nth Nat.Prime m := by omega
  have h1 : ‖((Nat.nth Nat.Prime m : ℕ) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖
      = ((Nat.nth Nat.Prime m : ℕ) : ℝ) ^ (-σ) := by
    rw [Complex.norm_natCast_cpow_of_pos hpos]
    simp
  have h2 : |‖1 - ((Nat.nth Nat.Prime m : ℕ) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖ - 1|
      ≤ ‖((Nat.nth Nat.Prime m : ℕ) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖ := by
    have := abs_norm_sub_norm_le (1 - ((Nat.nth Nat.Prime m : ℕ) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))) 1
    have h3 : ‖(1 : ℂ) - ((Nat.nth Nat.Prime m : ℕ) : ℂ) ^ (-((σ : ℂ) + t * Complex.I)) - 1‖
        = ‖((Nat.nth Nat.Prime m : ℕ) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖ := by
      rw [sub_sub_cancel_left, norm_neg]
    simpa [h3] using this
  refine h2.trans ?_
  rw [h1]
  apply Real.rpow_le_rpow_of_nonpos (by positivity)
  · exact_mod_cast hp
  · linarith

theorem OMA.solution : type_of% @OMA.S_mo_436641.main := by
  intro σ hσ ε hε
  set u : ℕ → ℝ := fun m => (m : ℝ) ^ (-σ) with hu
  have hus : Summable u := Real.summable_nat_rpow.mpr (by linarith)
  have hδ : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hT := tendsto_sum_nat_add u
  obtain ⟨N, hN⟩ := (eventually_atTop.mp (hT.eventually (gt_mem_nhds hδ)))
  refine ⟨N, fun n hn t => ?_⟩
  set g : ℕ → ℝ := fun k => ‖1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^
        (-((σ : ℂ) + t * Complex.I))‖ - 1 with hg
  have hbd : ∀ k, |g k| ≤ u (k + (n + 2)) := by
    intro k
    have := OMA.mo436641_term σ hσ t (k + n)
    have e : (((k + n : ℕ) : ℝ) + 2) = ((k + (n + 2) : ℕ) : ℝ) := by push_cast; ring
    rw [e] at this
    exact this
  have hsum_u : Summable (fun k => u (k + (n + 2))) := (summable_nat_add_iff (n + 2)).mpr hus
  have hsg : Summable (fun k => ‖g k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (fun k => by simpa using hbd k) hsum_u
  have hmul : Multipliable (fun k => 1 + g k) :=
    Real.multipliable_one_add_of_summable (hsg.of_norm)
  have hT' : ∑' k, ‖g k‖ ≤ ∑' k, u (k + (n + 2)) :=
    hsg.tsum_le_tsum (fun k => by simpa using hbd k) hsum_u
  have hTlt : ∑' k, u (k + (n + 2)) < Real.log (1 + ε) := hN (n + 2) (by omega)
  have hfin : ∀ s : Finset ℕ, ‖∏ i ∈ s, (1 + g i) - 1‖ ≤ Real.exp (∑' k, ‖g k‖) - 1 := by
    intro s
    refine (Finset.norm_prod_one_add_sub_one_le s g).trans ?_
    have : ∑ i ∈ s, ‖g i‖ ≤ ∑' k, ‖g k‖ := hsg.sum_le_tsum s (fun _ _ => norm_nonneg _)
    linarith [Real.exp_le_exp.mpr this]
  have hlim := hmul.hasProd
  have hcl : ‖∏' k, (1 + g k) - 1‖ ≤ Real.exp (∑' k, ‖g k‖) - 1 := by
    have h2 : Tendsto (fun s : Finset ℕ => ‖∏ i ∈ s, (1 + g i) - 1‖) atTop
        (𝓝 ‖∏' k, (1 + g k) - 1‖) :=
      (hlim.sub_const 1).norm
    exact le_of_tendsto' h2 hfin
  have e : (∏' k : ℕ, ‖1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^
        (-((σ : ℂ) + t * Complex.I))‖) = ∏' k, (1 + g k) := by
    congr 1; ext k; simp [hg]
  rw [e]
  have : Real.exp (∑' k, ‖g k‖) < 1 + ε := by
    calc Real.exp (∑' k, ‖g k‖) ≤ Real.exp (∑' k, u (k + (n + 2))) := Real.exp_le_exp.mpr hT'
      _ < Real.exp (Real.log (1 + ε)) := Real.exp_lt_exp.mpr hTlt
      _ = 1 + ε := Real.exp_log (by linarith)
  have := hcl.trans_lt (by linarith : Real.exp (∑' k, ‖g k‖) - 1 < ε)
  simpa [Real.norm_eq_abs] using this
