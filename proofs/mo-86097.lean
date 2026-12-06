import OMAStatements.S_mo_86097

namespace OMA.P86097
open OMA.S_mo_86097 Filter Topology

lemma uncSetNat : Uncountable (Set ℕ) := by
  refine ⟨fun h => ?_⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

lemma cm_add (a b : ℕ → ℚ) (n : ℕ) : cesaroMean (a + b) n = cesaroMean a n + cesaroMean b n := by
  simp [cesaroMean, Finset.sum_add_distrib, add_div]

lemma cm_smul (c : ℚ) (a : ℕ → ℚ) (n : ℕ) : cesaroMean (c • a) n = c * cesaroMean a n := by
  simp [cesaroMean, ← Finset.mul_sum, mul_div_assoc]

noncomputable def Lf (a : cesaroSpace) : ℝ := limUnder atTop (fun n => (cesaroMean a.1 n : ℝ))

lemma hL (a : cesaroSpace) : Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop (𝓝 (Lf a)) := by
  obtain ⟨l, hl⟩ := a.2
  rw [Lf, hl.limUnder_eq]
  exact hl

lemma Lf_eq (a : cesaroSpace) (l : ℝ) (h : Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop (𝓝 l)) :
    Lf a = l := tendsto_nhds_unique (hL a) h

noncomputable def L : cesaroSpace →ₗ[ℚ] ℝ where
  toFun := Lf
  map_add' a b := by
    apply Lf_eq
    have := (hL a).add (hL b)
    refine this.congr (fun n => ?_)
    simp [cm_add]
  map_smul' c a := by
    apply Lf_eq
    have := (hL a).const_mul (c : ℝ)
    refine this.congr (fun n => ?_)
    simp [cm_smul]

lemma L_apply (a : cesaroSpace) : L a = Lf a := rfl

lemma ker_L : LinearMap.ker L = cesaroZeroSubmodule := by
  ext a
  rw [LinearMap.mem_ker, L_apply]
  constructor
  · intro h
    have := hL a
    rw [h] at this
    exact this
  · intro h
    exact Lf_eq a 0 h

noncomputable def flr (x : ℝ) (n : ℕ) : ℚ := ((⌊x * ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℚ) - ((⌊x * (n : ℝ)⌋ : ℤ) : ℚ)

lemma flr_mean (x : ℝ) (n : ℕ) : (cesaroMean (flr x) n : ℝ) =
    ((⌊x * ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) / ((n : ℝ) + 1) := by
  have hs : ∑ k ∈ Finset.range (n + 1), flr x k = ((⌊x * ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℚ) := by
    unfold flr
    rw [Finset.sum_range_sub (fun i : ℕ => ((⌊x * (i : ℝ)⌋ : ℤ) : ℚ))]
    simp
  rw [cesaroMean, hs]
  push_cast
  ring

lemma flr_tendsto (x : ℝ) : Tendsto (fun n => (cesaroMean (flr x) n : ℝ)) atTop (𝓝 x) := by
  simp_rw [flr_mean]
  have h1 : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
    have := (tendsto_const_nhds (x := x)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hp]
    have := Int.lt_floor_add_one (x * ((n + 1 : ℕ) : ℝ))
    have e : (x - 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = x * ((n : ℝ) + 1) - 1 := by
      field_simp
    rw [e]
    push_cast at this ⊢
    linarith
  · have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hp]
    have := Int.floor_le (x * ((n + 1 : ℕ) : ℝ))
    push_cast at this ⊢
    linarith

lemma L_surj : Function.Surjective L := by
  intro x
  exact ⟨⟨flr x, ⟨x, flr_tendsto x⟩⟩, Lf_eq _ x (flr_tendsto x)⟩

lemma null_le : nullSeqSubmodule ≤ LinearMap.ker L := by
  intro a ha
  rw [ker_L]
  have h := Filter.Tendsto.cesaro (u := fun n => (a.1 n : ℝ)) ha
  have h2 := h.comp (tendsto_add_atTop_nat 1)
  show Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop (𝓝 0)
  refine h2.congr (fun n => ?_)
  simp [cesaroMean, Function.comp]
  ring


open Classical in
noncomputable def cS (S : Set ℕ) (m : ℕ) : ℚ := if (Nat.unpair m).1 ∈ S then 1 else 0

noncomputable def gS (S : Set ℕ) (n : ℕ) : ℚ := (-1 : ℚ) ^ n * cS S (n / 2)

lemma gS_sum_even (S : Set ℕ) (m : ℕ) : ∑ k ∈ Finset.range (2 * m), gS S k = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m) / 2 = m := by omega
    simp [gS, h1, h2, pow_succ, pow_mul]

lemma cS_bound (S : Set ℕ) (m : ℕ) : |cS S m| ≤ 1 := by
  unfold cS; split_ifs <;> simp

lemma gS_sum_bound (S : Set ℕ) (n : ℕ) : |∑ k ∈ Finset.range n, gS S k| ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [gS_sum_even]; simp
  · rw [Finset.sum_range_succ, gS_sum_even]
    have h2 : (2 * m) / 2 = m := by omega
    simp [gS, h2, pow_mul, cS_bound]

lemma gS_tendsto (S : Set ℕ) : Tendsto (fun n => (cesaroMean (gS S) n : ℝ)) atTop (𝓝 0) := by
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine squeeze_zero_norm (fun n => ?_) h0
  rw [Real.norm_eq_abs, cesaroMean]
  push_cast
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := gS_sum_bound S (n + 1)
  exact_mod_cast this

noncomputable def gE (S : Set ℕ) : cesaroSpace := ⟨gS S, ⟨0, gS_tendsto S⟩⟩

lemma gE_ker (S : Set ℕ) : gE S ∈ LinearMap.ker L := by
  rw [ker_L]; exact gS_tendsto S

lemma gE_noconv (S T : Set ℕ) (hST : S ≠ T) (l : ℝ)
    (h : Tendsto (fun n => ((gE S - gE T).1 n : ℝ)) atTop (𝓝 l)) : False := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
    by_contra hc
    push Not at hc
    exact hST (Set.ext hc)
  set x : ℕ → ℝ := fun n => ((gE S - gE T).1 n : ℝ) with hx
  have hd : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 0) := by
    have := (h.comp (tendsto_add_atTop_nat 1)).sub h
    simpa using this
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hd) 1 one_pos
  have hn := hN (2 * Nat.pair i N) (by have := Nat.right_le_pair i N; omega)
  have h1 : (2 * Nat.pair i N + 1) / 2 = Nat.pair i N := by omega
  have h2 : (2 * Nat.pair i N) / 2 = Nat.pair i N := by omega
  simp only [hx, Submodule.coe_sub, Pi.sub_apply, gE, gS, h1, h2, cS, Nat.unpair_pair, pow_succ,
    pow_mul, Real.dist_eq] at hn
  by_cases hS : i ∈ S
  · have hT : i ∉ T := fun hT => hi ⟨fun _ => hT, fun _ => hS⟩
    simp [hS, hT, h1] at hn; norm_num at hn
  · have hT : i ∈ T := by by_contra hT; exact hi ⟨fun h => absurd h hS, fun h => absurd h hT⟩
    simp [hS, hT, h1] at hn; norm_num at hn


theorem mainP : type_of% @OMA.S_mo_86097.main := by
  have hU := uncSetNat
  refine ⟨⟨(cesaroZeroSubmodule.quotEquivOfEq _ ker_L.symm).trans
      (L.quotKerEquivOfSurjective L_surj), fun a => ?_⟩, ⟨nullSeqSubmodule.liftQ L null_le,
      fun x => ?_, ?_, fun a => ?_⟩, ?_⟩
  · simp only [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    exact hL a
  · obtain ⟨a, ha⟩ := L_surj x
    exact ⟨Submodule.Quotient.mk a, by simpa using ha⟩
  · refine Function.Injective.uncountable (f := fun S : Set ℕ =>
      (⟨Submodule.Quotient.mk (gE S), by simpa using gE_ker S⟩ :
        LinearMap.ker (nullSeqSubmodule.liftQ L null_le))) ?_
    intro S T hST
    by_contra hne
    have := congrArg Subtype.val hST
    simp only at this
    rw [Submodule.Quotient.eq] at this
    exact gE_noconv S T hne 0 this
  · simp only [Submodule.liftQ_apply]
    exact hL a
  · refine Function.Injective.uncountable (f := fun S : Set ℕ =>
      (Submodule.Quotient.mk (gE S) : cesaroSpace ⧸ cauchySubmodule)) ?_
    intro S T hST
    by_contra hne
    simp only at hST
    rw [Submodule.Quotient.eq] at hST
    obtain ⟨l, hl⟩ := hST
    exact gE_noconv S T hne l hl

end OMA.P86097

theorem OMA.solution : type_of% @OMA.S_mo_86097.main := by
  exact OMA.P86097.mainP
