import OMAStatements.S_mo_481553
import Mathlib

namespace OMA.P_mo_481553

open Filter Set Function MeasureTheory
open scoped Classical Topology ENNReal

lemma sing_of {X : Type} [MeasurableSpace X] {μ ν : Measure X} (B : Set X)
    (h1 : μ Bᶜ = 0) (h2 : ν B = 0) : μ ⟂ₘ ν := by
  refine ⟨toMeasurable μ Bᶜ, measurableSet_toMeasurable _ _, by rw [measure_toMeasurable]; exact h1, ?_⟩
  refine measure_mono_null (fun x hx => ?_) h2
  by_contra hB
  exact hx (subset_toMeasurable μ Bᶜ hB)

lemma geom_ne_top : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k ≠ ∞ := by
  rw [ENNReal.tsum_geometric]; norm_num

lemma bc {X : Type} [MeasurableSpace X] {μ : Measure X} (s : ℕ → Set X)
    (hs : ∀ k, μ (s k) < (2⁻¹ : ℝ≥0∞) ^ k) : μ (limsup s atTop) = 0 :=
  measure_limsup_atTop_eq_zero
    (ne_top_of_le_ne_top geom_ne_top (ENNReal.tsum_le_tsum fun k => (hs k).le))

lemma eventually_not_mem {X : Type} {s : ℕ → Set X} {x : X} (hx : x ∉ limsup s atTop) :
    ∀ᶠ k in atTop, x ∉ s k := by
  rw [mem_limsup_iff_frequently_mem, not_frequently] at hx; exact hx

lemma pos_pow (k : ℕ) : (0 : ℝ≥0∞) < 2⁻¹ ^ k := ENNReal.pow_pos (by norm_num) k

end OMA.P_mo_481553

open OMA.P_mo_481553 OMA.S_mo_481553 Filter Set Function MeasureTheory Topology in
theorem OMA.solution : type_of% @OMA.S_mo_481553.main := by
  intro P X _ _ _ _ μ _ I pos neg U a d L hT hlin hsq hcub h hh
  obtain ⟨hpos, hneg, hatt, hest⟩ := hT
  obtain ⟨hd, hsep, hconv⟩ := hcub
  have hmap : μ.map (fun x => x + h) = μ.map (MeasurableEquiv.addRight h) := rfl
  by_cases hb : ∃ M, ∀ n, pos (U n h) ≤ M
  · obtain ⟨M, hM⟩ := hb
    obtain ⟨f, hf⟩ := hsep h hh
    obtain ⟨C, hC, hCf⟩ := hest f
    choose K1 hK1 hK1' using fun k : ℕ => hsq _ (pos_pow k)
    choose K2 hK2 hK2' using fun k : ℕ => hlin _ (pos_pow k)
    set B : ℕ → ℝ := fun k => 3 * K1 k * (C * M) + 3 * K2 k * (C * M ^ 2) + C * M ^ 3 with hBdef
    have hev : ∀ k : ℕ, ∃ n, k ≤ n ∧ ((k:ℝ) + 1) * |B k| < d n := fun k =>
      ((eventually_ge_atTop k).and (hd.eventually_gt_atTop (((k:ℝ) + 1) * |B k|))).exists
    choose nk hnk hdn using hev
    set E1 : ℕ → Set X := fun k => {x | K1 k * pos (U (nk k) h * f) <
      |I ((U (nk k) x ^ 2 - a (nk k)) * (U (nk k) h * f))|} with hE1def
    set E2 : ℕ → Set X := fun k => {x | K2 k * neg (U (nk k) h ^ 2 * f) <
      |I (U (nk k) x * (U (nk k) h ^ 2 * f))|} with hE2def
    have hE1 : μ (limsup E1 atTop) = 0 := bc E1 fun k => hK1' k (nk k) _
    have hE2 : μ (limsup E2 atTop) = 0 := bc E2 fun k => hK2' k (nk k) _
    set S : ℕ → X → ℝ := fun n y => I (cubic (a n) (U n y) * f) / d n with hSdef
    set G : Set X := {y | Tendsto (fun n => S n y) atTop (𝓝 (L f y))} with hGdef
    have hG : μ Gᶜ = 0 := by
      have := hconv f
      rw [ae_iff] at this
      simpa [G, S, compl_setOf] using this
    refine sing_of G hG ?_
    rw [hmap, MeasurableEquiv.map_apply]
    refine measure_mono_null (t := Gᶜ ∪ limsup E1 atTop ∪ limsup E2 atTop) ?_
      (by simp [hG, hE1, hE2])
    intro x hx
    by_contra hcon
    simp only [mem_union, not_or, mem_compl_iff, not_not] at hcon
    obtain ⟨⟨hxG, hx1⟩, hx2⟩ := hcon
    have hxh : x + h ∈ G := by simpa using hx
    have tk : Tendsto nk atTop atTop := tendsto_atTop_mono hnk tendsto_id
    have h1 : Tendsto (fun k => S (nk k) (x + h)) atTop (𝓝 (L f (x + h))) := hxh.comp tk
    have h2 : Tendsto (fun k => S (nk k) x) atTop (𝓝 (L f x)) := hxG.comp tk
    have h3 : Tendsto (fun k => S (nk k) (x + h) - S (nk k) x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [eventually_not_mem hx1, eventually_not_mem hx2] with k hk1 hk2
      simp only [E1, E2, mem_setOf_eq, not_lt] at hk1 hk2
      set n := nk k
      set u := U n x with hu
      set w := U n h with hw
      have hw0 : 0 ≤ pos w := hpos w
      have hwM : pos w ≤ M := hM n
      have hM0 : 0 ≤ M := hw0.trans hwM
      obtain ⟨c1, c2, c3⟩ := hCf w
      have hid : cubic (a n) (u + w) * f = cubic (a n) u * f + 3 • ((u ^ 2 - a n) * (w * f)) +
          3 • (u * (w ^ 2 * f)) + w ^ 3 * f := by
        simp only [cubic, nsmul_eq_mul]; push_cast; ring
      have hD : S n (x + h) - S n x = (3 * I ((u ^ 2 - a n) * (w * f)) +
          3 * I (u * (w ^ 2 * f)) + I (w ^ 3 * f)) / d n := by
        have hU : U n (x + h) = u + w := map_add _ _ _
        simp only [S]
        rw [hU, ← hu, hid, map_add, map_add, map_add, map_nsmul, map_nsmul]
        simp only [nsmul_eq_mul]
        push_cast
        ring
      have hdpos : 0 < d n := lt_of_le_of_lt (by positivity) (hdn k)
      have b1 : |I ((u ^ 2 - a n) * (w * f))| ≤ K1 k * (C * M) :=
        hk1.trans (mul_le_mul_of_nonneg_left (c1.trans (mul_le_mul_of_nonneg_left hwM hC.le))
          (hK1 k).le)
      have b2 : |I (u * (w ^ 2 * f))| ≤ K2 k * (C * M ^ 2) :=
        hk2.trans (mul_le_mul_of_nonneg_left (c2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hw0 hwM 2) hC.le)) (hK2 k).le)
      have b3 : |I (w ^ 3 * f)| ≤ C * M ^ 3 :=
        c3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hwM 3) hC.le)
      have hnum : |3 * I ((u ^ 2 - a n) * (w * f)) + 3 * I (u * (w ^ 2 * f)) + I (w ^ 3 * f)|
          ≤ |B k| := by
        refine le_trans ?_ (le_abs_self _)
        calc _ ≤ |3 * I ((u ^ 2 - a n) * (w * f)) + 3 * I (u * (w ^ 2 * f))| + |I (w ^ 3 * f)| :=
              abs_add_le _ _
          _ ≤ |3 * I ((u ^ 2 - a n) * (w * f))| + |3 * I (u * (w ^ 2 * f))| + |I (w ^ 3 * f)| := by
              gcongr; exact abs_add_le _ _
          _ = 3 * |I ((u ^ 2 - a n) * (w * f))| + 3 * |I (u * (w ^ 2 * f))| + |I (w ^ 3 * f)| := by
              rw [abs_mul, abs_mul]; norm_num
          _ ≤ B k := by simp only [B]; linarith
      rw [hD, Real.norm_eq_abs, abs_div, abs_of_pos hdpos, div_le_div_iff₀ hdpos (by positivity)]
      have := hdn k
      have hk0 : (0:ℝ) ≤ (k:ℝ) + 1 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hnum hk0]
    have h4 : Tendsto (fun k => S (nk k) (x + h)) atTop (𝓝 (L f x + 0)) := by
      have := h2.add h3
      simpa using this
    have := tendsto_nhds_unique h1 h4
    rw [map_add, add_zero] at this
    exact hf (by linarith)
  · push Not at hb
    choose K hK hK' using fun k : ℕ => hlin _ (pos_pow k)
    choose nk hnk using fun k => hb (2 * K k)
    choose g hg1 hg2 using fun k => hatt (U (nk k) h)
    set A : ℕ → Set X := fun k => {x | K k < |I (U (nk k) x * g k)|} with hAdef
    have hA : ∀ k, μ (A k) < 2⁻¹ ^ k := by
      intro k
      refine lt_of_le_of_lt (measure_mono fun x hx => ?_) (hK' k (nk k) (g k))
      simp only [A, mem_setOf_eq] at hx ⊢
      exact lt_of_le_of_lt (mul_le_of_le_one_right (hK k).le (hg1 k)) hx
    have hA0 := bc A hA
    refine sing_of (limsup A atTop)ᶜ (by simpa using hA0) ?_
    rw [hmap, MeasurableEquiv.map_apply]
    refine measure_mono_null (fun x hx => ?_) hA0
    by_contra hxA
    have hx' : x + h ∉ limsup A atTop := by simpa using hx
    apply hx'
    rw [mem_limsup_iff_frequently_mem]
    refine ((eventually_not_mem hxA).mono fun k hk => ?_).frequently
    simp only [A, mem_setOf_eq, not_lt] at hk ⊢
    rw [map_add, add_mul, map_add, hg2]
    have h5 := hnk k
    have h6 := neg_abs_le (I (U (nk k) x * g k))
    exact lt_abs.2 (Or.inl (by linarith))
