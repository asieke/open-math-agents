import OMAStatements.S_barnard_steinerberger_autocorrelation_constant

open OMA.S_barnard_steinerberger_autocorrelation_constant
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-!
Let N=m³. The m+1 overlapping windows give a cyclic correlation
at least the original level. Rounding their masses upwards in units
of 1/N then gives the upper bound record(m)/N². For the other direction
cut a cycle at a light arc, duplicate that arc and interpolate by a
density on the line. The latter interpolation is related to that in
Kravitz, Generalized difference sets and autocorrelation integrals,
Theorem 3.1, arXiv:2004.06611. We need both an unwrapping estimate
and a uniform finite bound on the array entries.
-/

namespace OMACorr

noncomputable def bin (m : ℕ) (x : ℝ) : ZMod (m ^ 3) :=
  (⌊((m : ℝ) ^ 2 + m) * x⌋ : ℤ)

noncomputable def window (m : ℕ) [NeZero m] (i : ZMod (m ^ 3)) (x : ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (m + 1), if bin m x = i + (j : ZMod (m ^ 3)) then 1 else 0

noncomputable def band (m k : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (m + 1),
    (Ico (((k : ℝ) - j) / ((m : ℝ) ^ 2 + m))
      (((k : ℝ) + m - j) / ((m : ℝ) ^ 2 + m))).indicator (fun _ => (1 : ℝ≥0∞)) t

noncomputable def stair (K L : ℕ) (b : ℕ → ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range L,
    (Ico ((i : ℝ) / K) (((i : ℝ) + 1) / K)).indicator (fun _ => (b i : ℝ≥0∞)) x

theorem opt_ub (m : ℕ) [NeZero m] (_hm : 2 ≤ m) (w : ZMod (m ^ 3) → ℕ)
    (hw : (∑ i, w i) ≤ (m + 2) * m ^ 3) (v : ℝ)
    (hv : ∀ k : ℕ, k ≤ m ^ 2 → v ≤ ((∑ i, w i * w (i + (k : ZMod (m ^ 3)))) : ℕ)) :
    v ≤ (record m : ℝ) := by
  have hbound (i : ZMod (m ^ 3)) : w i ≤ (m + 2) * m ^ 3 :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i)).trans hw
  let u : ZMod (m ^ 3) → Fin ((m + 2) * m ^ 3 + 1) :=
    fun i => ⟨w i, Nat.lt_succ_of_le (hbound i)⟩
  rw [← Nat.ceil_le]
  unfold record
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ u))
  simp only [u, if_pos hw]
  refine (Finset.le_inf'_iff _ _).mpr ?_
  intro k _
  exact Nat.ceil_le.mpr (hv k.val (Nat.le_of_lt_succ k.isLt))

theorem opt_get (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    ∃ w : ZMod (m ^ 3) → ℕ, 0 < (∑ i, w i) ∧ (∑ i, w i) ≤ (m + 2) * m ^ 3 ∧
      ∀ k : ℕ, k ≤ m ^ 2 → record m ≤ ∑ i, w i * w (i + (k : ZMod (m ^ 3))) := by
  by_cases hz : record m = 0
  · have hmass : (∑ _i : ZMod (m ^ 3), (1 : ℕ)) = m ^ 3 := by simp [ZMod.card]
    refine ⟨fun _ => 1, ?_, ?_, ?_⟩
    · rw [hmass]
      exact pow_pos (by omega : 0 < m) _
    · rw [hmass]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · intro k _
      rw [hz]
      exact Nat.zero_le _
  have hpos := Nat.pos_of_ne_zero hz
  have hle : record m ≤ record m := le_rfl
  conv_rhs at hle => unfold record
  obtain ⟨u, _, hu⟩ := (Finset.le_sup_iff hpos).mp hle
  split at hu
  · rename_i hbudget
    have hlag (k : ℕ) (hk : k ≤ m ^ 2) :
        record m ≤ ∑ i, (u i).val * (u (i + (k : ZMod (m ^ 3)))).val :=
      (Finset.le_inf'_iff _ _).mp hu ⟨k, Nat.lt_succ_of_le hk⟩ (Finset.mem_univ _)
    refine ⟨fun i => (u i).val, ?_, hbudget, hlag⟩
    apply Nat.pos_of_ne_zero
    intro hzero
    have hall (i : ZMod (m ^ 3)) : (u i).val = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (u j).val)).mp
        hzero i (Finset.mem_univ i)
    apply hz
    apply Nat.eq_zero_of_le_zero
    simpa only [hall, zero_mul, Finset.sum_const_zero] using hlag 0 (Nat.zero_le _)
  · exact (not_lt_of_ge hu hpos).elim

lemma unroll_sum {n : ℕ} [NeZero n] (a : ZMod n) (f : ZMod n → ℕ) :
    (∑ i ∈ Finset.range n, f (a + (i : ZMod n))) = ∑ i, f i := by
  calc
    _ = ∑ i : ZMod n, f (a + i) := by
      exact Finset.sum_nbij' (fun i : ℕ => (i : ZMod n)) ZMod.val
        (fun _ _ => Finset.mem_univ _)
        (fun i _ => Finset.mem_range.mpr i.val_lt)
        (fun _ hi => ZMod.val_natCast_of_lt (Finset.mem_range.mp hi))
        (fun i _ => ZMod.natCast_zmod_val i) (fun _ _ => rfl)
    _ = ∑ i, f i := Equiv.sum_comp (Equiv.addLeft a) f

lemma unroll_shift {n : ℕ} [NeZero n] (r c : ℕ) (w : ZMod n → ℕ)
    (hw : (∑ i, w i) ≤ c * n) :
    ∃ a : ZMod n, (∑ j ∈ Finset.range r, w (a + (j : ZMod n))) ≤ r * c := by
  have h : (∑ a : ZMod n, ∑ j ∈ Finset.range r, w (a + (j : ZMod n))) ≤
      ∑ _a : ZMod n, r * c := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _j ∈ Finset.range r, ∑ i, w i := by
        exact Finset.sum_congr rfl fun j _ => Equiv.sum_comp (Equiv.addRight (j : ZMod n)) w
      _ = r * ∑ i, w i := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ r * (c * n) := Nat.mul_le_mul_left r hw
      _ = ∑ _a : ZMod n, r * c := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, ← mul_assoc, mul_comm n]
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨a, ha⟩

theorem unroll_cycle (m : ℕ) [NeZero m] (_hm : 2 ≤ m)
    (w : ZMod (m ^ 3) → ℕ) (hp : 0 < ∑ i, w i) (hw : (∑ i, w i) ≤ (m + 2) * m ^ 3)
    (M : ℕ) (hM : ∀ k : ℕ, k ≤ m ^ 2 → M ≤ ∑ i, w i * w (i + (k : ZMod (m ^ 3)))) :
    ∃ b : ℕ → ℕ, 0 < (∑ i ∈ Finset.range (m ^ 3 + m ^ 2), b i) ∧
      (∑ i ∈ Finset.range (m ^ 3 + m ^ 2), b i) ≤ m ^ 2 * (m + 1) * (m + 2) ∧
      ∀ k : ℕ, k ≤ m ^ 2 → M ≤ ∑ i ∈ Finset.range (m ^ 3), b i * b (i + k) := by
  obtain ⟨a, ha⟩ := unroll_shift (m ^ 2) (m + 2) w hw
  let b : ℕ → ℕ := fun i => w (a + (i : ZMod (m ^ 3)))
  have hmass : (∑ i ∈ Finset.range (m ^ 3 + m ^ 2), b i) =
      (∑ i, w i) + ∑ j ∈ Finset.range (m ^ 2), b j := by
    rw [Finset.sum_range_add, show (∑ i ∈ Finset.range (m ^ 3), b i) = ∑ i, w i from
      unroll_sum a w]
    simp only [b, Nat.cast_add, ZMod.natCast_self, zero_add]
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [hmass]
    exact Nat.add_pos_left hp _
  · rw [hmass]
    calc
      _ ≤ (m + 2) * m ^ 3 + m ^ 2 * (m + 2) := Nat.add_le_add hw ha
      _ = m ^ 2 * (m + 1) * (m + 2) := by ring
  · intro k hk
    apply (hM k hk).trans
    rw [← unroll_sum a (fun i => w i * w (i + (k : ZMod (m ^ 3))))]
    simp only [b, Nat.cast_add, add_assoc, le_refl]

theorem window_meas (m : ℕ) [NeZero m] (i : ZMod (m ^ 3)) : Measurable (window m i) := by
  let f (z : ℤ) : ℝ≥0∞ := ∑ j ∈ Finset.range (m + 1),
    if (z : ZMod (m ^ 3)) = i + j then 1 else 0
  exact (measurable_of_countable f).comp
    (measurable_const.mul measurable_id' : Measurable fun x : ℝ => ((m : ℝ) ^ 2 + m) * x).floor

lemma window_sum_mul (m : ℕ) [NeZero m] (x : ℝ) (g : ZMod (m ^ 3) → ℝ≥0∞) :
    (∑ i, window m i x * g i) =
      ∑ j ∈ Finset.range (m + 1), g (bin m x - j) := by
  simp only [window, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [← sub_eq_iff_eq_add, ite_mul]

theorem window_total (m : ℕ) [NeZero m] (x : ℝ) :
    (∑ i, window m i x) = (m : ℝ≥0∞) + 1 := by
  simpa using window_sum_mul m x (fun _ => 1)

lemma window_offset (m k j : ℕ) (n x t : ℝ) (hn : 0 < n)
    (ht : t ∈ Ico (((k : ℝ) - j) / n) (((k : ℝ) + m - j) / n)) :
    ∃ d : ℕ, d < m + 1 ∧ ⌊n * (x + t)⌋ = ⌊n * x⌋ - (j : ℤ) + k + d := by
  have lo := (div_le_iff₀ hn).mp ht.1
  have hi := (lt_div_iff₀ hn).mp ht.2
  rw [mul_comm t] at lo hi
  have h₁ := Int.floor_mono (add_le_add_right lo (n * x))
  have h₂ := Int.floor_mono (add_le_add_right hi.le (n * x))
  simp only [← mul_add, ← add_sub_assoc, ← add_assoc, Int.floor_sub_natCast,
    Int.floor_add_natCast] at h₁ h₂
  refine ⟨(⌊n * (x + t)⌋ - ⌊n * x⌋ + j - k).toNat, ?_, ?_⟩ <;> omega

theorem window_major (m : ℕ) [NeZero m] (hm : 2 ≤ m) (k : ℕ) (x t : ℝ) :
    band m k t ≤ ∑ i, window m i x * window m (i + (k : ZMod (m ^ 3))) (x + t) := by
  rw [window_sum_mul]
  unfold band
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Set.indicator]
  split
  · rename_i ht
    obtain ⟨d, hd, he⟩ := window_offset m k j ((m : ℝ) ^ 2 + m) x t (by positivity) ht
    have hb : bin m (x + t) = bin m x - j + k + d := by
      simp only [bin, he, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    unfold window
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_range.mpr hd))
    rw [if_pos hb]
  · exact zero_le

theorem band_meas (m k : ℕ) : Measurable (band m k) := by
  unfold band
  exact Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.indicator measurableSet_Ico

theorem band_one (m : ℕ) (hm : 2 ≤ m) (k : ℕ) : (∫⁻ t, band m k t) = 1 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hden : 0 < (m : ℝ) ^ 2 + m := by positivity
  have hlen (j : ℕ) :
      ((k : ℝ) + m - j) / ((m : ℝ) ^ 2 + m) - ((k : ℝ) - j) / ((m : ℝ) ^ 2 + m) =
        (m : ℝ) / ((m : ℝ) ^ 2 + m) := by
    rw [← sub_div]
    ring
  have hmass : ((m : ℝ) + 1) * ((m : ℝ) / ((m : ℝ) ^ 2 + m)) = 1 := by
    rw [← mul_div_assoc, div_eq_iff hden.ne']
    ring
  unfold band
  rw [lintegral_finsetSum _ (fun _ _ => measurable_const.indicator measurableSet_Ico)]
  simp only [lintegral_indicator_const measurableSet_Ico, one_mul, Real.volume_Ico, hlen,
    Finset.sum_const, Finset.card_range]
  rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, hmass,
    ENNReal.ofReal_one]

theorem band_zero (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : k ≤ m ^ 2)
    (t : ℝ) (ht : 1 < |t|) : band m k t = 0 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hden : 0 < (m : ℝ) ^ 2 + m := by positivity
  have hk' : (k : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hk
  unfold band
  refine Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem ?_ _
  have hj' : (j : ℝ) ≤ m := by
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rintro ⟨hlo, hhi⟩
  apply ht.not_ge
  rw [abs_le]
  constructor
  · refine le_trans ((le_div_iff₀ hden).2 ?_) hlo
    linarith only [hj', sq_nonneg (m : ℝ), show (0 : ℝ) ≤ k by positivity]
  · refine le_trans hhi.le ((div_le_iff₀ hden).2 ?_)
    linarith only [hk', show (0 : ℝ) ≤ j by positivity]

theorem tonelli_bound {ι : Type} [Fintype ι]
    (f W : ℝ → ℝ≥0∞) (hf : Measurable f) (hw : Measurable W)
    (u v : ι → ℝ → ℝ≥0∞) (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i))
    (h : ∀ x t, W t ≤ ∑ i, u i x * v i (x + t)) :
    (∫⁻ t, W t * ∫⁻ x, f x * f (x + t)) ≤
      ∑ i, (∫⁻ x, f x * u i x) * ∫⁻ y, f y * v i y := by
  let a (i : ι) (x : ℝ) := f x * u i x
  let b (i : ι) (y : ℝ) := f y * v i y
  have ha (i : ι) : Measurable (a i) := hf.mul (hu i)
  have hb (i : ι) : Measurable (b i) := hf.mul (hv i)
  have hm : Measurable (Function.uncurry (fun t x : ℝ => W t * (f x * f (x + t)))) :=
    (hw.comp measurable_fst).mul
      ((hf.comp measurable_snd).mul (hf.comp (measurable_snd.add measurable_fst)))
  calc
    _ = ∫⁻ t, ∫⁻ x, W t * (f x * f (x + t)) := by
      refine lintegral_congr fun t => ?_
      exact (lintegral_const_mul (W t) (hf.mul (hf.comp (measurable_id.add_const t)))).symm
    _ = ∫⁻ x, ∫⁻ t, W t * (f x * f (x + t)) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ x, ∫⁻ t, ∑ i, a i x * b i (x + t) := by
      refine lintegral_mono fun x => lintegral_mono fun t => ?_
      rw [mul_comm (W t)]
      refine (mul_le_mul_right (h x t) (f x * f (x + t))).trans_eq ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _
    _ = ∫⁻ x, ∫⁻ y, ∑ i, a i x * b i y :=
      lintegral_congr fun x => lintegral_add_left_eq_self (fun y => ∑ i, a i x * b i y) x
    _ = ∫⁻ x, ∑ i, a i x * ∫⁻ y, b i y := by
      refine lintegral_congr fun x => ?_
      rw [lintegral_finsetSum]
      · exact Finset.sum_congr rfl fun i _ => lintegral_const_mul _ (hb i)
      · exact fun i _ => measurable_const.mul (hb i)
    _ = _ := by
      rw [lintegral_finsetSum]
      · exact Finset.sum_congr rfl fun i _ => lintegral_mul_const _ (ha i)
      · exact fun i _ => (ha i).mul measurable_const

theorem raster_family (m : ℕ) [NeZero m] (hm : 2 ≤ m) (c : ℝ) (hc : attainable c) :
    ∃ u : ZMod (m ^ 3) → ℝ≥0∞, (∑ i, u i) = (m : ℝ≥0∞) + 1 ∧
      ∀ k : ℕ, k ≤ m ^ 2 → ENNReal.ofReal c ≤ ∑ i, u i * u (i + (k : ZMod (m ^ 3))) := by
  obtain ⟨_, f, hf, hmass, hcorr⟩ := hc
  refine ⟨fun i => ∫⁻ x, f x * window m i x, ?_, ?_⟩
  · rw [← lintegral_finsetSum Finset.univ (f := fun i x => f x * window m i x)
        (fun i _ => hf.mul (window_meas m i))]
    simp_rw [← Finset.mul_sum, window_total]
    rw [lintegral_mul_const _ hf, hmass, one_mul]
  · intro k hk
    calc
      ENNReal.ofReal c = ∫⁻ t, band m k t * ENNReal.ofReal c := by
        rw [lintegral_mul_const _ (band_meas m k), band_one m hm k, one_mul]
      _ ≤ ∫⁻ t, band m k t * ∫⁻ x, f x * f (x + t) := by
        apply lintegral_mono
        intro t
        by_cases ht : |t| ≤ 1
        · exact mul_le_mul_right (hcorr t ht) _
        · simp only [band_zero m hm k hk t (lt_of_not_ge ht), zero_mul, le_refl]
      _ ≤ _ := tonelli_bound f (band m k) hf (band_meas m k)
        (window m) (fun i => window m (i + (k : ZMod (m ^ 3))))
        (window_meas m) (fun _ => window_meas m _) (window_major m hm k)

theorem ceil_upper (m : ℕ) [NeZero m] (hm : 2 ≤ m) (c : ℝ) (hc : 0 ≤ c)
    (u : ZMod (m ^ 3) → ℝ≥0∞) (hs : (∑ i, u i) = (m : ℝ≥0∞) + 1)
    (hu : ∀ k : ℕ, k ≤ m ^ 2 → ENNReal.ofReal c ≤ ∑ i, u i * u (i + (k : ZMod (m ^ 3)))) :
    c ≤ (record m : ℝ) / (m : ℝ) ^ 6 := by
  have hfin (i : ZMod (m ^ 3)) : u i ≠ ∞ := by
    have h : (∑ j, u j) ≠ ∞ := by
      rw [hs]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top m, ENNReal.one_ne_top⟩
    exact ENNReal.sum_ne_top.mp h i (Finset.mem_univ i)
  have hsum : ∑ i, (u i).toReal = (m : ℝ) + 1 := by
    rw [← ENNReal.toReal_sum (fun i _ => hfin i), hs,
      ENNReal.toReal_add (ENNReal.natCast_ne_top m) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one]
  let w (i : ZMod (m ^ 3)) := ⌈(m : ℝ) ^ 3 * (u i).toReal⌉₊
  have hnonneg (i : ZMod (m ^ 3)) : 0 ≤ (m : ℝ) ^ 3 * (u i).toReal :=
    mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hw : (∑ i, w i) ≤ (m + 2) * m ^ 3 := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ i, ((m : ℝ) ^ 3 * (u i).toReal + 1) :=
        Finset.sum_le_sum fun i _ => (Nat.ceil_lt_add_one (hnonneg i)).le
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
          Finset.card_univ, ZMod.card, nsmul_eq_mul]
        push_cast
        ring
  have hmpos : 0 < (m : ℝ) := by positivity
  apply (le_div_iff₀ (pow_pos hmpos 6)).mpr
  apply opt_ub m hm w hw
  intro k hk
  have hp (i : ZMod (m ^ 3)) (_ : i ∈ Finset.univ) :
      u i * u (i + (k : ZMod (m ^ 3))) ≠ ∞ :=
    ENNReal.mul_ne_top (hfin i) (hfin _)
  have hcorr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hp) (hu k hk)
  rw [ENNReal.toReal_ofReal hc, ENNReal.toReal_sum hp] at hcorr
  refine (mul_le_mul_of_nonneg_right hcorr (pow_nonneg hmpos.le 6)).trans ?_
  rw [Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.toReal_mul, Nat.cast_mul]
  calc
    _ = ((m : ℝ) ^ 3 * (u i).toReal) * ((m : ℝ) ^ 3 * (u (i + k)).toReal) := by ring
    _ ≤ _ := mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (hnonneg _) (Nat.cast_nonneg _)

theorem steps_meas (K L : ℕ) (b : ℕ → ℕ) : Measurable (stair K L b) := by
  unfold stair
  exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ico

theorem steps_mass (K L : ℕ) (b : ℕ → ℕ) (hK : 0 < K) :
    (∫⁻ x, stair K L b x) = ((∑ i ∈ Finset.range L, b i : ℕ) : ℝ≥0∞) / K := by
  have hKr : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  unfold stair
  rw [lintegral_finsetSum, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
      ← sub_div, add_sub_cancel_left, ENNReal.ofReal_div_of_pos hKr, ENNReal.ofReal_one,
      ENNReal.ofReal_natCast, one_div]
  · exact fun _ _ => measurable_const.indicator measurableSet_Ico

theorem steps_value (K L : ℕ) (b : ℕ → ℕ) (i : ℕ) (hi : i < L)
    (x : ℝ) (hx : x ∈ Ico ((i : ℝ) / K) (((i : ℝ) + 1) / K)) :
    stair K L b x = (b i : ℝ≥0∞) := by
  rw [stair, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · exact indicator_of_mem hx _
  · intro j _ hji
    apply indicator_of_notMem
    intro hxj
    have sep {p q : ℕ} (hpq : p < q) : ((p : ℝ) + 1) / K ≤ (q : ℝ) / K :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hpq) (Nat.cast_nonneg K)
    rcases lt_or_gt_of_ne hji with h | h
    · exact (sep h).not_gt (hx.1.trans_lt hxj.2)
    · exact (sep h).not_gt (hxj.1.trans_lt hx.2)

lemma overlap_expand (K L : ℕ) (b : ℕ → ℕ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, stair K L b x * g x) =
      ∑ i ∈ Finset.range L, ∫⁻ x in Ico ((i : ℝ) / K) (((i : ℝ) + 1) / K),
        (b i : ℝ≥0∞) * g x := by
  simp only [stair, Finset.sum_mul, ← Set.indicator_mul_left]
  rw [lintegral_finsetSum]
  · simp only [lintegral_indicator measurableSet_Ico]
  · intro i _
    exact (measurable_const.mul hg).indicator measurableSet_Ico

lemma overlap_piece {K L : ℕ} (b : ℕ → ℕ) (j : ℕ) (hj : j < L) (c : ℝ≥0∞)
    {u v t : ℝ} (hu : (j : ℝ) / K ≤ u + t) (hv : v + t ≤ ((j : ℝ) + 1) / K) :
    (∫⁻ x in Ico u v, c * stair K L b (x + t)) =
      ENNReal.ofReal (v - u) * (c * (b j : ℝ≥0∞)) := by
  calc
    _ = ∫⁻ _ in Ico u v, c * (b j : ℝ≥0∞) := by
      refine setLIntegral_congr_fun measurableSet_Ico ?_
      intro x hx
      exact congrArg (c * ·) (steps_value K L b j hj (x + t)
        ⟨hu.trans (add_le_add hx.1 le_rfl), (add_lt_add_of_lt_of_le hx.2 le_rfl).trans_le hv⟩)
    _ = _ := by rw [setLIntegral_const, Real.volume_Ico, mul_comm]

lemma overlap_cell (K L : ℕ) (b : ℕ → ℕ) (i k : ℕ) (hi : i + (k + 1) < L)
    (t : ℝ) (ht : (k : ℝ) / K ≤ t) (ht' : t ≤ ((k : ℝ) + 1) / K) :
    (∫⁻ x in Ico ((i : ℝ) / K) (((i : ℝ) + 1) / K),
        (b i : ℝ≥0∞) * stair K L b (x + t)) =
      ENNReal.ofReal (((k : ℝ) + 1) / K - t) * ((b i : ℝ≥0∞) * b (i + k)) +
      ENNReal.ofReal (t - (k : ℝ) / K) * ((b i : ℝ≥0∞) * b (i + (k + 1))) := by
  -- The shifted point crosses from cell i + k to cell i + k + 1 at s.
  let s := (↑(i + (k + 1)) : ℝ) / K - t
  have hleft : s - (i : ℝ) / K = ((k : ℝ) + 1) / K - t := by
    simp only [s, Nat.cast_add, Nat.cast_one, add_div]
    abel
  have hright : ((i : ℝ) + 1) / K - s = t - (k : ℝ) / K := by
    simp only [s, Nat.cast_add, Nat.cast_one, add_div]
    abel
  have hu : (i : ℝ) / K ≤ s := by
    rw [← sub_nonneg, hleft]
    exact sub_nonneg.mpr ht'
  have hv : s ≤ ((i : ℝ) + 1) / K := by
    rw [← sub_nonneg, hright]
    exact sub_nonneg.mpr ht
  have ha : (↑(i + k) : ℝ) / K ≤ (i : ℝ) / K + t := by
    rw [Nat.cast_add, add_div]
    exact add_le_add le_rfl ht
  have hs : s + t = ((↑(i + k) : ℝ) + 1) / K := by
    unfold s
    rw [sub_add_cancel, ← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
  have hb : ((i : ℝ) + 1) / K + t ≤ ((↑(i + (k + 1)) : ℝ) + 1) / K := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, add_right_comm (i : ℝ) ((k : ℝ) + 1) 1,
      add_div ((i : ℝ) + 1)]
    exact add_le_add le_rfl ht'
  rw [← Ico_union_Ico_eq_Ico hu hv, lintegral_union measurableSet_Ico Ico_disjoint_Ico_same,
    overlap_piece b (i + k) (Nat.lt_of_succ_lt hi) _ ha hs.le,
    overlap_piece b (i + (k + 1)) hi _ (sub_add_cancel _ t).ge hb, hleft, hright]

theorem overlap_lower (K L N : ℕ) (hK : 0 < K) (hL : N + K ≤ L) (b : ℕ → ℕ)
    (k : ℕ) (hk : k < K) (t : ℝ) (ht : (k : ℝ) / K ≤ t)
    (ht' : t ≤ ((k : ℝ) + 1) / K) :
    ENNReal.ofReal (((k : ℝ) + 1) / K - t) *
        ((∑ i ∈ Finset.range N, b i * b (i + k) : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (t - (k : ℝ) / K) *
        ((∑ i ∈ Finset.range N, b i * b (i + (k + 1)) : ℕ) : ℝ≥0∞)
      ≤ ∫⁻ x, stair K L b x * stair K L b (x + t) := by
  have hg : Measurable (fun x : ℝ => stair K L b (x + t)) :=
    (steps_meas K L b).comp (measurable_id.add_const t)
  rw [overlap_expand K L b _ hg]
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hNL : N < L := lt_of_lt_of_le (Nat.lt_add_of_pos_right hK) hL
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono hNL.le))
  refine le_of_eq (Finset.sum_congr rfl ?_)
  intro i hi
  have hi' : i + (k + 1) < L :=
    (add_lt_add_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_of_lt hk)).trans_le hL
  exact (overlap_cell K L b i k hi' t ht ht').symm

lemma normalize_cell {K : ℕ} (hK : 0 < K) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ k : ℕ, k < K ∧ (k : ℝ) / K ≤ t ∧ t ≤ ((k : ℝ) + 1) / K := by
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ⟨min ⌊t * K⌋₊ (K - 1), lt_of_le_of_lt (min_le_right ..) (Nat.sub_lt hK Nat.one_pos),
    (div_le_iff₀ hK').2 ?_, (le_div_iff₀ hK').2 ?_⟩
  · exact (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le (mul_nonneg ht hK'.le))
  · rw [Nat.cast_min, ← min_add_add_right, Nat.cast_sub hK, Nat.cast_one, sub_add_cancel]
    exact le_min (Nat.lt_floor_add_one _).le (mul_le_of_le_one_left hK'.le ht')

lemma normalize_nonneg {K N M : ℕ} (hK : 0 < K) (b : ℕ → ℕ)
    (hc : ∀ k : ℕ, k ≤ K → M ≤ ∑ i ∈ Finset.range N, b i * b (i + k))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ENNReal.ofReal ((M : ℝ) / K) ≤
      ∫⁻ x, stair K (N + K) b x * stair K (N + K) b (x + t) := by
  obtain ⟨k, hk, hl, hr⟩ := normalize_cell hK ht ht'
  refine le_trans ?_ (overlap_lower K (N + K) N hK le_rfl b k hk t hl hr)
  have h : (M : ℝ) / K =
      (((k : ℝ) + 1) / K - t + (t - (k : ℝ) / K)) * M := by ring
  rw [h, ENNReal.ofReal_mul' (Nat.cast_nonneg M),
    ENNReal.ofReal_add (sub_nonneg.mpr hr) (sub_nonneg.mpr hl), ENNReal.ofReal_natCast, add_mul]
  exact add_le_add (mul_le_mul_right (Nat.cast_le.mpr (hc k hk.le)) _)
    (mul_le_mul_right (Nat.cast_le.mpr (hc (k + 1) hk)) _)

lemma normalize_abs (f : ℝ → ℝ≥0∞) (t : ℝ) :
    (∫⁻ x, f x * f (x + |t|)) = ∫⁻ x, f x * f (x + t) := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, ← lintegral_add_right_eq_self (fun x => f x * f (x + -t)) t]
  exact lintegral_congr fun x => by rw [add_assoc, add_neg_cancel, add_zero, mul_comm]

lemma normalize_scale {K S B M : ℝ} (hK : 0 < K) (hS : 0 < S) (hb : S ≤ B) (hM : 0 ≤ M) :
    ENNReal.ofReal (K * M / B ^ 2) ≤
      (ENNReal.ofReal (K / S) * ENNReal.ofReal (K / S)) * ENNReal.ofReal (M / K) := by
  have h := (div_pos hK hS).le
  rw [← ENNReal.ofReal_mul h, ← ENNReal.ofReal_mul (mul_nonneg h h)]
  apply ENNReal.ofReal_le_ofReal
  calc
    K * M / B ^ 2 ≤ K * M / S ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hK.le hM) (pow_pos hS _) (pow_le_pow_left₀ hS.le hb _)
    _ = _ := by field_simp

theorem normalize_att (K N B M : ℕ) (hK : 0 < K) (b : ℕ → ℕ)
    (hp : 0 < (∑ i ∈ Finset.range (N + K), b i))
    (hb : (∑ i ∈ Finset.range (N + K), b i) ≤ B)
    (hc : ∀ k : ℕ, k ≤ K → M ≤ ∑ i ∈ Finset.range N, b i * b (i + k)) :
    attainable ((K : ℝ) * M / (B : ℝ) ^ 2) := by
  let S := ∑ i ∈ Finset.range (N + K), b i
  have hS : 0 < (S : ℝ) := Nat.cast_pos.mpr hp
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  let c := ENNReal.ofReal ((K : ℝ) / S)
  let f := stair K (N + K) b
  have hf : Measurable f := steps_meas _ _ _
  refine ⟨by positivity, fun x => c * f x, measurable_const.mul hf, ?_, ?_⟩
  · rw [lintegral_const_mul c hf, steps_mass _ _ _ hK]
    have hm : ENNReal.ofReal ((S : ℝ) / K) = (S : ℝ≥0∞) / K := by
      rw [ENNReal.ofReal_div_of_pos hK', ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    change ENNReal.ofReal ((K : ℝ) / S) * ((S : ℝ≥0∞) / K) = 1
    rw [← hm, ← ENNReal.ofReal_mul (div_pos hK' hS).le, div_mul_div_cancel₀ hS.ne',
      div_self hK'.ne', ENNReal.ofReal_one]
  · intro t ht
    have hlb := normalize_nonneg hK b hc (abs_nonneg t) ht
    rw [normalize_abs] at hlb
    calc
      ENNReal.ofReal ((K : ℝ) * M / (B : ℝ) ^ 2) ≤ (c * c) * ENNReal.ofReal ((M : ℝ) / K) :=
        normalize_scale hK' hS (Nat.cast_le.mpr hb) (Nat.cast_nonneg M)
      _ ≤ (c * c) * ∫⁻ x, f x * f (x + t) := mul_le_mul_right hlb _
      _ ≤ ∫⁻ x, (c * c) * (f x * f (x + t)) := lintegral_const_mul_le _ _
      _ = _ := lintegral_congr fun x => mul_mul_mul_comm c c (f x) (f (x + t))

lemma sandwich_factor (x : ℝ) (hx : 2 ≤ x) :
    (x + 1) ^ 2 * (x + 2) ^ 2 / x ^ 4 ≤ 1 + 16 / x := by
  have hx0 : 0 < x := by linarith
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ x ^ 4 + 16 * x ^ 3 := by
      have h := mul_nonneg (sub_nonneg.mpr hx)
        (show 0 ≤ 10 * x ^ 2 + 7 * x + 2 by positivity)
      linarith only [h]
    _ = _ := by field_simp

theorem sandwich (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    attainable (term m) ∧ ∀ c : ℝ, attainable c → c ≤ (1 + 16 / (m : ℝ)) * term m := by
  have hm0 : 0 < (m : ℝ) := by positivity
  have ht : attainable (term m) := by
    obtain ⟨w, hp, hw, hM⟩ := opt_get m hm
    obtain ⟨b, hb, hs, hc⟩ := unroll_cycle m hm w hp hw (record m) hM
    have ha := normalize_att (m ^ 2) (m ^ 3) (m ^ 2 * (m + 1) * (m + 2))
      (record m) (by positivity) b hb hs hc
    push_cast at ha
    convert ha using 1
    unfold term
    field_simp
  refine ⟨ht, ?_⟩
  intro c hc
  obtain ⟨u, hs, hu⟩ := raster_family m hm c hc
  calc
    c ≤ (record m : ℝ) / (m : ℝ) ^ 6 := ceil_upper m hm c hc.1 u hs hu
    _ = (((m : ℝ) + 1) ^ 2 * (m + 2 : ℝ) ^ 2 / (m : ℝ) ^ 4) * term m := by
      unfold term
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (sandwich_factor m (by exact_mod_cast hm)) ht.1

private theorem seriesBounds {v : ℝ} (hv : IsLUB {c : ℝ | attainable c} v)
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    term m ≤ v ∧ v ≤ (1 + 16 / (m : ℝ)) * term m := by
  obtain ⟨ha, hb⟩ := sandwich m hm
  exact ⟨hv.1 ha, hv.2 (fun _ hc => hb _ hc)⟩

private theorem seriesError {v : ℝ} (hv : IsLUB {c : ℝ | attainable c} v)
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    0 ≤ v - term m ∧ v - term m ≤ 16 / (m : ℝ) * v := by
  obtain ⟨hl, hu⟩ := seriesBounds hv m hm
  rw [add_mul, one_mul] at hu
  exact ⟨sub_nonneg.mpr hl, (sub_le_iff_le_add'.mpr hu).trans
    (mul_le_mul_of_nonneg_left hl (by positivity))⟩

private theorem seriesErrorsSummable {v : ℝ} (hv : IsLUB {c : ℝ | attainable c} v) :
    Summable (fun j : ℕ => v - term (2 ^ (j + 1))) := by
  have hg : Summable (fun j : ℕ => 16 / ((2 ^ j : ℕ) : ℝ) * v) := by
    have h : Summable (fun j : ℕ => (2 : ℝ)⁻¹ ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simp only [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ← inv_pow]
    exact (h.mul_left 16).mul_right v
  have he := fun j : ℕ => seriesError hv (2 ^ (j + 1)) (Nat.le_self_pow (Nat.succ_ne_zero j) 2)
  exact Summable.of_nonneg_of_le (fun j => (he j).1) (fun j => (he j).2)
    ((summable_nat_add_iff 1).mpr hg)

private theorem seriesTelescope {e : ℕ → ℝ} (he : Summable e) :
    HasSum (fun j => e j - e (j + 1)) (e 0) := by
  have hs := he.hasSum.sub ((summable_nat_add_iff 1).mpr he).hasSum
  rwa [he.tsum_eq_zero_add, add_sub_cancel_right] at hs

end OMACorr
open OMACorr

theorem OMA.solution : type_of% @OMA.S_barnard_steinerberger_autocorrelation_constant.main := by
  obtain ⟨ha, hb⟩ := sandwich 2 le_rfl
  let s := {c : ℝ | attainable c}
  have hv : IsLUB s (sSup s) :=
    isLUB_csSup ⟨term 2, ha⟩ ⟨_, fun _ hc => hb _ hc⟩
  have hs : HasSum (fun j : ℕ => term (2 ^ (j + 2)) - term (2 ^ (j + 1)))
      (sSup s - term 2) := by
    have h := seriesTelescope (seriesErrorsSummable hv)
    simp only [sub_sub_sub_cancel_left] at h
    exact h
  have heq : value = sSup s := by
    rw [value, hs.tsum_eq, add_comm, sub_add_cancel]
  rw [heq]
  exact ⟨hv, hs.summable.abs, seriesBounds hv⟩
