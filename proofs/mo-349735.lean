import OMAStatements.S_mo_349735

namespace OMA.S_mo_349735

private theorem int_strip_card (s : Finset ℤ) {a c M P : ℝ}
    (hP : 0 < P) (ha : P ≤ Real.sqrt 2 * |a|)
    (hs : ∀ n ∈ s, |(n : ℝ) * a + c| ≤ M) :
    s.card ≤ ⌊2 * Real.sqrt 2 * M / P⌋₊ + 1 := by
  by_cases hne : s.Nonempty
  · let lo := s.min' hne
    let width := ⌊2 * Real.sqrt 2 * M / P⌋₊
    have hlo : lo ∈ s := s.min'_mem hne
    have hsub : s ⊆ Finset.Icc lo (lo + (width : ℤ)) := by
      intro n hn
      have hmin : lo ≤ n := s.min'_le n hn
      have hd : 0 ≤ (n : ℝ) - lo := sub_nonneg.mpr (by exact_mod_cast hmin)
      have habs : ((n : ℝ) - lo) * |a| ≤ 2 * M := calc
        _ = |((n : ℝ) - lo) * a| := by rw [abs_mul, abs_of_nonneg hd]
        _ = |((n : ℝ) * a + c) - ((lo : ℝ) * a + c)| := by
          congr 1
          ring
        _ ≤ |(n : ℝ) * a + c| + |(lo : ℝ) * a + c| := abs_sub _ _
        _ ≤ _ := by linarith [hs n hn, hs lo hlo]
      have hwidth : (n : ℝ) - lo ≤ 2 * Real.sqrt 2 * M / P := by
        apply (le_div_iff₀ hP).mpr
        calc
          _ ≤ ((n : ℝ) - lo) * (Real.sqrt 2 * |a|) := mul_le_mul_of_nonneg_left ha hd
          _ = Real.sqrt 2 * (((n : ℝ) - lo) * |a|) := by ring
          _ ≤ Real.sqrt 2 * (2 * M) := mul_le_mul_of_nonneg_left habs (Real.sqrt_nonneg _)
          _ = _ := by ring
      have hfloor : (n - lo).toNat ≤ width := by
        apply Nat.le_floor
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hmin), Int.cast_sub]
        exact hwidth
      exact Finset.mem_Icc.mpr ⟨hmin, by omega⟩
    calc
      s.card ≤ (Finset.Icc lo (lo + (width : ℤ))).card := Finset.card_le_card hsub
      _ = width + 1 := by rw [Int.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private theorem lattice_strip_card (s : Finset GaussianInt) (B : ℕ)
    (vary fixed : GaussianInt → ℤ)
    (hcoords : ∀ x y, vary x = vary y → fixed x = fixed y → x = y)
    (hbox : ∀ x ∈ s, fixed x ∈ Finset.Icc (-(B : ℤ)) (B : ℤ))
    {a b M P : ℝ} (hP : 0 < P) (ha : P ≤ Real.sqrt 2 * |a|)
    (hstrip : ∀ x ∈ s, |(vary x : ℝ) * a + (fixed x : ℝ) * b| ≤ M) :
    s.card ≤ (2 * B + 1) * (⌊2 * Real.sqrt 2 * M / P⌋₊ + 1) := by
  classical
  let box := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hcard : box.card = 2 * B + 1 := by
    dsimp [box]
    rw [Int.card_Icc]
    omega
  rw [← hcard, Finset.card_eq_sum_card_fiberwise (t := box) (f := fixed) hbox]
  calc
    _ ≤ ∑ _j ∈ box, (⌊2 * Real.sqrt 2 * M / P⌋₊ + 1) := by
      apply Finset.sum_le_sum
      intro j _
      let fiber := s.filter (fun x => fixed x = j)
      have hinj : (fiber : Set GaussianInt).InjOn vary := by
        intro x hx y hy heq
        have hxj := (Finset.mem_filter.mp (show x ∈ fiber from hx)).2
        have hyj := (Finset.mem_filter.mp (show y ∈ fiber from hy)).2
        exact hcoords x y heq (hxj.trans hyj.symm)
      change fiber.card ≤ _
      rw [← Finset.card_image_of_injOn hinj]
      apply int_strip_card (fiber.image vary) (c := (j : ℝ) * b) hP ha
      intro n hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hxs, hxj⟩ := Finset.mem_filter.mp hx
      simpa only [hxj] using hstrip x hxs
    _ = _ := by simp

private theorem annulus_coords {T : ℝ} {x : GaussianInt} (hx : x ∈ annulus T) :
    x.re ∈ Finset.Icc (-(⌊2 * T⌋₊ : ℤ)) (⌊2 * T⌋₊ : ℤ) ∧
    x.im ∈ Finset.Icc (-(⌊2 * T⌋₊ : ℤ)) (⌊2 * T⌋₊ : ℤ) := by
  classical
  unfold annulus at hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
  exact Finset.mem_product.mp hp

private theorem complex_norm_le_max (w : ℂ) :
    ‖w‖ ≤ Real.sqrt 2 * max |w.re| |w.im| := by
  let m := max |w.re| |w.im|
  have hm : 0 ≤ m := (abs_nonneg w.re).trans (le_max_left _ _)
  apply (sq_le_sq₀ (norm_nonneg w) (mul_nonneg (Real.sqrt_nonneg _) hm)).mp
  have hre : |w.re| ^ 2 ≤ m ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) hm).mpr (le_max_left _ _)
  have him : |w.im| ^ 2 ≤ m ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) hm).mpr (le_max_right _ _)
  rw [sq_abs] at hre him
  change ‖w‖ ^ 2 ≤ (Real.sqrt 2 * m) ^ 2
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [pow_two] using (show w.re ^ 2 + w.im ^ 2 ≤ 2 * m ^ 2 by linarith)

private theorem annulus_slice_card (T₁ T₂ M : ℝ) (k : ℕ) (hT₂ : 0 < T₂)
    (z : GaussianInt) (hz : z ∈ annulus T₂) :
    ((annulus T₁).filter (fun x : GaussianInt => |((x : ℂ) * (z : ℂ) ^ k).re| ≤ M)).card ≤
      (2 * ⌊2 * T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊ + 1) := by
  classical
  let w := (z : ℂ) ^ k
  have hz_lower : T₂ < ‖(z : ℂ)‖ := by
    unfold annulus at hz
    exact (Finset.mem_filter.mp hz).2.1
  have hmax : T₂ ^ k ≤ Real.sqrt 2 * max |w.re| |w.im| := calc
    _ ≤ ‖w‖ := by
      dsimp [w]
      rw [Complex.norm_pow]
      exact pow_le_pow_left₀ hT₂.le hz_lower.le k
    _ ≤ _ := complex_norm_le_max w
  let s := (annulus T₁).filter (fun x : GaussianInt => |((x : ℂ) * w).re| ≤ M)
  have hstrip (x : GaussianInt) (hx : x ∈ s) :
      |(x.re : ℝ) * w.re - (x.im : ℝ) * w.im| ≤ M := by
    simpa only [Complex.mul_re, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
      using (Finset.mem_filter.mp hx).2
  change s.card ≤ _
  rcases le_total |w.im| |w.re| with hre | him
  · refine lattice_strip_card s ⌊2 * T₁⌋₊ Zsqrtd.re Zsqrtd.im
      (a := w.re) (b := -w.im) ?_ ?_ (pow_pos hT₂ k) ?_ ?_
    · exact fun _ _ hreal himag => Zsqrtd.ext_iff.mpr ⟨hreal, himag⟩
    · exact fun x hx => (annulus_coords (Finset.mem_filter.mp hx).1).2
    · rwa [max_eq_left hre] at hmax
    · intro x hx
      simpa only [mul_neg, ← sub_eq_add_neg] using hstrip x hx
  · refine lattice_strip_card s ⌊2 * T₁⌋₊ Zsqrtd.im Zsqrtd.re
      (a := -w.im) (b := w.re) ?_ ?_ (pow_pos hT₂ k) ?_ ?_
    · exact fun _ _ himag hreal => Zsqrtd.ext_iff.mpr ⟨hreal, himag⟩
    · exact fun x hx => (annulus_coords (Finset.mem_filter.mp hx).1).1
    · rw [abs_neg]
      rwa [max_eq_right him] at hmax
    · intro x hx
      simpa only [mul_neg, neg_add_eq_sub] using hstrip x hx

end OMA.S_mo_349735

theorem OMA.solution : type_of% @OMA.S_mo_349735.main := by
  intro T₁ T₂ M k _ hT₂ _ _
  unfold OMA.S_mo_349735.count
  calc
    _ ≤ ∑ _z ∈ OMA.S_mo_349735.annulus T₂,
        (2 * ⌊2 * T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊ + 1) :=
      Finset.sum_le_sum (fun z hz => OMA.S_mo_349735.annulus_slice_card T₁ T₂ M k hT₂ z hz)
    _ = _ := by simp
