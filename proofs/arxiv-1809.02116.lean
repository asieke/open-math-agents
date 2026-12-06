import OMAStatements.S_arxiv_1809_02116

namespace OMA.S_arxiv_1809_02116

lemma unique_root (v : Values) (k : ℕ) (hk : 0 < k) (h : k • v = 0) :
    ∃! r : ℕ, r < k ∧ asComplex v = root k ^ r := by
  have hp : IsPrimitiveRoot (root k) k := by
    unfold root; exact Complex.isPrimitiveRoot_exp k hk.ne'
  have h1 : asComplex v ^ k = 1 := by
    have : asComplex (k • v) = asComplex v ^ k := by
      simp [asComplex]
    rw [← this, h]; simp [asComplex]
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨i, hi, hie⟩ := hp.eq_pow_of_pow_eq_one h1
  refine ⟨i, ⟨hi, hie.symm⟩, ?_⟩
  rintro j ⟨hj, hje⟩
  exact hp.pow_inj hj hi (hje.symm.trans hie.symm)

lemma smul_gen_zero {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    ((m i : ℕ) : ℤ) • generator m i = 0 := by
  unfold generator
  ext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

lemma nsmul_of_dvd (v : Values) (a b : ℕ) (ha : a • v = 0) (hb : b • v = 0) :
    Nat.gcd a b • v = 0 := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero] at *
  exact Nat.dvd_gcd ha hb

lemma eq_sum {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (x : CyclicProduct m) :
    x = ∑ i, (((x i).val : ℕ) : ℤ) • generator m i := by
  ext j
  simp only [Finset.sum_apply, generator, Pi.smul_apply]
  rw [Finset.sum_eq_single j]
  · have : NeZero (m j) := ⟨(hm j).ne'⟩
    simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem X_main : type_of% @OMA.S_arxiv_1809_02116.main := by
  intro n m hm Q
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply unique_root _ _ (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ two_pos) (hm i))
    have h1 : (m i * m i) • Q (generator m i) = 0 := by
      have := Q.map_smul ((m i : ℕ) : ℤ) (generator m i)
      rw [smul_gen_zero, QuadraticMap.map_zero] at this
      rw [← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_mul, ← this]
    have h2 : (m i * 2) • Q (generator m i) = 0 := by
      have := QuadraticMap.polar_smul_left Q ((m i : ℕ) : ℤ) (generator m i) (generator m i)
      rw [smul_gen_zero, QuadraticMap.polar_zero_left, QuadraticMap.polar_self] at this
      rw [← Nat.cast_smul_eq_nsmul ℤ 2, smul_smul, ← Nat.cast_mul,
        natCast_zsmul] at this
      exact this.symm
    have := nsmul_of_dvd _ _ _ h1 h2
    rwa [Nat.gcd_mul_left, Nat.gcd_comm, mul_comm] at this
  · intro i j _
    apply unique_root _ _ (Nat.gcd_pos_of_pos_left _ (hm i))
    apply nsmul_of_dvd
    · have := QuadraticMap.polar_smul_left Q ((m i : ℕ) : ℤ) (generator m i) (generator m j)
      rw [smul_gen_zero, QuadraticMap.polar_zero_left] at this
      rw [← Nat.cast_smul_eq_nsmul ℤ, this.symm]
    · have := QuadraticMap.polar_smul_right Q ((m j : ℕ) : ℤ) (generator m i) (generator m j)
      rw [smul_gen_zero, QuadraticMap.polar_zero_right] at this
      rw [← Nat.cast_smul_eq_nsmul ℤ, this.symm]
  · intro Q' hgen hpol
    set D := Q - Q' with hD
    have hDg : ∀ i, D (generator m i) = 0 := by
      intro i; simp [hD, hgen i]
    have hDp : ∀ x y, QuadraticMap.polar D x y = QuadraticMap.polar Q x y - QuadraticMap.polar Q' x y := by
      intro x y; simp only [hD, QuadraticMap.polar, sub_apply]; abel
    have hDpg : ∀ i j, QuadraticMap.polar D (generator m i) (generator m j) = 0 := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · rw [hDp, hpol i j h, sub_self]
      · subst h; rw [QuadraticMap.polar_self, hDg, smul_zero]
      · rw [QuadraticMap.polar_comm, hDp, hpol j i h, sub_self]
    have hDpx : ∀ x j, QuadraticMap.polar D x (generator m j) = 0 := by
      intro x j
      rw [eq_sum m hm x]
      rw [← QuadraticMap.polarBilin_apply_apply, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_smul_left, hDpg, smul_zero]
    have hDs : ∀ (s : Finset (Fin n)) (x : CyclicProduct m),
        D (∑ i ∈ s, (((x i).val : ℕ) : ℤ) • generator m i) = 0 := by
      intro s x
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, QuadraticMap.map_add D, ih, QuadraticMap.map_smul, hDg,
          QuadraticMap.polar_comm, QuadraticMap.polar_smul_right, hDpx]
        simp
    have : D = 0 := by
      ext x
      rw [eq_sum m hm x, hDs]; rfl
    rw [hD, sub_eq_zero] at this
    exact this

end OMA.S_arxiv_1809_02116

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_02116.main := by
  exact OMA.S_arxiv_1809_02116.X_main
