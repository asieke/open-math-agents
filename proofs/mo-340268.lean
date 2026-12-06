import OMAStatements.S_mo_340268

open OMA.S_mo_340268

lemma OMA.q_nonneg (m : ℕ) (x : Fin (m+1) → ℝ) : 0 ≤ q m x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

lemma OMA.q_smul (m : ℕ) (s : ℝ) (x : Fin (m+1) → ℝ) : q m (s • x) = s ^ 2 * q m x := by
  simp [q, Finset.mul_sum, mul_pow]

def OMA.ray (m : ℕ) (x : B m) (s : ℝ) : B m :=
  ⟨(max 0 (min 1 s)) • x.1, by
    have h0 : 0 ≤ max 0 (min 1 s) := le_max_left _ _
    have h1 : max 0 (min 1 s) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [OMA.q_smul]
    have hx := x.2
    have hq := OMA.q_nonneg m x.1
    have : (max 0 (min 1 s)) ^ 2 ≤ 1 := by nlinarith
    nlinarith⟩

lemma OMA.continuous_ray (m : ℕ) (x : B m) : Continuous (OMA.ray m x) := by
  unfold OMA.ray
  refine Continuous.subtype_mk ?_ _
  exact (continuous_const.max (continuous_const.min continuous_id)).smul continuous_const

lemma OMA.ivt_pos (φ : ℝ → ℝ) (hφ : Continuous φ) (h0 : 0 < φ 0)
    (hne : ∀ s ∈ Set.Icc (0:ℝ) 1, φ s ≠ 0) : 0 < φ 1 := by
  by_contra h
  push Not at h
  have := intermediate_value_Icc' (zero_le_one' ℝ) hφ.continuousOn
  have hmem : (0:ℝ) ∈ Set.Icc (φ 1) (φ 0) := ⟨h, h0.le⟩
  obtain ⟨s, hs, hs0⟩ := this hmem
  exact hne s hs hs0

theorem OMA.solution : type_of% @OMA.S_mo_340268.main := by
  intro m
  have hnn : ∀ x : B m, 0 ≤ 1 - q m x.1 := fun x => sub_nonneg.mpr x.2
  let f : B m → C m := fun x => ⟨(x.1, Real.sqrt (1 - q m x.1)), by
    simp only
    rw [Real.sq_sqrt (hnn x)]; ring⟩
  let g : B m → C m := fun x => ⟨(x.1, -Real.sqrt (1 - q m x.1)), by
    simp only
    rw [neg_sq, Real.sq_sqrt (hnn x)]; ring⟩
  have hqc : Continuous (fun x : B m => q m x.1) := by
    unfold q
    exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp continuous_subtype_val).pow 2)
  have hsc : Continuous (fun x : B m => Real.sqrt (1 - q m x.1)) :=
    Real.continuous_sqrt.comp (continuous_const.sub hqc)
  have hfc : Continuous f :=
    Continuous.subtype_mk (continuous_subtype_val.prodMk hsc) _
  have hgc : Continuous g :=
    Continuous.subtype_mk (continuous_subtype_val.prodMk hsc.neg) _
  have hfi : Function.Injective f := by
    intro x y h
    have := congrArg (fun p : C m => p.1.1) h
    exact Subtype.ext this
  have hgi : Function.Injective g := by
    intro x y h
    have := congrArg (fun p : C m => p.1.1) h
    exact Subtype.ext this
  have hbd : ∀ x : B m, q m x.val = 1 → Real.sqrt (1 - q m x.1) = 0 := by
    intro x hx; rw [hx]; simp
  refine ⟨f, g, hfc, hfi, hgc, hgi, ?_, ?_⟩
  · intro x hx
    apply Subtype.ext
    simp only [f, g, hbd x hx]
    simp
  · rintro ⟨H, hHc, hHi, hH0, hHr, hHb⟩
    -- interior points never go to the equator
    have hint : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x : B m, q m x.1 < 1 → (H t x).1.2 ≠ 0 := by
      intro t ht x hx h0
      have hy : q m (H t x).1.1 = 1 := by
        have := (H t x).2
        rw [h0] at this
        simpa using this
      let y : B m := ⟨(H t x).1.1, hy.le⟩
      have hfy := hHb t ht y hy
      have : H t y = H t x := by
        apply Subtype.ext
        rw [hfy]
        apply Prod.ext
        · rfl
        · simp only [f, y, hbd y hy]; exact h0.symm
      have hxy := hHi t ht this
      rw [← hxy] at hx
      exact absurd hy (ne_of_lt hx)
    let z : B m := ⟨0, by simp [q]⟩
    -- center stays in upper half
    have hcen : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < (H t z).1.2 := by
      have hc : Continuous (fun t : ℝ => (H t z).1.2) :=
        continuous_snd.comp (continuous_subtype_val.comp
          ((hHc.comp (continuous_id.prodMk continuous_const))))
      intro t ht
      have h0 : 0 < (H 0 z).1.2 := by
        rw [hH0]; simp only [f, z, q]; simp
      have hφ : Continuous (fun s : ℝ => (H (t * s) z).1.2) := hc.comp (continuous_const.mul continuous_id)
      have := OMA.ivt_pos _ hφ (by simpa using h0) (by
        intro s hs
        apply hint
        · exact ⟨mul_nonneg ht.1 hs.1, by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩
        · simp [z, q])
      simpa using this
    have hnonneg : ∀ x : B m, 0 ≤ (H 1 x).1.2 := by
      intro x
      by_cases hx : q m x.1 < 1
      · have hφ : Continuous (fun s : ℝ => (H 1 (OMA.ray m x s)).1.2) :=
          continuous_snd.comp (continuous_subtype_val.comp
            (hHc.comp (continuous_const.prodMk (OMA.continuous_ray m x))))
        have r0 : OMA.ray m x 0 = z := by
          apply Subtype.ext; simp [OMA.ray, z]
        have r1 : OMA.ray m x 1 = x := by
          apply Subtype.ext; simp [OMA.ray]
        have := OMA.ivt_pos _ hφ (by rw [r0]; exact hcen 1 ⟨zero_le_one, le_rfl⟩) (by
          intro s hs
          apply hint 1 ⟨zero_le_one, le_rfl⟩
          have e : max 0 (min 1 s) = s := by
            rw [min_eq_right hs.2, max_eq_right hs.1]
          simp only [OMA.ray, OMA.q_smul, e]
          have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
          have := mul_le_of_le_one_left (OMA.q_nonneg m x.1) hs2
          linarith)
        rw [r1] at this
        exact this.le
      · have hx1 : q m x.1 = 1 := le_antisymm x.2 (not_lt.mp hx)
        have := hHb 1 ⟨zero_le_one, le_rfl⟩ x hx1
        rw [this]; simp [f, hbd x hx1]
    -- g z is in the range of H 1
    have hz : g z ∈ Set.range (H 1) := by rw [hHr]; exact ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := hz
    have := hnonneg x
    rw [hx] at this
    simp [g, z, q] at this
    linarith
