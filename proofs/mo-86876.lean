import OMAStatements.S_mo_86876

open OMA.S_mo_86876

def det3 (p q r : Plane) : ℝ := (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

lemma mo86876_between3 (a b c : Plane) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : det3 a b c = 0) :
    a ∈ segment ℝ b c ∨ b ∈ segment ℝ a c ∨ c ∈ segment ℝ a b := by
  unfold det3 at h
  have hcol : Collinear ℝ ({a, b, c} : Set Plane) := by
    rw [collinear_iff_of_mem (p₀ := a) (by simp)]
    refine ⟨b - a, ?_⟩
    have key : ∃ t : ℝ, c = t • (b - a) + a := by
      by_cases h0 : b 0 - a 0 = 0
      · have h1 : b 1 - a 1 ≠ 0 := by
          intro h1
          apply hab
          ext m
          fin_cases m
          · simp; linarith
          · simp; linarith
        refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
        ext m
        fin_cases m
        · simp
          field_simp
          rw [h0] at h
          have : (b 1 - a 1) * (c 0 - a 0) = 0 := by linarith
          have h2 := (mul_eq_zero.1 this).resolve_left h1
          rw [h0]; linarith
        · simp
          field_simp
          ring
      · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
        ext m
        fin_cases m
        · simp
          field_simp
          ring
        · simp
          field_simp
          linear_combination h
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · obtain ⟨t, ht⟩ := key
      exact ⟨t, by rw [vadd_eq_add]; exact ht⟩
  rcases hcol.wbtw_or_wbtw_or_wbtw with h1 | h1 | h1
  · right; left; exact mem_segment_iff_wbtw.2 h1
  · right; right; rw [segment_symm]; exact mem_segment_iff_wbtw.2 h1
  · left; rw [segment_symm]; exact mem_segment_iff_wbtw.2 h1

lemma mo86876_hull (a b c p : Plane) (hD : det3 a b c ≠ 0)
    (h1 : |det3 p b c| ≤ |det3 a b c|) (h2 : |det3 a p c| ≤ |det3 a b c|)
    (h3 : |det3 a b p| ≤ |det3 a b c|) :
    p ∈ convexHull ℝ (Set.range ![b + c - a, a + c - b, a + b - c]) := by
  have hpos : 0 < |det3 a b c| := abs_pos.2 hD
  have key : ∀ x : ℝ, |x| ≤ |det3 a b c| → x / det3 a b c ≤ 1 := by
    intro x hx
    calc x / det3 a b c ≤ |x / det3 a b c| := le_abs_self _
      _ = |x| / |det3 a b c| := abs_div _ _
      _ ≤ 1 := (div_le_one hpos).2 hx
  have hα := key _ h1
  have hβ := key _ h2
  have hγ := key _ h3
  have hs : det3 p b c / det3 a b c + det3 a p c / det3 a b c + det3 a b p / det3 a b c = 1 := by
    field_simp
    unfold det3
    ring
  have hp : p = (det3 p b c / det3 a b c) • a + (det3 a p c / det3 a b c) • b
      + (det3 a b p / det3 a b c) • c := by
    ext m
    fin_cases m
    · simp
      field_simp
      unfold det3
      ring
    · simp
      field_simp
      unfold det3
      ring
  generalize det3 p b c / det3 a b c = α at *
  generalize det3 a p c / det3 a b c = β at *
  generalize det3 a b p / det3 a b c = γ at *
  have hmem := (convex_convexHull ℝ (Set.range ![b + c - a, a + c - b, a + b - c])).sum_mem
    (t := (Finset.univ : Finset (Fin 3))) (w := ![(1 - α) / 2, (1 - β) / 2, (1 - γ) / 2])
    (z := ![b + c - a, a + c - b, a + b - c]) ?_ ?_ ?_
  · convert hmem using 1
    rw [Fin.sum_univ_three]
    ext m
    have := congrArg (fun q : Plane => q m) hp
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
    simp
    linear_combination this + ((a m + b m + c m) / 2) * hs
  · intro i _
    fin_cases i <;> simp <;> linarith
  · rw [Fin.sum_univ_three]
    simp
    linarith
  · intro i _
    exact subset_convexHull ℝ _ ⟨i, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_86876.main := by
  intro n hn v hv
  obtain ⟨hinj, hconv⟩ := hv
  have hn0 : 0 < n := by omega
  obtain ⟨⟨i, j, k⟩, -, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n × Fin n × Fin n))
    (fun x => |det3 (v x.1) (v x.2.1) (v x.2.2)|)
    ⟨(⟨0, hn0⟩, ⟨0, hn0⟩, ⟨0, hn0⟩), Finset.mem_univ _⟩
  have hmax' : ∀ x y z, |det3 (v x) (v y) (v z)| ≤ |det3 (v i) (v j) (v k)| := fun x y z =>
    hmax (x, y, z) (Finset.mem_univ _)
  have hD : det3 (v i) (v j) (v k) ≠ 0 := by
    intro h0
    have hall : ∀ x y z, det3 (v x) (v y) (v z) = 0 := by
      intro x y z
      have := hmax' x y z
      rw [h0, abs_zero] at this
      exact abs_nonpos_iff.1 this
    have hne : ∀ x y : Fin n, x.val ≠ y.val → v x ≠ v y := fun x y h e =>
      h (congrArg Fin.val (hinj e))
    have hseg : ∀ p q r : Fin n, q ≠ p → r ≠ p → v p ∈ segment ℝ (v q) (v r) → False := by
      intro p q r hq hr hm
      apply hconv p
      exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ (v '' {j | j ≠ p}) ⟨q, hq, rfl⟩)
        (subset_convexHull ℝ (v '' {j | j ≠ p}) ⟨r, hr, rfl⟩) hm
    have e01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this
    have e02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this
    have e12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this
    rcases mo86876_between3 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩)
      (hne _ _ (by simp)) (hne _ _ (by simp)) (hne _ _ (by simp)) (hall _ _ _) with h | h | h
    · exact hseg _ _ _ e01.symm e02.symm h
    · exact hseg _ _ _ e01 e12.symm h
    · exact hseg _ _ _ e02 e12 h
  have hhull : ∀ l, v l ∈ convexHull ℝ
      (Set.range ![v j + v k - v i, v i + v k - v j, v i + v j - v k]) := fun l =>
    mo86876_hull (v i) (v j) (v k) (v l) hD (hmax' l j k) (hmax' i l k) (hmax' i j l)
  let f3 : Fin 3 → Plane := ![v j + v k - v i, v i + v k - v j, v i + v j - v k]
  let w3 : Fin 3 → Plane := ![v i, v j, v k]
  let σ : Fin (n - 1) → Fin 3 := fun m => ⟨min m.val 2, by omega⟩
  have hσ : Function.Surjective σ := by
    intro t
    refine ⟨⟨t.val, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [σ]
    have := t.isLt
    omega
  let g : Plane := (1 / 3 : ℝ) • (v i + v j + v k)
  let h : Plane →ᵃ[ℝ] Plane := AffineMap.homothety g (-2 : ℝ)
  have hh : ∀ m, h (w3 m) = f3 m := by
    intro m
    fin_cases m
    all_goals
      ext t
      simp [h, w3, f3, g, AffineMap.homothety_apply]
      ring
  refine ⟨f3 ∘ σ, w3 ∘ σ, ?_, ?_, ?_⟩
  · rw [hσ.range_comp]
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨l, rfl⟩
    exact hhull l
  · rw [hσ.range_comp]
    rintro _ ⟨m, rfl⟩
    fin_cases m
    · exact subset_convexHull ℝ _ ⟨i, rfl⟩
    · exact subset_convexHull ℝ _ ⟨j, rfl⟩
    · exact subset_convexHull ℝ _ ⟨k, rfl⟩
  · rw [hσ.range_comp, hσ.range_comp]
    have hrange : Set.range f3 = h '' Set.range w3 := by
      rw [← Set.range_comp]
      congr 1
      funext m
      exact (hh m).symm
    rw [hrange, ← AffineMap.image_convexHull]
    unfold area
    rw [MeasureTheory.Measure.addHaar_image_homothety]
    simp [ENNReal.toReal_mul]
    norm_num
