import OMAStatements.S_mo_225017

open MeasureTheory Set Filter Topology OMA.S_mo_225017 in
lemma OMA.aux_dy (d : ℝ) (hd : 0 ≤ d) : ∃ D : ℕ → Finset ℝ,
    (∀ n, ∀ u ∈ D n, u ∈ Icc 0 d) ∧ (∀ n, d ∈ D n) ∧ Monotone D ∧
    (∀ u ∈ Ico 0 d, ∀ ε > 0, ∃ n, ∃ x ∈ D n, u ≤ x ∧ x < u + ε) := by
  classical
  refine ⟨fun n => (Finset.range (2^n+1)).image (fun k : ℕ => d * k / 2^n), ?_, ?_, ?_, ?_⟩
  · intro n u hu
    simp only [Finset.mem_image, Finset.mem_range] at hu
    obtain ⟨k, hk, rfl⟩ := hu
    have hk' : (k:ℝ) ≤ 2^n := by exact_mod_cast Nat.lt_succ_iff.mp hk
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  · intro n
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨2^n, by omega, ?_⟩
    push_cast
    field_simp
  · apply monotone_nat_of_le_succ
    intro n u hu
    simp only [Finset.mem_image, Finset.mem_range] at hu ⊢
    obtain ⟨k, hk, rfl⟩ := hu
    refine ⟨2*k, by rw [pow_succ]; omega, ?_⟩
    push_cast; rw [pow_succ]; field_simp
  · intro u hu ε hε
    have hdpos : 0 < d := lt_of_le_of_lt hu.1 hu.2
    have hδ : 0 < min ε (d-u) := lt_min hε (by linarith [hu.2])
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < min ε (d-u) / d by positivity)
      (show (1/2:ℝ) < 1 by norm_num)
    have h2 : (0:ℝ) < 2^n := by positivity
    have hn' : d / 2^n < min ε (d-u) := by
      have : d / 2^n = d * (1/2)^n := by rw [one_div, inv_pow]; ring
      rw [this]
      rw [lt_div_iff₀ hdpos] at hn
      linarith
    set k := ⌈u * 2^n / d⌉₊ with hk
    have hk1 : u * 2^n / d ≤ k := Nat.le_ceil _
    have hk2 : (k:ℝ) < u * 2^n / d + 1 := Nat.ceil_lt_add_one (by have := hu.1; positivity)
    have hx1 : u ≤ d * k / 2^n := by
      rw [le_div_iff₀ h2]
      have := (div_le_iff₀ hdpos).mp hk1
      linarith
    have hx2 : d * k / 2^n < u + min ε (d-u) := by
      rw [div_lt_iff₀ h2]
      have h3 : (k:ℝ) * d < u * 2^n + d := by
        have := (lt_div_iff₀ hdpos).mp (show (k:ℝ) - 1 < u * 2^n / d by linarith)
        nlinarith
      have h4 : d / 2^n * 2^n = d := by field_simp
      nlinarith
    have hkn : k < 2^n + 1 := by
      have : (k:ℝ) < 2^n := by
        have hx3 : d * k / 2^n < d := by
          have := min_le_right ε (d-u); linarith
        rw [div_lt_iff₀ h2] at hx3
        by_contra hcon
        push_neg at hcon
        nlinarith
      have : k < 2^n := by exact_mod_cast this
      omega
    refine ⟨n, d * k / 2^n, ?_, hx1, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨k, hkn, rfl⟩
    · have := min_le_left ε (d-u); linarith

open MeasureTheory Set Filter Topology OMA.S_mo_225017 in
lemma OMA.aux_path {E : Type*} (Y : ℝ → E) (i : E)
    (hY : ∀ u ≥ 0, ∃ b > u, ∀ v ∈ Ico u b, Y v = Y u) (d : ℝ) (D : ℕ → Finset ℝ)
    (hD1 : ∀ n, d ∈ D n)
    (hD4 : ∀ u ∈ Ico 0 d, ∀ ε > 0, ∃ n, ∃ x ∈ D n, u ≤ x ∧ x < u + ε)
    (h : ∀ n, ∀ u ∈ D n, Y u = i) : ∀ u ∈ Icc (0:ℝ) d, Y u = i := by
  intro u hu
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · exact h 0 _ (hD1 0)
  · obtain ⟨b, hb, hconst⟩ := hY u hu.1
    obtain ⟨n, x, hx, hx1, hx2⟩ := hD4 u ⟨hu.1, hlt⟩ (b - u) (by linarith)
    rw [← hconst x ⟨hx1, by linarith⟩]
    exact h n x hx

open MeasureTheory Set Filter Topology OMA.S_mo_225017 in
lemma OMA.aux_meas {Ω E : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → E) (j : E)
    (hm : ∀ u ≥ 0, ∀ j, MeasurableSet {w | X u w = j})
    (a : ℝ) (ha : 0 ≤ a) (F : Finset ℝ) (hF : ∀ v ∈ F, 0 ≤ v) (f : ℝ → E) :
    MeasurableSet (cyl X a F f) := by
  have : cyl X a F f = ⋂ u ∈ F, {w | X (a+u) w = f u} := by
    ext w; simp [cyl]
  rw [this]
  exact Finset.measurableSet_biInter _ (fun u hu => hm _ (add_nonneg ha (hF u hu)) _)

open MeasureTheory Set Filter Topology OMA.S_mo_225017 in
lemma OMA.aux_iInter {Ω E : Type*} (X : ℝ → Ω → E) (i : E)
    (hrc : ∀ w u, 0 ≤ u → ∃ b > u, ∀ v ∈ Ico u b, X v w = X u w)
    (a : ℝ) (ha : 0 ≤ a) (d : ℝ) (D : ℕ → Finset ℝ)
    (hD0 : ∀ n, ∀ u ∈ D n, u ∈ Icc 0 d)
    (hD1 : ∀ n, d ∈ D n)
    (hD4 : ∀ u ∈ Ico 0 d, ∀ ε > 0, ∃ n, ∃ x ∈ D n, u ≤ x ∧ x < u + ε) :
    (⋂ n, cyl X a (D n) (fun _ => i)) = {w | ∀ v ∈ Icc 0 d, X (a+v) w = i} := by
  ext w
  simp only [mem_iInter, mem_setOf_eq, cyl]
  constructor
  · intro h
    refine OMA.aux_path (fun v => X (a+v) w) i ?_ d D hD1 hD4 h
    intro u hu
    obtain ⟨b, hb, hc⟩ := hrc w (a+u) (add_nonneg ha hu)
    refine ⟨b - a, by linarith, fun v hv => ?_⟩
    have := hc (a+v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    exact this
  · intro h n u hu
    exact h u (hD0 n u hu)

open MeasureTheory Set Filter Topology OMA.S_mo_225017 in
lemma OMA.aux_tendsto {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → E) (i : E)
    (hm : ∀ u ≥ 0, ∀ j, MeasurableSet {w | X u w = j})
    (hrc : ∀ w u, 0 ≤ u → ∃ b > u, ∀ v ∈ Ico u b, X v w = X u w)
    (a : ℝ) (ha : 0 ≤ a) (d : ℝ) (D : ℕ → Finset ℝ)
    (hD0 : ∀ n, ∀ u ∈ D n, u ∈ Icc 0 d) (hd : 0 ≤ d)
    (hD1 : ∀ n, d ∈ D n) (hDm : Monotone D)
    (hD4 : ∀ u ∈ Ico 0 d, ∀ ε > 0, ∃ n, ∃ x ∈ D n, u ≤ x ∧ x < u + ε) :
    Tendsto (fun n => P (cyl X a (D n) (fun _ => i))) atTop
      (𝓝 (P {w | ∀ v ∈ Icc 0 d, X (a+v) w = i})) := by
  rw [← OMA.aux_iInter X i hrc a ha d D hD0 hD1 hD4]
  refine tendsto_measure_iInter_atTop (μ := P) (s := fun n => cyl X a (D n) (fun _ => i))
    (fun n => (OMA.aux_meas X i hm a ha _ (fun v hv => (hD0 n v hv).1) _).nullMeasurableSet) ?_
    ⟨0, measure_ne_top _ _⟩
  intro m n hmn w hw u hu
  exact hw u (hDm hmn hu)

theorem OMA.solution : type_of% @OMA.S_mo_225017.main := by
  intro Ω E _ _ P _ X i h0 hm hrc q hq s hs t ht
  have hstay : ∀ d, OMA.S_mo_225017.stay X i d
      = {w | ∀ v ∈ Set.Icc 0 d, X (0+v) w = i} := by
    intro d; ext w; simp [OMA.S_mo_225017.stay]
  -- step 0
  have hq0 : ∀ B : Finset ℝ, (∀ v ∈ B, 0 ≤ v) →
      q i B (fun _ => i) = P (OMA.S_mo_225017.cyl X 0 B (fun _ => i)) := by
    intro B hB
    have h := hq 0 le_rfl {0} B (fun _ => i) (fun _ => i) (by simp)
      (by intro u hu; simp at hu; simp [hu]) hB
    have hc : P (OMA.S_mo_225017.cyl X 0 {0} (fun _ => i))ᶜ = 0 := by
      have := MeasureTheory.ae_iff.mp h0
      convert this using 2
      ext w; simp [OMA.S_mo_225017.cyl]
    have hone : P (OMA.S_mo_225017.cyl X 0 {0} (fun _ => i)) = 1 := by
      rw [← MeasureTheory.prob_compl_eq_zero_iff
        (OMA.aux_meas X i hm 0 le_rfl _ (by simp) _)]
      exact hc
    rw [Set.inter_comm, MeasureTheory.measure_inter_conull hc, hone, one_mul] at h
    exact h.symm
  obtain ⟨Ds, hDs0, hDs1, hDsm, hDs4⟩ := OMA.aux_dy s hs
  obtain ⟨Dt, hDt0, hDt1, hDtm, hDt4⟩ := OMA.aux_dy t ht
  have hSs : OMA.S_mo_225017.stay X i s = ⋂ n, OMA.S_mo_225017.cyl X 0 (Ds n) (fun _ => i) := by
    rw [OMA.aux_iInter X i hrc 0 le_rfl s Ds hDs0 hDs1 hDs4, hstay]
  have hmS : MeasurableSet (OMA.S_mo_225017.stay X i s) := by
    rw [hSs]
    exact MeasurableSet.iInter fun n =>
      OMA.aux_meas X i hm 0 le_rfl _ (fun v hv => (hDs0 n v hv).1) _
  have key : ∀ m, P (OMA.S_mo_225017.stay X i s ∩
      OMA.S_mo_225017.cyl X s (Dt m) (fun _ => i)) =
      P (OMA.S_mo_225017.stay X i s) * P (OMA.S_mo_225017.cyl X 0 (Dt m) (fun _ => i)) := by
    intro m
    have hB : ∀ v ∈ Dt m, 0 ≤ v := fun v hv => (hDt0 m v hv).1
    have hfin : P (OMA.S_mo_225017.cyl X 0 (Dt m) (fun _ => i)) ≠ ⊤ := MeasureTheory.measure_ne_top _ _
    have h1 : Filter.Tendsto (fun n => P (OMA.S_mo_225017.cyl X 0 (Ds n) (fun _ => i) ∩
        OMA.S_mo_225017.cyl X s (Dt m) (fun _ => i))) Filter.atTop
        (nhds (P (OMA.S_mo_225017.stay X i s ∩ OMA.S_mo_225017.cyl X s (Dt m) (fun _ => i)))) := by
      have hmeas : ∀ n, MeasurableSet (OMA.S_mo_225017.cyl X 0 (Ds n) (fun _ => i) ∩
          OMA.S_mo_225017.cyl X s (Dt m) (fun _ => i)) := fun n =>
        (OMA.aux_meas X i hm 0 le_rfl _ (fun v hv => (hDs0 n v hv).1) _).inter
          (OMA.aux_meas X i hm s hs _ hB _)
      have := MeasureTheory.tendsto_measure_iInter_atTop (μ := P)
        (s := fun n => OMA.S_mo_225017.cyl X 0 (Ds n) (fun _ => i) ∩
          OMA.S_mo_225017.cyl X s (Dt m) (fun _ => i))
        (fun n => (hmeas n).nullMeasurableSet) ?_ ⟨0, MeasureTheory.measure_ne_top _ _⟩
      · rw [← Set.iInter_inter, ← hSs] at this
        exact this
      · intro a b hab w hw
        exact ⟨fun u hu => hw.1 u (hDsm hab hu), hw.2⟩
    have h2 : Filter.Tendsto (fun n => P (OMA.S_mo_225017.cyl X 0 (Ds n) (fun _ => i) ∩
        OMA.S_mo_225017.cyl X s (Dt m) (fun _ => i))) Filter.atTop
        (nhds (P (OMA.S_mo_225017.stay X i s) * P (OMA.S_mo_225017.cyl X 0 (Dt m) (fun _ => i)))) := by
      have h3 := OMA.aux_tendsto P X i hm hrc 0 le_rfl s Ds hDs0 hs hDs1 hDsm hDs4
      rw [← hstay] at h3
      have h4 := ENNReal.Tendsto.mul_const h3 (Or.inr hfin)
      refine h4.congr (fun n => ?_)
      have h5 := hq s hs (Ds n) (Dt m) (fun _ => i) (fun _ => i) (hDs1 n) (hDs0 n) hB
      rw [h5, hq0 _ hB]
    exact tendsto_nhds_unique h1 h2
  -- final limit
  have hT : ∀ m, MeasurableSet (OMA.S_mo_225017.stay X i s ∩
      OMA.S_mo_225017.cyl X s (Dt m) (fun _ => i)) := fun m =>
    hmS.inter (OMA.aux_meas X i hm s hs _ (fun v hv => (hDt0 m v hv).1) _)
  have hL : Filter.Tendsto (fun m => P (OMA.S_mo_225017.stay X i s ∩
      OMA.S_mo_225017.cyl X s (Dt m) (fun _ => i))) Filter.atTop
      (nhds (P (OMA.S_mo_225017.stay X i (s+t)))) := by
    have := MeasureTheory.tendsto_measure_iInter_atTop (μ := P)
      (s := fun m => OMA.S_mo_225017.stay X i s ∩
        OMA.S_mo_225017.cyl X s (Dt m) (fun _ => i))
      (fun m => (hT m).nullMeasurableSet) ?_ ⟨0, MeasureTheory.measure_ne_top _ _⟩
    · have heq : (⋂ m, (OMA.S_mo_225017.stay X i s ∩
          OMA.S_mo_225017.cyl X s (Dt m) (fun _ => i))) = OMA.S_mo_225017.stay X i (s+t) := by
        rw [← Set.inter_iInter, OMA.aux_iInter X i hrc s hs t Dt hDt0 hDt1 hDt4]
        ext w
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, OMA.S_mo_225017.stay, Set.mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩ u ⟨hu0, hu1⟩
          by_cases hus : u ≤ s
          · exact h1 u ⟨hu0, hus⟩
          · have := h2 (u - s) ⟨by linarith, by linarith⟩
            simpa using this
        · intro h
          refine ⟨fun u hu => h u ⟨hu.1, by linarith [hu.2]⟩, fun v hv => h (s+v) ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
      rw [heq] at this
      exact this
    · intro a b hab w hw
      exact ⟨hw.1, fun u hu => hw.2 u (hDtm hab hu)⟩
  have hR : Filter.Tendsto (fun m => P (OMA.S_mo_225017.stay X i s) *
      P (OMA.S_mo_225017.cyl X 0 (Dt m) (fun _ => i))) Filter.atTop
      (nhds (P (OMA.S_mo_225017.stay X i s) * P (OMA.S_mo_225017.stay X i t))) := by
    have h3 := OMA.aux_tendsto P X i hm hrc 0 le_rfl t Dt hDt0 ht hDt1 hDtm hDt4
    rw [← hstay] at h3
    exact ENNReal.Tendsto.const_mul h3 (Or.inr (MeasureTheory.measure_ne_top _ _))
  have hL' := hL.congr key
  exact tendsto_nhds_unique hL' hR
