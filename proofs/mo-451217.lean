import OMAStatements.S_mo_451217

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace OMA.S_mo_451217

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {r a : ℝ} {S : Set ℝ}

lemma law_prob (r : ℝ) : IsProbabilityMeasure (law r) := by
  unfold law
  infer_instance

abbrev walkPast (X : ℕ → Ω → ℝ) (n : ℕ) :=
  MeasurableSpace.comap (fun ω (j : Iic n) => X j ω) inferInstance

omit [MeasurableSpace Ω] in
lemma walk_eval {j n : ℕ} (h : j ≤ n) : Measurable[walkPast X n] (X j) :=
  (measurable_pi_apply (⟨j,h⟩ : Iic n)).comp
    (show Measurable[walkPast X n] (fun ω (k : Iic n) => X k ω) from
      Measurable.of_comap_le le_rfl)

omit [MeasurableSpace Ω] in
lemma stays_past (hS : MeasurableSet S) (n : ℕ) : MeasurableSet[walkPast X n] (stays X S n) := by
  have he : stays X S n = ⋂ j : Iic n, X j ⁻¹' S := by
    ext ω
    constructor
    · exact fun h => mem_iInter.mpr fun j => h j j.property
    exact fun h j hj => mem_iInter.mp h ⟨j,hj⟩
  rw [he]
  let := walkPast X n
  exact MeasurableSet.iInter fun j => (walk_eval j.property) hS

omit [IsProbabilityMeasure P] in
lemma Walk.past_le (hX : Walk P X r) (n : ℕ) : walkPast X n ≤ ‹MeasurableSpace Ω› :=
  (measurable_pi_lambda _ (fun j : Iic n => hX.2.1 j)).comap_le

omit [IsProbabilityMeasure P] in
lemma Walk.stays_meas (hX : Walk P X r) (hS : MeasurableSet S) (n : ℕ) :
    MeasurableSet (stays X S n) := hX.past_le n _ (stays_past hS n)

omit [MeasurableSpace Ω] in
lemma stays_succ (X : ℕ → Ω → ℝ) (S : Set ℝ) (n : ℕ) :
    stays X S (n+1) = stays X S n ∩ X (n+1) ⁻¹' S := by
  ext ω
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega),h _ le_rfl⟩
  rintro ⟨h,h'⟩ j hj
  rcases Nat.eq_or_lt_of_le hj with rfl|h₁
  · exact h'
  exact h j (Nat.le_of_lt_succ h₁)

lemma next_meas (r : ℝ) (hS : MeasurableSet S) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun x => ∫⁻ z, S.indicator f (x+z) ∂law r := by
  let := law_prob r
  exact Measurable.lintegral_prod_right (f := fun x z => S.indicator f (x+z))
    ((hf.indicator hS).comp (measurable_fst.add measurable_snd))

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {r a : ℝ} {S : Set ℝ}

lemma Walk.step (hX : Walk P X r) (hS : MeasurableSet S) (n : ℕ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω in stays X S (n+1), f (X (n+1) ω) ∂P) =
      ∫⁻ ω in stays X S n, ∫⁻ z, S.indicator f (X n ω + z) ∂law r ∂P := by
  let := law_prob r
  let V := fun ω => ((stays X S n).indicator (fun _ => (1:ℝ≥0∞)) ω,X n ω)
  let Y := fun ω => X (n+1) ω - X n ω
  let G := fun u : (ℝ≥0∞ × ℝ) × ℝ => u.1.1 * S.indicator f (u.1.2 + u.2)
  have hp : Measurable[walkPast X n] V :=
    (measurable_const.indicator (stays_past hS n)).prodMk (walk_eval le_rfl)
  have hV : Measurable V := hp.mono (hX.past_le n) le_rfl
  have hY : Measurable Y := (hX.2.1 _).sub (hX.2.1 _)
  have hG : Measurable G :=
    measurable_fst.fst.mul ((hf.indicator hS).comp (measurable_fst.snd.add measurable_snd))
  have hi : IndepFun V Y P :=
    indep_of_indep_of_le_left (hX.2.2 n).2 hp.comap_le
  have he : P.map (fun ω => (V ω,Y ω)) = (P.map V).prod (law r) := by
    rw [hi.map_prod_eq_prod_map_map hV.aemeasurable hY.aemeasurable]
    exact congrArg (Measure.prod (P.map V)) (hX.2.2 n).1.map_eq
  have h₁ : (stays X S (n+1)).indicator (fun ω => f (X (n+1) ω)) =
      fun ω => G (V ω,Y ω) := by
    ext ω
    rw [stays_succ]
    by_cases h : ω ∈ stays X S n <;> by_cases h' : X (n+1) ω ∈ S <;>
      simp [G,V,Y,h,h']
  rw [← lintegral_indicator (hX.stays_meas hS (n+1)),h₁,
    ← lintegral_map hG (hV.prodMk hY),he,lintegral_prod G hG.aemeasurable]
  have hF : Measurable (fun v => ∫⁻ z, G (v,z) ∂law r) :=
    Measurable.lintegral_prod_right (f := fun v z => G (v,z)) hG
  rw [lintegral_map hF hV, ← lintegral_indicator (hX.stays_meas hS n)]
  apply lintegral_congr
  intro ω
  by_cases h : ω ∈ stays X S n <;> simp [G,V,h]

lemma Walk.run_eq (hX : Walk P X r) (hS : MeasurableSet S) (n : ℕ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    run r S n f = ∫⁻ ω in stays X S n, f (X n ω) ∂P := by
  induction n generalizing f with
  | zero =>
    rw [run,← lintegral_indicator (hX.stays_meas hS 0)]
    by_cases h : 0 ∈ S <;> simp [stays,hX.1,h]
  | succ n ih =>
    rw [run,ih (next_meas r hS hf),hX.step hS n hf]

lemma Walk.cdf_eq (hX : Walk P X r) (a : ℝ) (n : ℕ) :
    P (stays X (Iic a) n) = cdf r a n := by
  rw [cdf,hX.run_eq measurableSet_Iic n measurable_const]
  simp

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {r a : ℝ} {S : Set ℝ}

noncomputable def density (r : ℝ) (S : Set ℝ) (n : ℕ) (y : ℝ) :=
  run r S n (fun x => cauchyPDF 0 r.toNNReal (y-x))

lemma cauchy_integral (hr : 0 < r) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (x : ℝ) :
    (∫⁻ z, f (x+z) ∂law r) = ∫⁻ y, f y * cauchyPDF 0 r.toNNReal (y-x) := by
  have h : Measurable (fun z => f (x+z)) :=
    hf.comp (show Measurable (fun z => x+z) by fun_prop)
  rw [law,cauchyMeasure_of_scale_ne_zero _ (Real.toNNReal_pos.mpr hr).ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_cauchyPDF _ _) h,
    ← lintegral_add_right_eq_self (μ := volume)
      (fun y => f y * cauchyPDF 0 r.toNNReal (y-x)) x]
  apply lintegral_congr
  intro z
  simp [add_comm,mul_comm]

lemma Walk.density_meas (hX : Walk P X r) (hS : MeasurableSet S) (n : ℕ) :
    Measurable (density r S n) := by
  have he : density r S n = fun y =>
      ∫⁻ ω in stays X S n, cauchyPDF 0 r.toNNReal (y - X n ω) ∂P :=
    funext fun y => hX.run_eq hS n ((measurable_cauchyPDF 0 _).comp
      (show Measurable (fun x : ℝ => y-x) by fun_prop))
  rw [he]
  exact Measurable.lintegral_prod_left
    (f := fun ω y => cauchyPDF 0 r.toNNReal (y - X n ω))
    ((measurable_cauchyPDF 0 _).comp (measurable_snd.sub ((hX.2.1 n).comp measurable_fst)))

lemma Walk.integrate (hX : Walk P X r) (hr : 0 < r) (hS : MeasurableSet S) (n : ℕ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω in stays X S (n+1), f (X (n+1) ω) ∂P) =
      ∫⁻ y, S.indicator f y * density r S n y := by
  rw [hX.step hS n hf]
  simp only [cauchy_integral hr (hf.indicator hS)]
  let g := fun ω y => S.indicator f y * cauchyPDF 0 r.toNNReal (y-X n ω)
  have hg : Measurable (Function.uncurry g) :=
    ((hf.indicator hS).comp measurable_snd).mul
      ((measurable_cauchyPDF 0 _).comp (measurable_snd.sub ((hX.2.1 n).comp measurable_fst)))
  rw [lintegral_lintegral_swap (f := g) hg.aemeasurable]
  apply lintegral_congr
  intro y
  have hm : Measurable (fun x => cauchyPDF 0 r.toNNReal (y-x)) :=
    (measurable_cauchyPDF 0 _).comp (show Measurable (fun x : ℝ => y-x) by fun_prop)
  unfold g density
  rw [hX.run_eq hS n hm]
  exact lintegral_const_mul _ (hm.comp (hX.2.1 n))

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {r a : ℝ} {S : Set ℝ}

lemma pdf_ceiling (hr : 0 < r) (x : ℝ) :
    cauchyPDFReal 0 r.toNNReal x ≤ 1/r := by
  rw [cauchyPDFReal,Real.coe_toNNReal _ hr.le,sub_zero]
  have hπ : 0 < Real.pi := Real.pi_pos
  field_simp
  nlinarith [Real.pi_gt_three, mul_nonneg hπ.le (sq_nonneg x),
    mul_nonneg (show 0 ≤ Real.pi-1 by linarith [Real.pi_gt_three]) (sq_nonneg r)]

omit [MeasurableSpace Ω] in
lemma stays_univ (X : ℕ → Ω → ℝ) (n : ℕ) : stays X univ n = univ := by
  ext
  simp [stays]

lemma Walk.free_bounds (hX : Walk P X r) (hr : 0 < r) (n : ℕ) (y : ℝ) :
    density r univ n y ≠ 0 ∧ density r univ n y ≠ ⊤ := by
  have hm : Measurable (fun x => cauchyPDF 0 r.toNNReal (y-x)) :=
    (measurable_cauchyPDF 0 _).comp (show Measurable (fun x : ℝ => y-x) by fun_prop)
  rw [density,hX.run_eq MeasurableSet.univ n hm,stays_univ,Measure.restrict_univ]
  constructor
  · apply ne_of_gt
    rw [lintegral_pos_iff_support (show Measurable
      (fun ω => cauchyPDF 0 r.toNNReal (y-X n ω)) from hm.comp (hX.2.1 n))]
    have he : Function.support (fun ω => cauchyPDF 0 r.toNNReal (y-X n ω)) = univ := by
      apply eq_univ_iff_forall.mpr
      intro ω
      exact (ENNReal.ofReal_pos.mpr (cauchyPDF_pos _ (Real.toNNReal_pos.mpr hr).ne' _)).ne'
    simp [he]
  have hle : (∫⁻ ω, cauchyPDF 0 r.toNNReal (y-X n ω) ∂P) ≤
      ∫⁻ _ω, ENNReal.ofReal (1/r) ∂P :=
    lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (pdf_ceiling hr _)
  simp only [lintegral_const,measure_univ,mul_one] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

lemma Walk.bridge_meas (hX : Walk P X r) (a : ℝ) (n : ℕ) :
    Measurable (bridge r a n) :=
  ((hX.density_meas (measurableSet_Iic (a := a)) n).div
    (hX.density_meas MeasurableSet.univ n)).indicator measurableSet_Iic

lemma Walk.conditional (hX : Walk P X r) (hr : 0 < r) (a : ℝ) (n : ℕ)
    (A : Set ℝ) (hA : MeasurableSet A) :
    P (stays X (Iic a) (n+1) ∩ X (n+1) ⁻¹' A) =
      ∫⁻ y in A, bridge r a n y ∂P.map (X (n+1)) := by
  have h₁ := hX.integrate hr (measurableSet_Iic (a := a)) n
    ((measurable_const (a := (1:ℝ≥0∞))).indicator hA)
  have h₂ := hX.integrate hr MeasurableSet.univ n ((hX.bridge_meas a n).indicator hA)
  rw [stays_univ,Measure.restrict_univ] at h₂
  rw [← lintegral_indicator hA,lintegral_map ((hX.bridge_meas a n).indicator hA) (hX.2.1 _),h₂]
  have he : (fun ω => A.indicator (fun _ => (1:ℝ≥0∞)) (X (n+1) ω)) =
      (X (n+1) ⁻¹' A).indicator (fun _ => 1) := by
    ext ω
    by_cases h : X (n+1) ω ∈ A <;> simp [h]
  rw [he,lintegral_indicator_const ((hX.2.1 _) hA),one_mul,
    Measure.restrict_apply ((hX.2.1 _) hA),inter_comm] at h₁
  rw [h₁]
  apply lintegral_congr
  intro y
  obtain ⟨h₀,hf⟩ := hX.free_bounds hr n y
  by_cases ha : y ≤ a <;> by_cases hy : y ∈ A <;> simp [bridge,ha,hy]
  exact (ENNReal.div_mul_cancel h₀ hf).symm

end

section

variable {r b : ℝ}

lemma at_most_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Set Ω) : P.real A ≤ 1 := by
  simp

lemma law_real (hr : 0 < r) {S : Set ℝ} (hS : MeasurableSet S) :
    (law r).real S = ∫ x in S, cauchyPDFReal 0 r.toNNReal x := by
  have h : 0 ≤ᵐ[volume.restrict S] cauchyPDFReal 0 r.toNNReal :=
    ae_of_all _ (fun x => (cauchyPDF_pos _ (Real.toNNReal_pos.mpr hr).ne' _).le)
  rw [Measure.real,law,cauchyMeasure_of_scale_ne_zero _ (Real.toNNReal_pos.mpr hr).ne',
    withDensity_apply _ hS]
  simp only [cauchyPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cauchyPDFReal _).integrableOn h,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae h)]

lemma law_band (hr : 0 < r) (hb : 0 < b) (x : ℝ) :
    (law r).real (Ioc (x-b) x) ≤ b/r := by
  rw [law_real hr measurableSet_Ioc]
  have h := setIntegral_mono_on (integrable_cauchyPDFReal _).integrableOn
    (integrableOn_const (C := 1/r) (μ := volume) (s := Ioc (x-b) x) (by simp)) measurableSet_Ioc
    (fun y _ => pdf_ceiling hr y)
  rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul] at h
  simpa [show x - (x-b) = b by ring,max_eq_left hb.le,div_eq_mul_inv] using h

lemma law_tail (hr : 0 < r) (hb : 0 < b) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ x ∈ S, b ≤ |x|) : (law r).real S ≤ 2*r/b := by
  let := law_prob b
  rw [law_real hr hS]
  calc
    _ ≤ ∫ x in S, 2*r/b * cauchyPDFReal 0 b.toNNReal x := by
      apply setIntegral_mono_on (integrable_cauchyPDFReal _).integrableOn
        ((integrable_cauchyPDFReal _).const_mul _).integrableOn hS
      intro x hx
      rw [cauchyPDFReal,cauchyPDFReal,Real.coe_toNNReal _ hr.le,Real.coe_toNNReal _ hb.le,sub_zero]
      have hπ := Real.pi_pos
      field_simp
      nlinarith [sq_abs x,pow_le_pow_left₀ hb.le (h x hx) 2]
    _ ≤ _ := by
      rw [integral_const_mul,← law_real hb hS]
      exact mul_le_of_le_one_right (by positivity) (at_most_one _ _)

lemma law_lower (hr : 0 < r) {u : ℝ} (hu : u ≤ r) :
    1/(5*Real.pi) ≤ (law r).real (Ioi u) := by
  let := law_prob r
  have hπ := Real.pi_pos
  apply le_trans _ (measureReal_mono (show Ioo r (2*r) ⊆ Ioi u from fun _ hx => hu.trans_lt hx.1))
  rw [law_real hr measurableSet_Ioo]
  calc
    _ = ∫ _x in Ioo r (2*r), 1/(5*Real.pi*r) := by
      rw [setIntegral_const,Real.volume_real_Ioo,smul_eq_mul,
        show 2*r-r = r by ring,max_eq_left hr.le]
      field_simp
    _ ≤ _ := by
      apply setIntegral_mono_on (integrableOn_const (by simp))
        (integrable_cauchyPDFReal _).integrableOn measurableSet_Ioo
      intro x hx
      rw [cauchyPDFReal,Real.coe_toNNReal _ hr.le,sub_zero]
      field_simp
      nlinarith [pow_le_pow_left₀ (hr.trans hx.1).le hx.2.le 2]

end

section

variable {Ω : Type*} {X : ℝ → Ω → ℝ} {γ s t u h : ℝ}

abbrev past (X : ℝ → Ω → ℝ) (s : ℝ) :=
  MeasurableSpace.comap (fun ω (t : Icc 0 s) => X t ω) inferInstance

abbrev future (X : ℝ → Ω → ℝ) (s : ℝ) :=
  MeasurableSpace.comap (fun ω (t : Ici s) => X t ω - X s ω) inferInstance

lemma past_eval (ht : t ∈ Icc 0 s) : Measurable[past X s] (X t) :=
  (measurable_pi_apply (⟨t,ht⟩ : Icc 0 s)).comp
    (show Measurable[past X s] (fun ω (t : Icc 0 s) => X t ω) from
      Measurable.of_comap_le le_rfl)

lemma future_eval (ht : s ≤ t) : Measurable[future X s] (fun ω => X t ω - X s ω) :=
  (measurable_pi_apply (⟨t,ht⟩ : Ici s)).comp
    (show Measurable[future X s] (fun ω (t : Ici s) => X t ω - X s ω) from
      Measurable.of_comap_le le_rfl)

def grid (X : ℝ → Ω → ℝ) (h : ℝ) (n : ℕ) := X (n*h)

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω}

lemma Process.past_le (hX : Process P X γ) (s : ℝ) : past X s ≤ mΩ :=
  (measurable_pi_lambda _ (fun t : Icc 0 s => hX.2.1 t.val)).comap_le

lemma Process.independent (hX : Process P X γ) (hs : 0 ≤ s) {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {f : Ω → α} {g : Ω → β}
    (hf : Measurable[past X s] f) (hg : Measurable[future X s] g) : IndepFun f g P :=
  indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (hX.2.2.2.2 s hs) hf.comap_le) hg.comap_le

lemma Process.split (hX : Process P X γ) (hs : 0 ≤ s) {A B : Set Ω}
    (hA : MeasurableSet[past X s] A) (hB : MeasurableSet[future X s] B) :
    P.real (A ∩ B) = P.real A * P.real B := by
  have hi : Indep (past X s) (future X s) P := hX.2.2.2.2 s hs
  simp only [Measure.real,(Indep_iff _ _ _).mp hi A B hA hB,ENNReal.toReal_mul]

lemma Process.incr (hX : Process P X γ) (hs : 0 ≤ s) (hst : s < t) :
    HasLaw (fun ω => X t ω - X s ω) (law (γ*(t-s))) P :=
  hX.2.2.2.1 s t hs hst

lemma Process.at_time (hX : Process P X γ) (ht : 0 < t) : HasLaw (X t) (law (γ*t)) P := by
  simpa [hX.1] using hX.incr (le_refl 0) ht

lemma Process.walk (hX : Process P X γ) (hh : 0 < h) : Walk P (grid X h) (γ*h) := by
  refine ⟨fun ω => by simp [grid,hX.1],fun n => hX.2.1 _,fun n => ?_⟩
  have hs : 0 ≤ n*h := by positivity
  have ht : n*h < (↑(n+1 : ℕ))*h := by push_cast; linarith
  constructor
  · have hl := hX.incr hs ht
    rw [show (↑(n+1 : ℕ))*h - n*h = h by push_cast; ring] at hl
    exact hl
  · apply hX.independent hs _ (future_eval ht.le)
    let := past X (n*h)
    apply measurable_pi_lambda
    intro k
    apply past_eval (t := k.val*h)
    exact ⟨by positivity,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.property) hh.le⟩

end

section

def obs (u : ℝ) := Icc 0 u ∩ insert u (range (fun q : ℚ => (q : ℝ)))

instance obs_countable (u : ℝ) : Countable (obs u) :=
  (((countable_range _).insert u).mono (inter_subset_right (s := Icc 0 u))).to_subtype

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → ℝ} {γ s t u h a b : ℝ}

lemma Process.below_iff (hX : Process P X γ) (ω : Ω) :
    ω ∈ below X u a ↔ ∀ t : obs u, X t ω ≤ a := by
  refine ⟨fun h t => h _ t.property.1, fun h t ht => ?_⟩
  rcases ht.2.eq_or_lt with rfl | htu
  · exact h ⟨t,ht,mem_insert _ _⟩
  by_contra! hbad
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.mp (hX.2.2.1 ω t ht.1)
    (X t ω - a) (sub_pos.mpr hbad)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min htu (show t < t+δ by linarith))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hq'
  have hq'' : (q : ℝ) ∈ obs u :=
    ⟨⟨ht.1.trans hq.le,h₁.le⟩,Or.inr ⟨q,rfl⟩⟩
  have hc' := hc (x := (q : ℝ)) hq.le
    (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hq)]; linarith)
  rw [Real.dist_eq] at hc'
  linarith [(abs_lt.mp hc').1,h ⟨_,hq''⟩]

lemma Process.below_past (hX : Process P X γ) (u a : ℝ) :
    MeasurableSet[past X u] (below X u a) := by
  have he : below X u a = ⋂ t : obs u, X t ⁻¹' Iic a := by
    ext ω
    rw [hX.below_iff,mem_iInter]
    rfl
  rw [he]
  let := past X u
  exact MeasurableSet.iInter fun t => past_eval t.property.1 measurableSet_Iic

lemma Process.below_meas (hX : Process P X γ) (u a : ℝ) :
    MeasurableSet (below X u a) :=
  hX.past_le u _ (hX.below_past u a)

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → ℝ} {γ s t u h a b : ℝ}

lemma low_tail (hX : Process P X γ) (hγ : 0 < γ) (hs : 0 < s) (hb : 0 < b) :
    P.real {ω | X s ω < -b} ≤ 2*(γ*s)/b := by
  rw [(hX.at_time hs).measureReal_eq (p := fun x => x < -b) measurableSet_Iio]
  exact law_tail (mul_pos hγ hs) hb measurableSet_Iio fun x hx =>
    (show b ≤ -x by linarith [show x < -b from hx]).trans (neg_le_abs _)

lemma high_tail (hX : Process P X γ) (hγ : 0 < γ) (hs : 0 < s) (hb : 0 < b) :
    P.real {ω | b < X s ω} ≤ 2*(γ*s)/b := by
  rw [(hX.at_time hs).measureReal_eq (p := fun x => b < x) measurableSet_Ioi]
  exact law_tail (mul_pos hγ hs) hb measurableSet_Ioi fun x hx =>
    (show b ≤ x from le_of_lt hx).trans (le_abs_self _)

lemma incr_low (hX : Process P X γ) (hγ : 0 < γ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hb : 0 < b) : P.real {ω | X t ω - X s ω < -b} ≤ 2*(γ*(t-s))/b := by
  rcases hst.eq_or_lt with rfl | hst
  · simp [not_lt.mpr hb.le]
  rw [(hX.incr hs hst).measureReal_eq (p := fun x => x < -b) measurableSet_Iio]
  exact law_tail (mul_pos hγ (sub_pos.mpr hst)) hb measurableSet_Iio fun x hx =>
    (show b ≤ -x by linarith [show x < -b from hx]).trans (neg_le_abs _)

noncomputable def loss := 1 - 1/(5*Real.pi)

lemma loss_pos : 0 < loss := by
  unfold loss
  rw [sub_pos,div_lt_iff₀ (by positivity)]
  linarith [Real.pi_gt_three]

lemma loss_lt : loss < 1 := sub_lt_self _ (by positivity)

lemma incr_high [IsProbabilityMeasure P] (hX : Process P X γ) (hγ : 0 < γ) (hs : 0 ≤ s) (hst : s < t)
    (hu : u ≤ γ*(t-s)) :
    P.real {ω | X t ω - X s ω ≤ u} ≤ loss := by
  have hm : MeasurableSet {ω | u < X t ω - X s ω} :=
    ((hX.2.1 t).sub (hX.2.1 s)) measurableSet_Ioi
  rw [show {ω | X t ω - X s ω ≤ u} = {ω | u < X t ω - X s ω}ᶜ by ext; simp,
    measureReal_compl hm,probReal_univ,
    (hX.incr hs hst).measureReal_eq (p := fun x => u < x) measurableSet_Ioi]
  exact sub_le_sub_left (law_lower (mul_pos hγ (sub_pos.mpr hst)) hu) 1

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ → Ω → ℝ} {γ s t u h a b : ℝ}

lemma zero_step (hX : Process P X γ) (hγ : 0 < γ) (hs : 0 < s) (hst : s ≤ t/2) :
    P.real (below X t 0) ≤ 4*s/t + P.real (below X s 0) * loss := by
  have ht : 0 < t := by linarith
  have hst' : s < t := by linarith
  let b := γ*t/2
  have hb : 0 < b := by unfold b; positivity
  have hle : b ≤ γ*(t-s) := by unfold b; nlinarith
  have hsub : below X t 0 ⊆ {ω | X s ω < -b} ∪
      (below X s 0 ∩ {ω | X t ω - X s ω ≤ b}) := by
    intro ω hω
    rcases lt_or_ge (X s ω) (-b) with h | h
    · exact Or.inl h
    refine Or.inr ⟨fun r hr => hω r ⟨hr.1,hr.2.trans hst'.le⟩,?_⟩
    exact show X t ω - X s ω ≤ b by linarith [hω t ⟨ht.le,le_rfl⟩]
  apply le_trans (measureReal_mono hsub) ((measureReal_union_le _ _).trans _)
  rw [hX.split (B := {ω | X t ω - X s ω ≤ b}) hs.le (hX.below_past s 0) (future_eval hst'.le measurableSet_Iic)]
  refine add_le_add ((low_tail hX hγ hs hb).trans ?_)
    (mul_le_mul_of_nonneg_left (incr_high hX hγ hs.le hst' hle) measureReal_nonneg)
  unfold b
  field_simp
  linarith

lemma Process.zero (hX : Process P X γ) (hγ : 0 < γ) (T : ℝ) (hT : 0 < T) :
    P (below X T 0) = 0 := by
  let D := (fun t => P.real (below X t 0)) '' Ioi 0
  have hb : BddAbove D := ⟨1,by rintro _ ⟨_,_,rfl⟩; exact at_most_one _ _⟩
  have hne : D.Nonempty := ⟨_,T,hT,rfl⟩
  have hc : sSup D ≤ sSup D * loss := by
    apply csSup_le hne
    rintro _ ⟨t,(ht : 0 < t),rfl⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    let s := min (t/2) (ε*t/4)
    have hs : 0 < s := by unfold s; positivity
    apply le_trans (zero_step hX hγ hs (min_le_left _ _))
    rw [add_comm]
    refine add_le_add (mul_le_mul_of_nonneg_right (le_csSup hb ⟨s,hs,rfl⟩) loss_pos.le) ?_
    rw [div_le_iff₀ ht]
    linarith [show s ≤ ε*t/4 from min_le_right _ _]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine le_antisymm ((le_csSup hb (show P.real (below X T 0) ∈ D from ⟨T,hT,rfl⟩)).trans ?_)
    measureReal_nonneg
  exact le_of_not_gt fun he => (mul_lt_of_lt_one_right he loss_lt).not_ge hc

end

section

variable {Ω : Type*} {X : ℝ → Ω → ℝ} {s t u a : ℝ} {F : Finset ℝ}

def first (X : ℝ → Ω → ℝ) (a : ℝ) (F : Finset ℝ) (s : ℝ) :=
  {ω | a < X s ω ∧ ∀ t ∈ F, t < s → X t ω ≤ a}

def crosses (X : ℝ → Ω → ℝ) (a : ℝ) (F : Finset ℝ) :=
  {ω | ∃ t ∈ F, a < X t ω}

lemma crosses_eq (X : ℝ → Ω → ℝ) (a : ℝ) (F : Finset ℝ) :
    crosses X a F = ⋃ s ∈ F, first X a F s := by
  ext ω
  simp only [mem_iUnion,crosses,mem_ofPred_eq]
  constructor
  · intro hex
    let G := F.filter (fun t => a < X t ω)
    have hG : G.Nonempty := Finset.filter_nonempty_iff.mpr hex
    obtain ⟨hs,h⟩ := Finset.mem_filter.mp (G.min'_mem hG)
    refine ⟨_,hs,h,fun t ht hlt => le_of_not_gt fun he => ?_⟩
    exact hlt.not_ge (G.min'_le _ (Finset.mem_filter.mpr ⟨ht,he⟩))
  rintro ⟨s,hs,h⟩
  exact ⟨s,hs,h.1⟩

lemma first_disjoint (X : ℝ → Ω → ℝ) (a : ℝ) (F : Finset ℝ) :
    (F : Set ℝ).PairwiseDisjoint (first X a F) := by
  intro s hs t ht hne
  apply disjoint_left.mpr
  intro ω h₁ h₂
  rcases lt_or_gt_of_ne hne with h | h
  · exact h₁.1.not_ge (h₂.2 s hs h)
  · exact h₂.1.not_ge (h₁.2 t ht h)

lemma first_past (hF : ∀ t ∈ F, t ∈ Icc 0 u) (hs : s ∈ F) :
    MeasurableSet[past X s] (first X a F s) := by
  let := past X s
  let G := F.filter (· < s)
  have he : first X a F s = (X s ⁻¹' Ioi a) ∩ ⋂ t ∈ (G : Set ℝ), X t ⁻¹' Iic a := by
    ext ω
    simp [first,G]
  rw [he]
  refine (past_eval (show s ∈ Icc 0 s from ⟨(hF s hs).1,le_rfl⟩) measurableSet_Ioi).inter
    (MeasurableSet.biInter (Finset.finite_toSet G).countable ?_)
  intro t ht
  obtain ⟨ht,hlt⟩ := Finset.mem_filter.mp ht
  exact past_eval (show t ∈ Icc 0 s from ⟨(hF t ht).1,hlt.le⟩) measurableSet_Iic

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ → Ω → ℝ} {γ s t u h a b : ℝ}

lemma split_bound (hX : Process P X γ) {F : Finset ℝ} (hF : ∀ t ∈ F, t ∈ Icc 0 u)
    {E : Set Ω} {c : ℝ}
    (h : ∀ s ∈ F, P.real (first X a F s ∩ E) ≤ P.real (first X a F s) * c) :
    P.real (crosses X a F ∩ E) ≤ P.real (crosses X a F) * c := by
  rw [crosses_eq,measureReal_biUnion_finset (first_disjoint X a F)
    (fun s hs => hX.past_le s _ (first_past hF hs)),Finset.sum_mul]
  simp only [iUnion_inter]
  exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum h)

lemma early_bound (hX : Process P X γ) (hγ : 0 < γ) (hu : 0 < u)
    {F : Finset ℝ} (hF : ∀ t ∈ F, t ∈ Icc 0 u) (ha : 0 < a) :
    P.real (crosses X a F) ≤ 10*Real.pi*(γ*u)/a := by
  let E := {ω | X u ω ≤ a}
  have hm : P.real (crosses X a F ∩ E) ≤ P.real (crosses X a F) * loss := by
    apply split_bound hX hF
    intro s hs
    obtain ⟨h₀,h₁⟩ := hF s hs
    rcases h₁.eq_or_lt with rfl | h₁
    · have he : first X a F s ∩ E = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun _ h => h.1.1.not_ge h.2
      rw [he,measureReal_empty]
      exact mul_nonneg measureReal_nonneg loss_pos.le
    let B := {ω | X u ω - X s ω ≤ 0}
    have hsub : first X a F s ∩ E ⊆ first X a F s ∩ B := by
      rintro ω ⟨hw,he⟩
      exact ⟨hw,sub_nonpos.mpr (le_trans he hw.1.le)⟩
    apply le_trans (measureReal_mono hsub)
    rw [hX.split (B := B) h₀ (first_past hF hs) (future_eval h₁.le measurableSet_Iic)]
    exact mul_le_mul_of_nonneg_left
      (incr_high hX hγ h₀ h₁ (mul_nonneg hγ.le (sub_nonneg.mpr h₁.le))) measureReal_nonneg
  have hsub : crosses X a F ⊆ (crosses X a F ∩ E) ∪ {ω | a < X u ω} := by
    intro ω hw
    rcases le_or_gt (X u ω) a with h | h
    · exact Or.inl ⟨hw,h⟩
    exact Or.inr h
  have h := (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add hm (high_tail hX hγ hu ha)))
  unfold loss at h
  have hπ := Real.pi_pos
  field_simp at h ⊢
  linarith

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ → Ω → ℝ} {γ s t u h a b : ℝ}

lemma snap {n : ℕ} (hh : 0 < h) (hs : s ∈ Icc 0 (n*h)) :
    ∃ k ≤ n, s ≤ k*h ∧ (k:ℝ)*h - s ≤ h := by
  refine ⟨⌈s/h⌉₊,Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr hs.2),
    (div_le_iff₀ hh).mp (Nat.le_ceil _),?_⟩
  have hle := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hs.1 hh.le)) hh
  rw [add_mul,div_mul_cancel₀ _ hh.ne'] at hle
  linarith

lemma missed_finite (hX : Process P X γ) (hγ : 0 < γ) (hh : 0 < h) (hb : 0 < b)
    {n : ℕ} {F : Finset ℝ} (hF : ∀ t ∈ F, t ∈ Icc 0 (n*h)) :
    P.real (crosses X a F ∩ stays (grid X h) (Iic (a-b)) n) ≤ 2*(γ*h)/b := by
  let c := 2*(γ*h)/b
  have hc : 0 ≤ c := by unfold c; positivity
  apply le_trans _ (mul_le_of_le_one_left hc (at_most_one P (crosses X a F)))
  apply split_bound hX hF
  intro s hs
  obtain ⟨k,hk,hsk,hkh⟩ := snap hh (hF s hs)
  let B := {ω | X (k*h) ω - X s ω < -b}
  have hsub : first X a F s ∩ stays (grid X h) (Iic (a-b)) n ⊆ first X a F s ∩ B := by
    rintro ω ⟨hw,he⟩
    refine ⟨hw,?_⟩
    exact show X (k*h) ω - X s ω < -b by
      linarith [hw.1,show X (k*h) ω ≤ a-b from he k hk]
  apply le_trans (measureReal_mono hsub)
  rw [hX.split (B := B) (hF s hs).1 (first_past hF hs) (future_eval hsk measurableSet_Iio)]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  exact (incr_low hX hγ (hF s hs).1 hsk hb).trans
    (div_le_div_of_nonneg_right (by nlinarith) hb.le)

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ → Ω → ℝ} {γ s t u h a b : ℝ}

lemma real_iff {A : Set Ω} {c : ℝ} (hc : 0 ≤ c) :
    P.real A ≤ c ↔ P A ≤ ENNReal.ofReal c := by
  constructor
  · intro hd
    have he := ENNReal.ofReal_le_ofReal hd
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  · intro hd
    simpa [measureReal_def,ENNReal.toReal_ofReal hc] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hd

lemma missed (hX : Process P X γ) (hγ : 0 < γ) (hh : 0 < h) (hb : 0 < b)
    (n : ℕ) (a : ℝ) :
    P.real (stays (grid X h) (Iic (a-b)) n \ below X (n*h) a) ≤ 2*(γ*h)/b := by
  let T := (n:ℝ)*h
  let f := fun F : Finset (obs T) => F.image (fun i => i.val)
  let E := fun F => crosses X a (f F) ∩ stays (grid X h) (Iic (a-b)) n
  have hsub : stays (grid X h) (Iic (a-b)) n \ below X T a ⊆ ⋃ F, E F := by
    rintro ω ⟨he,hω⟩
    rw [hX.below_iff] at hω
    push Not at hω
    obtain ⟨t,ht⟩ := hω
    exact mem_iUnion.mpr ⟨{t},⟨_,Finset.mem_image.mpr ⟨t,by simp,rfl⟩,ht⟩,he⟩
  have hmono : Monotone E := by
    rintro F G h ω ⟨⟨t,ht,hx⟩,hw⟩
    exact ⟨⟨t,Finset.image_mono (fun i : obs T => i.val) h ht,hx⟩,hw⟩
  have hc : 0 ≤ 2*(γ*h)/b := by positivity
  apply le_trans (measureReal_mono hsub)
  rw [real_iff hc,hmono.directed_le.measure_iUnion]
  refine iSup_le fun F => (real_iff hc).mp (missed_finite hX hγ hh hb ?_)
  intro t ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  exact i.property.1

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ → Ω → ℝ} {γ s t u h a b : ℝ}

lemma random_band (hX : Process P X γ) (hγ : 0 < γ) (hs : 0 < s) (hb : 0 < b)
    (a : ℝ) {Y : Ω → ℝ} (hy : Measurable Y) (hy' : Measurable[future X s] Y) :
    P.real {ω | X s ω ∈ Ioc (a-Y ω-b) (a-Y ω)} ≤ b/(γ*s) := by
  have hi : IndepFun Y (X s) P :=
    (hX.independent hs.le (past_eval ⟨hs.le,le_rfl⟩) hy').symm
  let S := {z : ℝ × ℝ | z.2 ∈ Ioc (a-z.1-b) (a-z.1)}
  have hS : MeasurableSet S := by
    exact (measurableSet_lt ((measurable_const.sub measurable_fst).sub measurable_const)
      measurable_snd).inter (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
  let := law_prob (γ*s)
  have hc : 0 ≤ b/(γ*s) := by positivity
  change P.real ((fun ω => (Y ω,X s ω)) ⁻¹' S) ≤ _
  rw [real_iff hc,← Measure.map_apply (hy.prodMk (hX.2.1 _)) hS,
    hi.map_prod_eq_prod_map_map hy.aemeasurable (hX.2.1 _).aemeasurable,
    (hX.at_time hs).map_eq,Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ _y, ENNReal.ofReal (b/(γ*s)) ∂P.map Y := by
      exact lintegral_mono fun y => (real_iff hc).mp (law_band (mul_pos hγ hs) hb (a-y))
    _ = _ := by simp [Measure.map_apply hy]

noncomputable def post (X : ℝ → Ω → ℝ) (h : ℝ) {m n : ℕ} (hmn : m ≤ n) :=
  (Finset.Icc m n).sup' ⟨m,Finset.mem_Icc.mpr ⟨le_rfl,hmn⟩⟩
    (fun k => fun ω => X (k*h) ω - X (m*h) ω)

lemma post_bound (hX : Process P X γ) (hγ : 0 < γ) (hh : 0 < h) (hb : 0 < b)
    (a : ℝ) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    P.real {ω | X (m*h) ω ∈ Ioc (a-post X h hmn ω-b) (a-post X h hmn ω)} ≤ b/(γ*(m*h)) := by
  apply random_band hX hγ (by positivity) hb
  · exact Finset.measurable_sup' _ (fun k _ => (hX.2.1 _).sub (hX.2.1 _))
  · let := future X (m*h)
    apply Finset.measurable_sup'
    intro k hk
    exact future_eval
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1) hh.le)

end

section

variable {Ω : Type*} {X : ℝ → Ω → ℝ} {γ h a b : ℝ} {m n : ℕ}

noncomputable def watch (h : ℝ) (m : ℕ) :=
  (Finset.range (m+1)).image (fun k : ℕ => k*h)

lemma watch_times (hh : 0 < h) (m : ℕ) : ∀ t ∈ watch h m, t ∈ Icc 0 (m*h) := by
  intro t ht
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ht
  exact ⟨by positivity,mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) hh.le⟩

lemma coarse {ω : Ω} (hmn : m ≤ n) (h₁ : ω ∈ stays (grid X h) (Iic a) n)
    (h₂ : ω ∉ stays (grid X h) (Iic (a-b)) n)
    (h₃ : ω ∉ crosses X (a-b) (watch h m)) :
    X (m*h) ω ∈ Ioc (a-post X h hmn ω-b) (a-post X h hmn ω) := by
  change ¬ ∀ k ≤ n, X (k*h) ω ≤ a-b at h₂
  push Not at h₂
  obtain ⟨k,hk,hkh⟩ := h₂
  have hmk : m ≤ k := by
    apply le_of_not_gt
    intro hlt
    exact h₃ ⟨_,Finset.mem_image.mpr
      ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hlt.le),rfl⟩,hkh⟩
  have hlo : X (k*h) ω - X (m*h) ω ≤ post X h hmn ω := by
    rw [post]
    erw [Finset.sup'_apply (C := fun _ : Ω => ℝ)]
    exact Finset.le_sup' (fun i : ℕ => X (i*h) ω - X (m*h) ω) (Finset.mem_Icc.mpr ⟨hmk,hk⟩)
  have hup : post X h hmn ω ≤ a - X (m*h) ω := by
    rw [post]
    erw [Finset.sup'_apply (C := fun _ : Ω => ℝ)]
    apply Finset.sup'_le
    intro i hi
    exact sub_le_sub (h₁ i (Finset.mem_Icc.mp hi).2) le_rfl
  exact ⟨by linarith,by linarith⟩

lemma inclusion (X : ℝ → Ω → ℝ) (hh : 0 < h) (a : ℝ) (n : ℕ) :
    below X (n*h) a ⊆ stays (grid X h) (Iic a) n := by
  intro ω hω k hk
  exact hω (k*h) ⟨by positivity,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le⟩

end

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ → Ω → ℝ} {γ s t u h a b : ℝ}

lemma random_zero (hX : Process P X γ) (hγ : 0 < γ) (T : Ω → ℝ)
    (hT : ∀ᵐ ω ∂P, 0 < T ω) : P {ω | ω ∈ below X (T ω) 0} = 0 := by
  have he : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 < (q : ℝ) → ω ∉ below X q 0 := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 < (q : ℝ)
    · simp only [hq,true_implies,ae_iff,not_not,ofPred_mem_eq]
      exact hX.zero hγ _ hq
    exact ae_of_all _ (fun _ hp => False.elim (hq hp))
  have ht : ∀ᵐ ω ∂P, ω ∉ below X (T ω) 0 := by
    filter_upwards [he,hT] with ω h ht
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ht
    exact fun hω => h q hq (fun t h₁ => hω t ⟨h₁.1,h₁.2.trans hq'.le⟩)
  simpa only [ae_iff,not_not] using ht

lemma joint (hX : Process P X γ) (hγ : 0 < γ) (hh : 0 < h) (a : ℝ)
    (k : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    let n := k+1
    let d := (∫⁻ y in A, bridge (γ*h) a k y ∂P.map (X (n*h))).toReal -
      P.real (below X (n*h) a ∩ X (n*h) ⁻¹' A)
    0 ≤ d ∧ d ≤ P.real (stays (grid X h) (Iic a) n \ below X (n*h) a) := by
  dsimp only
  have hc := (hX.walk hh).conditional (mul_pos hγ hh) a k A hA
  unfold grid at hc
  rw [← hc,← measureReal_def]
  erw [← measureReal_sdiff (inter_subset_inter_left _ (inclusion X hh a (k+1)))
      ((hX.below_meas _ _).inter (hX.2.1 _ hA))]
  exact ⟨measureReal_nonneg,measureReal_mono (fun _ hw => ⟨hw.1.1,fun he => hw.2 ⟨he,hw.1.2⟩⟩)⟩

end

end OMA.S_mo_451217

open OMA.S_mo_451217

theorem OMA.solution : type_of% @OMA.S_mo_451217.main := by
  constructor
  · intro Ω _ P _ X r hr hX a n
    exact ⟨hX.cdf_eq a n,hX.bridge_meas a n,hX.conditional hr a n⟩
  intro Ω _ P _ X γ hγ hX
  refine ⟨hX.zero hγ,random_zero hX hγ,?_⟩
  intro h a b n m hh hb hba hm hmn
  rw [← (hX.walk hh).cdf_eq,← measureReal_def,
    ← measureReal_sdiff (inclusion X hh a n) (hX.below_meas _ _)]
  refine ⟨measureReal_nonneg,?_,?_⟩
  swap
  · rintro k rfl A hA
    exact joint hX hγ hh a k A hA
  let A := crosses X (a-b) (watch h m)
  let B := {ω | X (m*h) ω ∈ Ioc (a-post X h hmn ω-b) (a-post X h hmn ω)}
  let C := stays (grid X h) (Iic (a-b)) n \ below X (n*h) a
  have hsub : stays (grid X h) (Iic a) n \ below X (n*h) a ⊆ (A ∪ B) ∪ C := by
    rintro ω ⟨h₁,h₂⟩
    by_cases h₃ : ω ∈ stays (grid X h) (Iic (a-b)) n
    · exact Or.inr ⟨h₃,h₂⟩
    by_cases h₄ : ω ∈ A
    · exact Or.inl (Or.inl h₄)
    exact Or.inl (Or.inr (coarse hmn h₁ h₃ h₄))
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans
  exact add_le_add ((measureReal_union_le A B).trans
    (add_le_add (early_bound hX hγ (by positivity) (watch_times hh m) (sub_pos.mpr hba))
      (post_bound hX hγ hh hb a hm hmn))) (missed hX hγ hh hb n a)
