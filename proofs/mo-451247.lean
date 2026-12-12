import OMAStatements.S_mo_451247

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace OMA.S_mo_451247

section

/-! ## Some measure theoretic preliminaries -/

variable {Z : Type} [MeasurableSpace Z] {b : Z → ℝ} {Q : Measure Z}

lemma w_ac (Q : Measure Z) (hb : Measurable b) (hp : ∀ z, 0 < b z) :
    Q ≪ weighted Q b := by
  intro s hs
  have h : ∀ᵐ z ∂weighted Q b, z ∉ s := by simpa [ae_iff] using hs
  rw [weighted, ae_withDensity_iff hb.ennreal_ofReal] at h
  simpa [ae_iff] using
    (show ∀ᵐ z ∂Q, z ∉ s from h.mono fun z hz => hz (ENNReal.ofReal_pos.mpr (hp z)).ne')

lemma w_sigma [SigmaFinite Q] : SigmaFinite (weighted Q b) :=
  SigmaFinite.withDensity (μ := Q) (fun z => (b z).toNNReal)

lemma w_finite [IsFiniteMeasure Q] (hb : Measurable b) (n : ℕ) :
    weighted Q b {x | b x ≤ n} ≠ ∞ := by
  · rw [weighted,withDensity_apply _ (measurableSet_le hb measurable_const)]
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _x in {x | b x ≤ n}, ENNReal.ofReal (n:ℝ) ∂Q := by
        exact lintegral_mono_ae ((ae_restrict_mem (measurableSet_le hb measurable_const)).mono
          fun _ hx => ENNReal.ofReal_le_ofReal hx)
      _ < ∞ := by
        rw [setLIntegral_const]; finiteness

lemma w_nonzero [IsProbabilityMeasure Q] (hb : Measurable b) (hp : ∀ z, 0 < b z) :
    weighted Q b ≠ 0 := by
  intro h
  have hQ := w_ac Q hb hp
  rw [h] at hQ
  have h0 : Q univ = 0 := hQ (by simp)
  simp at h0

end

section

open MeasurableSpace

lemma genFamily {Z : Type} [m : MeasurableSpace Z] [CountablyGenerated Z]
    {b : Z → ℝ} (hb : Measurable b) :
    ∃ C : Set (Set Z), C.Countable ∧ IsPiSystem C ∧ m = generateFrom C ∧
      univ ∈ C ∧ (∀ n : ℕ, {x | b x ≤ n} ∈ C) ∧ ∀ s ∈ C, MeasurableSet s := by
  let a : ℕ ⊕ ℕ → Set Z :=
    Sum.elim (natGeneratingSequence Z) (fun n => {x | b x ≤ n})
  have ha (i) : MeasurableSet (a i) := by
    rcases i with n|n
    · exact measurableSet_natGeneratingSequence n
    · exact measurableSet_le hb measurable_const
  let p (s : Finset (ℕ ⊕ ℕ)) := ⋂ i ∈ s, a i
  let C := range p
  have hm : ∀ s ∈ C, MeasurableSet s := by
    rintro _ ⟨s,rfl⟩
    exact MeasurableSet.biInter s.countable_toSet (fun i _ => ha i)
  have hac (i : ℕ ⊕ ℕ) : a i ∈ C := ⟨{i}, by simp [p]⟩
  refine ⟨C, countable_range p, ?_, le_antisymm ?_ (generateFrom_le hm),
    ⟨∅, by simp [p]⟩, fun n => hac (.inr n), hm⟩
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    refine ⟨s ∪ t,?_⟩
    ext x
    simp [p, or_imp, forall_and]
  · calc
      m = generateFrom (range (natGeneratingSequence Z)) :=
        generateFrom_natGeneratingSequence Z |>.symm
      _ ≤ generateFrom C := generateFrom_mono (by
        rintro _ ⟨n,rfl⟩; exact hac (.inl n))

end

section

/-! ## Conditional laws given all invariant sets -/

variable {Z : Type} [MeasurableSpace Z]

structure Index (T : Z ≃ᵐ Z) where
  point : Z

def ix (T : Z ≃ᵐ Z) (x : Z) : Index T := ⟨x⟩

instance indexMeas (T : Z ≃ᵐ Z) : MeasurableSpace (Index T) where
  MeasurableSet' A := MeasurableSet (ix T ⁻¹' A) ∧ T ⁻¹' (ix T ⁻¹' A) = ix T ⁻¹' A
  measurableSet_empty := ⟨MeasurableSet.empty,rfl⟩
  measurableSet_compl A h := by
    rw [preimage_compl,preimage_compl,h.2]
    exact ⟨h.1.compl,rfl⟩
  measurableSet_iUnion A h := by
    simp only [preimage_iUnion]
    exact ⟨MeasurableSet.iUnion fun n => (h n).1, iUnion_congr fun n => (h n).2⟩

lemma ix_m (T : Z ≃ᵐ Z) : Measurable (ix T) := fun _ h => h.1

variable {T : Z ≃ᵐ Z}
lemma ix_inv {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {f : Index T → Y} (hf : Measurable f) (z : Z) : f (ix T (T z)) = f (ix T z) := by
  let s := f ⁻¹' {f (ix T z)}
  have h : MeasurableSet s := hf (measurableSet_singleton _)
  have h' : T ⁻¹' (ix T ⁻¹' s) = ix T ⁻¹' s := h.2
  change z ∈ T ⁻¹' (ix T ⁻¹' s)
  rw [h']
  rfl

lemma ix_set {s : Set Z} (hs : MeasurableSet s) (ht : T ⁻¹' s = s) :
    MeasurableSet (Index.point (T := T) ⁻¹' s) := ⟨hs,ht⟩

end

section

variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  {T : Z ≃ᵐ Z} {Q : Measure Z} [IsProbabilityMeasure Q] {b : Z → ℝ}

noncomputable def law (T : Z ≃ᵐ Z) (Q : Measure Z) [IsProbabilityMeasure Q] :
    Kernel (Index T) Z := condDistrib id (ix T) Q

instance law_prob (T : Z ≃ᵐ Z) (Q : Measure Z) [IsProbabilityMeasure Q] :
    IsMarkovKernel (law T Q) := by unfold law; infer_instance

lemma law_set {s : Set (Index T)} (hs : MeasurableSet s) :
    ((Q.map (ix T)).restrict s).bind (law T Q) = Q.restrict (ix T ⁻¹' s) := by
  ext A hA
  rw [Measure.bind_apply hA (law T Q).measurable.aemeasurable, Measure.restrict_map (ix_m T) hs,
    lintegral_map (Kernel.measurable_coe _ hA) (ix_m T),
    law, setLIntegral_preimage_condDistrib (ix_m T) measurable_id.aemeasurable hA hs,
    Measure.restrict_apply hA]
  exact congrArg Q (inter_comm _ _)

lemma w_law_m (Q : Measure Z) [IsProbabilityMeasure Q] (T : Z ≃ᵐ Z)
    (hb : Measurable b) {A : Set Z} (hA : MeasurableSet A) :
    Measurable (fun x => weighted (law T Q x) b A) := by
  simp_rw [weighted,withDensity_apply _ hA, ← lintegral_indicator hA]
  exact (hb.ennreal_ofReal.indicator hA).lintegral_kernel

lemma w_law_set (hb : Measurable b) {A : Set Z} (hA : MeasurableSet A)
    {s : Set (Index T)} (hs : MeasurableSet s) :
    (∫⁻ x in s, weighted (law T Q x) b A ∂Q.map (ix T)) =
      weighted Q b (A ∩ ix T ⁻¹' s) := by
  simp_rw [weighted,withDensity_apply _ hA, ← lintegral_indicator hA]
  rw [← Measure.lintegral_bind (law T Q).measurable.aemeasurable
    (hb.ennreal_ofReal.indicator hA).aemeasurable, law_set hs,
    lintegral_indicator hA, Measure.restrict_restrict hA,
    withDensity_apply _ (hA.inter (ix_m T hs))]

end

section

variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  {T : Z ≃ᵐ Z} {Q : Measure Z} [IsProbabilityMeasure Q] {b : Z → ℝ}

lemma law_01 (Q : Measure Z) [IsProbabilityMeasure Q] {A : Set Z} (hA : MeasurableSet A)
    (hi : T ⁻¹' A = A) :
    ∀ᵐ x ∂Q.map (ix T), law T Q x A = 0 ∨ law T Q x Aᶜ = 0 := by
  let S := Index.point (T := T) ⁻¹' A
  have hS : MeasurableSet S := ix_set hA hi
  have he : (fun x => law T Q x A) =ᵐ[Q.map (ix T)] S.indicator (fun _ => (1:ℝ≥0∞)) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Kernel.measurable_coe _ hA)
      (measurable_const.indicator hS) ?_
    intro t ht _
    rw [← Measure.bind_apply hA (law T Q).measurable.aemeasurable, law_set ht,
      Measure.restrict_apply hA, lintegral_indicator hS,
      Measure.restrict_restrict hS, lintegral_one, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Measure.map_apply (ix_m T) (hS.inter ht), preimage_inter]
    rfl
  filter_upwards [he] with x hx
  by_cases hs : x ∈ S
  · right
    rw [measure_compl hA (measure_ne_top _ _),hx,indicator_of_mem hs,measure_univ,tsub_self]
  · left
    rw [hx,indicator_of_notMem hs]

lemma law_inv_set (hb : Measurable b)
    (hT : MeasurePreserving T (weighted Q b) (weighted Q b))
    {A : Set Z} (hA : MeasurableSet A) :
    ∀ᵐ x ∂Q.map (ix T), weighted (law T Q x) b (T ⁻¹' A) = weighted (law T Q x) b A := by
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (w_law_m Q T hb (T.measurable hA))
    (w_law_m Q T hb hA)
  intro s hs _
  rw [w_law_set hb (T.measurable hA) hs, w_law_set hb hA hs]
  have hi : T ⁻¹' (ix T ⁻¹' s) = ix T ⁻¹' s := hs.2
  simpa only [preimage_inter,hi] using hT.measure_preimage
    (hA.inter (ix_m T hs)).nullMeasurableSet

end

section

variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  {T : Z ≃ᵐ Z} {Q : Measure Z} [IsProbabilityMeasure Q] {b : Z → ℝ}

lemma law_inv (hb : Measurable b)
    (hT : MeasurePreserving T (weighted Q b) (weighted Q b)) :
    ∀ᵐ x ∂Q.map (ix T), MeasurePreserving T (weighted (law T Q x) b)
      (weighted (law T Q x) b) := by
  obtain ⟨C,hC,hpi,hgen,_,hB,hm⟩ := genFamily hb
  have := hC.to_subtype
  have ha := ae_all_iff.mpr (fun s : C => law_inv_set hb hT (hm _ s.property))
  filter_upwards [ha] with x hx
  refine ⟨T.measurable, Eq.symm ?_⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun n : ℕ => {z | b z ≤ n})
    hgen hpi ?_ hB (w_finite hb) ?_
  · exact eq_univ_of_forall fun z => mem_iUnion.mpr (exists_nat_ge (b z))
  · intro s hs
    rw [Measure.map_apply T.measurable (hm _ hs)]
    exact (hx ⟨s,hs⟩).symm

lemma law_decomp (hb : Measurable b) (hp : ∀ z, 0 < b z)
    (he : ∀ᵐ x ∂Q.map (ix T), Ergodic T (weighted (law T Q x) b)) :
    Decomposition T Q (weighted Q b) := by
  refine ⟨fun z => weighted (law T Q (ix T z)) b, ?_, ?_, ?_⟩
  · intro z
    ext s hs
    exact ix_inv (w_law_m Q T hb hs) z
  · intro A hA
    refine ⟨(w_law_m Q T hb hA).comp (ix_m T), ?_⟩
    rw [← lintegral_map (w_law_m Q T hb hA) (ix_m T)]
    simpa using (w_law_set (Q := Q) (T := T) hb hA MeasurableSet.univ).symm
  · filter_upwards [ae_of_ae_map (ix_m T).aemeasurable he] with z hz
    exact ⟨w_sigma,w_nonzero hb hp,hz⟩

end

section

/-! ## Reversible averaging on a finite measure equivalent to volume -/

variable {Z : Type} [MeasurableSpace Z] {T : Z ≃ᵐ Z} {b : Z → ℝ} {f g : Z → ℝ}

noncomputable def a (b : Z → ℝ) (T : Z ≃ᵐ Z) (x : Z) :=
  b x / (2 * (b x + b (T x)))

noncomputable def avg (b : Z → ℝ) (T : Z ≃ᵐ Z) (f : Z → ℝ) (x : Z) :=
  (1-a b T x-a b T.symm x) * f x + a b T x * f (T x) + a b T.symm x * f (T.symm x)

lemma a_bounds (hp : ∀ x, 0 < b x) (T : Z ≃ᵐ Z) (x : Z) :
    0 < a b T x ∧ a b T x ≤ 1/2 := by
  have := hp x
  have := hp (T x)
  unfold a
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

lemma hold_nonneg (hp : ∀ x, 0 < b x) (T : Z ≃ᵐ Z) (x : Z) :
    0 ≤ 1-a b T x-a b T.symm x := by
  linarith [(a_bounds hp T x).2,(a_bounds hp T.symm x).2]

lemma avg_mono (hp : ∀ x, 0 < b x) (h : ∀ x, f x ≤ g x) (T : Z ≃ᵐ Z) (x : Z) :
    avg b T f x ≤ avg b T g x := by
  unfold avg
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h x) (hold_nonneg hp T x))
    (mul_le_mul_of_nonneg_left (h _) (a_bounds hp T x).1.le))
    (mul_le_mul_of_nonneg_left (h _) (a_bounds hp T.symm x).1.le)

lemma avg_const (b : Z → ℝ) (T : Z ≃ᵐ Z) (c : ℝ) (x : Z) :
    avg b T (fun _ => c) x = c := by
  unfold avg
  ring

lemma avg_m (hb : Measurable b) (T : Z ≃ᵐ Z) (hf : Measurable f) :
    Measurable (avg b T f) := by unfold avg a; fun_prop

lemma avg_bounds (hp : ∀ x, 0 < b x) (T : Z ≃ᵐ Z) {C : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ C) (x : Z) :
    0 ≤ avg b T f x ∧ avg b T f x ≤ C := by
  exact ⟨(avg_const b T 0 x).symm.le.trans (avg_mono hp (fun y => (hf y).1) T x),
    (avg_mono hp (fun y => (hf y).2) T x).trans (avg_const b T C x).le⟩

end

section

variable {Z : Type} [MeasurableSpace Z] {T : Z ≃ᵐ Z} {b f : Z → ℝ}
  {Q : Measure Z}

noncomputable def move (b : Z → ℝ) (T : Z ≃ᵐ Z) (f : Z → ℝ) (x : Z) :=
  a b T x * (f (T x) - f x)

lemma move_cancel (hb : Measurable b) (hp : ∀ x, 0 < b x)
    (hT : MeasurePreserving T (weighted Q b) (weighted Q b)) (f : Z → ℝ) :
    ∫ x, move b T.symm f x ∂Q = -∫ x, move b T f x ∂Q := by
  let F (x : Z) := (f (T.symm x) - f x) / (2 * (b x + b (T.symm x)))
  have he := hT.integral_comp T.measurableEmbedding F
  simp only [weighted,integral_withDensity_eq_integral_toReal_smul
    hb.ennreal_ofReal (ae_of_all _ fun x => ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (hp _).le, smul_eq_mul] at he
  calc
    _ = ∫ x, b x * F x ∂Q := by
      apply integral_congr_ae
      filter_upwards with x
      unfold move a F
      ring
    _ = ∫ x, b x * F (T x) ∂Q := he.symm
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      simp only [move,a,F,MeasurableEquiv.symm_apply_apply,add_comm (b (T x))]
      ring

lemma bd_integrable [IsFiniteMeasure Q] (hf : Measurable f) {C : ℝ} (hc : ∀ x, |f x| ≤ C) :
    Integrable f Q :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hc x)

lemma move_int [IsFiniteMeasure Q] (hb : Measurable b) (hp : ∀ x, 0 < b x)
    (T : Z ≃ᵐ Z) (hf : Measurable f) {C : ℝ} (hc : ∀ x, 0 ≤ f x ∧ f x ≤ C) :
    Integrable (move b T f) Q := by
  refine bd_integrable (by unfold move a; fun_prop) (C := C) fun x => ?_
  rw [move,abs_mul,abs_of_pos (a_bounds hp T x).1]
  have hd : |f (T x) - f x| ≤ C :=
    abs_le.mpr ⟨by linarith [hc x, hc (T x)],by linarith [hc x,hc (T x)]⟩
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(a_bounds hp T x).2]) |>.trans hd

end

section

variable {Z : Type} [MeasurableSpace Z] {T : Z ≃ᵐ Z} {b f : Z → ℝ}
  {Q : Measure Z}

lemma w_restrict (Q : Measure Z) (b : Z → ℝ) {s : Set Z} (hs : MeasurableSet s) :
    weighted (Q.restrict s) b = (weighted Q b).restrict s := by
  ext A hA
  unfold weighted
  rw [Measure.restrict_apply hA,withDensity_apply _ (hA.inter hs),
    withDensity_apply _ hA, Measure.restrict_restrict hA]

lemma avg_stationary [IsFiniteMeasure Q] (hb : Measurable b) (hp : ∀ x, 0 < b x)
    (hT : MeasurePreserving T (weighted Q b) (weighted Q b))
    (hf : Measurable f) {C : ℝ} (hc : ∀ x, 0 ≤ f x ∧ f x ≤ C) :
    ∫ x, avg b T f x ∂Q = ∫ x, f x ∂Q := by
  have he : avg b T f = fun x => f x + move b T f x + move b T.symm f x := by
    ext x
    unfold avg move
    ring
  have hfi : Integrable f Q := bd_integrable hf (C := C)
    (fun x => by rw [abs_of_nonneg (hc x).1]; exact (hc x).2)
  have ha : Integrable (move b T f) Q := move_int hb hp T hf hc
  have hd : Integrable (move b T.symm f) Q := move_int hb hp T.symm hf hc
  have hi : Integrable (fun x => f x + move b T f x) Q := hfi.add ha
  rw [he,integral_add hi hd,integral_add hfi ha,move_cancel hb hp hT]
  ring

/-! ## A potential separating the positive and negative parts of a test

Start at zero, average over the two neighbors and the current point,
add the test and take the positive part. The potential increases.
Strictly positive jumps make its divergence set invariant. On this set
every invariant restriction has nonnegative average of the test by the
finite horizon maximal inequality. On the complement the reverse
inequality follows from truncating the limiting potential.
-/

noncomputable def potential (b : Z → ℝ) (T : Z ≃ᵐ Z) (g : Z → ℝ) : ℕ → Z → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => max 0 (g x + avg b T (potential b T g n) x)

def high (b : Z → ℝ) (T : Z ≃ᵐ Z) (g : Z → ℝ) :=
  {x | ∀ k : ℕ, ∃ n : ℕ, (k:ℝ) < potential b T g n x}

end

section

variable {Z : Type} [MeasurableSpace Z] {T : Z ≃ᵐ Z} {b g : Z → ℝ}

lemma pot_m (hb : Measurable b) (T : Z ≃ᵐ Z) (hg : Measurable g) (n : ℕ) :
    Measurable (potential b T g n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hg.add (avg_m hb T ih))

lemma pot_pos (b : Z → ℝ) (T : Z ≃ᵐ Z) (g : Z → ℝ) (n : ℕ) (x : Z) :
    0 ≤ potential b T g n x := by
  cases n
  · exact le_rfl
  · exact le_max_left _ _

lemma pot_mono (hp : ∀ x, 0 < b x) (T : Z ≃ᵐ Z) (g : Z → ℝ) :
    Monotone (potential b T g) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun x => pot_pos b T g 1 x
  | succ n ih =>
    intro x
    exact max_le_max le_rfl (add_le_add_right (avg_mono hp ih T x) _)

lemma pot_bdd (hp : ∀ x, 0 < b x) (T : Z ≃ᵐ Z) {C : ℝ} (hc : ∀ x, |g x| ≤ C)
    (n : ℕ) (x : Z) : 0 ≤ potential b T g n x ∧ potential b T g n x ≤ n*C := by
  induction n generalizing x with
  | zero => simp [potential]
  | succ n ih =>
    have hn : 0 ≤ C := (abs_nonneg _).trans (hc x)
    refine ⟨pot_pos _ _ _ _ _, max_le (by positivity) ?_⟩
    have he := (avg_bounds hp T ih x).2
    push_cast
    linarith [(le_abs_self _).trans (hc x)]

lemma high_m (hb : Measurable b) (T : Z ≃ᵐ Z) (hg : Measurable g) :
    MeasurableSet (high b T g) := by
  simp only [high,ofPred_forall,ofPred_exists]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun n =>
    measurableSet_lt measurable_const (pot_m hb T hg n)

end

section

variable {Z : Type} [MeasurableSpace Z] {T : Z ≃ᵐ Z} {b g : Z → ℝ}

lemma high_inv (hp : ∀ x, 0 < b x) (T : Z ≃ᵐ Z) (g : Z → ℝ) :
    T ⁻¹' high b T g = high b T g := by
  have h (x y : Z) (r : ℝ) (hr : 0 < r)
      (he : ∀ n, r * potential b T g n y ≤ avg b T (potential b T g n) x)
      (hy : y ∈ high b T g) : x ∈ high b T g := by
    intro k
    obtain ⟨l,hl⟩ := exists_nat_gt (((k:ℝ)-g x)/r)
    obtain ⟨n,hn⟩ := hy l
    have hu := (div_lt_iff₀ hr).mp (hl.trans hn)
    refine ⟨n+1,lt_of_lt_of_le ?_ (le_max_right _ _)⟩
    linarith [he n]
  ext x
  constructor
  · exact h x (T x) _ (a_bounds hp T x).1 fun n => by
      unfold avg
      have hu := mul_nonneg (hold_nonneg hp T x) (pot_pos b T g n x)
      have hv := mul_nonneg (a_bounds hp T.symm x).1.le (pot_pos b T g n (T.symm x))
      linarith
  · exact h (T x) x _ (a_bounds hp T.symm (T x)).1 fun n => by
      unfold avg
      rw [MeasurableEquiv.symm_apply_apply]
      have hu := mul_nonneg (hold_nonneg hp T (T x)) (pot_pos b T g n (T x))
      have hv := mul_nonneg (a_bounds hp T (T x)).1.le (pot_pos b T g n (T (T x)))
      linarith

end

section

variable {Z : Type} [MeasurableSpace Z] {T : Z ≃ᵐ Z} {b g f : Z → ℝ}
  {Q : Measure Z} [IsFiniteMeasure Q]

lemma avg_diff (hb : Measurable b) (hp : ∀ x, 0 < b x)
    (hT : MeasurePreserving T (weighted Q b) (weighted Q b))
    (hf : Measurable f) {C : ℝ} (hc : ∀ x, 0 ≤ f x ∧ f x ≤ C) :
    Integrable (fun x => f x - avg b T f x) Q ∧
      ∫ x, f x - avg b T f x ∂Q = 0 := by
  have hi : Integrable f Q := bd_integrable hf (C := C) fun x => by
    rw [abs_of_nonneg (hc x).1]; exact (hc x).2
  have ha : Integrable (avg b T f) Q := bd_integrable (avg_m hb T hf) (C := C) fun x => by
    rw [abs_of_nonneg (avg_bounds hp T hc x).1]; exact (avg_bounds hp T hc x).2
  exact ⟨hi.sub ha,by rw [integral_sub hi ha,avg_stationary hb hp hT hf hc, sub_self]⟩

lemma ind_lim (hg : Measurable g) {C : ℝ} (hc : ∀ x, |g x| ≤ C)
    {E : ℕ → Set Z} (hm : ∀ n, MeasurableSet (E n)) (he : ∀ᵐ x ∂Q, ∀ᶠ n in atTop, x ∈ E n) :
    Tendsto (fun n => ∫ x, (E n).indicator g x ∂Q) atTop (𝓝 (∫ x, g x ∂Q)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hg.indicator (hm n)).aestronglyMeasurable) (integrable_const _)
  · intro n
    filter_upwards with x
    exact (norm_indicator_le_norm_self g x).trans (by rw [Real.norm_eq_abs]; exact hc x)
  · filter_upwards [he] with x hx
    exact tendsto_const_nhds.congr' (hx.mono fun n hn => (indicator_of_mem hn g).symm)

end

section

variable {Z : Type} [MeasurableSpace Z] {T : Z ≃ᵐ Z} {b g : Z → ℝ}
  {Q : Measure Z} [IsFiniteMeasure Q]

lemma sign_high (hb : Measurable b) (hp : ∀ x, 0 < b x)
    (hT : MeasurePreserving T (weighted Q b) (weighted Q b))
    (hg : Measurable g) {C : ℝ} (hc : ∀ x, |g x| ≤ C)
    (he : ∀ᵐ x ∂Q, x ∈ high b T g) :
    0 ≤ ∫ x, g x ∂Q := by
  let E (n : ℕ) := {x | 0 < potential b T g (n+1) x}
  have hm (n) : MeasurableSet (E n) := measurableSet_lt measurable_const (pot_m hb T hg _)
  have hl : ∀ᵐ x ∂Q, ∀ᶠ n in atTop, x ∈ E n := by
    filter_upwards [he] with x hx
    obtain ⟨k,hk⟩ := hx 0
    rw [Nat.cast_zero] at hk
    exact (eventually_ge_atTop k).mono fun n hn =>
      hk.trans_le (pot_mono hp T g (show k ≤ n+1 by omega) x)
  refine ge_of_tendsto (ind_lim hg hc hm hl) (Eventually.of_forall fun n => ?_)
  obtain ⟨hi,hz⟩ := avg_diff hb hp hT (pot_m hb T hg (n+1)) (pot_bdd hp T hc (n+1))
  rw [← hz]
  refine integral_mono hi ((bd_integrable hg hc).indicator (hm n)) fun x => ?_
  have ha := avg_mono hp (pot_mono hp T g (Nat.le_succ n)) T x
  by_cases hx : x ∈ E n
  · rw [indicator_of_mem hx]
    change 0 < max 0 (g x + avg b T (potential b T g n) x) at hx
    change max 0 (g x + avg b T (potential b T g n) x) - avg b T (potential b T g (n+1)) x ≤ g x
    rw [max_eq_right (by exact (lt_of_not_ge fun h => (not_lt_of_ge (max_le le_rfl h)) hx).le : 0 ≤
      g x + avg b T (potential b T g n) x)]
    linarith
  · rw [indicator_of_notMem hx]
    exact sub_nonpos.mpr ((not_lt.mp hx).trans (avg_bounds hp T (pot_bdd hp T hc _) x).1)

end

section

variable {Z : Type} [MeasurableSpace Z] {T : Z ≃ᵐ Z} {b g : Z → ℝ}

noncomputable def clip (b : Z → ℝ) (T : Z ≃ᵐ Z) (g : Z → ℝ) (k : ℕ) (x : Z) :=
  ⨆ n : ℕ, min (k:ℝ) (potential b T g n x)

lemma clip_m (hb : Measurable b) (T : Z ≃ᵐ Z) (hg : Measurable g) (k : ℕ) :
    Measurable (clip b T g k) :=
  Measurable.iSup fun n => measurable_const.min (pot_m hb T hg n)

lemma clip_ge (b : Z → ℝ) (T : Z ≃ᵐ Z) (g : Z → ℝ) (k n : ℕ) (x : Z) :
    min (k:ℝ) (potential b T g n x) ≤ clip b T g k x :=
  le_ciSup (f := fun i => min (k:ℝ) (potential b T g i x))
    ⟨k,forall_mem_range.mpr fun _ => min_le_left _ _⟩ n

lemma clip_bound (b : Z → ℝ) (T : Z ≃ᵐ Z) (g : Z → ℝ) (k : ℕ) (x : Z) :
    0 ≤ clip b T g k x ∧ clip b T g k x ≤ k := by
  exact ⟨(le_min (by positivity) (pot_pos b T g 0 x)).trans (clip_ge _ _ _ _ _ _),
    ciSup_le fun _ => min_le_left _ _⟩

lemma clip_lim (hp : ∀ x, 0 < b x) (T : Z ≃ᵐ Z) (g : Z → ℝ) (k : ℕ) (x : Z) :
    Tendsto (fun n => min (k:ℝ) (potential b T g n x)) atTop (𝓝 (clip b T g k x)) :=
  tendsto_atTop_ciSup (fun _ _ h => min_le_min le_rfl (pot_mono hp T g h x))
    ⟨k,forall_mem_range.mpr fun _ => min_le_left _ _⟩

end

section

variable {Z : Type} [MeasurableSpace Z] {T : Z ≃ᵐ Z} {b g : Z → ℝ}

lemma clip_ineq (hp : ∀ x, 0 < b x) (T : Z ≃ᵐ Z) (g : Z → ℝ) (k : ℕ) (x : Z)
    (hx : clip b T g k x < k) :
    g x + avg b T (clip b T g k) x ≤ clip b T g k x := by
  let m (n : ℕ) (y : Z) := min (k:ℝ) (potential b T g n y)
  have hlim : Tendsto (fun n => g x + avg b T (m n) x) atTop
      (𝓝 (g x + avg b T (clip b T g k) x)) := by
    have hl (y : Z) : Tendsto (fun n => m n y) atTop (𝓝 (clip b T g k y)) :=
      clip_lim hp T g k y
    exact tendsto_const_nhds.add (((tendsto_const_nhds.mul (hl x)).add
      (tendsto_const_nhds.mul (hl (T x)))).add (tendsto_const_nhds.mul (hl (T.symm x))))
  refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have hu : potential b T g (n+1) x ≤ clip b T g k x :=
    (min_le_iff.mp (clip_ge b T g k (n+1) x)).resolve_left (not_le.mpr hx)
  exact (add_le_add_right (avg_mono hp (fun y => min_le_right (k:ℝ)
    (potential b T g n y)) T x) (g x)).trans ((le_max_right _ _).trans hu)

lemma clip_eventually (T : Z ≃ᵐ Z) (b g : Z → ℝ) {x : Z} (hx : x ∉ high b T g) :
    ∀ᶠ k : ℕ in atTop, clip b T g k x < k := by
  change ¬∀ k : ℕ, ∃ n : ℕ, (k:ℝ) < potential b T g n x at hx
  push Not at hx
  obtain ⟨r,hr⟩ := hx
  filter_upwards [eventually_gt_atTop r] with k hk
  exact lt_of_le_of_lt (ciSup_le (fun n => (min_le_right _ _).trans (hr n)))
    (Nat.cast_lt.mpr hk)

end

section

variable {Z : Type} [MeasurableSpace Z] {T : Z ≃ᵐ Z} {b g : Z → ℝ}
  {Q : Measure Z} [IsFiniteMeasure Q]

lemma sign_low (hb : Measurable b) (hp : ∀ x, 0 < b x)
    (hT : MeasurePreserving T (weighted Q b) (weighted Q b))
    (hg : Measurable g) {C : ℝ} (hc : ∀ x, |g x| ≤ C)
    (he : ∀ᵐ x ∂Q, x ∉ high b T g) :
    ∫ x, g x ∂Q ≤ 0 := by
  let E (k : ℕ) := {x | clip b T g k x < k}
  have hm (k) : MeasurableSet (E k) := measurableSet_lt (clip_m hb T hg k) measurable_const
  have hl : ∀ᵐ x ∂Q, ∀ᶠ k in atTop, x ∈ E k := he.mono fun _ => clip_eventually T b g
  refine le_of_tendsto (ind_lim hg hc hm hl) (Eventually.of_forall fun k => ?_)
  obtain ⟨hi,hz⟩ := avg_diff hb hp hT (clip_m hb T hg k) (clip_bound b T g k)
  rw [← hz]
  refine integral_mono ((bd_integrable hg hc).indicator (hm k)) hi fun x => ?_
  by_cases hx : x ∈ E k
  · rw [indicator_of_mem hx]
    exact le_sub_iff_add_le.mpr (clip_ineq hp T g k x hx)
  · rw [indicator_of_notMem hx]
    exact sub_nonneg.mpr ((avg_bounds hp T (clip_bound b T g k) x).2.trans (not_lt.mp hx))

lemma sign_same (hb : Measurable b) (hp : ∀ x, 0 < b x)
    (hT : MeasurePreserving T (weighted Q b) (weighted Q b))
    (hg : Measurable g) {C : ℝ} (hc : ∀ x, |g x| ≤ C)
    (he : Q (high b T g) = 0 ∨ Q (high b T g)ᶜ = 0)
    {s : Set Z} (hs : MeasurableSet s) (hi : T ⁻¹' s = s) :
    ((∫ x, g x ∂Q) ≤ 0 ∧ (∫ x in s, g x ∂Q) ≤ 0) ∨
    (0 ≤ (∫ x, g x ∂Q) ∧ 0 ≤ (∫ x in s, g x ∂Q)) := by
  have hu := hT.restrict_preimage hs
  rw [hi,← w_restrict Q b hs] at hu
  rcases he with h|h
  · have h0 : ∀ᵐ x ∂Q, x ∉ high b T g := by simpa [ae_iff] using h
    exact Or.inl ⟨sign_low hb hp hT hg hc h0,sign_low hb hp hu hg hc (ae_restrict_of_ae h0)⟩
  · have h0 : ∀ᵐ x ∂Q, x ∈ high b T g := h
    exact Or.inr ⟨sign_high hb hp hT hg hc h0,sign_high hb hp hu hg hc (ae_restrict_of_ae h0)⟩

end

section

/-! ## A countable collection of tests for all invariant subsets -/

variable {Z : Type} [MeasurableSpace Z] {T : Z ≃ᵐ Z} {b : Z → ℝ}
  {Q : Measure Z} [IsProbabilityMeasure Q]

noncomputable def test (A : Set Z) (r : ℚ) (x : Z) : ℝ := A.indicator 1 x - r

lemma test_m {A : Set Z} (hA : MeasurableSet A) (r : ℚ) :
    Measurable (test A r) := (measurable_const.indicator hA).sub measurable_const

lemma test_int (Q : Measure Z) [IsFiniteMeasure Q] {A : Set Z} (hA : MeasurableSet A) (r : ℚ) :
    ∫ x, test A r x ∂Q = Q.real A - Q.real univ * r := by
  unfold test
  rw [integral_sub ((integrable_const _).indicator hA) (integrable_const _),
    integral_indicator_one hA,integral_const,smul_eq_mul]

lemma ratio_eq {x y : ℝ}
    (h : ∀ r : ℚ, (x ≤ r ∧ y ≤ r) ∨ ((r:ℝ) ≤ x ∧ (r:ℝ) ≤ y)) :
    x = y := by
  rcases lt_trichotomy x y with h'|h'|h'
  · obtain ⟨q,hq,hr⟩ := exists_rat_btwn h'
    rcases h q with h|h <;> linarith
  · exact h'
  · obtain ⟨q,hq,hr⟩ := exists_rat_btwn h'
    rcases h q with h|h <;> linarith

lemma independent (hb : Measurable b) (hp : ∀ x, 0 < b x)
    (hT : MeasurePreserving T (weighted Q b) (weighted Q b))
    {s A : Set Z} (hs : MeasurableSet s) (hi : T ⁻¹' s = s) (hA : MeasurableSet A)
    (he : ∀ r : ℚ, Q (high b T (test A r)) = 0 ∨ Q (high b T (test A r))ᶜ = 0) :
    Q (A ∩ s) = Q s * Q A := by
  by_cases hz : Q s = 0
  · rw [hz,zero_mul]
    exact measure_mono_null inter_subset_right hz
  have hpos : 0 < Q.real s := ENNReal.toReal_pos hz (measure_ne_top _ _)
  have heq : Q.real A = Q.real (A ∩ s) / Q.real s := by
    apply ratio_eq
    intro r
    have hbnd (x) : |test A r x| ≤ 1 + |(r:ℝ)| := by
      exact (abs_sub _ _).trans (add_le_add_left (by
        simp [indicator]; split <;> norm_num) _)
    have hh := sign_same hb hp hT (test_m hA r) hbnd (he r) hs hi
    rw [test_int Q hA r,test_int (Q.restrict s) hA r] at hh
    simp only [measureReal_def,Measure.restrict_apply hA, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, measure_univ,ENNReal.toReal_one,one_mul] at hh
    rw [div_le_iff₀ hpos, le_div_iff₀ hpos]
    unfold Measure.real
    rcases hh with h|h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  rw [eq_div_iff hpos.ne'] at heq
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_mul,mul_comm]
  exact heq.symm

end

section

variable {Z : Type} [m : MeasurableSpace Z] {T : Z ≃ᵐ Z} {b : Z → ℝ}
  {Q : Measure Z} [IsProbabilityMeasure Q]

lemma fiber_ergodic (hb : Measurable b) (hp : ∀ x, 0 < b x)
    (hT : MeasurePreserving T (weighted Q b) (weighted Q b))
    {C : Set (Set Z)} (hpi : IsPiSystem C) (hgen : m = MeasurableSpace.generateFrom C)
    (hu : univ ∈ C) (hm : ∀ s ∈ C, MeasurableSet s)
    (he : ∀ A : C, ∀ r : ℚ, Q (high b T (test A r)) = 0 ∨ Q (high b T (test A r))ᶜ = 0) :
    Ergodic T (weighted Q b) := by
  refine ⟨hT,⟨?_⟩⟩
  intro s hs hi
  have heq : Q.restrict s = Q s • Q := by
    refine Measure.ext_of_generateFrom_of_iUnion C (fun _ => univ) hgen hpi
      (eq_univ_of_forall fun _ => mem_iUnion.mpr ⟨0,mem_univ _⟩) (fun _ => hu) (fun _ => measure_ne_top _ _) ?_
    intro A hA
    rw [Measure.restrict_apply (hm A hA),Measure.smul_apply,smul_eq_mul]
    exact independent hb hp hT hs hi (hm A hA) (he ⟨A,hA⟩)
  have hz : (weighted Q b) s = 0 ∨ (weighted Q b) sᶜ = 0 := by
    have hu := congrArg (fun ν : Measure Z => ν sᶜ) heq
    simp only [Measure.restrict_apply hs.compl,compl_inter_self,measure_empty,
      Measure.smul_apply, smul_eq_mul, eq_comm (a := (0:ℝ≥0∞)), mul_eq_zero] at hu
    exact hu.imp (fun h => withDensity_absolutelyContinuous Q _ h)
      (fun h => withDensity_absolutelyContinuous Q _ h)
  simpa only [eventuallyConst_set', ae_eq_empty, ae_eq_univ] using hz

lemma decompose [StandardBorelSpace Z] (hb : Measurable b) (hp : ∀ x, 0 < b x)
    (hT : MeasurePreserving T (weighted Q b) (weighted Q b)) :
    Decomposition T Q (weighted Q b) := by
  have : Nonempty Z := nonempty_of_isProbabilityMeasure Q
  obtain ⟨C,hC,hpi,hgen,hu,_,hm⟩ := genFamily hb
  have := hC.to_subtype
  apply law_decomp hb hp
  have ha := ae_all_iff.mpr (fun A : C => ae_all_iff.mpr fun r : ℚ =>
    law_01 Q (high_m hb T (test_m (hm A A.property) r)) (high_inv hp T _))
  filter_upwards [law_inv hb hT,ha] with x hx he
  exact fiber_ergodic hb hp hx hpi hgen hu hm he

end

section

/-! ## A density test for the angular criterion -/

open Metric

noncomputable def δ (n : ℕ) : ℝ := 1/((n:ℝ)+1)

lemma δ_pos (n : ℕ) : 0 < δ n := by unfold δ; positivity

def Thick (s : Set ℝ) (q d : ℝ) : Prop :=
  3*d/2 < volume.real (s ∩ closedBall q d)

lemma thick_exists {s : Set ℝ} (hs : volume s ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℚ, Thick s q (δ n) := by
  have : NeZero (volume.restrict s) := by
    refine ⟨fun h => hs ?_⟩
    simpa using congrArg (fun μ : Measure ℝ => μ univ) h
  obtain ⟨x,hx⟩ := (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div.{0,0}
    volume s 1).exists
  have he (n : ℕ) : ∃ q : ℚ, x < q ∧ (q:ℝ) < x + δ n :=
    exists_rat_btwn (by linarith [δ_pos n])
  choose q h1 h2 using he
  have hd : Tendsto δ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall δ_pos⟩
  have hu := hx (fun n => (q n:ℝ)) δ hd (Eventually.of_forall fun n => by
    rw [mem_closedBall,Real.dist_eq,abs_le]
    constructor <;> linarith [h1 n,h2 n,δ_pos n])
  have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hu
  rw [ENNReal.toReal_one] at ht
  filter_upwards [ht.eventually (Ioi_mem_nhds (by norm_num : (3:ℝ)/4 < 1))] with n hn
  refine ⟨q n,?_⟩
  change 3/4 < (_ / _ : ℝ≥0∞).toReal at hn
  rw [ENNReal.toReal_div,← measureReal_def,← measureReal_def,Real.volume_real_closedBall
    (δ_pos n).le,lt_div_iff₀ (by linarith [δ_pos n])] at hn
  unfold Thick
  linarith

end

section

variable {X : Type} [MeasurableSpace X] {σ : Measure X}
  {A : Set (X × ℝ)}

def denseRays (A : Set (X × ℝ)) (q d : ℝ) : Set X :=
  {x | Thick (Prod.mk x ⁻¹' A) q d}

lemma denseRays_m (hA : MeasurableSet A) (q d : ℝ) : MeasurableSet (denseRays A q d) := by
  have hm := hA.inter (measurable_snd (Metric.isClosed_closedBall (x := q) (ε := d)).measurableSet)
  exact measurableSet_lt measurable_const
    (measurable_measure_prodMk_left (ν := volume) hm).ennreal_toReal

lemma denseRays_pos (hA : MeasurableSet A) (h : σ.prod volume A ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℚ, 0 < σ (denseRays A q (δ n)) := by
  have ha (n : ℕ) (q : ℚ) :
      ∀ᵐ x ∂σ, x ∈ denseRays A q (δ n) → 0 < σ (denseRays A q (δ n)) := by
    by_cases hz : σ (denseRays A q (δ n)) = 0
    · have h0 : ∀ᵐ x ∂σ, x ∉ denseRays A q (δ n) := by simpa [ae_iff] using hz
      exact h0.mono fun x hx h' => (hx h').elim
    · exact ae_of_all _ fun _ _ => pos_iff_ne_zero.mpr hz
  have hall := ae_all_iff.mpr (fun n => ae_all_iff.mpr (ha n))
  by_contra hbad
  apply h
  rw [Measure.prod_apply hA]
  calc
    _ = ∫⁻ _x, (0:ℝ≥0∞) ∂σ := by
      apply lintegral_congr_ae
      filter_upwards [hall] with x hx
      by_contra he
      apply hbad
      filter_upwards [thick_exists he] with n hn
      obtain ⟨q,hq⟩ := hn
      exact ⟨q,hx n q hq⟩
    _ = 0 := lintegral_zero

end

section

open Metric

lemma thick_hits {s t : Set ℝ} {p q d c : ℝ} (hd : 0 < d)
    (ht : MeasurableSet t) (hs : Thick s p d) (ht' : Thick t q d)
    (hc : |c - (q-p)| < d/4) : ∃ u ∈ s, u+c ∈ t := by
  let S := s ∩ closedBall p d
  let T := (fun u => u+c) ⁻¹' (t ∩ closedBall q d)
  let R := closedBall p (d + d/4)
  have hm : MeasurableSet T := (measurable_id.add measurable_const)
    (ht.inter isClosed_closedBall.measurableSet)
  have hR : volume R ≠ ∞ := by unfold R; rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top
  have hu : S ∪ T ⊆ R := by
    rintro u (hu|hu)
    · exact closedBall_subset_closedBall (by linarith) hu.2
    · have h : u+c ∈ closedBall q d := hu.2
      rw [mem_closedBall,Real.dist_eq,abs_le] at h
      rw [abs_lt] at hc
      unfold R
      rw [mem_closedBall,Real.dist_eq,abs_le]
      constructor <;> linarith
  have hT : 3*d/2 < volume.real T := by
    unfold T
    rw [(measurePreserving_add_right volume c).measureReal_preimage
      (ht.inter isClosed_closedBall.measurableSet).nullMeasurableSet]
    exact ht'
  by_contra! hbad
  have hdj : Disjoint S T := disjoint_left.mpr fun u hu hv => hbad u hu.1 hv.1
  have hle := measureReal_mono hu hR
  have hS : volume S ≠ ∞ := measure_ne_top_of_subset (subset_union_left.trans hu) hR
  have hT' : volume T ≠ ∞ := measure_ne_top_of_subset (subset_union_right.trans hu) hR
  rw [measureReal_union hdj hm hS hT'] at hle
  have hmR : volume.real R = 2*(d + d/4) := Real.volume_real_closedBall (by linarith)
  have hs' : 3*d/2 < volume.real S := hs
  linarith

end

section

variable {X : Type} [MeasurableSpace X] {T U : X × ℝ ≃ᵐ X × ℝ}

def slide (r : ℝ) (z : X × ℝ) : X × ℝ := (z.1, r + z.2)

def Polar (T : X × ℝ ≃ᵐ X × ℝ) : Prop :=
  ∀ x t, T (x,t) = ((T (x,0)).1,t + (T (x,0)).2)

lemma commute_slide (h : Polar T) (r : ℝ) (z : X × ℝ) :
    T (slide r z) = slide r (T z) := by
  obtain ⟨x,t⟩ := z
  change T (x,r+t) = _
  rw [h x (r+t),h x t]
  simp [slide,add_assoc]

lemma polar_iter (h : Polar T) (hU : U = T ∨ U = T.symm) (n : ℕ)
    (x : X) (t : ℝ) : U^[n] (x,t) = ((U^[n] (x,0)).1,t + (U^[n] (x,0)).2) := by
  have hc (z) : U (slide t z) = slide t (U z) := by
    rcases hU with rfl|rfl
    · exact commute_slide h t z
    · apply T.injective
      rw [MeasurableEquiv.apply_symm_apply,commute_slide h,MeasurableEquiv.apply_symm_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact hc _

lemma inv_iter {A : Set (X × ℝ)} (hA : T ⁻¹' A = A) (hU : U = T ∨ U = T.symm)
    (n : ℕ) {z : X × ℝ} (hz : z ∈ A) : U^[n] z ∈ A := by
  have he (w) : T w ∈ A ↔ w ∈ A := Set.ext_iff.mp hA w
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases hU with rfl|rfl
    · exact (he _).mpr ih
    · apply (he _).mp
      rwa [MeasurableEquiv.apply_symm_apply]

end

section

variable {X : Type} [MeasurableSpace X] {T : X × ℝ ≃ᵐ X × ℝ}
    {σ : Measure X} {μ : Measure (X × ℝ)}

lemma polar_ergodic (hm : μ ≪ σ.prod volume) (h : Polar T)
    (hp : MeasurePreserving T μ μ) (hc : Communicates σ T) : Ergodic T μ := by
  refine ⟨hp,⟨?_⟩⟩
  intro s hs hi
  rw [eventuallyConst_set',ae_eq_empty,ae_eq_univ]
  by_contra! hh
  obtain ⟨n,⟨p,hp'⟩,⟨q,hq'⟩⟩ :=
    ((denseRays_pos hs (mt (fun he => hm he) hh.1)).and
      (denseRays_pos hs.compl (mt (fun he => hm he) hh.2))).exists
  obtain ⟨x,hx,U,hU,m,hy,ha⟩ := hc _ _ (denseRays_m hs _ _) (denseRays_m hs.compl _ _)
    hp' hq' ((q:ℝ)-p) (δ n/4) (by linarith [δ_pos n])
  obtain ⟨t,ht,ht'⟩ := thick_hits (δ_pos n)
    ((measurable_const.prodMk measurable_id) hs.compl) hx hy ha
  have hz := inv_iter hi hU m (z := (x,t)) ht
  rw [polar_iter h hU] at hz
  exact ht' hz

end

section

variable {Z : Type} [MeasurableSpace Z] {T : Z ≃ᵐ Z} {μ : Measure Z}

lemma orbit_hits (he : Ergodic T μ) {A B : Set Z} (hB : MeasurableSet B)
    (ha : μ A ≠ 0) (hb : μ B ≠ 0) :
    ∃ z ∈ A, ∃ U : Z ≃ᵐ Z, (U = T ∨ U = T.symm) ∧ ∃ n : ℕ, U^[n] z ∈ B := by
  let W := ⋃ n : ℕ, (T^[n] ⁻¹' B) ∪ ((T.symm)^[n] ⁻¹' B)
  have hm : MeasurableSet W := MeasurableSet.iUnion fun n =>
    ((T.measurable.iterate n) hB).union ((T.symm.measurable.iterate n) hB)
  have hsub : B ⊆ W := fun _ hz => mem_iUnion.mpr ⟨0,Or.inl hz⟩
  have hw : T ⁻¹' W = W := by
    ext z
    change T z ∈ W ↔ z ∈ W
    constructor
    · intro h
      obtain ⟨n,h|h⟩ := mem_iUnion.mp h
      · exact mem_iUnion.mpr ⟨n+1,Or.inl h⟩
      · cases n with
        | zero => exact mem_iUnion.mpr ⟨1,Or.inl h⟩
        | succ n =>
          simp only [mem_preimage,Function.iterate_succ_apply,MeasurableEquiv.symm_apply_apply] at h
          exact mem_iUnion.mpr ⟨n,Or.inr h⟩
    · intro h
      obtain ⟨n,h|h⟩ := mem_iUnion.mp h
      · cases n with
        | zero =>
          exact mem_iUnion.mpr ⟨1,Or.inr (by simpa using h)⟩
        | succ n => exact mem_iUnion.mpr ⟨n,Or.inl h⟩
      · exact mem_iUnion.mpr ⟨n+1,Or.inr (by
          simpa only [mem_preimage,Function.iterate_succ_apply,
            MeasurableEquiv.symm_apply_apply] using h)⟩
  have hz := (he.toPreErgodic.measure_self_or_compl_eq_zero hm hw).resolve_left
    (fun h => hb (measure_mono_null hsub h))
  have hh : (A ∩ W).Nonempty := by
    by_contra h
    exact ha (measure_mono_null (fun z hA hW => h ⟨z,hA,hW⟩) hz)
  obtain ⟨z,hA,hW⟩ := hh
  obtain ⟨n,h|h⟩ := mem_iUnion.mp hW
  · exact ⟨z,hA,T,Or.inl rfl,n,h⟩
  · exact ⟨z,hA,T.symm,Or.inr rfl,n,h⟩

end

section

variable {X : Type} [MeasurableSpace X] {T : X × ℝ ≃ᵐ X × ℝ}
    {σ : Measure X} {μ : Measure (X × ℝ)}

lemma ergodic_polar (hm : σ.prod volume ≪ μ) (h : Polar T)
    (he : Ergodic T μ) : Communicates σ T := by
  intro A B _ hB ha hb r ε hε
  have hp (C : Set X) (hc : 0 < σ C) (p : ℝ) :
      μ (C ×ˢ Ioo (p-ε/2) (p+ε/2)) ≠ 0 := by
    intro hz
    have hh := hm hz
    rw [Measure.prod_prod,Real.volume_Ioo,mul_eq_zero] at hh
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' (hh.resolve_left hc.ne')
  obtain ⟨⟨x,t⟩,⟨hx,ht⟩,U,hU,n,hn⟩ := orbit_hits he
    (hB.prod measurableSet_Ioo) (hp A ha 0) (hp B hb r)
  rw [polar_iter h hU] at hn
  refine ⟨x,hx,U,hU,n,hn.1,?_⟩
  have hh : r-ε/2 < t + (U^[n] (x,0)).2 ∧ t + (U^[n] (x,0)).2 < r+ε/2 := hn.2
  change (0:ℝ)-ε/2 < t ∧ t < 0+ε/2 at ht
  rw [abs_lt]
  constructor <;> linarith

end

end OMA.S_mo_451247

open OMA.S_mo_451247

theorem OMA.solution : type_of% @OMA.S_mo_451247.main := by
  intro X _ _ σ _ Q _ b T h1 h2 hb hp h hT
  exact ⟨⟨ergodic_polar (h2.trans (w_ac Q hb hp)) h,
    polar_ergodic ((withDensity_absolutelyContinuous Q _).trans h1) h hT⟩,
    decompose hb hp hT⟩
