import OMAStatements.S_mo_201745

/-!
The proof first forgets the moment constraint to compose transports by
refining the measure at a common endpoint. A second copy of the source
then allows us to correct the moment by adding a σ-finite output.
These observations yield a certificate from any chain. Conversely, a
certificate supplies enough common mass to perform a sequence of exchanges
while reusing that common mass at every stage.
-/

open MeasureTheory Set TopologicalSpace Relation
open scoped ENNReal NNReal

namespace OMA.S_mo_201745

section

variable {n : ℕ} {μ ν ξ η : Mass n} {t : Bool}

def Transport (t : Bool) (μ ν : Mass n) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (a b : ι → Mass n) (R : ℝ), 0 < R ∧
    Measure.sum a = μ ∧ Measure.sum b = ν ∧
    ∀ i, IsFiniteMeasure (a i) ∧ IsFiniteMeasure (b i) ∧
      a i univ = b i univ ∧
      (∃ c : Point n, (∀ᵐ x ∂a i, dist x c ≤ R) ∧ (∀ᵐ x ∂b i, dist x c ≤ R)) ∧
      (t = true → (∫ x, x ∂a i) = ∫ x, x ∂b i)

theorem balanced_iff : Balanced μ ν ↔ Transport true μ ν := by
  simp [Balanced, Transport]

theorem Balanced.forget (h : Balanced μ ν) : Transport false μ ν := by
  obtain ⟨ι, hi, a, b, R, hR, ha, hb, hp⟩ := h
  refine ⟨ι, hi, a, b, R, hR, ha, hb, fun i => ?_⟩
  exact ⟨(hp i).1, (hp i).2.1, (hp i).2.2.1, (hp i).2.2.2.1, by simp⟩

theorem Transport.symm (h : Transport t μ ν) : Transport t ν μ := by
  obtain ⟨ι, hi, a, b, R, hR, ha, hb, hp⟩ := h
  refine ⟨ι, hi, b, a, R, hR, hb, ha, fun i => ?_⟩
  obtain ⟨u, v, e, ⟨c, hc, hd⟩, g⟩ := hp i
  exact ⟨v, u, e.symm, ⟨c, hd, hc⟩, fun ht => (g ht).symm⟩

theorem sumElim {ι κ : Type} (a : ι → Mass n) (b : κ → Mass n) :
    Measure.sum (Sum.elim a b) = Measure.sum a + Measure.sum b := by
  ext s hs
  rw [Measure.add_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
    Measure.sum_apply _ hs, Summable.tsum_sum ENNReal.summable ENNReal.summable]
  rfl

theorem Transport.add (h : Transport t μ ν) (g : Transport t ξ η) :
    Transport t (μ + ξ) (ν + η) := by
  obtain ⟨ι, hi, a, b, R, hR, ha, hb, hp⟩ := h
  obtain ⟨κ, hj, c, d, S, hS, hc, hd, hq⟩ := g
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a c, Sum.elim b d, R + S, add_pos hR hS,
    by rw [sumElim, ha, hc], by rw [sumElim, hb, hd], ?_⟩
  rintro (i | j)
  · obtain ⟨u, v, e, ⟨z, f, k⟩, l⟩ := hp i
    have hr : R ≤ R + S := by linarith
    exact ⟨u, v, e, ⟨z, f.mono fun _ h => h.trans hr, k.mono fun _ h => h.trans hr⟩, l⟩
  · obtain ⟨u, v, e, ⟨z, f, k⟩, l⟩ := hq j
    have hs : S ≤ R + S := by linarith
    exact ⟨u, v, e, ⟨z, f.mono fun _ h => h.trans hs, k.mono fun _ h => h.trans hs⟩, l⟩

theorem sumScale {ι : Type} (a : ι → Mass n) (r : ℝ≥0∞) :
    Measure.sum (fun i => r • a i) = r • Measure.sum a := by
  ext s hs
  simp only [Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul, ENNReal.tsum_mul_left]

theorem Transport.scale (h : Transport t μ ν) (r : ℝ≥0) :
    Transport t (r • μ) (r • ν) := by
  obtain ⟨ι, hi, a, b, R, hR, ha, hb, hp⟩ := h
  refine ⟨ι, hi, fun i => r • a i, fun i => r • b i, R, hR,
    by rw [← Measure.coe_nnreal_smul, ← ha, ← sumScale]; rfl,
    by rw [← Measure.coe_nnreal_smul, ← hb, ← sumScale]; rfl, fun i => ?_⟩
  obtain ⟨u, v, e, ⟨z, f, k⟩, l⟩ := hp i
  refine ⟨inferInstance, inferInstance, by rw [Measure.smul_apply, Measure.smul_apply, e],
    ⟨z, Measure.ae_smul_measure f _, Measure.ae_smul_measure k _⟩, fun ht => ?_⟩
  simp only [← Measure.coe_nnreal_smul,
    integral_smul_measure, l ht]

theorem Transport.times (h : Transport t μ ν) (m : ℕ) :
    Transport t (m • μ) (m • ν) := by
  simpa only [Nat.cast_smul_eq_nsmul] using h.scale (m : ℝ≥0)

theorem sigmaTimes (μ : Mass n) [SigmaFinite μ] (m : ℕ) : SigmaFinite (m • μ) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
  infer_instance

theorem Transport.refl (μ : Mass n) [SigmaFinite μ] : Transport t μ μ := by
  let z := denseSeq (Point n)
  let s := fun i : ℕ => Metric.ball (z i.unpair.1) 1 ∩ spanningSets μ i.unpair.2
  have hm : ∀ i, MeasurableSet (s i) := fun _ =>
    measurableSet_ball.inter (measurableSet_spanningSets μ _)
  have hu : (⋃ i, s i) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (Point n)) x 1 one_pos
    obtain ⟨b, hb⟩ := mem_iUnion.mp (show x ∈ ⋃ b, spanningSets μ b by
      rw [iUnion_spanningSets]; trivial)
    refine mem_iUnion.mpr ⟨Nat.pair a b, ?_⟩
    simpa only [s, Nat.unpair_pair, mem_inter_iff, Metric.mem_ball] using And.intro ha hb
  let a := fun i => μ.restrict (disjointed s i)
  have hd := MeasurableSet.disjointed hm
  have ha : Measure.sum a = μ := by
    unfold a
    rw [← Measure.restrict_iUnion (disjoint_disjointed s) hd,
      iUnion_disjointed, hu, Measure.restrict_univ]
  refine ⟨ℕ, inferInstance, a, a, 1, one_pos, ha, ha, fun i => ?_⟩
  have hf : IsFiniteMeasure (a i) := by
    constructor
    unfold a; rw [Measure.restrict_apply_univ]
    exact (measure_mono (fun _ h => (disjointed_subset s i h).2)).trans_lt
      (measure_spanningSets_lt_top μ i.unpair.2)
  have he : ∀ᵐ x ∂a i, dist x (z i.unpair.1) ≤ 1 :=
    (ae_restrict_mem (μ := μ) (hd i)).mono fun _ h =>
      (Metric.mem_ball.mp (disjointed_subset s i h).1).le
  exact ⟨hf, hf, rfl, ⟨_, he, he⟩, fun _ => rfl⟩

end

section

variable {n : ℕ} {μ ν ξ : Mass n} {ι κ : Type}

/-- Refine two decompositions of the same middle measure, using the
densities of one family to subdivide the other. -/
theorem refineMiddle [Countable ι] [SigmaFinite ν] (b : ι → Mass n) (c : κ → Mass n)
    (hb : Measure.sum b = ν) (hc : Measure.sum c = ν) (hf : ∀ i, IsFiniteMeasure (b i)) :
    ∃ q : ι → κ → Mass n, (∀ i, Measure.sum (q i) = b i) ∧
      ∀ j, Measure.sum (fun i => q i j) = c j := by
  let f := fun i => (b i).rnDeriv ν
  have hm : ∀ i, Measurable (f i) := fun _ => Measure.measurable_rnDeriv _ _
  have he (i) : ν.withDensity (f i) = b i := by
    have := hf i
    exact Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le
      ((Measure.le_sum b i).trans_eq hb))
  have h1 : (∑' i, f i) =ᵐ[ν] 1 := by
    apply (withDensity_eq_iff_of_sigmaFinite (Measurable.tsum' hm).aemeasurable
      measurable_one.aemeasurable).mp
    rw [withDensity_one, withDensity_tsum hm]
    simpa only [he] using hb
  refine ⟨fun i j => (c j).withDensity (f i), fun i => ?_, fun j => ?_⟩
  · rw [← withDensity_sum, hc, he]
  · have hj := Measure.absolutelyContinuous_of_le ((Measure.le_sum c j).trans_eq hc)
    rw [← withDensity_tsum hm, withDensity_congr_ae (h1.filter_mono hj.ae_le), withDensity_one]

noncomputable def partMass (μ : Mass n) (m : ℝ≥0∞) : Mass n := (m / μ univ) • μ

theorem partMass_total (μ : Mass n) [IsFiniteMeasure μ] {m : ℝ≥0∞} (hm : m ≤ μ univ) :
    partMass μ m univ = m := by
  by_cases h : μ univ = 0
  · have e := nonpos_iff_eq_zero.mp (hm.trans_eq h)
    simp [e, partMass]
  · rw [partMass, Measure.smul_apply, smul_eq_mul, ENNReal.div_mul_cancel h (measure_ne_top _ _)]

theorem partMass_sum (μ : Mass n) [IsFiniteMeasure μ] (m : ι → ℝ≥0∞)
    (hm : ∑' i, m i = μ univ) : Measure.sum (fun i => partMass μ (m i)) = μ := by
  by_cases h : μ univ = 0
  · rw [Measure.measure_univ_eq_zero.mp h]
    ext s hs
    simp [partMass]
  · ext s hs
    simp only [partMass, Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul,
      div_eq_mul_inv, ENNReal.tsum_mul_right, hm]
    rw [← div_eq_mul_inv, ENNReal.div_self h (measure_ne_top _ _), one_mul]

/-- For a nonempty piece of the refinement, both middle packets meet.
Thus the right endpoint stays within a controlled distance of the left center. -/
theorem partMass_close {a b c d q : Mass n} {R S : ℝ} {u v : Point n}
    (hR : 0 < R) (hS : 0 < S)
    (ha : ∀ᵐ x ∂a, dist x u ≤ R) (hb : ∀ᵐ x ∂b, dist x u ≤ R)
    (hc : ∀ᵐ x ∂c, dist x v ≤ S) (hd : ∀ᵐ x ∂d, dist x v ≤ S)
    (hl : q ≤ b) (hr : q ≤ c) :
    (∀ᵐ x ∂partMass a (q univ), dist x u ≤ 2 * (R + S)) ∧
    (∀ᵐ x ∂partMass d (q univ), dist x u ≤ 2 * (R + S)) := by
  refine ⟨Measure.ae_smul_measure (ha.mono fun x h => by linarith) _, ?_⟩
  by_cases hq : q = 0
  · simp [hq, partMass]
  have := ae_neBot.mpr hq
  obtain ⟨z, hz, hz'⟩ := ((hb.filter_mono (ae_mono hl)).and
    (hc.filter_mono (ae_mono hr))).exists
  apply Measure.ae_smul_measure
  filter_upwards [hd] with x hx
  linarith [dist_triangle x v u, dist_triangle v z u, dist_comm v z]

theorem Transport.compose [SigmaFinite ν] (h : Transport false μ ν)
    (g : Transport false ν ξ) : Transport false μ ξ := by
  obtain ⟨ι, hi, a, b, R, hR, ha, hb, hp⟩ := h
  obtain ⟨κ, hj, c, d, S, hS, hc, hd, hq⟩ := g
  obtain ⟨q, hl, hr⟩ := refineMiddle b c hb hc fun i => (hp i).2.1
  let m := fun i j => q i j univ
  have left (i) : Measure.sum (fun j => partMass (a i) (m i j)) = a i := by
    have := (hp i).1
    apply partMass_sum
    rw [(hp i).2.2.1, ← hl, Measure.sum_apply _ MeasurableSet.univ]
  have right (j) : Measure.sum (fun i => partMass (d j) (m i j)) = d j := by
    have := (hq j).2.1
    apply partMass_sum
    rw [← (hq j).2.2.1, ← hr, Measure.sum_apply _ MeasurableSet.univ]
  refine ⟨ι × κ, inferInstance, fun p => partMass (a p.1) (m p.1 p.2),
    fun p => partMass (d p.2) (m p.1 p.2), 2 * (R + S), by positivity, ?_, ?_, ?_⟩
  · rw [← Measure.sum_sum (fun i j => partMass (a i) (m i j))]
    simp only [left, ha]
  · have eq : Measure.sum (fun j => Measure.sum (fun i => partMass (d j) (m i j))) = ξ := by
      simp only [right, hd]
    rw [← eq]
    ext s hs
    simp only [Measure.sum_apply _ hs, ENNReal.tsum_prod']
    exact ENNReal.tsum_comm
  · rintro ⟨i,j⟩
    obtain ⟨fa, fb, e, ⟨u, hu, hu'⟩, _⟩ := hp i
    obtain ⟨fc, fd, e', ⟨v, hv, hv'⟩, _⟩ := hq j
    have l : q i j ≤ b i := (Measure.le_sum (q i) j).trans_eq (hl i)
    have r : q i j ≤ c j := (Measure.le_sum (fun i => q i j) i).trans_eq (hr j)
    have al := partMass_total (a i) ((l univ).trans_eq e.symm)
    have dr := partMass_total (d j) ((r univ).trans_eq e')
    have fm := (l univ).trans_lt (measure_lt_top (b i) univ)
    exact ⟨⟨al.trans_lt fm⟩, ⟨dr.trans_lt fm⟩, al.trans dr.symm,
      ⟨u, partMass_close hR hS hu hu' hv hv' l r⟩, by simp⟩

end

section

variable {n : ℕ} {ι : Type} [Countable ι]

/-- Split each proposed point symmetrically, choosing displacements in a unit
ball to prevent infinitely many masses from accumulating at a single atom. -/
theorem splitPoints [Nontrivial (Point n)] (w : ι → Point n) :
    ∃ t : ι → Point n, (∀ i, ‖t i‖ ≤ 1) ∧ Function.Injective (fun i => w i + t i) ∧
      Function.Injective (fun i => w i - t i) := by
  let r := fun x y : Point n => ∀ i j, w i + x ≠ w j + y
  have : Std.Symm r := ⟨fun _ _ h i j => (h j i).symm⟩
  have aux : ∀ s : Finset (Point n), (∀ x ∈ s, ‖x‖ ≤ 1) →
      ∃ y, ‖y‖ ≤ 1 ∧ ∀ x ∈ s, r x y := by
    intro s _
    let g := fun p : s × ι × ι => w p.2.1 + p.1.val - w p.2.2
    have h : ¬ Metric.ball (0 : Point n) 1 ⊆ range g := by
      intro h
      exact (Metric.measure_ball_pos volume (0 : Point n) one_pos).not_ge
        ((measure_mono h).trans_eq ((countable_range g).measure_zero volume))
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp h
    refine ⟨y, (by simpa using (Metric.mem_ball.mp hy).le), ?_⟩
    intro x hx i j e
    exact hy' ⟨(⟨x, hx⟩, i, j), show w i + x - w j = y by rw [e]; abel⟩
  obtain ⟨f, hf, hp⟩ := exists_seq_of_forall_finset_exists' (fun x : Point n => ‖x‖ ≤ 1) r aux
  obtain ⟨a, ha⟩ := Countable.exists_injective_nat ι
  refine ⟨fun i => f (a i), fun i => hf _, ?_, ?_⟩
  · intro i j e
    by_contra h
    exact hp (ha.ne h) i j e
  · intro i j e
    by_contra h
    exact hp (ha.ne (Ne.symm h)) i j (sub_eq_sub_iff_add_eq_add.mp e)

theorem sigmaAtoms (w : ι → Point n) (m : ι → ℝ≥0∞) (hw : Function.Injective w)
    (hm : ∀ i, m i < ∞) : SigmaFinite (Measure.sum fun i => m i • Measure.dirac (w i)) := by
  classical
  refine Measure.sigmaFinite_of_countable
    ((countable_range (fun i => ({w i} : Set (Point n)))).insert (range w)ᶜ) ?_ ?_
  · rintro s (rfl | ⟨i, rfl⟩)
    · rw [Measure.sum_apply_of_countable]
      have he (i) : (m i • Measure.dirac (w i)) (range w)ᶜ = 0 := by
        have hx : w i ∈ range w := mem_range_self _
        simp [Measure.smul_apply, Measure.dirac_apply, hx]
      simp [he]
    · rw [Measure.sum_apply_of_countable, tsum_eq_single i]
      · simpa [Measure.smul_apply, Measure.dirac_apply] using hm i
      · intro j h
        simp [Measure.smul_apply, hw.ne h]
  · apply eq_univ_of_forall
    intro x
    by_cases h : x ∈ range w
    · obtain ⟨i, rfl⟩ := h
      exact mem_sUnion.mpr ⟨{w i}, Or.inr ⟨i, rfl⟩, rfl⟩
    · exact mem_sUnion.mpr ⟨(range w)ᶜ, Or.inl rfl, h⟩

noncomputable def twinAtom (m : ℝ≥0∞) (w t : Point n) : Mass n :=
  (m / 2) • Measure.dirac (w + t) + (m / 2) • Measure.dirac (w - t)

theorem twinAtom_mass (m : ℝ≥0∞) (w t : Point n) : twinAtom m w t univ = m := by
  simp [twinAtom, ENNReal.add_halves]

theorem twinAtom_close {m : ℝ≥0∞} {R : ℝ} {c w t : Point n} (hw : dist w c ≤ R)
    (ht : ‖t‖ ≤ 1) : ∀ᵐ x ∂twinAtom m w t, dist x c ≤ R + 1 := by
  rw [twinAtom, ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    change dist (w + t) c ≤ R + 1
    rw [dist_eq_norm, add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (dist_eq_norm w c ▸ hw) ht)
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    change dist (w - t) c ≤ R + 1
    rw [dist_eq_norm, sub_right_comm]
    exact (norm_sub_le _ _).trans (add_le_add (dist_eq_norm w c ▸ hw) ht)

theorem twinAtom_moment {m : ℝ≥0∞} (hm : m < ∞) (w t : Point n) :
    (∫ x, x ∂twinAtom m w t) = m.toReal • w := by
  have h : m / 2 ≠ ∞ := (ENNReal.div_lt_top hm.ne (by norm_num : (2 : ℝ≥0∞) ≠ 0)).ne
  have hi (v : Point n) : Integrable (fun x => x) ((m / 2) • Measure.dirac v) :=
    (integrable_dirac (by simp)).smul_measure h
  rw [twinAtom, integral_add_measure (hi _) (hi _)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  module

theorem sigmaTwins (w t : ι → Point n) (m : ι → ℝ≥0∞)
    (hp : Function.Injective (fun i => w i + t i))
    (hn : Function.Injective (fun i => w i - t i)) (hm : ∀ i, m i < ∞) :
    SigmaFinite (Measure.sum fun i => twinAtom (m i) (w i) (t i)) := by
  have h (i) : m i / 2 < ∞ := ENNReal.div_lt_top (hm i).ne (by norm_num)
  have := sigmaAtoms _ _ hp h
  have := sigmaAtoms _ _ hn h
  unfold twinAtom
  rw [← Measure.sum_add_sum]
  infer_instance

end

section

variable {n : ℕ} {p q : Mass n} {R : ℝ} {c : Point n}

theorem intPacket [IsFiniteMeasure p] (h : ∀ᵐ x ∂p, dist x c ≤ R) :
    Integrable (fun x => x) p := by
  refine (integrable_const (μ := p) (R + ‖c‖)).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [h] with x hx
  change ‖x‖ ≤ R + ‖c‖
  simpa using (dist_triangle x c 0).trans (add_le_add_left hx (dist c 0))

theorem packetBound [IsFiniteMeasure p] (h : ∀ᵐ x ∂p, dist x c ≤ R) :
    ‖(∫ x, x ∂p) - (p univ).toReal • c‖ ≤ R * (p univ).toReal := by
  have e : ∀ᵐ x ∂p, ‖x - c‖ ≤ R := by simpa only [dist_eq_norm] using h
  have g := norm_integral_le_of_norm_le_const (f := fun x => x - c) e
  rw [integral_sub (intPacket h) (integrable_const c), integral_const, measureReal_def] at g
  exact g

/-- Twice the first moment of the source minus the target moment is
realized by a mass at distance at most three times the radius. -/
theorem pointForPacket [IsFiniteMeasure p] [IsFiniteMeasure q]
    (hR : 0 < R) (e : p univ = q univ) (hp : ∀ᵐ x ∂p, dist x c ≤ R)
    (hq : ∀ᵐ x ∂q, dist x c ≤ R) :
    ∃ w, dist w c ≤ 3 * R ∧
      (∫ x, x ∂p) + (∫ x, x ∂p) = (∫ x, x ∂q) + (p univ).toReal • w := by
  by_cases hz : p univ = 0
  · have hp0 := Measure.measure_univ_eq_zero.mp hz
    have hq0 := Measure.measure_univ_eq_zero.mp (e.symm.trans hz)
    exact ⟨c, by simp; positivity, by simp [hp0, hq0]⟩
  let m := (p univ).toReal
  let P := ∫ x, x ∂p
  let Q := ∫ x, x ∂q
  have hm : 0 < m := ENNReal.toReal_pos hz (measure_ne_top _ _)
  let w := m⁻¹ • (P + P - Q)
  have hw : m • w = P + P - Q := smul_inv_smul₀ hm.ne' _
  refine ⟨w, ?_, ?_⟩
  · have ha : ‖P - m • c‖ ≤ R * m := packetBound hp
    have hb : ‖Q - m • c‖ ≤ R * m := by
      simpa only [← e] using packetBound hq
    rw [dist_eq_norm]
    apply le_of_mul_le_mul_left _ hm
    calc
      m * ‖w - c‖ = ‖m • (w - c)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm]
      _ = ‖(P - m • c) + (P - m • c) - (Q - m • c)‖ := by
        rw [smul_sub, hw]; congr 1; abel
      _ ≤ ‖(P - m • c) + (P - m • c)‖ + ‖Q - m • c‖ := norm_sub_le _ _
      _ ≤ (R * m + R * m) + R * m :=
        add_le_add ((norm_add_le _ _).trans (add_le_add ha ha)) hb
      _ = m * (3 * R) := by ring
  · change P + P = Q + m • w
    rw [hw]; abel

theorem correctPacket [IsFiniteMeasure p] [IsFiniteMeasure q]
    {t w : Point n} (hR : 0 < R) (e : p univ = q univ)
    (hp : ∀ᵐ x ∂p, dist x c ≤ R) (hq : ∀ᵐ x ∂q, dist x c ≤ R)
    (hw : dist w c ≤ 3 * R) (ht : ‖t‖ ≤ 1)
    (hg : (∫ x, x ∂p) + (∫ x, x ∂p) = (∫ x, x ∂q) + (p univ).toReal • w) :
    let a := twinAtom (p univ) w t
    IsFiniteMeasure (p + p) ∧ IsFiniteMeasure (q + a) ∧
      (p + p) univ = (q + a) univ ∧
      (∃ z, (∀ᵐ x ∂p + p, dist x z ≤ 3 * R + 1) ∧
        (∀ᵐ x ∂q + a, dist x z ≤ 3 * R + 1)) ∧
      (∫ x, x ∂(p + p)) = ∫ x, x ∂(q + a) := by
  let a := twinAtom (p univ) w t
  have ha : a univ = p univ := twinAtom_mass _ _ _
  have : IsFiniteMeasure a := ⟨ha.trans_lt (measure_lt_top _ _)⟩
  have hc : ∀ᵐ x ∂a, dist x c ≤ 3 * R + 1 := twinAtom_close hw ht
  have hp' : ∀ᵐ x ∂p, dist x c ≤ 3 * R + 1 := hp.mono fun x h => by linarith
  have hq' : ∀ᵐ x ∂q, dist x c ≤ 3 * R + 1 := hq.mono fun x h => by linarith
  refine ⟨inferInstance, inferInstance, ?_, ⟨c, ae_add_measure_iff.mpr ⟨hp', hp'⟩,
    ae_add_measure_iff.mpr ⟨hq', hc⟩⟩, ?_⟩
  · rw [Measure.add_apply, Measure.add_apply, ha, e]
  · rw [integral_add_measure (intPacket hp) (intPacket hp),
      integral_add_measure (intPacket hq) (intPacket hc), hg]
    exact congrArg _ (twinAtom_moment (measure_lt_top _ _) w t).symm

/-- Supply two copies of the source. A symmetric pair of correction atoms
in each output packet restores its first moment. -/
theorem Transport.correct (h : Transport false p q) [SigmaFinite q] :
    ∃ a : Mass n, SigmaFinite a ∧ Balanced (p + p) (q + a) := by
  rcases subsingleton_or_nontrivial (Point n) with h0 | h1
  · have g : Transport true p q := by
      obtain ⟨ι, hi, a, b, R, hR, ha, hb, hp⟩ := h
      refine ⟨ι, hi, a, b, R, hR, ha, hb, fun i => ?_⟩
      exact ⟨(hp i).1, (hp i).2.1, (hp i).2.2.1, (hp i).2.2.2.1,
        fun _ => Subsingleton.elim _ _⟩
    exact ⟨q, inferInstance, balanced_iff.mpr (g.add g)⟩
  obtain ⟨ι, hi, a, b, R, hR, ha, hb, hp⟩ := h
  choose z hz hz' using fun i => (hp i).2.2.2.1
  have fa (i) := (hp i).1
  have fb (i) := (hp i).2.1
  choose w hw hg using fun i => pointForPacket hR (hp i).2.2.1 (hz i) (hz' i)
  obtain ⟨t, ht, hplus, hminus⟩ := splitPoints w
  let u := fun i => twinAtom (a i univ) (w i) (t i)
  refine ⟨Measure.sum u, sigmaTwins w t _ hplus hminus (fun i => measure_lt_top _ _),
    ι, hi, fun i => a i + a i, fun i => b i + u i, 3 * R + 1, by positivity,
    by rw [← Measure.sum_add_sum, ha], by rw [← Measure.sum_add_sum, hb], fun i => ?_⟩
  exact correctPacket hR (hp i).2.2.1 (hz i) (hz' i) (hw i) (ht i) (hg i)

end

section

variable {n : ℕ} {μ ν ξ : Mass n}

/-- Add together the balanced steps of a chain. The common measure δ is
the sum of its interior states. Ignoring moments, either endpoint can also
supply all the states simultaneously, using one copy per state. -/
theorem chainData (h : TransGen Step μ ν) :
    SigmaFinite μ ∧ SigmaFinite ν ∧ Transport false μ ν ∧
      ∃ (N : ℕ) (δ : Mass n), 0 < N ∧ SigmaFinite δ ∧
        Transport true (μ + δ) (ν + δ) ∧
        Transport false (N • μ) (μ + ν + δ) ∧
        Transport false (N • ν) (μ + ν + δ) := by
  induction h with
  | @single y h =>
    obtain ⟨fx, fy, e⟩ := h
    refine ⟨fx, fy, e.forget, 2, 0, by decide, inferInstance, ?_, ?_, ?_⟩
    · simpa only [add_zero] using balanced_iff.mp e
    · rw [two_smul, add_zero]
      exact (Transport.refl μ).add e.forget
    · rw [two_smul, add_zero]
      exact e.forget.symm.add (Transport.refl y)
  | @tail y z _ h ih =>
    obtain ⟨fx, fy, f, N, δ, hn, fd, e, a, b⟩ := ih
    obtain ⟨_, fz, g⟩ := h
    have t := f.compose g.forget
    refine ⟨fx, fz, t, N + 1, δ + y, by omega, inferInstance, ?_, ?_, ?_⟩
    · rw [← add_assoc, show z + (δ + y) = y + δ + z by ac_rfl]
      exact e.add (balanced_iff.mp g)
    · rw [succ_nsmul, show μ + z + (δ + y) = μ + y + δ + z by ac_rfl]
      exact a.add t
    · have := sigmaTimes y N
      rw [succ_nsmul, show μ + z + (δ + y) = μ + y + δ + z by ac_rfl]
      exact ((g.forget.symm.times N).compose b).add (Transport.refl z)

theorem chainCertificate (h : TransGen Step μ ν) : Certificate μ ν := by
  obtain ⟨fx, fy, _, N, δ, hn, fd, e, a, b⟩ := chainData h
  obtain ⟨u, fu, hu⟩ := a.correct
  obtain ⟨v, fv, hv⟩ := b.correct
  exact ⟨N + N, δ, u, v, by omega, fd, fu, fv, balanced_iff.mpr e,
    by rw [add_smul]; exact hu, by rw [add_smul]; exact hv⟩

theorem oneStep (h : Transport true μ ν) [SigmaFinite μ] [SigmaFinite ν] :
    TransGen Step μ ν :=
  .single ⟨inferInstance, inferInstance, balanced_iff.mpr h⟩

theorem scaleChain (h : TransGen Step μ ν) (r : ℝ≥0) :
    TransGen Step (r • μ) (r • ν) := by
  refine TransGen.lift (p := Step) (fun x : Mass n => r • x) ?_ μ ν h
  rintro a b ⟨fa, fb, e⟩
  exact ⟨inferInstance, inferInstance, balanced_iff.mpr ((balanced_iff.mp e).scale r)⟩

theorem addChain (h : TransGen Step μ ν) (ξ : Mass n) [SigmaFinite ξ] :
    TransGen Step (μ + ξ) (ν + ξ) := by
  refine TransGen.lift (p := Step) (fun x : Mass n => x + ξ) ?_ μ ν h
  rintro a b ⟨fa, fb, e⟩
  exact ⟨inferInstance, inferInstance,
    balanced_iff.mpr ((balanced_iff.mp e).add (Transport.refl ξ))⟩

end

section

variable {n : ℕ} {μ ν ξ : Mass n}

/-- Exchange the leftovers a and b against a fixed common reserve. The
source and target decompositions in the certificate are used in opposite
directions and added to N copies of its first decomposition. -/
theorem exchange {N : ℕ} {δ a b : Mass n}
    (e : Transport true (μ + δ) (ν + δ))
    (p : Transport true (N • μ) (μ + ν + δ + a))
    (q : Transport true (N • ν) (μ + ν + δ + b)) :
    Transport true ((N + 1) • (μ + ν + δ) + a) ((N + 1) • (μ + ν + δ) + b) := by
  have h := (p.symm.add (e.times N)).add q
  simp only [succ_nsmul, smul_add] at h ⊢
  convert h using 1 <;> abel

/-- Reuse the same reserve m times, exchanging all copies one at a time. -/
theorem exchangeCopies {Z a b : Mass n} [SigmaFinite Z] [SigmaFinite a] [SigmaFinite b]
    (h : Transport true (Z + a) (Z + b)) (m : ℕ) : TransGen Step (Z + m • a) (Z + m • b) := by
  have aux (k : ℕ) (hk : k ≤ m) :
      TransGen Step (Z + m • a) (Z + (m - k) • a + k • b) := by
    induction k with
    | zero =>
      have := sigmaTimes a m
      simp only [Nat.sub_zero, zero_smul, add_zero]
      exact oneStep (Transport.refl _)
    | succ k ih =>
      have := sigmaTimes a (m - (k + 1))
      have := sigmaTimes b k
      have e := h.add (Transport.refl ((m - (k + 1)) • a + k • b))
      refine (ih (by omega)).tail ?_
      have z : m - k = (m - (k + 1)) + 1 := by omega
      rw [z, succ_nsmul, succ_nsmul,
        show Z + ((m - (k + 1)) • a + a) + k • b =
          Z + a + ((m - (k + 1)) • a + k • b) by ac_rfl,
        show Z + (m - (k + 1)) • a + (k • b + b) =
          Z + b + ((m - (k + 1)) • a + k • b) by ac_rfl]
      exact ⟨inferInstance, inferInstance, balanced_iff.mpr e⟩
  simpa only [Nat.sub_self, zero_smul, add_zero] using aux m le_rfl

theorem unscaleChain {m : ℕ} (hm : 0 < m) (h : TransGen Step (m • μ) (m • ν)) :
    TransGen Step μ ν := by
  have hp : (m : ℝ≥0) ≠ 0 := by positivity
  have e := scaleChain h (m : ℝ≥0)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℝ≥0, ← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul, smul_smul,
    inv_mul_cancel₀ hp, one_smul, one_smul] at e

theorem certificateChain [SigmaFinite μ] [SigmaFinite ν] (h : Certificate μ ν) :
    TransGen Step μ ν := by
  obtain ⟨N, δ, a, b, hn, fd, fa, fb, g, p, q⟩ := h
  have t := exchange (balanced_iff.mp g) (balanced_iff.mp p) (balanced_iff.mp q)
  have := sigmaTimes (μ + ν + δ) (N + 1)
  have e := exchangeCopies t (N + 1)
  rw [← smul_add, ← smul_add] at e
  have := sigmaTimes μ N
  have := sigmaTimes ν N
  have := sigmaTimes (N • μ) (N + 1)
  have := sigmaTimes (N • ν) (N + 1)
  have := sigmaTimes (μ + ν + δ + a) (N + 1)
  have := sigmaTimes (μ + ν + δ + b) (N + 1)
  have u := oneStep ((balanced_iff.mp p).times (N + 1))
  have v := oneStep ((balanced_iff.mp q).symm.times (N + 1))
  exact unscaleChain hn (unscaleChain (Nat.succ_pos N) ((u.trans e).trans v))

end

section

variable {n : ℕ} {μ ν ξ : Mass n} {ε : ℝ≥0∞}

theorem smallFinite {a : Mass n} (h : a univ < ε) : IsFiniteMeasure a :=
  ⟨h.trans_le le_top⟩

theorem joinSmall {a b : Mass n} (ha : a univ < ε / 2) (hb : b univ < ε / 2) :
    (a + b) univ < ε := by
  rw [Measure.add_apply]
  exact (ENNReal.add_lt_add ha hb).trans_eq (ENNReal.add_halves ε)

/-- Move from arbitrary TV perturbations to positive additions, by
carrying the negative parts of both perturbations along the chain. -/
theorem closedTest (h : ClosedTransport μ ν) : Test μ ν := by
  intro ε hε
  obtain ⟨x, y, ⟨a, b, p, hab⟩, ⟨c, d, q, hcd⟩, e⟩ := h (ε / 2) (ENNReal.half_pos hε.ne')
  have ha := (le_self_add : a univ ≤ a univ + b univ).trans_lt hab
  have hb := (le_add_self : b univ ≤ a univ + b univ).trans_lt hab
  have hc := (le_self_add : c univ ≤ c univ + d univ).trans_lt hcd
  have hd := (le_add_self : d univ ≤ c univ + d univ).trans_lt hcd
  have := smallFinite hb
  have := smallFinite hd
  refine ⟨a + d, c + b, joinSmall ha hd, joinSmall hc hb, chainCertificate ?_⟩
  rw [← add_assoc, p, ← add_assoc ν, q, add_assoc, add_assoc, add_comm d b]
  exact addChain e (b + d)

theorem testClosed [SigmaFinite μ] [SigmaFinite ν] (h : Test μ ν) : ClosedTransport μ ν := by
  intro ε hε
  obtain ⟨a, b, ha, hb, e⟩ := h ε hε
  have := smallFinite ha
  have := smallFinite hb
  exact ⟨μ + a, ν + b, ⟨a, 0, by simp, by simpa using ha⟩,
    ⟨b, 0, by simp, by simpa using hb⟩, certificateChain e⟩

/-- Equalize the two perturbed middle states by carrying the other
perturbation along each chain, then concatenate. -/
theorem testTrans [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ]
    (h : Test μ ν) (g : Test ν ξ) : Test μ ξ := by
  intro ε hε
  obtain ⟨a, b, ha, hb, e⟩ := h (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨c, d, hc, hd, f⟩ := g (ε / 2) (ENNReal.half_pos hε.ne')
  have := smallFinite ha
  have := smallFinite hb
  have := smallFinite hc
  have := smallFinite hd
  have u := addChain (certificateChain e) c
  have v := addChain (certificateChain f) b
  rw [add_right_comm ν] at v
  refine ⟨a + c, d + b, joinSmall ha hc, joinSmall hd hb, chainCertificate ?_⟩
  rw [← add_assoc, ← add_assoc]
  exact u.trans v

end

end OMA.S_mo_201745

open OMA.S_mo_201745

theorem OMA.solution : type_of% @OMA.S_mo_201745.main := by
  intro n μ ν fμ fν
  exact ⟨⟨closedTest, testClosed⟩,
    fun ξ fξ h g => testClosed (testTrans (closedTest h) (closedTest g))⟩
