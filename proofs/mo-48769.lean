import OMAStatements.S_mo_48769

/-!
# A twisted band attached to a disk

Source: https://mathoverflow.net/questions/48769
Credit: @asieke. See the related chart formulation by @xstreck1 in PR #222138.
Petya's comment on the question suggests a normal bundle obstruction
in small codimension. Here a prescribed line along a circle gives an
obstruction in all codimensions, with the dimension fixed at three.

In coordinates (z,w,b) in two complex planes and extra real dimensions,
take the bounded part of w = z conjugate(w), b = 0. Off the unit circle
this is just a disk. At z = a² for a unit complex number a it contains
the segment w = ta. Locally one can divide the second coordinate by
a nonvanishing complex frame and take its imaginary part to vanish.

If there were a global smooth three-fold, the tangent spaces along
the disk would contain its horizontal two-plane and one more line.
We construct a continuous unit vector on these vertical lines by
projecting successively along finitely many radial steps. Going once
around the circle reverses the prescribed direction. This is a direct
elementary obstruction, with no orientability assumption on the
hypothetical containing manifold.
-/

open Filter Topology Set Module
open scoped Real ComplexConjugate ContDiff
open OMA.S_mo_48769
noncomputable section
namespace TwistedBand

variable {n N : ℕ} {z w a : ℂ} {t r : ℝ}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Three (S : Set E) : Prop :=
  ∀ x ∈ S, ∃ (e : OpenPartialHomeomorph E E) (V : Submodule ℝ E),
    x ∈ e.source ∧ finrank ℝ V = 3 ∧
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
    ∀ y ∈ e.source, (y ∈ S ↔ e y ∈ V)

def LocallyThree (K : Set E) : Prop :=
  ∀ x ∈ K, ∃ U S : Set E, IsOpen U ∧ x ∈ U ∧ Three S ∧ K ∩ U ⊆ S

def rechart (L : E ≃L[ℝ] F) (e : OpenPartialHomeomorph F F) : OpenPartialHomeomorph E E :=
  (L.toHomeomorph.toOpenPartialHomeomorph.trans e).trans
    L.symm.toHomeomorph.toOpenPartialHomeomorph

lemma rechart_source (L : E ≃L[ℝ] F) (e : OpenPartialHomeomorph F F) (x : E) :
    x ∈ (rechart L e).source ↔ L x ∈ e.source := by
  simp [rechart]

lemma rechart_target (L : E ≃L[ℝ] F) (e : OpenPartialHomeomorph F F) (x : E) :
    x ∈ (rechart L e).target ↔ L x ∈ e.target := by
  simp [rechart]

lemma rechart_smooth (L : E ≃L[ℝ] F) (e : OpenPartialHomeomorph F F)
    (he : ContDiffOn ℝ ∞ e e.source) :
    ContDiffOn ℝ ∞ (rechart L e) (rechart L e).source :=
  L.symm.contDiff.comp_contDiffOn (he.comp L.contDiff.contDiffOn
    (fun x h => (rechart_source L e x).mp h))

lemma rechart_smooth_inv (L : E ≃L[ℝ] F) (e : OpenPartialHomeomorph F F)
    (he : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (rechart L e).symm (rechart L e).target :=
  L.symm.contDiff.comp_contDiffOn (he.comp L.contDiff.contDiffOn
    (fun x h => (rechart_target L e x).mp h))

lemma transfer {S : Set F} (L : E ≃L[ℝ] F) (h : Three S) : Three (L ⁻¹' S) := by
  intro x hx
  obtain ⟨e, V, he, hv, hs, ht, hc⟩ := h (L x) hx
  let A : F →ₗ[ℝ] E := L.symm.toLinearEquiv.toLinearMap
  have hi : Function.Injective A := L.symm.injective
  refine ⟨rechart L e, V.map A, (rechart_source L e _).mpr he,
    (Submodule.equivMapOfInjective A hi V).finrank_eq.symm.trans hv,
    rechart_smooth L e hs, rechart_smooth_inv L e ht, ?_⟩
  intro y hy
  change L y ∈ S ↔ A (e (L y)) ∈ V.map A
  rw [hc _ ((rechart_source L e y).mp hy)]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, eq⟩ => hi eq ▸ h⟩

lemma local_transfer {S : Set F} (L : E ≃L[ℝ] F) (h : LocallyThree S) :
    LocallyThree (L ⁻¹' S) := by
  intro x hx
  obtain ⟨U, T, ho, hu, ht, hi⟩ := h (L x) hx
  exact ⟨L ⁻¹' U, L ⁻¹' T, ho.preimage L.continuous, hu, transfer L ht, fun y hy => hi hy⟩

abbrev Vert (n : ℕ) := ℂ × (Fin n → ℝ)
abbrev Space (n : ℕ) := ℂ × Vert n

def band (n : ℕ) : Set (Space n) :=
  {p | ‖p.1‖ ≤ 2 ∧ ‖p.2.1‖ ≤ 1 ∧ p.2.1 = p.1 * conj p.2.1 ∧ p.2.2 = 0}

def disk : Set ℂ := Metric.closedBall 0 1

lemma in_disk : z ∈ disk ↔ ‖z‖ ≤ 1 := by simp [disk]

lemma floor_mem (n : ℕ) (hz : ‖z‖ ≤ 2) : (z, (0 : Vert n)) ∈ band n := by
  simp [band, hz]

lemma edge_mem (n : ℕ) (ha : ‖a‖ = 1) (ht : |t| ≤ 1) :
    (a^2, ((t : ℂ)*a, (0 : Fin n → ℝ))) ∈ band n := by
  have he : a * conj a = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; simp
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp [norm_pow, ha]
  · simpa [norm_mul, ha] using ht
  · simp only [map_mul, Complex.conj_ofReal]
    linear_combination -((t : ℂ)*a) * he

lemma edge_disk (ha : ‖a‖ = 1) : a^2 ∈ disk := by simp [in_disk, norm_pow, ha]

def frame (a z : ℂ) : ℂ := a + z * conj a

lemma some_frame (z : ℂ) : ∃ a, frame a z ≠ 0 := by
  by_cases h : frame 1 z = 0
  · have he : z = -1 := by
      simp only [frame, map_one, mul_one] at h
      linear_combination h
    exact ⟨Complex.I, by rw [he]; simp [frame, ← two_mul, Complex.I_ne_zero]⟩
  exact ⟨1, h⟩

lemma real_frame (hw : w = z * conj w) (hf : frame a z ≠ 0) :
    conj (w / frame a z) = w / frame a z := by
  have hc : conj w = conj z * w := by
    simpa only [map_mul, starRingEnd_self_apply] using congrArg (starRingEnd ℂ) hw
  rw [map_div₀, div_eq_div_iff ((map_ne_zero _).mpr hf) hf]
  unfold frame
  rw [map_add, map_mul, starRingEnd_self_apply]
  linear_combination a * hc - conj a * hw

def patch (n : ℕ) (a : ℂ) : Set (Space n) := {p | frame a p.1 ≠ 0}

lemma patch_open (n : ℕ) (a : ℂ) : IsOpen (patch n a) := by
  exact isOpen_ne_fun (show Continuous (fun p : Space n => frame a p.1) by
    unfold frame; fun_prop) continuous_const

def flatten (a : ℂ) (p : Space n) : Space n := (p.1, p.2.1 / frame a p.1, p.2.2)
def unflatten (a : ℂ) (p : Space n) : Space n := (p.1, p.2.1 * frame a p.1, p.2.2)

lemma flat_smooth (n : ℕ) (a : ℂ) : ContDiffOn ℝ ∞ (flatten a) (patch n a) := by
  unfold flatten
  simp only [div_eq_mul_inv]
  have h : ∀ p ∈ patch n a, frame a p.1 ≠ 0 := fun _ hp => hp
  have hg : ContDiffOn ℝ ∞ (fun p : Space n => frame a p.1) (patch n a) := by
    unfold frame
    fun_prop
  fun_prop (disch := exact h)

lemma unflat_smooth (n : ℕ) (a : ℂ) : ContDiffOn ℝ ∞ (unflatten a) (patch n a) := by
  unfold unflatten frame
  fun_prop

def sheetChart (n : ℕ) (a : ℂ) : OpenPartialHomeomorph (Space n) (Space n) where
  toFun := flatten a
  invFun := unflatten a
  source := patch n a
  target := patch n a
  map_source' := fun _ hp => hp
  map_target' := fun _ hp => hp
  left_inv' p hp := by
    change frame a p.1 ≠ 0 at hp
    simp [flatten, unflatten, div_mul_cancel₀ _ hp]
  right_inv' p hp := by
    change frame a p.1 ≠ 0 at hp
    simp [flatten, unflatten, mul_div_cancel_right₀ _ hp]
  continuousOn_toFun := (flat_smooth n a).continuousOn
  continuousOn_invFun := (unflat_smooth n a).continuousOn
  open_source := patch_open n a
  open_target := patch_open n a

def include3 (n : ℕ) : (ℂ × ℝ) →ₗ[ℝ] Space n where
  toFun p := (p.1, (p.2 : ℂ), 0)
  map_add' p q := by simp
  map_smul' r p := by simp [Complex.real_smul]

lemma include3_injective (n : ℕ) : Function.Injective (include3 n) := by
  rintro ⟨z, x⟩ ⟨w, y⟩ he
  simp [include3] at he
  exact Prod.ext he.1 he.2

lemma rank3 (n : ℕ) : finrank ℝ (LinearMap.range (include3 n)) = 3 := by
  rw [LinearMap.finrank_range_of_inj (include3_injective n), Module.finrank_prod,
    Complex.finrank_real_complex, Module.finrank_self]

lemma flat_in {p : Space n} (hp : p ∈ band n) (he : p ∈ patch n a) :
    flatten a p ∈ LinearMap.range (include3 n) := by
  have hq := Complex.conj_eq_iff_re.mp (real_frame hp.2.2.1 (show frame a p.1 ≠ 0 from he))
  refine ⟨(p.1, (p.2.1 / frame a p.1).re), ?_⟩
  change (p.1, (((p.2.1 / frame a p.1).re : ℝ) : ℂ), (0 : Fin n → ℝ)) = _
  rw [hq]
  exact Prod.ext rfl (Prod.ext rfl hp.2.2.2.symm)

lemma band_local (n : ℕ) : LocallyThree (band n) := by
  intro p _
  obtain ⟨a, ha⟩ := some_frame p.1
  let S : Set (Space n) := {q | q ∈ patch n a ∧ flatten a q ∈ LinearMap.range (include3 n)}
  refine ⟨patch n a, S, patch_open n a, ha, ?_, fun _ h => ⟨h.2, flat_in h.1 h.2⟩⟩
  intro q hq
  refine ⟨sheetChart n a, _, hq.1, rank3 n, flat_smooth n a, unflat_smooth n a, ?_⟩
  exact fun y hy => ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩

lemma band_compact (n : ℕ) : IsCompact (band n) := by
  have hc : IsClosed (band n) := by
    unfold band
    simp only [Set.ofPred_and]
    refine (isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) continuous_const)))
  apply (isCompact_closedBall (0 : Space n) 2).of_isClosed_subset hc
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def,
    hp.2.2.2, norm_zero]
  exact max_le hp.1 (max_le (hp.2.1.trans (by norm_num)) (by norm_num))

def velocity (S : Set E) (p : E) : Set E :=
  {v | ∃ γ : ℝ → E, γ 0 = p ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, γ t ∈ S}

lemma linear_curve (p v : E) : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p

lemma derivative_mem [FiniteDimensional ℝ E] {γ : ℝ → E} {v : E}
    {V : Submodule ℝ E} (hd : HasDerivAt γ v 0) (he : ∀ᶠ t in 𝓝 0, γ t ∈ V) : v ∈ V := by
  apply V.closed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.mp hd)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  rw [zero_add]
  exact V.smul_mem _ (V.sub_mem ht he.self_of_nhds)

structure SmoothPatch (S : Set E) (e : OpenPartialHomeomorph E E) (V : Submodule ℝ E) : Prop where
  rank : finrank ℝ V = 3
  forward : ContDiffOn ℝ ∞ e e.source
  backward : ContDiffOn ℝ ∞ e.symm e.target
  chart : ∀ q ∈ e.source, q ∈ S ↔ e q ∈ V

lemma patch_at {S : Set E} (hs : Three S) {x : E} (hx : x ∈ S) :
    ∃ (e : OpenPartialHomeomorph E E) (V : Submodule ℝ E), x ∈ e.source ∧ SmoothPatch S e V := by
  obtain ⟨e, V, he, hr, hf, hb, hc⟩ := hs x hx
  exact ⟨e, V, he, hr, hf, hb, hc⟩

lemma inverse_linear {e : OpenPartialHomeomorph E E} {p : E}
    (hf : ContDiffOn ℝ ∞ e e.source) (hb : ContDiffOn ℝ ∞ e.symm e.target)
    (hp : p ∈ e.source) (v : E) :
    fderiv ℝ e.symm (e p) (fderiv ℝ e p v) = v := by
  have hd := (hf.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hd' := (hb.contDiffAt (e.open_target.mem_nhds (e.map_source hp))).differentiableAt
    (by simp)
  have he : e.symm ∘ e =ᶠ[𝓝 p] id := e.eventually_left_inverse hp
  have h := (hd'.hasFDerivAt.comp p hd.hasFDerivAt).congr_of_eventuallyEq he.symm
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) v

def chartSubspace (e : OpenPartialHomeomorph E E) (V : Submodule ℝ E) (p : E) :
    Submodule ℝ E := V.map (fderiv ℝ e.symm (e p)).toLinearMap

lemma tangent_rank {S : Set E} {e : OpenPartialHomeomorph E E} {V : Submodule ℝ E}
    (h : SmoothPatch S e V) {p : E} (hp : p ∈ e.source) :
    finrank ℝ (chartSubspace e V p) = 3 := by
  have he (v : E) : fderiv ℝ e p (fderiv ℝ e.symm (e p) v) = v := by
    have ht := inverse_linear (e := e.symm) h.backward h.forward (e.map_source hp) v
    rw [e.symm_symm, e.left_inv hp] at ht
    exact ht
  have hi : Function.Injective (fderiv ℝ e.symm (e p)).toLinearMap :=
    (show Function.LeftInverse (fderiv ℝ e p) (fderiv ℝ e.symm (e p)) from he).injective
  exact (Submodule.equivMapOfInjective _ hi V).finrank_eq.symm.trans h.rank

lemma velocity_sub [FiniteDimensional ℝ E] {S : Set E} {e : OpenPartialHomeomorph E E}
    {V : Submodule ℝ E} (h : SmoothPatch S e V) {p : E} (hp : p ∈ e.source) :
    velocity S p ⊆ chartSubspace e V p := by
  rintro v ⟨γ, rfl, hd, hm⟩
  have he := (h.forward.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hg := he.hasFDerivAt.comp_hasDerivAt 0 hd
  refine ⟨_, derivative_mem hg ?_, inverse_linear h.forward h.backward hp v⟩
  filter_upwards [hm, hd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp)] with t ht ht'
  exact (h.chart _ ht').mp ht

lemma lift_velocity {S : Set E} {e : OpenPartialHomeomorph E E} {V : Submodule ℝ E}
    (h : SmoothPatch S e V) {p : E} (hp : p ∈ e.source) (hs : p ∈ S) :
    (chartSubspace e V p : Set E) ⊆ velocity S p := by
  rintro v ⟨w, hw, rfl⟩
  let γ (t : ℝ) := e p + t • w
  have h0 : γ 0 = e p := by simp [γ]
  have hd : HasDerivAt γ w 0 := linear_curve _ _
  have ht := e.map_source hp
  have hb := (h.backward.contDiffAt (e.open_target.mem_nhds ht)).differentiableAt (by simp)
  refine ⟨e.symm ∘ γ, by rw [Function.comp_apply, h0, e.left_inv hp],
    hb.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h0.symm, ?_⟩
  have hγ : ∀ᶠ t in 𝓝 0, γ t ∈ e.target :=
    hd.continuousAt.preimage_mem_nhds (h0.symm ▸ e.open_target.mem_nhds ht)
  filter_upwards [hγ] with t ht'
  rw [Function.comp_apply, h.chart _ (e.map_target ht'), e.right_inv ht']
  exact V.add_mem ((h.chart p hp).mp hs) (V.smul_mem t hw)

lemma tangent_eq [FiniteDimensional ℝ E] {S : Set E} {e : OpenPartialHomeomorph E E}
    {V : Submodule ℝ E} (h : SmoothPatch S e V) {p : E} (hp : p ∈ e.source) (hs : p ∈ S) :
    velocity S p = (chartSubspace e V p : Set E) :=
  Set.Subset.antisymm (velocity_sub h hp) (lift_velocity h hp hs)

def vertical (T : Submodule ℝ (Space n)) : Submodule ℝ (Vert n) :=
  T.comap (LinearMap.inr ℝ ℂ (Vert n))

lemma vertical_mem {T : Submodule ℝ (Space n)} {p : Space n}
    (hh : ∀ z : ℂ, (z, 0) ∈ T) (hp : p ∈ T) : p.2 ∈ vertical T := by
  change ((0:ℂ), p.2) ∈ T
  obtain ⟨u, v⟩ := p
  simpa using T.sub_mem hp (hh u)

def splitT (T : Submodule ℝ (Space n)) (hh : ∀ z : ℂ, (z, 0) ∈ T) :
    (ℂ × vertical T) ≃ₗ[ℝ] T where
  toFun p := ⟨(p.1, p.2.1), by
    have h : ((0:ℂ), p.2.1) ∈ T := p.2.2
    simpa using T.add_mem (hh p.1) h⟩
  invFun p := (p.1.1, ⟨p.1.2, vertical_mem hh p.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma vertical_rank {T : Submodule ℝ (Space n)} (hh : ∀ z : ℂ, (z, 0) ∈ T)
    (ht : finrank ℝ T = 3) : finrank ℝ (vertical T) = 1 := by
  have he := (splitT T hh).finrank_eq
  rw [finrank_prod, Complex.finrank_real_complex, ht] at he
  omega

lemma vertical_span {T : Submodule ℝ (Space n)} (hh : ∀ z : ℂ, (z, 0) ∈ T)
    (ht : finrank ℝ T = 3) {v w : Vert n} (hv : v ∈ vertical T) (hn : v ≠ 0)
    (hw : w ∈ vertical T) : ∃ c : ℝ, c • v = w := by
  have he := (finrank_eq_one_iff_of_nonzero (⟨v, hv⟩ : vertical T)
    (fun h => hn (congrArg Subtype.val h))).mp (vertical_rank hh ht)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show
    (⟨w, hw⟩ : vertical T) ∈ Submodule.span ℝ {(⟨v, hv⟩ : vertical T)} by rw [he]; trivial)
  exact ⟨c, congrArg Subtype.val hc⟩

def foot (n : ℕ) (z : ℂ) : Space n := (z, 0)

def line (S : Set (Space n)) (z : ℂ) : Set (Vert n) :=
  {v | ((0:ℂ), v) ∈ velocity S (foot n z)}

lemma foot_mem {S : Set (Space n)} (hk : band n ⊆ S) (hz : z ∈ disk) :
    foot n z ∈ S :=
  hk (floor_mem n ((in_disk.mp hz).trans (by norm_num)))

lemma horizontal {S : Set (Space n)} (hk : band n ⊆ S) (hz : z ∈ disk) (v : ℂ) :
    (v, (0 : Vert n)) ∈ velocity S (foot n z) := by
  refine ⟨fun t : ℝ => foot n z + t • (v, (0 : Vert n)), by simp, linear_curve _ _, ?_⟩
  have hc : Continuous (fun t : ℝ => ‖z + t • v‖) := by fun_prop
  have hh : ‖z + (0:ℝ) • v‖ < 2 := by
    simpa using (in_disk.mp hz).trans_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hh)] with t ht
  simpa [foot] using hk (floor_mem n (le_of_lt ht))

lemma prescribed {S : Set (Space n)} (hk : band n ⊆ S) (ha : ‖a‖ = 1) :
    (a, (0 : Fin n → ℝ)) ∈ line S (a^2) := by
  refine ⟨fun t : ℝ => foot n (a^2) + t • ((0:ℂ), (a, (0 : Fin n → ℝ))),
    by simp, linear_curve _ _, ?_⟩
  filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with t ht
  simpa [foot, Complex.real_smul] using hk (edge_mem n ha (abs_le.mpr ht))

structure Contains (S : Set (Space n)) : Prop where
  smooth : Three S
  incl : band n ⊆ S

lemma vertical_chart {S : Set (Space n)} {e : OpenPartialHomeomorph (Space n) (Space n)}
    {V : Submodule ℝ (Space n)} (hk : band n ⊆ S) (hz : z ∈ disk)
    (h : SmoothPatch S e V) (hp : foot n z ∈ e.source) :
    line S z = (vertical (chartSubspace e V (foot n z)) : Set (Vert n)) := by
  unfold line
  rw [tangent_eq h hp (foot_mem hk hz)]
  rfl

lemma line_submodule {S : Set (Space n)} (h : Contains S) (hz : z ∈ disk) :
    ∃ W : Submodule ℝ (Vert n), (W : Set (Vert n)) = line S z ∧ finrank ℝ W = 1 := by
  obtain ⟨e, V, hp, he⟩ := patch_at h.smooth (foot_mem h.incl hz)
  exact ⟨_, (vertical_chart h.incl hz he hp).symm,
    vertical_rank (fun v => velocity_sub he hp (horizontal h.incl hz v)) (tangent_rank he hp)⟩

lemma line_nonzero {S : Set (Space n)} (h : Contains S) (hz : z ∈ disk) :
    ∃ v ∈ line S z, v ≠ 0 := by
  obtain ⟨W, he, hr⟩ := line_submodule h hz
  have := Module.nontrivial_of_finrank_pos (by rw [hr]; decide : 0 < finrank ℝ W)
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  exact ⟨v, he ▸ v.property, fun h => hv (Subtype.ext h)⟩

lemma line_smul {S : Set (Space n)} (h : Contains S) (hz : z ∈ disk)
    {v : Vert n} (hv : v ∈ line S z) (c : ℝ) : c • v ∈ line S z := by
  obtain ⟨W, he, _⟩ := line_submodule h hz
  rw [← he] at hv ⊢
  exact W.smul_mem c hv

lemma line_span {S : Set (Space n)} (h : Contains S) (hz : z ∈ disk)
    {v w : Vert n} (hv : v ∈ line S z) (hn : v ≠ 0)
    (hw : w ∈ line S z) : ∃ c : ℝ, c • v = w := by
  obtain ⟨e, V, hp, he⟩ := patch_at h.smooth (foot_mem h.incl hz)
  rw [vertical_chart h.incl hz he hp] at hv hw
  exact vertical_span (fun x => velocity_sub he hp (horizontal h.incl hz x))
    (tangent_rank he hp) hv hn hw

lemma local_frame {S : Set (Space n)} (h : Contains S) (hz : z ∈ disk) :
    ∃ f : ℂ → Vert n, ContinuousAt f z ∧ f z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, w ∈ disk → f w ∈ line S w ∧ f w ≠ 0 := by
  obtain ⟨e, V, hp, he⟩ := patch_at h.smooth (foot_mem h.incl hz)
  obtain ⟨v, hv, hn⟩ := line_nonzero h hz
  have hv' : ((0 : ℂ),v) ∈ chartSubspace e V (foot n z) := velocity_sub he hp hv
  obtain ⟨u, hu, heq⟩ := hv'
  let f (w : ℂ) := (fderiv ℝ e.symm (e (foot n w)) u).2
  have hfoot : Continuous (foot n) := by unfold foot; fun_prop
  have hc : ContinuousAt f z := by
    have hl := (he.forward.contDiffAt (e.open_source.mem_nhds hp)).continuousAt
    have hr := (he.backward.contDiffAt (e.open_target.mem_nhds (e.map_source hp)))
      |>.continuousAt_fderiv (by simp)
    exact (((hr.comp hl).comp hfoot.continuousAt).clm_apply
      (continuousAt_const (y := u))).snd
  have hf : f z ≠ 0 := by
    have hi : f z = v := congrArg Prod.snd heq
    rwa [hi]
  refine ⟨f, hc, hf, ?_⟩
  filter_upwards [hfoot.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp),
    hc.eventually_ne hf] with w hw hnw
  intro hwd
  refine ⟨?_, hnw⟩
  rw [vertical_chart h.incl hwd he hw]
  exact vertical_mem (fun x => velocity_sub he hw (horizontal h.incl hwd x))
    (show fderiv ℝ e.symm (e (foot n w)) u ∈ chartSubspace e V (foot n w) from ⟨u, hu, rfl⟩)

def dot (v u : Vert n) : ℝ :=
  v.1.re * u.1.re + v.1.im * u.1.im + ∑ i, v.2 i * u.2 i

lemma dot_cont (n : ℕ) : Continuous (fun q : Vert n × Vert n => dot q.1 q.2) := by
  unfold dot
  fun_prop

lemma dot_smul (v u : Vert n) (r : ℝ) : dot (r • v) u = r * dot v u := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, mul_assoc, Finset.mul_sum, mul_add]

lemma smul_dot (v u : Vert n) (r : ℝ) : dot v (r • u) = r * dot v u := by
  have he (v u : Vert n) : dot v u = dot u v := by
    unfold dot
    simp only [mul_comm]
  rw [he, dot_smul, he]

lemma dot_pos {v : Vert n} (hv : v ≠ 0) : 0 < dot v v := by
  unfold dot
  by_contra! h
  have hs : 0 ≤ ∑ i, v.2 i * v.2 i :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hr : v.1.re = 0 := by nlinarith [sq_nonneg v.1.im]
  have hi : v.1.im = 0 := by nlinarith [sq_nonneg v.1.re]
  have he : ∑ i, v.2 i * v.2 i = 0 := by rw [hr, hi] at h; linarith
  apply hv
  refine Prod.ext (Complex.ext hr hi) ?_
  funext i
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (v.2 j))).mp he i (Finset.mem_univ _)
  exact mul_self_eq_zero.mp hh

def onto (v u : Vert n) := (dot v u / dot v v) • v

lemma onto_self {v : Vert n} (hv : v ≠ 0) : onto v v = v := by
  rw [onto, div_self (dot_pos hv).ne', one_smul]

lemma onto_scale (v u : Vert n) (ht : t ≠ 0) : onto (t • v) u = onto v u := by
  rw [onto, onto, dot_smul, dot_smul, smul_dot, smul_smul]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

def pick (S : Set (Space n)) (z : ℂ) : Vert n := by
  classical
  exact if h : ∃ v ∈ line S z, v ≠ 0 then Classical.choose h else 0

lemma pick_spec {S : Set (Space n)} (h : Contains S) (hz : z ∈ disk) :
    pick S z ∈ line S z ∧ pick S z ≠ 0 := by
  unfold pick
  rw [dif_pos (line_nonzero h hz)]
  exact Classical.choose_spec (line_nonzero h hz)

def proj (S : Set (Space n)) (q : ℂ × Vert n) : Vert n := onto (pick S q.1) q.2

lemma proj_eq {S : Set (Space n)} (h : Contains S) (hz : z ∈ disk)
    {v : Vert n} (hv : v ∈ line S z) (hn : v ≠ 0) (u : Vert n) :
    proj S (z,u) = onto v u := by
  obtain ⟨hc, he⟩ := pick_spec h hz
  obtain ⟨t, ht⟩ := line_span h hz hv hn hc
  have hne : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    exact he ht.symm
  change onto (pick S z) u = _
  rw [← ht, onto_scale v u hne]

lemma proj_mem {S : Set (Space n)} (h : Contains S) (hz : z ∈ disk) (v : Vert n) :
    proj S (z,v) ∈ line S z :=
  line_smul h hz (pick_spec h hz).1 _

lemma proj_cont {S : Set (Space n)} (h : Contains S) :
    ContinuousOn (proj S) (disk ×ˢ (Set.univ : Set (Vert n))) := by
  rintro ⟨z, v⟩ hp
  obtain ⟨f, hc, hn, he⟩ := local_frame h hp.1
  have ha : ContinuousAt (fun q : Space n => f q.1) (z, v) :=
    hc.comp (f := Prod.fst) continuousAt_fst
  have hu : ContinuousAt (fun q : Space n => onto (f q.1) q.2) (z, v) := by
    have h₁ : ContinuousAt (fun q : Space n => dot (f q.1) q.2) (z,v) :=
      (dot_cont n).continuousAt.comp (ha.prodMk continuousAt_snd)
    have h₂ : ContinuousAt (fun q : Space n => dot (f q.1) (f q.1)) (z,v) :=
      (dot_cont n).continuousAt.comp (ha.prodMk ha)
    exact (h₁.div h₂ (dot_pos hn).ne').smul ha
  apply hu.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hp
  have hev : ∀ᶠ q : Space n in 𝓝 (z, v), q.1 ∈ disk → f q.1 ∈ line S q.1 ∧ f q.1 ≠ 0 :=
    continuousAt_fst.eventually he
  filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with p h₁ h₂
  exact proj_eq h h₁.1 (h₂ h₁.1).1 (h₂ h₁.1).2 _

lemma proj_uniform {S : Set (Space n)} (h : Contains S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ disk, ∀ w ∈ disk, dist z w < δ →
      ∀ v ∈ line S z, ‖v‖ = 1 → proj S (w,v) ≠ 0 := by
  have hu := ((isCompact_closedBall (0:ℂ) 1).prod
    (isCompact_sphere (0:Vert n) 1)).uniformContinuousOn_of_continuous
    ((proj_cont h).mono (Set.prod_mono (Subset.refl _) (subset_univ _)))
  obtain ⟨δ, hd, he⟩ := Metric.uniformContinuousOn_iff.mp hu 1 zero_lt_one
  refine ⟨δ, hd, ?_⟩
  intro z hz w hw hzw v hv hn h0
  have hm : v ∈ Metric.sphere (0:Vert n) 1 := by simpa using hn
  have hne := norm_ne_zero_iff.mp (by rw [hn]; norm_num : ‖v‖ ≠ 0)
  have hd' : dist (z,v) (w,v) < δ := by simpa [Prod.dist_eq, max_lt_iff, hd] using hzw
  have hh := he (z,v) ⟨hz, hm⟩ (w,v) ⟨hw, hm⟩ hd'
  rw [h0, proj_eq h hz hv hne, onto_self hne, dist_zero_right, hn] at hh
  exact lt_irrefl _ hh

def normalized (v : Vert n) := ‖v‖⁻¹ • v

lemma norm_normalized {v : Vert n} (hv : v ≠ 0) : ‖normalized v‖ = 1 := by
  rw [normalized, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀
    (norm_ne_zero_iff.mpr hv)]

lemma normalized_cont {f : ℂ → Vert n} (hc : ContinuousOn f disk)
    (hn : ∀ z ∈ disk, f z ≠ 0) : ContinuousOn (fun z => normalized (f z)) disk :=
  (hc.norm.inv₀ fun _ hz => norm_ne_zero_iff.mpr (hn _ hz)).smul hc

def Oriented (S : Set (Space n)) (t : ℝ) : Prop :=
  ∃ f : ℂ → Vert n, ContinuousOn f disk ∧ ∀ z ∈ disk, f z ∈ line S (t • z) ∧ ‖f z‖ = 1

lemma orient_zero {S : Set (Space n)} (h : Contains S) : Oriented S 0 := by
  have hz : (0:ℂ) ∈ disk := by simp [in_disk]
  obtain ⟨v, hv, hn⟩ := line_nonzero h hz
  refine ⟨fun _ => normalized v, continuousOn_const, ?_⟩
  intro z _
  rw [zero_smul]
  exact ⟨line_smul h hz hv _, norm_normalized hn⟩

lemma disk_smul (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ disk) : t • z ∈ disk := by
  rw [in_disk, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_one₀ ht.2 (norm_nonneg _) (in_disk.mp hz)

lemma radial_dist (hz : z ∈ disk) (r t : ℝ) : dist (r • z) (t • z) ≤ |r-t| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (in_disk.mp hz)

lemma orient_step {S : Set (Space n)} (h : Contains S) {δ : ℝ}
    (he : ∀ z ∈ disk, ∀ w ∈ disk, dist z w < δ →
      ∀ v ∈ line S z, ‖v‖ = 1 → proj S (w,v) ≠ 0)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hrt : |r-t| < δ) (ho : Oriented S r) : Oriented S t := by
  obtain ⟨f, hf, hv⟩ := ho
  let g (z : ℂ) := proj S (t • z, f z)
  have hc : ContinuousOn g disk :=
    (proj_cont h).comp ((show Continuous (fun z : ℂ => t • z) by fun_prop).continuousOn.prodMk hf)
      (fun _ hz => ⟨disk_smul ht hz, mem_univ _⟩)
  have hn (z : ℂ) (hz : z ∈ disk) : g z ≠ 0 :=
    he _ (disk_smul hr hz) _ (disk_smul ht hz) ((radial_dist hz r t).trans_lt hrt)
      _ (hv z hz).1 (hv z hz).2
  exact ⟨_, normalized_cont hc hn, fun z hz => ⟨line_smul h (disk_smul ht hz)
    (proj_mem h (disk_smul ht hz) (f z)) _, norm_normalized (hn z hz)⟩⟩

lemma orient {S : Set (Space n)} (h : Contains S) :
    ∃ f : ℂ → Vert n, ContinuousOn f disk ∧ ∀ z ∈ disk, f z ∈ line S z ∧ ‖f z‖ = 1 := by
  obtain ⟨δ, hd, he⟩ := proj_uniform h
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd
  let D := (m : ℝ) + 1
  have hp : 0 < D := by unfold D; positivity
  have hf (j : ℕ) (hj : j ≤ m+1) : (j:ℝ)/D ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_one hp).mpr ?_⟩
    unfold D
    exact_mod_cast hj
  have hi (j : ℕ) (hj : j ≤ m+1) : Oriented S ((j:ℝ)/D) := by
    induction j with
    | zero => simpa only [Nat.cast_zero, zero_div] using orient_zero h
    | succ j ih =>
      apply orient_step h he (hf j (by omega)) (hf (j+1) hj) _ (ih (by omega))
      rw [Nat.cast_add, Nat.cast_one, ← sub_div, sub_add_cancel_left, neg_div, abs_neg,
        abs_of_pos (one_div_pos.mpr hp)]
      exact hm
  have hs := hi (m+1) le_rfl
  rw [Nat.cast_add, Nat.cast_one, show ((m:ℝ)+1)/D = 1 from div_self hp.ne'] at hs
  simpa only [Oriented, one_smul] using hs

lemma odd_zero {g : ℂ → ℝ} (hg : ContinuousOn g (Metric.sphere 0 1)) (ho : g (-1) = -g 1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ g a = 0 := by
  have hp := isPreconnected_sphere (show 1 < Module.rank ℝ ℂ by
    rw [Complex.rank_real_complex]; norm_num) 0 1
  have h₁ : (1:ℂ) ∈ Metric.sphere 0 1 := by simp
  have h₂ : (-1:ℂ) ∈ Metric.sphere 0 1 := by simp
  have hz : 0 ∈ g '' Metric.sphere 0 1 := by
    rcases le_total (g 1) 0 with h|h
    · exact hp.intermediate_value h₁ h₂ hg ⟨h, by linarith⟩
    · exact hp.intermediate_value h₂ h₁ hg ⟨by linarith, h⟩
  obtain ⟨a, ha, h₀⟩ := hz
  exact ⟨a, by simpa using ha, h₀⟩

lemma twist {f : ℂ → Vert n} (hf : ContinuousOn f disk) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ dot (a,0) (f (a^2)) = 0 := by
  let g (a : ℂ) := dot (a,0) (f (a^2))
  have hc : ContinuousOn (fun a : ℂ => f (a^2)) (Metric.sphere 0 1) :=
    hf.comp (show ContinuousOn (fun a : ℂ => a^2) _ by fun_prop)
      (fun a ha => edge_disk (by simpa using ha))
  have hg : ContinuousOn g (Metric.sphere 0 1) :=
    (dot_cont n).comp_continuousOn
      ((show Continuous (fun a : ℂ => (a,(0 : Fin n → ℝ))) by fun_prop).continuousOn.prodMk hc)
  apply odd_zero hg
  simp [g, dot]

lemma impossible {S : Set (Space n)} (h : Contains S) : False := by
  obtain ⟨f, hf, hu⟩ := orient h
  obtain ⟨a, ha, hz⟩ := twist hf
  have hd := edge_disk ha
  obtain ⟨hm, hn⟩ := hu _ hd
  have hne : (a, (0 : Fin n → ℝ)) ≠ (0 : Vert n) := by
    intro he
    have hx : a = 0 := congrArg Prod.fst he
    simp [hx] at ha
  obtain ⟨r, hr⟩ := line_span h hd (prescribed h.incl ha) hne hm
  rw [← hr, smul_dot] at hz
  have hr0 := (mul_eq_zero.mp hz).resolve_right (dot_pos hne).ne'
  rw [← hr, hr0, zero_smul, norm_zero] at hn
  exact zero_ne_one hn

lemma coordinates (n : ℕ) : Nonempty (Ambient (n+4) ≃L[ℝ] Space n) := by
  apply FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
  simp only [Ambient, Space, Vert, finrank_euclideanSpace, Fintype.card_fin, finrank_prod,
    Complex.finrank_real_complex, Module.finrank_pi]
  omega

lemma ambient_counterexample (n : ℕ) :
    ∃ K : Set (Ambient (n+4)), IsCompact K ∧ LocallyThree K ∧
      ∀ S : Set (Ambient (n+4)), Three S → K ⊆ S → False := by
  obtain ⟨L⟩ := coordinates n
  refine ⟨L ⁻¹' band n, ?_, local_transfer L (band_local n), ?_⟩
  · have he : L ⁻¹' band n = L.symm '' band n := by
      ext x
      exact ⟨fun hx => ⟨L x, hx, L.symm_apply_apply x⟩, fun ⟨y, hy, hxy⟩ => by
        rw [← hxy, mem_preimage, L.apply_symm_apply]; exact hy⟩
    rw [he]
    exact (band_compact n).image L.symm.continuous
  · intro S hs hk
    apply impossible (S := L.symm ⁻¹' S)
    refine ⟨transfer L.symm hs, ?_⟩
    intro p hp
    exact hk (show L.symm p ∈ L ⁻¹' band n by rw [mem_preimage, L.apply_symm_apply]; exact hp)

lemma embedded_iff {S : Set (Ambient N)} : EmbeddedThree S ↔ Three S := by
  constructor
  · intro h p hp
    obtain ⟨e, he, hf, hb, V, hr, hV⟩ := h p hp
    refine ⟨e, V, he, hr, hf, hb, ?_⟩
    intro x hx
    have heq := Set.ext_iff.mp hV x
    simpa only [mem_inter_iff, hx, true_and, mem_preimage, SetLike.mem_coe] using heq
  · intro h p hp
    obtain ⟨e, V, he, hr, hf, hb, hV⟩ := h p hp
    refine ⟨e, he, hf, hb, V, hr, ?_⟩
    ext x
    exact and_congr_right fun hx => hV x hx


end TwistedBand
end

open TwistedBand

theorem OMA.solution : type_of% @OMA.S_mo_48769.main := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n+4 := ⟨N-4, by omega⟩
  obtain ⟨K, hc, hl, hx⟩ := ambient_counterexample n
  refine ⟨K, hc, ?_, ?_⟩
  · intro p hp
    obtain ⟨U, S, ho, hu, hs, hi⟩ := hl p hp
    exact ⟨S, embedded_iff.mpr hs, U, ho, hu, hi⟩
  · rintro ⟨S, hs, hi⟩
    exact hx S (embedded_iff.mp hs) hi
