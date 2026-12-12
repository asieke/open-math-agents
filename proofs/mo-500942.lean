import OMAStatements.S_mo_500942

/-!
Take the supremum of sums of norms over disjoint localizations.
Independent refinements on complementary pieces give exact additivity of
this norm on disjoint supports. Extend its localizations from the clopens
to finite measures via compactness. A common control measure and a
simultaneous choice of Radon–Nikodym derivatives on a countable rational
span then recover the fibres.

Related background on measurable fields and modules includes Haydon,
Levy and Raynaud, *Randomly Normed Spaces*, and Lučić, Pasqualetto and
Vojnović, *On the reflexivity properties of Banach bundles and Banach
modules* (https://doi.org/10.1007/s43037-023-00315-9). The proof below
derives the distortion criterion directly on the Stone space.
-/

open TopologicalSpace MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_500942

section

variable {K X : Type*} [TopologicalSpace K] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Clopens K → X →L[ℝ] X} {C : ℝ}

/-- Refine two disjoint pieces independently and pool the refinements. -/
lemma combine (hP : BooleanAction P) (x : X) {A B : Clopens K} (hd : Disjoint A B)
    {ι κ : Type} [Fintype ι] [Fintype κ] (F : ι → Clopens K) (G : κ → Clopens K)
    (hF : Pairwise (fun i j => Disjoint (F i) (F j)))
    (hG : Pairwise (fun i j => Disjoint (G i) (G j))) :
    ∃ T : ι ⊕ κ → Clopens K, Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      ∑ i, ‖P (T i) (P (A ⊔ B) x)‖ =
        (∑ i, ‖P (F i) (P A x)‖) + ∑ i, ‖P (G i) (P B x)‖ := by
  refine ⟨Sum.elim (fun i => F i ⊓ A) (fun j => G j ⊓ B), ?_, ?_⟩
  · intro i j h
    cases i <;> cases j
    · exact Disjoint.mono inf_le_left inf_le_left (hF (fun e => h (congrArg _ e)))
    · exact Disjoint.mono inf_le_right inf_le_right hd
    · exact Disjoint.mono inf_le_right inf_le_right hd.symm
    · exact Disjoint.mono inf_le_left inf_le_left (hG (fun e => h (congrArg _ e)))
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← hP.inter, inf_assoc,
      inf_sup_self, inf_eq_left.mpr (show B ≤ A ⊔ B from le_sup_right)]

lemma variation_norm (hP : BooleanAction P) (H : VariationBound P C) :
    ∃ V : Seminorm ℝ X, (∀ x, ‖x‖ ≤ V x ∧ V x ≤ C * ‖x‖) ∧
      ∀ x (A B : Clopens K), Disjoint A B →
        V (P (A ⊔ B) x) = V (P A x) + V (P B x) := by
  let S (x : X) := {r : ℝ | ∃ (ι : Type) (_ : Fintype ι) (F : ι → Clopens K),
    Pairwise (fun i j => Disjoint (F i) (F j)) ∧ r = ∑ i, ‖P (F i) x‖}
  have base (x : X) : ‖x‖ ∈ S x :=
    ⟨Unit, inferInstance, fun _ => ⊤, fun _ _ h => False.elim (h (Subsingleton.elim _ _)),
      by simp [hP.top]⟩
  have ub (x : X) : C * ‖x‖ ∈ upperBounds (S x) := by
    rintro r ⟨ι, hi, F, hd, rfl⟩
    exact H ι F hd x
  let v (x : X) := sSup (S x)
  have lower (x : X) {a} (ha : a ∈ S x) : a ≤ v x :=
    le_csSup ⟨_, ub x⟩ ha
  have upper (x : X) {a} (ha : ∀ r ∈ S x, r ≤ a) : v x ≤ a :=
    csSup_le ⟨_, base x⟩ ha
  have bound (x : X) : ‖x‖ ≤ v x ∧ v x ≤ C * ‖x‖ :=
    ⟨lower x (base x), upper x fun _ hr => ub x hr⟩
  have hzero : v 0 = 0 := by
    simpa using le_antisymm (bound 0).2 (by simpa using (bound 0).1)
  have hadd (x y : X) : v (x + y) ≤ v x + v y := by
    apply upper
    rintro _ ⟨ι, hi, F, hd, rfl⟩
    refine le_trans ?_ (add_le_add (lower x ⟨ι, hi, F, hd, rfl⟩) (lower y ⟨ι, hi, F, hd, rfl⟩))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by rw [map_add]; apply norm_add_le
  have hsmul (r : ℝ) (x : X) : v (r • x) ≤ ‖r‖ * v x := by
    apply upper
    rintro _ ⟨ι, hi, F, hd, rfl⟩
    simp only [map_smul, norm_smul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (lower x ⟨ι, hi, F, hd, rfl⟩) (norm_nonneg _)
  refine ⟨Seminorm.ofSMulLE v hzero hadd hsmul, bound, ?_⟩
  intro x A B hd
  change v _ = v _ + v _
  apply le_antisymm
  · rw [hP.union A B hd]
    exact hadd _ _
  rw [← le_sub_iff_add_le]
  apply upper
  rintro _ ⟨ι, hi, F, hf, rfl⟩
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  apply upper
  rintro _ ⟨κ, hk, G, hg, rfl⟩
  obtain ⟨T, ht, he⟩ := combine hP x hd F G hf hg
  rw [le_sub_iff_add_le, add_comm, ← he]
  exact lower _ ⟨ι ⊕ κ, inferInstance, T, ht, rfl⟩

end

section

variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [TotallyDisconnectedSpace K] [SecondCountableTopology K] [m : MeasurableSpace K] [BorelSpace K]

lemma clopen_gen : m = MeasurableSpace.generateFrom {s : Set K | IsClopen s} :=
  BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom

/-- Finite additivity suffices on clopens, since every clopen cover of a
clopen has a finite subcover. -/
lemma extend_mass (u : Clopens K → ℝ) (hn : ∀ A, 0 ≤ u A) (hz : u ⊥ = 0)
    (ha : ∀ A B, Disjoint A B → u (A ⊔ B) = u A + u B) :
    ∃ ν : Measure K, IsFiniteMeasure ν ∧ ∀ A : Clopens K, ν.real A = u A := by
  classical
  let R := {s : Set K | IsClopen s}
  have hr : IsSetRing R :=
    ⟨isClopen_empty, fun _ _ hs ht => IsClopen.union hs ht,
      fun _ _ hs ht => IsClopen.diff hs ht⟩
  let w (s : Set K) := if h : IsClopen s then ENNReal.ofReal (u ⟨s, h⟩) else 0
  have hw (A : Clopens K) : w A = ENNReal.ofReal (u A) := by
    simp [w, A.isClopen]
    rfl
  have hw0 : w ∅ = 0 := by
    rw [← Clopens.coe_bot, hw, hz, ENNReal.ofReal_zero]
  have hwadd {s t} (hs : s ∈ R) (ht : t ∈ R) (hd : Disjoint s t) :
      w (s ∪ t) = w s + w t := by
    let A : Clopens K := ⟨s, hs⟩
    let B : Clopens K := ⟨t, ht⟩
    change w ↑(A ⊔ B) = w A + w B
    rw [hw, hw, hw, ha _ _ (Clopens.coe_disjoint.mp hd), ENNReal.ofReal_add (hn _) (hn _)]
  let M := hr.addContent_of_union w hw0 hwadd
  have hsig : M.IsSigmaSubadditive := by
    intro f hf hu
    have hc := (show IsClopen (⋃ i, f i) from hu).isClosed.isCompact
    obtain ⟨s, hs⟩ := hc.elim_finite_subcover f (fun i => IsClopen.isOpen (hf i)) (Subset.rfl)
    have he : (⋃ i, f i) = ⋃ i ∈ s, f i :=
      Subset.antisymm hs (iUnion_subset fun i => iUnion_subset fun _ => subset_iUnion f i)
    rw [he]
    exact (addContent_biUnion_le hr (fun i _ => hf i)).trans (ENNReal.sum_le_tsum s)
  let ν := M.measure hr.isSetSemiring clopen_gen.le hsig
  have eq (A : Clopens K) : ν A = ENNReal.ofReal (u A) :=
    (M.measure_eq hr.isSetSemiring clopen_gen hsig A.isClopen).trans (hw A)
  refine ⟨ν, ⟨?_⟩, fun A => ?_⟩
  · rw [← Clopens.coe_top, eq]
    exact ENNReal.ofReal_lt_top
  · rw [measureReal_def, eq, ENNReal.toReal_ofReal (hn A)]

lemma ext_clopens {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ A : Clopens K, μ.real A = ν.real A) : μ = ν := by
  have he (s : Set K) (hs : IsClopen s) : μ s = ν s := by
    have ht : (μ s).toReal = (ν s).toReal := h ⟨s, hs⟩
    simpa [ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal ht
  exact ext_of_generate_finite _ clopen_gen
    (fun _ hs _ ht _ => IsClopen.inter hs ht) he (he univ isClopen_univ)

/-- To interpolate a local triangle inequality, extend its nonnegative
defect and invoke uniqueness on the generating ring. -/
lemma le_clopens {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ A : Clopens K, μ.real A ≤ ν.real A) (s : Set K) : μ.real s ≤ ν.real s := by
  obtain ⟨δ, hδ, he⟩ := extend_mass (fun A : Clopens K => ν.real A - μ.real A)
    (fun A => sub_nonneg.mpr (h A)) (by simp) (by
      intro A B hd
      rw [Clopens.coe_sup, measureReal_union (Clopens.coe_disjoint.mpr hd) B.isOpen.measurableSet,
        measureReal_union (Clopens.coe_disjoint.mpr hd) B.isOpen.measurableSet]
      ring)
  have hm : ν = μ + δ := by
    apply ext_clopens
    intro A
    rw [measureReal_add_apply, he]
    ring
  rw [hm, measureReal_add_apply]
  exact le_add_of_nonneg_right measureReal_nonneg

end

section

variable {K X : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [TotallyDisconnectedSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma generators [SeparableSpace X] :
    ∃ j : Core →+ X, DenseRange j ∧ ∀ (q : ℚ) d, j (q • d) = (q : ℝ) • j d := by
  let _ := NormedSpace.restrictScalars ℚ ℝ X
  let _ := IsScalarTower.restrictScalars ℚ ℝ X
  let j := Finsupp.linearCombination ℚ (denseSeq X)
  refine ⟨j.toAddMonoidHom, ?_, fun q d => ?_⟩
  · apply DenseRange.of_comp (g := fun n : ℕ => Finsupp.single n (1 : ℚ))
    convert denseRange_denseSeq X using 1
    ext n
    change j (Finsupp.single n 1) = _
    simp [j]
  · change j _ = _ • j _
    rw [map_smul, Rat.cast_smul_eq_qsmul]

lemma fibres (j : Core →+ X) (hj : ∀ (q : ℚ) d, j (q • d) = (q : ℝ) • j d)
    (P : Clopens K → X →L[ℝ] X) (V : Seminorm ℝ X)
    (ν : X → Measure K) [hν : ∀ x, IsFiniteMeasure (ν x)]
    (hv : ∀ x (A : Clopens K), (ν x).real A = V (P A x)) :
    ∃ (μ : Measure K) (N : K → Seminorm ℚ Core), IsFiniteMeasure μ ∧
      (∀ d, Integrable (fun t => N t d) μ) ∧
      ∀ d (A : Clopens K), (∫ t in (A : Set K), N t d ∂μ) = V (P A (j d)) := by
  classical
  let m (d : Core) := ν (j d)
  obtain ⟨μ, hμ, hdom, _⟩ := exists_isFiniteMeasure_absolutelyContinuous (Measure.sum m)
  have hd (d : Core) : m d ≪ μ :=
    (Measure.absolutelyContinuous_sum_right (μs := m) d Measure.AbsolutelyContinuous.rfl).trans hdom
  let r (d : Core) (t : K) := ((m d).rnDeriv μ t).toReal
  have hi (d : Core) : Integrable (r d) μ := Measure.integrable_toReal_rnDeriv
  have he (d : Core) (A : Set K) : (∫ t in A, r d t ∂μ) = (m d).real A :=
    Measure.setIntegral_toReal_rnDeriv (hd d) A
  have hval (d : Core) (A : Clopens K) : (m d).real A = V (P A (j d)) := hv _ _
  have hadd : ∀ᵐ t ∂μ, ∀ a b, r (a + b) t ≤ r a t + r b t := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    apply ae_le_of_forall_setIntegral_le (hi _) ((hi a).add (hi b))
    intro s _ _
    simp only [Pi.add_apply]
    rw [integral_add (hi a).integrableOn (hi b).integrableOn, he, he, he,
      ← measureReal_add_apply]
    apply le_clopens
    intro A
    rw [measureReal_add_apply, hval, hval, hval, map_add, map_add]
    exact map_add_le_add _ _ _
  have hsmul : ∀ᵐ t ∂μ, ∀ (q : ℚ) a, r (q • a) t = ‖q‖ * r a t := by
    refine ae_all_iff.mpr fun q => ae_all_iff.mpr fun a => ?_
    have hm : m (q • a) = ‖q‖₊ • m a := by
      apply ext_clopens
      intro A
      rw [measureReal_nnreal_smul_apply, hval, hval, hj, map_smul,
        map_smul_eq_mul, Rat.norm_cast_real]
      rfl
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hi _) ((hi a).const_mul ‖q‖)
    intro s _ _
    rw [integral_const_mul, he, he, hm, measureReal_nnreal_smul_apply]
    rfl
  let Good (t : K) := (∀ a b, r (a + b) t ≤ r a t + r b t) ∧
    ∀ (q : ℚ) a, r (q • a) t = ‖q‖ * r a t
  let N (t : K) : Seminorm ℚ Core :=
    if h : Good t then Seminorm.of (fun d => r d t) h.1 h.2 else 0
  have hn (d) : (fun t => N t d) =ᵐ[μ] r d := by
    filter_upwards [hadd.and hsmul] with t ht
    dsimp [N]
    rw [dif_pos (show Good t from ht)]
    rfl
  refine ⟨μ, N, hμ, fun d => (hi d).congr (hn d).symm, ?_⟩
  intro d A
  exact (integral_congr_ae (ae_restrict_of_ae (hn d))).trans ((he d A).trans (hv _ _))

end

section

variable {K X : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Clopens K → X →L[ℝ] X}

lemma sections (hP : BooleanAction P) (V : Seminorm ℝ X)
    (ν : X → Measure K) [hν : ∀ x, IsFiniteMeasure (ν x)]
    (hv : ∀ x (A : Clopens K), (ν x).real A = V (P A x))
    {ι : Type} [Fintype ι] (A : ι → Clopens K)
    (hd : Pairwise (fun i k => Disjoint (A i) (A k))) (x : ι → X) :
    V (∑ i, P (A i) (x i)) = ∑ i, V (P (A i) (x i)) := by
  classical
  let y := ∑ i, P (A i) (x i)
  apply le_antisymm
  · suffices ∀ s : Finset ι, V (∑ i ∈ s, P (A i) (x i)) ≤ ∑ i ∈ s, V (P (A i) (x i))
      from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (map_add_le_add _ _ _).trans (add_le_add le_rfl ih)
  have piece (i : ι) : P (A i) y = P (A i) (x i) := by
    dsimp [y]
    rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [← hP.inter, inf_idem]
    · intro k _ hk
      rw [← hP.inter, disjoint_iff.mp (hd hk.symm), hP.bot]
  have md : Pairwise (Function.onFun Disjoint (fun i => (A i : Set K))) :=
    fun _ _ h => Clopens.coe_disjoint.mpr (hd h)
  have he := measureReal_iUnion_fintype (μ := ν y) md (fun i => (A i).isOpen.measurableSet)
  have hmono : (ν y).real (⋃ i, (A i : Set K)) ≤ (ν y).real (⊤ : Clopens K) :=
    measureReal_mono (subset_univ _)
  rw [he, hv, hP.top] at hmono
  simp only [hv, piece] at hmono
  exact hmono

lemma necessary (hP : BooleanAction P) {C : ℝ} (h : DirectIntegral P C) :
    VariationBound P C := by
  obtain ⟨μ, j, N, V, _, dense, _, hN, hV, hs⟩ := h
  intro ι _ A hd x
  refine dense.induction_on (p := fun y => ∑ i, ‖P (A i) y‖ ≤ C * ‖y‖) x ?_ ?_
  · apply isClosed_le
    · exact continuous_finsetSum _ fun i _ => (P (A i)).continuous.norm
    · exact continuous_const.mul continuous_norm
  intro d
  have he (B : Clopens K) : V (P B (j d)) = ∫ t in (B : Set K), N t d ∂μ := by
    simpa using hs Unit (fun _ => B)
      (fun _ _ h => False.elim (h (Subsingleton.elim _ _))) (fun _ => d)
  have md : Pairwise (Function.onFun Disjoint (fun i => (A i : Set K))) :=
    fun _ _ h => Clopens.coe_disjoint.mpr (hd h)
  calc
    _ ≤ ∑ i, V (P (A i) (j d)) := Finset.sum_le_sum fun i _ => (hV _).1
    _ = ∫ t in ⋃ i, (A i : Set K), N t d ∂μ := by
      simp only [he]
      exact (integral_iUnion_fintype (fun i => (A i).isOpen.measurableSet) md
        (fun _ => (hN d).integrableOn)).symm
    _ ≤ ∫ t in ((⊤ : Clopens K) : Set K), N t d ∂μ :=
      setIntegral_mono_set (hN d).integrableOn
        (Filter.Eventually.of_forall fun t => apply_nonneg _ _)
        (Filter.Eventually.of_forall fun t _ => Set.mem_univ t)
    _ = V (j d) := by rw [← he, hP.top]
    _ ≤ _ := (hV _).2

end

end OMA.S_mo_500942

open OMA.S_mo_500942

theorem OMA.solution : type_of% @OMA.S_mo_500942.main := by
  intro K X _ _ _ _ _ _ _ _ _ _ _ P hP C _
  refine ⟨fun H => ?_, necessary hP⟩
  obtain ⟨V, hV, ha⟩ := variation_norm hP H
  have measures (x : X) : ∃ ν : Measure K, IsFiniteMeasure ν ∧
      ∀ A : Clopens K, ν.real A = V (P A x) :=
    extend_mass _ (fun _ => apply_nonneg _ _) (by rw [hP.bot, map_zero]) (ha x)
  choose ν hν hv using measures
  obtain ⟨j, dense, hj⟩ := generators (X := X)
  obtain ⟨μ, N, hm, hi, he⟩ := fibres j hj P V ν hv
  refine ⟨μ, j, N, V, hm, dense, hj, hi, hV, ?_⟩
  intro ι _ A hd d
  rw [sections hP V ν hv A hd (fun i => j (d i))]
  exact Finset.sum_congr rfl fun i _ => (he _ _).symm
