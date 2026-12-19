import OMAStatements.S_mo_314625

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OMA.Disproof314625

open OMA.S_mo_314625

noncomputable section

/-- Lebesgue measure on `[0,1]`, as a probability measure on `ℝ`. -/
abbrev m0 : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure m0 := ⟨by simp [m0]⟩

/-- The whole of `L^∞(m0)`. -/
def A0 : Submodule ℝ (ℝ →ₘ[m0] ℝ) := Lp.LpSubmodule ℝ ℝ ∞ m0

lemma mem_A0 {f : ℝ →ₘ[m0] ℝ} : f ∈ A0 ↔ f ∈ Lp ℝ ∞ m0 := Iff.rfl

/-- The class of a bounded measurable function, as an element of `A0`. -/
def el (φ : ℝ → ℝ) (h : MemLp φ ∞ m0) : A0 := ⟨AEEqFun.mk φ h.1, (h.toLp φ).2⟩

/-- Evaluation of a character at the class of a function. -/
def ev (χ : Spec A0) (φ : ℝ → ℝ) : ℝ := by
  classical exact if h : MemLp φ ∞ m0 then gelfand (el φ h) χ else 0

lemma ev_of (χ : Spec A0) {φ : ℝ → ℝ} (h : MemLp φ ∞ m0) : ev χ φ = χ.1 (el φ h) := by
  simp only [ev, h, dif_pos]; rfl

lemma one_mem_A0 : (1 : ℝ →ₘ[m0] ℝ) ∈ A0 := ((memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))).2

lemma ev_mul (χ : Spec A0) {φ ψ : ℝ → ℝ} (hφ : MemLp φ ∞ m0) (hψ : MemLp ψ ∞ m0) :
    ev χ (φ * ψ) = ev χ φ * ev χ ψ := by
  have hφψ : MemLp (φ * ψ) ∞ m0 := hψ.mul hφ
  rw [ev_of χ hφψ, ev_of χ hφ, ev_of χ hψ]
  have hmem : ((el φ hφ : ℝ →ₘ[m0] ℝ) * (el ψ hψ : ℝ →ₘ[m0] ℝ)) ∈ A0 := (el (φ * ψ) hφψ).2
  rw [← χ.2.2 (el φ hφ) (el ψ hψ) hmem]
  rfl

lemma ev_add (χ : Spec A0) {φ ψ : ℝ → ℝ} (hφ : MemLp φ ∞ m0) (hψ : MemLp ψ ∞ m0) :
    ev χ (φ + ψ) = ev χ φ + ev χ ψ := by
  rw [ev_of χ (hφ.add hψ), ev_of χ hφ, ev_of χ hψ, ← map_add]
  rfl

lemma ev_smul (χ : Spec A0) (a : ℝ) {φ : ℝ → ℝ} (hφ : MemLp φ ∞ m0) :
    ev χ (a • φ) = a * ev χ φ := by
  rw [ev_of χ (hφ.const_smul a), ev_of χ hφ, ← smul_eq_mul, ← map_smul]
  rfl

lemma ev_const (χ : Spec A0) (a : ℝ) : ev χ (fun _ => a) = a := by
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) ∞ m0 := memLp_const 1
  have : (fun _ : ℝ => a) = a • (fun _ : ℝ => (1 : ℝ)) := by funext x; simp
  rw [this, ev_smul χ a h1, ev_of χ h1]
  have : el (fun _ => (1 : ℝ)) h1 = ⟨1, one_mem_A0⟩ := rfl
  rw [this, χ.2.1 one_mem_A0, mul_one]

lemma ev_sub (χ : Spec A0) {φ ψ : ℝ → ℝ} (hφ : MemLp φ ∞ m0) (hψ : MemLp ψ ∞ m0) :
    ev χ (φ - ψ) = ev χ φ - ev χ ψ := by
  rw [ev_of χ (hφ.sub hψ), ev_of χ hφ, ev_of χ hψ, ← map_sub]
  rfl

lemma continuous_ev (φ : ℝ → ℝ) : Continuous (fun χ : Spec A0 => ev χ φ) := by
  by_cases h : MemLp φ ∞ m0
  · simp only [ev, h, dif_pos]
    exact (continuous_apply (A := fun _ : A0 => ℝ) (el φ h)).comp continuous_induced_dom
  · simp only [ev, h, dif_neg, not_false_eq_true]
    exact continuous_const

/-- The identity, clamped to `[0,1]`. -/
def cl (x : ℝ) : ℝ := max 0 (min x 1)

lemma continuous_cl : Continuous cl := continuous_const.max (continuous_id.min continuous_const)

lemma measurable_cl : Measurable cl := continuous_cl.measurable

lemma cl_mem (x : ℝ) : 0 ≤ cl x ∧ cl x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma cl_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : cl x = x := by
  simp [cl, hx.1, hx.2]

lemma memLp_bdd {φ : ℝ → ℝ} (hφ : Measurable φ) (C : ℝ) (h : ∀ x, |φ x| ≤ C) :
    MemLp φ ∞ m0 :=
  memLp_top_of_bound hφ.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact h x)

lemma memLp_cl : MemLp cl ∞ m0 :=
  memLp_bdd measurable_cl 1 fun x => by
    rw [abs_of_nonneg (cl_mem x).1]; exact (cl_mem x).2

lemma memLp_const' (a : ℝ) : MemLp (fun _ : ℝ => a) ∞ m0 := memLp_const a

/-- The class of the indicator of `{cl < t}`. -/
def eF (t : ℝ) (x : ℝ) : ℝ := if cl x < t then 1 else 0

lemma measurable_eF (t : ℝ) : Measurable (eF t) :=
  Measurable.ite (measurableSet_lt measurable_cl measurable_const) measurable_const measurable_const

lemma memLp_eF (t : ℝ) : MemLp (eF t) ∞ m0 :=
  memLp_bdd (measurable_eF t) 1 fun x => by unfold eF; split_ifs <;> simp

def G (t : ℝ) (x : ℝ) : ℝ := if cl x < t then 0 else Real.sqrt (cl x - t)

def H (t : ℝ) (x : ℝ) : ℝ := if cl x < t then Real.sqrt (t - cl x) else 0

lemma sqrt_bound (y t : ℝ) (hy : y ≤ 1 + |t|) : |Real.sqrt y| ≤ 2 + |t| := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg t]

lemma memLp_G (t : ℝ) : MemLp (G t) ∞ m0 :=
  memLp_bdd (Measurable.ite (measurableSet_lt measurable_cl measurable_const) measurable_const
    ((measurable_cl.sub_const t).sqrt)) (2 + |t|) fun x => by
    unfold G
    split_ifs
    · simp; positivity
    · apply sqrt_bound
      have := cl_mem x
      have := neg_abs_le t
      linarith

lemma memLp_H (t : ℝ) : MemLp (H t) ∞ m0 :=
  memLp_bdd (Measurable.ite (measurableSet_lt measurable_cl measurable_const)
    ((measurable_const.sub measurable_cl).sqrt) measurable_const) (2 + |t|) fun x => by
    unfold H
    split_ifs
    · apply sqrt_bound
      have := cl_mem x
      have := le_abs_self t
      linarith
    · simp; positivity

lemma eF_mul (t : ℝ) : eF t * eF t = eF t := by
  funext x; simp only [Pi.mul_apply, eF]; split_ifs <;> simp

lemma G_mul (t : ℝ) : G t * G t = ((fun _ => (1 : ℝ)) - eF t) * (cl - fun _ => t) := by
  funext x
  simp only [Pi.mul_apply, Pi.sub_apply, G, eF]
  split_ifs with h
  · simp
  · rw [Real.mul_self_sqrt (by linarith [not_lt.mp h])]; ring

lemma H_mul (t : ℝ) : H t * H t = eF t * ((fun _ => t) - cl) := by
  funext x
  simp only [Pi.mul_apply, Pi.sub_apply, H, eF]
  split_ifs with h
  · rw [Real.mul_self_sqrt (by linarith)]; ring
  · simp

/-- The projection of the spectrum onto `[0,1]`: evaluation at the identity. -/
def pr (χ : Spec A0) : ℝ := ev χ cl

lemma continuous_pr : Continuous pr := continuous_ev cl

lemma ev_eF_01 (χ : Spec A0) (t : ℝ) : ev χ (eF t) = 0 ∨ ev χ (eF t) = 1 := by
  have h := ev_mul χ (memLp_eF t) (memLp_eF t)
  rw [eF_mul] at h
  have : ev χ (eF t) * (ev χ (eF t) - 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

lemma ev_G (χ : Spec A0) (t : ℝ) : 0 ≤ (1 - ev χ (eF t)) * (pr χ - t) := by
  have h := ev_mul χ (memLp_G t) (memLp_G t)
  rw [G_mul, ev_mul χ ((memLp_const' 1).sub (memLp_eF t)) (memLp_cl.sub (memLp_const' t)),
    ev_sub χ (memLp_const' 1) (memLp_eF t), ev_sub χ memLp_cl (memLp_const' t),
    ev_const, ev_const] at h
  rw [pr, h]
  exact mul_self_nonneg _

lemma ev_H (χ : Spec A0) (t : ℝ) : 0 ≤ ev χ (eF t) * (t - pr χ) := by
  have h := ev_mul χ (memLp_H t) (memLp_H t)
  rw [H_mul, ev_mul χ (memLp_eF t) ((memLp_const' t).sub memLp_cl),
    ev_sub χ (memLp_const' t) memLp_cl, ev_const] at h
  rw [pr, h]
  exact mul_self_nonneg _

lemma ev_eF_of_lt (χ : Spec A0) {t : ℝ} (ht : pr χ < t) : ev χ (eF t) = 1 := by
  rcases ev_eF_01 χ t with h | h
  · have := ev_G χ t
    rw [h] at this
    linarith
  · exact h

lemma ev_eF_of_gt (χ : Spec A0) {t : ℝ} (ht : t < pr χ) : ev χ (eF t) = 0 := by
  rcases ev_eF_01 χ t with h | h
  · exact h
  · have := ev_H χ t
    rw [h] at this
    linarith

/-- If points of `K ∩ Q` approximate `x` under `pr`, then some point of `K ∩ Q` lies over `x`. -/
lemma exists_of_approx {K : Set (Spec A0)} (hK : IsCompact K) {Q : Set (Spec A0)} (hQ : IsClosed Q)
    (x : ℝ) (h : ∀ ε > 0, ∃ χ ∈ K, χ ∈ Q ∧ |pr χ - x| ≤ ε) : ∃ χ ∈ K, χ ∈ Q ∧ pr χ = x := by
  let t : ℕ → Set (Spec A0) := fun n => Q ∩ {χ | |pr χ - x| ≤ 1 / ((n : ℝ) + 1)}
  have htc : ∀ n, IsClosed (t n) := fun n =>
    hQ.inter (isClosed_le ((continuous_pr.sub continuous_const).abs) continuous_const)
  have hst : ∀ u : Finset ℕ, (K ∩ ⋂ i ∈ u, t i).Nonempty := by
    intro u
    obtain ⟨χ, hχK, hχQ, hχ⟩ := h (1 / (((u.sup id : ℕ) : ℝ) + 1)) (by positivity)
    refine ⟨χ, hχK, ?_⟩
    simp only [mem_iInter]
    intro i hi
    refine ⟨hχQ, ?_⟩
    have hle : (i : ℝ) ≤ ((u.sup id : ℕ) : ℝ) := by exact_mod_cast Finset.le_sup (f := id) hi
    show |pr χ - x| ≤ 1 / ((i : ℝ) + 1)
    calc |pr χ - x| ≤ 1 / (((u.sup id : ℕ) : ℝ) + 1) := hχ
      _ ≤ 1 / ((i : ℝ) + 1) := by gcongr
  obtain ⟨χ, hχK, hχ⟩ := hK.inter_iInter_nonempty t htc hst
  simp only [mem_iInter] at hχ
  refine ⟨χ, hχK, (hχ 0).1, ?_⟩
  by_contra hne
  have hpos : 0 < |pr χ - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  have h2 : |pr χ - x| ≤ 1 / ((n : ℝ) + 1) := (hχ n).2
  linarith

lemma countable_right_isolated (P : Set ℝ) :
    {x ∈ P | ∃ ε > 0, ∀ y ∈ P, ¬ (x < y ∧ y < x + ε)}.Countable := by
  have hex : ∀ x ∈ {x ∈ P | ∃ ε > 0, ∀ y ∈ P, ¬ (x < y ∧ y < x + ε)},
      ∃ q : ℚ, x < q ∧ ∀ y ∈ P, x < y → (q : ℝ) < y := by
    rintro x ⟨_, ε, hε, h⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    refine ⟨q, hq1, fun y hy hxy => ?_⟩
    by_contra hqy
    push Not at hqy
    exact h y hy ⟨hxy, by linarith⟩
  choose! f hf using hex
  refine MapsTo.countable_of_injOn (mapsTo_univ f _) ?_ countable_univ
  intro x hx x' hx' hxx'
  rcases lt_trichotomy x x' with hlt | heq | hgt
  · exfalso
    have h1 := (hf x hx).2 x' hx'.1 hlt
    have h2 := (hf x' hx').1
    rw [hxx'] at h1
    linarith
  · exact heq
  · exfalso
    have h1 := (hf x' hx').2 x hx.1 hgt
    have h2 := (hf x hx).1
    rw [hxx'] at h2
    linarith

lemma countable_left_isolated (P : Set ℝ) :
    {x ∈ P | ∃ ε > 0, ∀ y ∈ P, ¬ (x - ε < y ∧ y < x)}.Countable := by
  have hex : ∀ x ∈ {x ∈ P | ∃ ε > 0, ∀ y ∈ P, ¬ (x - ε < y ∧ y < x)},
      ∃ q : ℚ, (q : ℝ) < x ∧ ∀ y ∈ P, y < x → y < (q : ℝ) := by
    rintro x ⟨_, ε, hε, h⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    refine ⟨q, hq2, fun y hy hxy => ?_⟩
    by_contra hqy
    push Not at hqy
    exact h y hy ⟨by linarith, hxy⟩
  choose! f hf using hex
  refine MapsTo.countable_of_injOn (mapsTo_univ f _) ?_ countable_univ
  intro x hx x' hx' hxx'
  rcases lt_trichotomy x x' with hlt | heq | hgt
  · exfalso
    have h1 := (hf x' hx').2 x hx.1 hlt
    have h2 := (hf x hx).1
    rw [hxx'] at h2
    linarith
  · exact heq
  · exfalso
    have h1 := (hf x hx).2 x' hx'.1 hgt
    have h2 := (hf x' hx').1
    rw [hxx'] at h1
    linarith

/-- A compact set on which `pr` is injective has a countable image. -/
lemma countable_image {K : Set (Spec A0)} (hK : IsCompact K) (hinj : InjOn pr K) :
    (pr '' K).Countable := by
  set P := pr '' K
  have key : ∀ x ∈ P, (∃ ε > 0, ∀ y ∈ P, ¬ (x < y ∧ y < x + ε)) ∨
      (∃ ε > 0, ∀ y ∈ P, ¬ (x - ε < y ∧ y < x)) := by
    intro x _
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hR, hL⟩ := hcon
    push Not at hR hL
    have hQ1 : IsClosed {χ : Spec A0 | ev χ (eF x) = 1} :=
      isClosed_eq (continuous_ev _) continuous_const
    have hQ0 : IsClosed {χ : Spec A0 | ev χ (eF x) = 0} :=
      isClosed_eq (continuous_ev _) continuous_const
    obtain ⟨χ1, h1K, h1Q, h1x⟩ := exists_of_approx hK hQ1 x (by
      intro ε hε
      obtain ⟨y, ⟨χ, hχK, rfl⟩, hy1, hy2⟩ := hL ε hε
      exact ⟨χ, hχK, ev_eF_of_lt χ hy2, by rw [abs_le]; constructor <;> linarith⟩)
    obtain ⟨χ2, h2K, h2Q, h2x⟩ := exists_of_approx hK hQ0 x (by
      intro ε hε
      obtain ⟨y, ⟨χ, hχK, rfl⟩, hy1, hy2⟩ := hR ε hε
      exact ⟨χ, hχK, ev_eF_of_gt χ hy1, by rw [abs_le]; constructor <;> linarith⟩)
    have h12 := hinj h1K h2K (h1x.trans h2x.symm)
    subst h12
    simp only [Set.mem_ofPred_eq] at h1Q h2Q
    linarith
  refine ((countable_right_isolated P).union (countable_left_isolated P)).mono ?_
  intro x hx
  rcases key x hx with h | h
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr ⟨hx, h⟩

lemma measure_fiber (μ : Measure (Spec A0)) (hμ : IsInducedMeasure A0 μ) (x : ℝ) :
    μ {χ | pr χ = x} = 0 := by
  obtain ⟨hfin, _, hint⟩ := hμ
  have key : ∀ ε > 0, μ.real {χ | pr χ = x} ≤ 2 * ε := by
    intro ε hε
    set D : ℝ → ℝ := eF (x + ε) - eF (x - ε) with hDdef
    have hD : MemLp D ∞ m0 := (memLp_eF _).sub (memLp_eF _)
    have hDD : D * D = D := by
      funext y
      simp only [hDdef, Pi.mul_apply, Pi.sub_apply, eF]
      by_cases h1 : cl y < x - ε
      · have h2 : cl y < x + ε := by linarith
        simp [h1, h2]
      · by_cases h2 : cl y < x + ε <;> simp [h1, h2]
    have hD01 : ∀ χ : Spec A0, ev χ D = 0 ∨ ev χ D = 1 := by
      intro χ
      have h := ev_mul χ hD hD
      rw [hDD] at h
      have : ev χ D * (ev χ D - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    have hsub : {χ | pr χ = x} ⊆ {χ | 1 ≤ ev χ D} := by
      intro χ hχ
      simp only [Set.mem_ofPred_eq] at hχ ⊢
      rw [hDdef, ev_sub χ (memLp_eF _) (memLp_eF _), ev_eF_of_lt χ (by linarith),
        ev_eF_of_gt χ (by linarith)]
      norm_num
    have hnn : 0 ≤ᵐ[μ] (fun χ => ev χ D) :=
      ae_of_all _ fun χ => by rcases hD01 χ with h | h <;> simp [h]
    have hInt : Integrable (fun χ => ev χ D) μ :=
      Integrable.of_bound (continuous_ev D).measurable.aestronglyMeasurable 1
        (ae_of_all _ fun χ => by rcases hD01 χ with h | h <;> simp [h])
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hnn hInt 1
    have hEq : ∫ χ, ev χ D ∂μ = ∫ y, D y ∂m0 := by
      have : (fun χ => ev χ D) = fun χ => gelfand (el D hD) χ := by
        funext χ; rw [ev_of χ hD]; rfl
      rw [this, hint (el D hD)]
      exact integral_congr_ae (AEEqFun.coeFn_mk _ _)
    have hD_ae : D =ᵐ[m0] (Ico (x - ε) (x + ε)).indicator 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      simp only [hDdef, Pi.sub_apply, eF, cl_eq hy]
      by_cases h1 : y < x - ε
      · have h2 : y < x + ε := by linarith
        have h3 : y ∉ Ico (x - ε) (x + ε) := fun h => by linarith [h.1]
        simp [h1, h2, h3]
      · by_cases h2 : y < x + ε
        · have h3 : y ∈ Ico (x - ε) (x + ε) := ⟨not_lt.mp h1, h2⟩
          simp [h1, h2, h3]
        · have h3 : y ∉ Ico (x - ε) (x + ε) := fun h => h2 h.2
          simp [h1, h2, h3]
    have hm : ∫ y, D y ∂m0 ≤ 2 * ε := by
      rw [integral_congr_ae hD_ae, integral_indicator_one measurableSet_Ico]
      have h1 : m0 (Ico (x - ε) (x + ε)) ≤ volume (Ico (x - ε) (x + ε)) :=
        Measure.restrict_apply_le _ _
      have h2 : volume (Ico (x - ε) (x + ε)) = ENNReal.ofReal (2 * ε) := by
        rw [Real.volume_Ico]; ring_nf
      rw [h2] at h1
      calc m0.real (Ico (x - ε) (x + ε)) ≤ (ENNReal.ofReal (2 * ε)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        _ = 2 * ε := ENNReal.toReal_ofReal (by linarith)
    calc μ.real {χ | pr χ = x} ≤ μ.real {χ | 1 ≤ ev χ D} := measureReal_mono hsub
      _ = 1 * μ.real {χ | 1 ≤ ev χ D} := (one_mul _).symm
      _ ≤ ∫ χ, ev χ D ∂μ := hmarkov
      _ = ∫ y, D y ∂m0 := hEq
      _ ≤ 2 * ε := hm
  have h0 : μ.real {χ | pr χ = x} = 0 := by
    apply le_antisymm _ measureReal_nonneg
    by_contra hpos
    push Not at hpos
    have := key (μ.real {χ | pr χ = x} / 4) (by positivity)
    linarith
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0

lemma measure_univ_eq (μ : Measure (Spec A0)) (hμ : IsInducedMeasure A0 μ) : μ univ = 1 := by
  obtain ⟨hfin, _, hint⟩ := hμ
  have h := hint ⟨1, one_mem_A0⟩
  have h1 : (fun χ : Spec A0 => gelfand (⟨1, one_mem_A0⟩ : A0) χ) = fun _ => 1 :=
    funext fun χ => χ.2.1 one_mem_A0
  rw [h1, integral_const, smul_eq_mul, mul_one] at h
  have h2 : ∫ x, ((⟨1, one_mem_A0⟩ : A0) : ℝ →ₘ[m0] ℝ) x ∂m0 = 1 := by
    rw [integral_congr_ae (AEEqFun.coeFn_one)]
    simp
  rw [h2] at h
  rw [← ofReal_measureReal (measure_ne_top μ univ), h, ENNReal.ofReal_one]

lemma no_iso (μ : Measure (Spec A0)) (hμ : IsInducedMeasure A0 μ) :
    ¬ NaturallyIsomorphic A0 μ := by
  rintro ⟨T, U, _, hU, _, hTU, hnat⟩
  have hμ1 := measure_univ_eq μ hμ
  have hfib := measure_fiber μ hμ
  obtain ⟨hfin, hreg, _⟩ := hμ
  have hpi : ∀ᵐ x ∂m0, pr (T x) = x := by
    have h1 := hnat (el cl memLp_cl)
    filter_upwards [h1, AEEqFun.coeFn_mk cl memLp_cl.1, ae_restrict_mem measurableSet_Icc]
      with x hx1 hx2 hx3
    rw [pr, ev_of _ memLp_cl]
    change gelfand (el cl memLp_cl) (T x) = x
    rw [hx1]
    change (AEEqFun.mk cl memLp_cl.1 : ℝ →ₘ[m0] ℝ) x = x
    rw [hx2, cl_eq hx3]
  set X1 := (toMeasurable m0 {x | pr (T x) ≠ x})ᶜ with hX1def
  have hX1m : MeasurableSet X1 := (measurableSet_toMeasurable _ _).compl
  have hX1c : m0 X1ᶜ = 0 := by
    rw [hX1def, compl_compl, measure_toMeasurable]
    exact ae_iff.mp hpi
  have hX1one : m0 X1 = 1 := (prob_compl_eq_zero_iff hX1m).mp hX1c
  have hX1sub : ∀ x ∈ X1, pr (T x) = x := by
    intro x hx
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  obtain ⟨hVnm, hVμ⟩ := hU X1 hX1m.nullMeasurableSet
  have hVc : μ (U ⁻¹' X1)ᶜ = 0 := by
    rw [measure_compl₀ hVnm (measure_ne_top _ _), hVμ, hμ1, hX1one, tsub_self]
  have hWc : μ {s | T (U s) = s}ᶜ = 0 := ae_iff.mp hTU
  set S1 := U ⁻¹' X1 ∩ {s | T (U s) = s} with hS1def
  have hS1c : μ S1ᶜ = 0 := by
    rw [hS1def, compl_inter]
    exact measure_union_null hVc hWc
  have hS1nm : NullMeasurableSet S1 μ := by
    have := (NullMeasurableSet.of_null hS1c).compl
    rwa [compl_compl] at this
  have hinj : InjOn pr S1 := by
    have hpr : ∀ s ∈ S1, pr s = U s := by
      intro s hs
      have h2 : T (U s) = s := hs.2
      calc pr s = pr (T (U s)) := by rw [h2]
        _ = U s := hX1sub _ hs.1
    intro s hs s' hs' h
    have hUU : U s = U s' := by rw [← hpr s hs, ← hpr s' hs', h]
    have e1 : T (U s) = s := hs.2
    have e2 : T (U s') = s' := hs'.2
    rw [← e1, ← e2, hUU]
  obtain ⟨M, hMS, hMm, hMae⟩ := hS1nm.exists_measurable_subset_ae_eq
  have hS1univ : S1 =ᵐ[μ] (univ : Set (Spec A0)) := ae_eq_univ.mpr hS1c
  have hM1 : μ M = 1 := by rw [measure_congr (hMae.trans hS1univ), hμ1]
  obtain ⟨K, hKM, hKc, hKpos⟩ := hMm.exists_lt_isCompact_of_ne_top (measure_ne_top μ M)
    (show (0 : ℝ≥0∞) < μ M by rw [hM1]; exact zero_lt_one)
  have hKinj : InjOn pr K := hinj.mono (hKM.trans hMS)
  have hcount := countable_image hKc hKinj
  have hzero : μ K = 0 := by
    apply measure_mono_null (t := ⋃ y ∈ pr '' K, {χ | pr χ = y})
    · intro χ hχ
      simp only [mem_iUnion]
      exact ⟨pr χ, mem_image_of_mem _ hχ, rfl⟩
    · exact (measure_biUnion_null_iff hcount).mpr fun y _ => hfib y
  rw [hzero] at hKpos
  exact lt_irrefl _ hKpos

lemma closedA0 : IsClosedSubalgebraLinfty A0 := by
  refine ⟨one_mem_A0, ?_, fun f hf => hf, ?_⟩
  · intro f hf g hg
    rw [mem_A0, Lp.mem_Lp_iff_memLp] at hf hg ⊢
    exact MemLp.ae_eq (AEEqFun.coeFn_mul f g).symm (hg.mul hf)
  · have : {f : Lp ℝ ∞ m0 | (f : ℝ →ₘ[m0] ℝ) ∈ A0} = univ := eq_univ_of_forall fun f => f.2
    rw [this]
    exact isClosed_univ

lemma sepA0 : SeparatesPoints A0 := by
  refine ⟨fun _ => el cl memLp_cl, fun _ => id, fun _ => ⟨measurable_id, ?_⟩, fun x y h => h 0⟩
  filter_upwards [AEEqFun.coeFn_mk cl memLp_cl.1, ae_restrict_mem measurableSet_Icc]
    with x hx1 hx2
  change (AEEqFun.mk cl memLp_cl.1 : ℝ →ₘ[m0] ℝ) x = id x
  rw [hx1, cl_eq hx2]
  rfl

end

end OMA.Disproof314625

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314625.main) := by
  intro h
  obtain ⟨μ, hμ, hiso⟩ := h ℝ OMA.Disproof314625.m0 OMA.Disproof314625.A0
    OMA.Disproof314625.closedA0 OMA.Disproof314625.sepA0
  exact OMA.Disproof314625.no_iso μ hμ hiso
