import OMAStatements.S_mo_474407

/-!
Choose the first element of a fixed dense sequence within a geometric
tolerance. Evaluations of each approximation are measurable by a countable
case split. For each L² class the errors have summable norms and hence
are summable pointwise almost everywhere. A limsup makes a single
measurable choice, including on exceptional points.
-/

open OMA.S_mo_474407 MeasureTheory ProbabilityTheory TopologicalSpace Filter Topology
namespace RandomSites
noncomputable section

variable {X : Type} [MeasurableSpace X] {ρ : Measure X}

private lemma fast {f : H ρ} {u : ℕ → H ρ} (h : ∀ n, dist f (u n) < (1/2:ℝ)^n) :
    ∀ᵐ x ∂ρ, Tendsto (fun n => u n x) atTop (𝓝 (f x)) := by
  have hs : Summable (fun n => ‖u n - f‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
    intro n
    rw [← dist_eq_norm,dist_comm]
    exact (h n).le
  have he : ∑' n, eLpNorm (fun x => (u n - f : H ρ) x) 2 ρ ≠ ⊤ := by
    have hh := ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg (u n - f)) hs
    simp only [ofReal_norm,Lp.enorm_def] at hh
    exact hh ▸ ENNReal.ofReal_ne_top
  have hpt := summable_norm_of_tsum_eLpNorm_ne_top (p := 2) (by norm_num)
    (f := fun n x => (u n - f : H ρ) x) (fun n => Lp.aestronglyMeasurable _) he
  have hsub : ∀ᵐ x ∂ρ, ∀ n, (u n - f : H ρ) x = u n x - f x :=
    ae_all_iff.mpr (fun n => Lp.coeFn_sub _ _)
  filter_upwards [hpt,hsub] with x hx hx'
  simp_rw [hx'] at hx
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hx.tendsto_atTop_zero

private lemma chooseEval (ρ : Measure X) [SeparableSpace (H ρ)] [MeasurableSpace (H ρ)]
    [BorelSpace (H ρ)] :
    ∃ E : H ρ × X → ℝ, Measurable E ∧ (∀ f, ∀ᵐ x ∂ρ, E (f,x) = f x) := by
  classical
  let d := denseSeq (H ρ)
  have h (n : ℕ) (f : H ρ) : ∃ i : ℕ, dist f (d i) < (1/2:ℝ)^n :=
    Metric.denseRange_iff.mp (denseRange_denseSeq _) f _ (by positivity)
  let k (n : ℕ) (f : H ρ) := Nat.find (h n f)
  have hk (n : ℕ) : Measurable (k n) :=
    measurable_find (h n) (fun i => isOpen_lt (continuous_id.dist continuous_const)
      continuous_const |>.measurableSet)
  let eval (n : ℕ) (z : H ρ × X) := d (k n z.1) z.2
  have hm (n : ℕ) : Measurable (eval n) := by
    have hd : Measurable (fun z : ℕ × X => d z.1 z.2) :=
      measurable_from_prod_countable_right fun i => (Lp.stronglyMeasurable (d i)).measurable
    exact hd.comp (((hk n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨_,Measurable.limsup hm,fun f => ?_⟩
  have ht := fast (f := f) (u := fun n => d (k n f)) (fun n => Nat.find_spec (h n f))
  filter_upwards [ht] with x hx using hx.limsup_eq

private lemma pair {E : H ρ × X → ℝ} (he : ∀ f, ∀ᵐ x ∂ρ, E (f,x) = f x)
    (f g : H ρ) :
    Integrable (fun x => (E (f,x) - E (g,x))^2) ρ ∧
    (∫ x, (E (f,x) - E (g,x))^2 ∂ρ) = ‖f-g‖^2 := by
  have h : (fun x => ((f-g : H ρ) x)^2) =ᵐ[ρ] fun x => (E (f,x) - E (g,x))^2 := by
    filter_upwards [he f,he g,Lp.coeFn_sub f g] with x hf hg hx
    simp only [hf,hg,hx,Pi.sub_apply]
  refine ⟨(Lp.memLp (f-g)).integrable_sq.congr h,?_⟩
  rw [← integral_congr_ae h,← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,sq]

private lemma lawLarge {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure A} {Q : Measure B} {Z : ℕ → A → B}
    (hZ : Draws P Q Z) {f : B → ℝ} (hf : Measurable f) (hi : Integrable f Q) :
    ∀ᵐ ω ∂P, Tendsto (fun n => OMA.S_mo_474407.average n fun i => f (Z i ω)) atTop (𝓝 (∫ x, f x ∂Q)) := by
  have hiid := hZ.2.comp (fun _ => f) (fun _ => hf)
  have h (i : ℕ) : IdentDistrib (Z i) id P Q :=
    ⟨(hZ.1 i).measurable.aemeasurable, aemeasurable_id, by rw [(hZ.1 i).map_eq,Measure.map_id]⟩
  have he (i : ℕ) : IdentDistrib (f ∘ Z i) f P Q := (h i).comp hf
  rw [← (he 0).integral_eq]
  exact strong_law_ae_real (fun i => f ∘ Z i) ((he 0).integrable_iff.mpr hi)
    (fun _ _ hij => hiid.indepFun hij) (fun i => (he i).trans (he 0).symm)

private lemma gather {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℕ → ℕ → Ω → ℝ) (g : ℕ → ℝ)
    (h : ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n => f i n ω) atTop (𝓝 (g i))) :
    ∀ᵐ ω ∂P, ∀ n, Tendsto
      (fun m => OMA.S_mo_474407.average n fun i => f i m ω)
      atTop (𝓝 (OMA.S_mo_474407.average n g)) := by
  filter_upwards [ae_all_iff.mpr h] with ω hω
  intro n
  exact (tendsto_finsetSum (f := fun i m => f i m ω)
    (Finset.range n) (fun i _ => hω i)).div_const (n : ℝ)

end
end RandomSites

open RandomSites

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_474407.main := by
  intro X _ ρ _ _ _ _
  obtain ⟨E,hE,he⟩ := chooseEval ρ
  refine ⟨E,hE,he,pair he,?_⟩
  intro D _ μ _ f g hf hg hi R L
  have hL : Measurable L :=
    ((hE.comp ((hf.comp measurable_fst).prodMk measurable_snd)).sub
      (hE.comp ((hg.comp measurable_fst).prodMk measurable_snd))).pow_const 2
  have hpair (d : D) : Integrable (fun x => L (d,x)) ρ ∧
      (∫ x, L (d,x) ∂ρ) = ‖f d - g d‖^2 := pair he (f d) (g d)
  have hn (d : D) (x : X) : ‖L (d,x)‖ = L (d,x) :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg (sq_nonneg _))
  have hint : Integrable L (μ.prod ρ) := by
    refine (integrable_prod_iff hL.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun d => (hpair d).1),?_⟩
    simp_rw [hn,fun d => (hpair d).2]
    exact hi
  refine ⟨hint,?_,?_⟩
  · rw [integral_prod L hint]
    simp_rw [fun d => (hpair d).2]
    rfl
  intro Ω Ξ _ _ P Q _ _ Z S hZ hS
  have hR := lawLarge hZ ((hf.sub hg).norm.pow_const 2) hi
  filter_upwards [hR] with ω hω
  have hs (i : ℕ) :
      ∀ᵐ ξ ∂Q, Tendsto
        (fun m => OMA.S_mo_474407.average m fun j => L (Z i ω,S j ξ))
        atTop (𝓝 (‖f (Z i ω) - g (Z i ω)‖^2)) := by
    rw [← (hpair (Z i ω)).2]
    exact lawLarge hS (hL.comp (measurable_const.prodMk measurable_id))
      (hpair (Z i ω)).1
  have h := gather (P := Q)
    (fun i m ξ => OMA.S_mo_474407.average m fun j => L (Z i ω,S j ξ))
    (fun i => ‖f (Z i ω) - g (Z i ω)‖^2) hs
  filter_upwards [h] with ξ hξ
  exact ⟨hω,hξ⟩
