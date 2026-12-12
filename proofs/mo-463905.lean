import OMAStatements.S_mo_463905

/-!
# Simultaneous slow points of Lipschitz diffusions

Source: https://mathoverflow.net/questions/463905 (Nate River)
For context on the Brownian oscillation problem of Dvoretzky, see
Burgess Davis, *On Brownian slow points*, https://doi.org/10.1007/BF00532967.

The proof works directly with the Euler sums in the question. On the
grid of mesh h = 64⁻ʲ we prove, almost surely and uniformly on compact
time intervals,

  ‖ΔX‖ + ‖ΔW‖ = O(h^(1/3)),
  ‖ΔX − σ(X_left) ΔW‖ = O(h^(2/3)).

For this, take the common refinement of the two endpoint sums. The
coefficients on the common past cancel up to their modulus of continuity.
Gaussian exponentials bound the probability of a large stochastic sum
on the event of small quadratic variation, without any integrability
assumption on the initial state. This yields the two estimates by
Borel–Cantelli and deterministic chaining. A second chaining argument
at every zero of σ then gives the desired right limit.

For the converse, a block of b independent increments can hit a small
ball about a specified axis after normalization. Take b large enough
that the miss probability is less than 1/64. Use disjoint blocks strictly
to the right of each candidate time, at successively smaller scales.
There are only O(64^n) different block histories up to scale n, so
almost surely every time sees such hits arbitrarily far down the
scales. This contradicts the second estimate at a slow point where
the diffusion acts nontrivially on that axis.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology

namespace OMA.S_mo_463905

-- The Gaussian compensator for one predictable coefficient.
section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ} {W X : ℝ≥0 → Ω → State d}
  {u δ : ℝ≥0}

abbrev Op (d : ℕ) := State d →L[ℝ] State d

noncomputable def atGrid (h : ℝ≥0) (k : ℕ) := (k : ℝ≥0) * h

lemma grid_next (h : ℝ≥0) (k : ℕ) : atGrid h (k+1) = atGrid h k + h := by
  simp [atGrid, add_mul]

lemma grid_mono (h : ℝ≥0) : Monotone (atGrid h) :=
  fun _ _ hij => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) h.coe_nonneg

noncomputable def inc (X : ℝ≥0 → Ω → State d) (u δ : ℝ≥0) (ω : Ω) :=
  X (u+δ) ω - X u ω

lemma coord_meas (i : Fin d) : Measurable (fun z : State d => z i) :=
  (PiLp.continuous_apply _ _ i).measurable

lemma inc_meas (hX : Adapted F X) (u δ : ℝ≥0) :
    Measurable[F (u+δ)] (inc X u δ) :=
  (hX (u+δ)).sub ((hX u).mono (F.mono le_self_add) le_rfl)

lemma inc_indep (hW : IsBrownianInFiltration P F W) (u : ℝ≥0) (hδ : 0 < δ)
    {Y : Type*} [MeasurableSpace Y] {f : Ω → Y} (hf : Measurable[F u] f) :
    IndepFun f (inc W u δ) P := by
  have hi := hW.2.2.2 u (u+δ) (lt_add_of_pos_right _ hδ)
  rw [← BorelSpace.measurable_eq] at hi
  exact indep_of_indep_of_le_left hi (measurable_iff_comap_le.mp hf)

lemma inc_law (hW : IsBrownianInFiltration P F W) (u δ : ℝ≥0) (i : Fin d) :
    P.map (fun ω => inc W u δ ω i) = gaussianReal 0 δ :=
  ((hW.2.1 i).shift u |>.hasLaw_eval δ).map_eq

noncomputable def compensated (δ : ℝ≥0) (c y : ℝ) := c*y - (δ:ℝ)*c^2/2

lemma gaussian_factor (δ : ℝ≥0) (z c : ℝ) :
    (∫⁻ y, ENNReal.ofReal (exp (z + compensated δ c y)) ∂gaussianReal 0 δ) =
      ENNReal.ofReal (exp z) := by
  have he : (fun y => exp (z + compensated δ c y)) =
      fun y => exp (z - (δ:ℝ)*c^2/2) * exp (c*y) := by
    ext y
    rw [← exp_add, compensated]
    ring_nf
  have hi : Integrable (fun y => exp (z + compensated δ c y)) (gaussianReal 0 δ) := by
    rw [he]
    exact (integrable_exp_mul_gaussianReal _).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun y => (exp_pos _).le), he, integral_const_mul]
  have hm : (∫ y, exp (c*y) ∂gaussianReal 0 δ) = exp (0*c + (δ:ℝ)*c^2/2) :=
    mgf_gaussianReal (X := id) (by simp) _
  rw [hm, ← exp_add, zero_mul, zero_add, sub_add_cancel]

lemma indep_exp [IsProbabilityMeasure P] {z c y : Ω → ℝ} (hz : Measurable z) (hc : Measurable c) (hy : Measurable y)
    (hi : IndepFun (fun ω => (z ω,c ω)) y P) (hl : P.map y = gaussianReal 0 δ) :
    (∫⁻ ω, ENNReal.ofReal (exp (z ω + compensated δ (c ω) (y ω))) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (exp (z ω)) ∂P := by
  let G := fun v : (ℝ × ℝ) × ℝ => ENNReal.ofReal (exp (v.1.1 + compensated δ v.1.2 v.2))
  let V := fun ω => (z ω,c ω)
  have hG : Measurable G := by unfold G compensated; fun_prop
  have hV : Measurable V := hz.prodMk hc
  rw [← lintegral_map hG (hV.prodMk hy),
    hi.map_prod_eq_prod_map_map hV.aemeasurable hy.aemeasurable, hl,
    lintegral_prod G hG.aemeasurable]
  simp only [G, gaussian_factor]
  exact lintegral_map (f := fun v : ℝ × ℝ => ENNReal.ofReal (exp v.1))
    measurable_fst.exp.ennreal_ofReal hV

end

-- Accumulate compensators over a deterministic uniform grid.
section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {d : ℕ} {W X : ℝ≥0 → Ω → State d}
  {δ : ℝ≥0} {c : ℕ → Ω → ℝ}

noncomputable def realNoise (W : ℝ≥0 → Ω → State d) (δ : ℝ≥0) (j : Fin d)
    (c : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, c i ω * inc W (atGrid δ i) δ ω j

noncomputable def realVariance (δ : ℝ≥0) (c : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, (δ:ℝ) * (c i ω)^2

noncomputable def logGain (W : ℝ≥0 → Ω → State d) (δ : ℝ≥0) (j : Fin d)
    (c : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, compensated δ (t * c i ω) (inc W (atGrid δ i) δ ω j)

lemma gain_eq (W : ℝ≥0 → Ω → State d) (δ : ℝ≥0) (j : Fin d) (c : ℕ → Ω → ℝ)
    (t : ℝ) (n : ℕ) (ω : Ω) :
    logGain W δ j c t n ω =
      t * realNoise W δ j c n ω - t^2/2 * realVariance δ c n ω := by
  rw [logGain, realNoise, realVariance, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold compensated
  ring

lemma gain_meas (hW : Adapted F W) (hc : ∀ i, Measurable[F (atGrid δ i)] (c i))
    (j : Fin d) (t : ℝ) (n : ℕ) : Measurable[F (atGrid δ n)] (logGain W δ j c t n) := by
  induction n with
  | zero =>
    unfold logGain
    simp only [Finset.range_zero, Finset.sum_empty]
    exact measurable_const
  | succ n ih =>
    have hm := F.mono (show atGrid δ n ≤ atGrid δ n + δ from le_self_add)
    have hx := (coord_meas j).comp (inc_meas hW (atGrid δ n) δ)
    have htc : Measurable[F (atGrid δ n + δ)] fun ω => t * c n ω :=
      measurable_const.mul ((hc n).mono hm le_rfl)
    rw [grid_next]
    unfold logGain
    simp only [Finset.sum_range_succ]
    exact (ih.mono hm le_rfl).add ((htc.mul hx).sub
      ((measurable_const.mul (htc.pow_const 2)).div_const 2))

lemma gain_mean (hW : IsBrownianInFiltration P F W) (hδ : 0 < δ)
    (hc : ∀ i, Measurable[F (atGrid δ i)] (c i)) (j : Fin d) (t : ℝ) (n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (exp (logGain W δ j c t n ω)) ∂P) = 1 := by
  induction n with
  | zero => simp [logGain]
  | succ n ih =>
    have hz := gain_meas hW.1 hc j t n
    have htc : Measurable[F (atGrid δ n)] fun ω => t * c n ω :=
      measurable_const.mul (hc n)
    have hy := (coord_meas j).comp (inc_meas hW.1 (atGrid δ n) δ)
    have hi := inc_indep hW _ hδ (hz.prodMk htc)
    have he := indep_exp (hz.mono (F.le _) le_rfl) (htc.mono (F.le _) le_rfl)
      (hy.mono (F.le _) le_rfl) (hi.comp measurable_id (coord_meas j))
      (inc_law hW (atGrid δ n) δ j)
    apply Eq.trans _ (he.trans ih)
    simp only [logGain, Finset.sum_range_succ, Function.comp_apply]

end

-- Exponential tails on an event of bounded quadratic variation.
section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {d : ℕ} {W X : ℝ≥0 → Ω → State d}
  {δ : ℝ≥0} {c : ℕ → Ω → ℝ} {V ρ : ℝ}

lemma gain_tail (hW : IsBrownianInFiltration P F W) (hδ : 0 < δ)
    (hc : ∀ i, Measurable[F (atGrid δ i)] (c i)) (j : Fin d) (t : ℝ) (n : ℕ) (z : ℝ) :
    P {ω | z ≤ logGain W δ j c t n ω} ≤ ENNReal.ofReal (exp (-z)) := by
  let g := logGain W δ j c t n
  have hm : Measurable g := (gain_meas hW.1 hc j t n).mono (F.le _) le_rfl
  have hm' : Measurable fun ω => ENNReal.ofReal (exp (-z)) * ENNReal.ofReal (exp (g ω)) :=
    measurable_const.mul hm.exp.ennreal_ofReal
  have hb := mul_meas_ge_le_lintegral (μ := P) hm' 1
  rw [one_mul, lintegral_const_mul _ hm.exp.ennreal_ofReal, show
    (∫⁻ ω, ENNReal.ofReal (exp (g ω)) ∂P) = 1 from gain_mean hW hδ hc j t n, mul_one] at hb
  apply le_trans (measure_mono ?_) hb
  intro ω hω
  change z ≤ g ω at hω
  change 1 ≤ ENNReal.ofReal (exp (-z)) * ENNReal.ofReal (exp (g ω))
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by linarith))

lemma scalar_tail (hW : IsBrownianInFiltration P F W) (hδ : 0 < δ)
    (hc : ∀ i, Measurable[F (atGrid δ i)] (c i)) (j : Fin d) (n : ℕ)
    (hV : 0 < V) (hρ : 0 < ρ) :
    P {ω | realVariance δ c n ω ≤ V ∧ ρ < |realNoise W δ j c n ω|} ≤
      ENNReal.ofReal (2 * exp (-(ρ^2/(2*V)))) := by
  let t := ρ/V
  let z := ρ^2/(2*V)
  have ht : 0 < t := by unfold t; positivity
  have he : z = t*ρ - t^2/2 * V := by unfold z t; field_simp; ring
  have hsub : {ω | realVariance δ c n ω ≤ V ∧ ρ < |realNoise W δ j c n ω|} ⊆
      {ω | z ≤ logGain W δ j c t n ω} ∪ {ω | z ≤ logGain W δ j c (-t) n ω} := by
    rintro ω ⟨hv,hy⟩
    have hm := mul_le_mul_of_nonneg_left hv (show 0 ≤ t^2/2 by positivity)
    rcases lt_abs.mp hy with h|h
    · left
      change z ≤ logGain W δ j c t n ω
      rw [gain_eq, he]
      exact sub_le_sub (mul_le_mul_of_nonneg_left h.le ht.le) hm
    right
    change z ≤ logGain W δ j c (-t) n ω
    rw [gain_eq, he, neg_sq, neg_mul, ← mul_neg]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (by linarith) ht.le) hm
  rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (gain_tail hW hδ hc j t n z) (gain_tail hW hδ hc j (-t) n z)))

end

-- Expand operator increments along the coordinate axes.
section

variable {Ω : Type*} {d : ℕ}

noncomputable def axis (i : Fin d) : State d := EuclideanSpace.single i 1

lemma norm_axis (i : Fin d) : ‖axis i‖ = 1 := by simp [axis]

lemma sum_coord {ι : Type*} (s : Finset ι) (x : ι → State d) (i : Fin d) :
    (∑ j ∈ s, x j) i = ∑ j ∈ s, x j i :=
  map_sum (EuclideanSpace.proj i : State d →L[ℝ] ℝ) _ _

lemma by_axes (x : State d) : ∑ i, x i • axis i = x := by
  ext j
  rw [sum_coord]
  simp [axis, PiLp.smul_apply]

lemma norm_sum_coords (x : State d) : ‖x‖ ≤ ∑ i, |x i| := by
  calc
    _ = ‖∑ i, x i • axis i‖ := by rw [by_axes]
    _ ≤ ∑ i, ‖x i • axis i‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul, norm_axis]

lemma has_axis {A : Op d} (hA : A ≠ 0) : ∃ i, A (axis i) ≠ 0 := by
  by_contra! hn
  apply hA
  ext x i
  have he : A x = 0 := by
    conv_lhs => rw [← by_axes x]
    simp [map_sum, map_smul, hn]
  rw [he]
  rfl

noncomputable def noise (W : ℝ≥0 → Ω → State d) (δ : ℝ≥0)
    (C : ℕ → Ω → Op d) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, C i ω (inc W (atGrid δ i) δ ω)

noncomputable def varianceBound (δ : ℝ≥0) (C : ℕ → Ω → Op d) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, (δ:ℝ) * ‖C i ω‖^2

noncomputable def entry (C : ℕ → Ω → Op d) (r j : Fin d) (i : ℕ) (ω : Ω) :=
  C i ω (axis j) r

lemma noise_coord (W : ℝ≥0 → Ω → State d) (δ : ℝ≥0)
    (C : ℕ → Ω → Op d) (n : ℕ) (ω : Ω) (r : Fin d) :
    noise W δ C n ω r = ∑ j, realNoise W δ j (entry C r j) n ω := by
  unfold noise realNoise
  rw [sum_coord, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let x := inc W (atGrid δ i) δ ω
  change C i ω x r = ∑ j, entry C r j i ω * x j
  conv_lhs => rw [← by_axes x, map_sum, sum_coord]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
  rfl

lemma small_noise (W : ℝ≥0 → Ω → State d) (δ : ℝ≥0)
    (C : ℕ → Ω → Op d) (n : ℕ) (ω : Ω) {ρ : ℝ}
    (h : ∀ r j, |realNoise W δ j (entry C r j) n ω| ≤ ρ) :
    ‖noise W δ C n ω‖ ≤ (d:ℝ)^2 * ρ := by
  apply (norm_sum_coords _).trans
  calc
    _ ≤ ∑ _r : Fin d, ∑ _j : Fin d, ρ := by
      apply Finset.sum_le_sum
      intro r _
      rw [noise_coord]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h r j)
    _ = _ := by simp; ring

lemma entry_variance (δ : ℝ≥0) (C : ℕ → Ω → Op d) (n : ℕ) (ω : Ω) (r j : Fin d) :
    realVariance δ (entry C r j) n ω ≤ varianceBound δ C n ω := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ δ.coe_nonneg
  have he := (C i ω).le_opNorm (axis j)
  rw [norm_axis, mul_one] at he
  have hf : |entry C r j i ω| ≤ ‖C i ω‖ := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans he
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hf 2

end

-- A uniform probability bound for large operator sums with small variance.
section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {d : ℕ} {W X : ℝ≥0 → Ω → State d}
  {δ : ℝ≥0} {C : ℕ → Ω → Op d} {V ρ : ℝ}

lemma finite_cover {Y : Type*} [MeasurableSpace Y] {Q : Measure Y} {ι : Type*} [Fintype ι]
    {A : Set Y} (E : ι → Set Y) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ω ∈ A, ∃ i, ω ∈ E i) (he : ∀ i, Q (E i) ≤ ENNReal.ofReal c) :
    Q A ≤ ENNReal.ofReal (Fintype.card ι * c) := by
  apply (measure_mono (show A ⊆ ⋃ i, E i from fun ω hω => mem_iUnion.mpr (h ω hω))).trans
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum he).trans
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hc), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

lemma matrix_tail (hW : IsBrownianInFiltration P F W) (hδ : 0 < δ)
    (hC : ∀ i, Measurable[F (atGrid δ i)] (C i)) (n : ℕ)
    (hV : 0 < V) (hρ : 0 < ρ) :
    P {ω | varianceBound δ C n ω ≤ V ∧ (d:ℝ)^2 * ρ < ‖noise W δ C n ω‖} ≤
      ENNReal.ofReal (2 * (d:ℝ)^2 * exp (-(ρ^2/(2*V)))) := by
  let E := fun p : Fin d × Fin d => {ω | realVariance δ (entry C p.1 p.2) n ω ≤ V ∧
    ρ < |realNoise W δ p.2 (entry C p.1 p.2) n ω|}
  rw [show 2 * (d:ℝ)^2 * exp (-(ρ^2/(2*V))) =
    Fintype.card (Fin d × Fin d) * (2 * exp (-(ρ^2/(2*V)))) by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring]
  apply finite_cover E (by positivity)
  · rintro ω ⟨hv,hy⟩
    by_contra! hn
    apply hy.not_ge
    apply small_noise
    intro r j
    exact le_of_not_gt fun h => hn (r,j) ⟨(entry_variance δ C n ω r j).trans hv, h⟩
  intro p
  have hc : ∀ i, Measurable[F (atGrid δ i)] (entry C p.1 p.2 i) :=
    fun i => (coord_meas p.1).comp
      ((ContinuousLinearMap.measurable_apply (axis p.2)).comp (hC i))
  exact scalar_tail hW hδ hc p.2 n hV hρ

end

-- Rewrite each endpoint sum exactly on the common subdivision.
section

variable {Ω : Type*} {d : ℕ}

lemma grid_zero (δ : ℝ≥0) : atGrid δ 0 = 0 := by simp [atGrid]

lemma grid_add (δ : ℝ≥0) (j k : ℕ) :
    atGrid δ (j+k) = atGrid δ j + atGrid δ k := by simp [atGrid, add_mul]

lemma grid_mul (δ : ℝ≥0) (j k : ℕ) :
    atGrid δ (j*k) = atGrid (atGrid δ k) j := by simp [atGrid, mul_assoc]

lemma grid_subdiv (h : ℝ≥0) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    atGrid (h/N) (k*N) = atGrid h k := by
  rw [grid_mul, show atGrid (h/N) N = h from mul_div_cancel₀ _ (by positivity)]

lemma grid_time (h : ℝ≥0) (k N j : ℕ) :
    gridTime (atGrid h k) N j = atGrid (h/N) (j*k) := by
  unfold gridTime atGrid
  push_cast
  rw [← mul_div_assoc]
  ring

lemma sum_blocks {Y : Type*} [AddCommMonoid Y] (g : ℕ → Y) (k N : ℕ) :
    (∑ i ∈ Finset.range (k*N), g i) =
      ∑ j ∈ Finset.range N, ∑ r ∈ Finset.range k, g (j*k+r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, Nat.mul_comm k N]

lemma inc_sum (W : ℝ≥0 → Ω → State d) (δ : ℝ≥0) (i k : ℕ) (ω : Ω) :
    (∑ r ∈ Finset.range k, inc W (atGrid δ (i+r)) δ ω) =
      W (atGrid δ (i+k)) ω - W (atGrid δ i) ω := by
  have he := Finset.sum_range_sub (fun r => W (atGrid δ (i+r)) ω) k
  simpa only [inc, ← Nat.add_assoc, grid_next, Nat.add_zero] using he

def rep (k i : ℕ) := i / k * k

lemma rep_le (k i : ℕ) : rep k i ≤ i := Nat.div_mul_le_self _ _

lemma rep_block (j k r : ℕ) (hr : r < k) : rep k (j*k+r) = j*k := by
  rw [rep, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]

noncomputable def frozen {Y : Type*} (X : ℝ≥0 → Ω → State d) (g : State d → Y)
    (δ : ℝ≥0) (k i : ℕ) (ω : Ω) := g (X (atGrid δ (rep k i)) ω)

noncomputable def incrementTerm (W : ℝ≥0 → Ω → State d) (δ : ℝ≥0)
    (D : ℕ → Ω → State d) (C : ℕ → Ω → Op d) (i : ℕ) (ω : Ω) :=
  (δ:ℝ) • D i ω + C i ω (inc W (atGrid δ i) δ ω)

lemma one_block (W : ℝ≥0 → Ω → State d) (δ : ℝ≥0) (i k : ℕ) (ω : Ω)
    (y : State d) (A : Op d) :
    (∑ r ∈ Finset.range k, ((δ:ℝ) • y + A (inc W (atGrid δ (i+r)) δ ω))) =
      ((k:ℝ) * δ) • y + A (W (atGrid δ (i+k)) ω - W (atGrid δ i) ω) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← map_sum,
    inc_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

lemma sum_refine (X W : ℝ≥0 → Ω → State d) (μ : State d → State d) (σ : State d → Op d)
    (h : ℝ≥0) (k p : ℕ) (ω : Ω) :
    let N := 2^p
    let δ := h / (N:ℕ)
    sdeSum μ σ X W (atGrid h k) p ω =
      ∑ i ∈ Finset.range (k*N), incrementTerm W δ (frozen X μ δ k) (frozen X σ δ k) i ω := by
  intro N δ
  rw [sdeSum]
  change (∑ j ∈ Finset.range N, _) = _
  rw [sum_blocks]
  apply Finset.sum_congr rfl
  intro j _
  simp only [grid_time]
  have he : (atGrid h k : ℝ) / N = (k:ℝ) * δ := by
    unfold atGrid δ
    push_cast
    ring
  rw [he, Nat.succ_mul, ← one_block]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [incrementTerm, frozen, rep_block j k r (Finset.mem_range.mp hr), δ, N]

end

-- Separate the differences of the drift and stochastic terms.
section

variable {Ω : Type*} {d : ℕ}

noncomputable def contrast {Y : Type*} [Sub Y] (X : ℝ≥0 → Ω → State d) (g : State d → Y)
    (δ : ℝ≥0) (k N : ℕ) (a : Ω → Y) (i : ℕ) (ω : Ω) :=
  frozen X g δ (k+1) i ω - if i < k*N then frozen X g δ k i ω else a ω

noncomputable def driftTotal (δ : ℝ≥0) (D : ℕ → Ω → State d) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, (δ:ℝ) • D i ω

noncomputable def residual (X W : ℝ≥0 → Ω → State d) (A : Ω → Op d) (u h : ℝ≥0) (ω : Ω) :=
  inc X u h ω - A ω (inc W u h ω)

noncomputable def approxResidual (X W : ℝ≥0 → Ω → State d) (μ : State d → State d)
    (σ : State d → Op d) (A : Ω → Op d) (u h : ℝ≥0) (p : ℕ) (ω : Ω) :=
  (sdeSum μ σ X W (u+h) p ω - sdeSum μ σ X W u p ω) - A ω (inc W u h ω)

lemma prefix_sum (f g : ℕ → State d) (a b : ℕ) :
    (∑ i ∈ Finset.range (a+b), if i < a then f i else g i) =
      (∑ i ∈ Finset.range a, f i) + ∑ r ∈ Finset.range b, g (a+r) := by
  rw [Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
  exact Finset.sum_congr rfl fun r _ => if_neg (by omega)

lemma residual_refine (X W : ℝ≥0 → Ω → State d) (μ : State d → State d) (σ : State d → Op d)
    (A : Ω → Op d) (h : ℝ≥0) (k p : ℕ) (ω : Ω) :
    let N := 2^p
    let δ := h / (N:ℕ)
    approxResidual X W μ σ A (atGrid h k) h p ω =
      driftTotal δ (contrast X μ δ k N (fun _ => 0)) ((k+1)*N) ω +
      noise W δ (contrast X σ δ k N A) ((k+1)*N) ω := by
  intro N δ
  let term := fun m i => incrementTerm W δ (frozen X μ δ m) (frozen X σ δ m) i ω
  let corr := fun i => A ω (inc W (atGrid δ i) δ ω)
  have hN : 0 < N := by unfold N; positivity
  have hend : (∑ r ∈ Finset.range N, corr (k*N+r)) = A ω (inc W (atGrid h k) h ω) := by
    unfold corr
    rw [← map_sum, inc_sum, ← Nat.succ_mul, show δ = h/N by rfl,
      grid_subdiv _ hN, grid_subdiv _ hN, grid_next]
    rfl
  rw [approxResidual, ← grid_next, sum_refine, sum_refine]
  change ((∑ i ∈ Finset.range ((k+1)*N), term (k+1) i) -
    (∑ i ∈ Finset.range (k*N), term k i)) - A ω (inc W (atGrid h k) h ω) = _
  rw [← hend, sub_sub, ← prefix_sum, ← Nat.succ_mul, ← Finset.sum_sub_distrib,
    driftTotal, noise, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i < k*N
  · simp only [term, incrementTerm, contrast, if_pos hi, smul_sub,
      sub_apply]
    abel
  simp only [term, corr, incrementTerm, contrast, if_neg hi, sub_zero,
    sub_apply]
  abel

lemma contrast_meas {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → State d} (hX : Adapted F X)
    {σ : State d → Op d} (hσ : Measurable σ) {δ : ℝ≥0} {k N : ℕ}
    {A : Ω → Op d} (hA : Measurable[F (atGrid δ (k*N))] A) (i : ℕ) :
    Measurable[F (atGrid δ i)] (contrast X σ δ k N A i) := by
  have hf : ∀ j, Measurable[F (atGrid δ i)] (frozen X σ δ j i) :=
    fun j => hσ.comp ((hX _).mono (F.mono (grid_mono δ (rep_le j i))) le_rfl)
  by_cases hi : i < k*N
  · unfold contrast
    simp only [if_pos hi]
    exact (hf _).sub (hf _)
  unfold contrast
  simp only [if_neg hi]
  exact (hf _).sub (hA.mono (F.mono (grid_mono δ (le_of_not_gt hi))) le_rfl)

end

-- Control the coefficients on the common past and the final interval separately.
section

variable {Ω Y : Type*} {d : ℕ} [NormedAddCommGroup Y]
  {X : ℝ≥0 → Ω → State d} {ω : Ω}

lemma near_rep (δ : ℝ≥0) {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k+1) (i : ℕ) :
    dist (atGrid δ (rep j i)) (atGrid δ i) ≤ ((k:ℝ)+1)*δ := by
  have hi : i ≤ rep j i + (k+1) := by
    have he := Nat.mod_add_div i j
    rw [Nat.mul_comm j] at he
    unfold rep
    have := Nat.mod_lt i hj
    omega
  have hl := NNReal.coe_le_coe.mpr (grid_mono δ hi)
  rw [grid_add] at hl
  simp only [NNReal.coe_add] at hl
  have hf := NNReal.coe_le_coe.mpr (grid_mono δ (rep_le j i))
  rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr hf)]
  have he : (atGrid δ (k+1) : ℝ) = ((k:ℝ)+1)*δ := by simp [atGrid]
  linarith

lemma uniform_freeze {g : State d → Y} (hg : Continuous g)
    (hX : Continuous fun t => X t ω) (h : ℝ≥0) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, let N := 2^p
                         let δ := h / (N:ℕ)
                         ∀ j : ℕ, 0 < j → j ≤ k+1 → ∀ i < (k+1)*N,
                         dist (frozen X g δ j i ω) (g (X (atGrid δ i) ω)) < ε := by
  let v := atGrid h (k+1)
  have hc : ContinuousOn (fun t => g (X t ω)) (Icc 0 v) := (hg.comp hX).continuousOn
  obtain ⟨r,hr,hm⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  have ht := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop
    (h:ℝ)).const_mul ((k:ℝ)+1)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with p hp
  let N : ℕ := 2^p
  let δ := h / N
  intro _ _ j hj hjk i hi
  have hN : 0 < N := by unfold N; positivity
  have hi' : atGrid δ i ≤ v := (grid_mono δ hi.le).trans (grid_subdiv h hN (k+1)).le
  have hr' : atGrid δ (rep j i) ≤ v := (grid_mono δ (rep_le j i)).trans hi'
  apply hm _ ⟨zero_le,hr'⟩ _ ⟨zero_le,hi'⟩
  apply (near_rep δ hj hjk i).trans_lt
  simpa [δ, N] using hp

noncomputable def allowance (k N : ℕ) (C : ℝ) (i : ℕ) :=
  if i < k*N then C/((k:ℝ)+1) else 2*C

lemma uniform_contrast {g : State d → Y} (hg : Continuous g)
    (hX : Continuous fun t => X t ω) {h : ℝ≥0} {k : ℕ} {a : Ω → Y} {C : ℝ} (hC : 0 < C)
    (hb : ∀ t ∈ Icc (atGrid h k) (atGrid h (k+1)), ‖g (X t ω) - a ω‖ ≤ C) :
    ∀ᶠ p : ℕ in atTop, let N := 2^p
                         let δ := h / (N:ℕ)
                         ∀ i < (k+1)*N, ‖contrast X g δ k N a i ω‖ ≤ allowance k N C i := by
  let e := C/((k:ℝ)+1)/2
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ C := by
    unfold e
    have ht : C / ((k:ℝ)+1) ≤ C := div_le_self hC.le (by simp)
    linarith
  filter_upwards [uniform_freeze hg hX h k he] with p hp
  intro N δ i hi
  have h1 := hp (k+1) (by omega) le_rfl i hi
  rw [contrast, allowance, ← dist_eq_norm]
  by_cases hlt : i < k*N
  · have h2 := hp k (Nat.pos_of_ne_zero (by intro hk; simp [hk] at hlt)) (by omega) i hi
    rw [if_pos hlt, if_pos hlt]
    apply (dist_triangle_right _ _ (g (X (atGrid δ i) ω))).trans
    exact le_trans (add_le_add h1.le h2.le) (le_of_eq (by unfold e; ring))
  rw [if_neg hlt, if_neg hlt]
  apply (dist_triangle _ (g (X (atGrid δ i) ω)) _).trans
  have hN : 0 < N := by unfold N; positivity
  have hi' : atGrid δ i ∈ Icc (atGrid h k) (atGrid h (k+1)) := by
    rw [← grid_subdiv h hN k, ← grid_subdiv h hN (k+1)]
    exact ⟨grid_mono δ (le_of_not_gt hlt), grid_mono δ hi.le⟩
  rw [two_mul]
  exact add_le_add (h1.le.trans he') (by rw [dist_eq_norm]; exact hb _ hi')

end

-- Sum the deterministic bounds on the drift and quadratic variation.
section

variable {Ω : Type*} {d : ℕ} {k N : ℕ} {h : ℝ≥0} {K C : ℝ}

lemma allowance_sum (h : ℝ≥0) (k : ℕ) (hN : 0 < N) (C : ℝ) (g : ℝ → ℝ) :
    (∑ i ∈ Finset.range ((k+1)*N), ((h / (N:ℕ) : ℝ≥0) : ℝ) * g (allowance k N C i)) =
      (h:ℝ) * (k * g (C/(k+1)) + g (2*C)) := by
  let δ := ((h / (N:ℕ) : ℝ≥0) : ℝ)
  have he : (∑ i ∈ Finset.range ((k+1)*N), δ * g (allowance k N C i)) =
      (∑ _i ∈ Finset.range (k*N), δ * g (C/(k+1))) +
      (∑ _i ∈ Finset.range N, δ * g (2*C)) := by
    rw [Nat.succ_mul, Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [allowance, if_pos (Finset.mem_range.mp hi)]
    apply Finset.sum_congr rfl
    intro i _
    rw [allowance, if_neg (by omega)]
  rw [he, Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
    nsmul_eq_mul, nsmul_eq_mul]
  unfold δ
  push_cast
  field_simp

lemma drift_bound {D : ℕ → Ω → State d} {ω : Ω} (hN : 0 < N) (hC : 0 < C)
    (hb : ∀ i < (k+1)*N, ‖D i ω‖ ≤ allowance k N C i) :
    ‖driftTotal (h/N) D ((k+1)*N) ω‖ ≤ 3*C*h := by
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ i ∈ Finset.range ((k+1)*N),
    ((h / (N:ℕ) : ℝ≥0) : ℝ) * id (allowance k N C i))
  · apply Finset.sum_le_sum
    intro i hi
    rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hb _ (Finset.mem_range.mp hi)) (NNReal.coe_nonneg _)
  rw [allowance_sum h k hN C id, mul_comm (3*C)]
  apply mul_le_mul_of_nonneg_left _ h.coe_nonneg
  have hk : (k:ℝ) * (C / (k+1)) ≤ C := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  simp only [id_eq]
  linarith

lemma variance_bound {A : ℕ → Ω → Op d} {ω : Ω} (hN : 0 < N) (_hK : 0 < K)
    (hb : ∀ i < (k+1)*N, ‖A i ω‖ ≤ allowance k N K i) :
    varianceBound (h/N) A ((k+1)*N) ω ≤ 8*K^2*h := by
  apply le_trans (b := ∑ i ∈ Finset.range ((k+1)*N),
    ((h / (N:ℕ) : ℝ≥0) : ℝ) * (allowance k N K i)^2)
  · apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (hb _ (Finset.mem_range.mp hi)) 2) (NNReal.coe_nonneg _)
  rw [allowance_sum h k hN K (fun t => t^2), mul_comm (8*K^2)]
  apply mul_le_mul_of_nonneg_left _ h.coe_nonneg
  have hk : (k:ℝ) * (K / (k+1))^2 ≤ K^2 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (K^2)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [show (0:ℝ) ≤ k by positivity]) (sq_nonneg _)
  nlinarith

end

-- Pass through an almost surely convergent subsequence of the two endpoint sums.
section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ} {W X : ℝ≥0 → Ω → State d}
  {μ : State d → State d} {σ : State d → Op d} {A : Ω → Op d}
  {h : ℝ≥0} {k : ℕ} {C K ρ : ℝ}

structure Dynamics (P : Measure Ω) (F : Filtration ℝ≥0 m) (W X : ℝ≥0 → Ω → State d)
    (μ : State d → State d) (σ : State d → Op d) : Prop where
  bm : IsBrownianInFiltration P F W
  adapted : Adapted F X
  cont : ∀ᵐ ω ∂P, Continuous fun t => X t ω
  drift : Continuous μ
  diffusion : Continuous σ
  law : ∀ t : ℝ≥0, TendstoInMeasure P (sdeSum μ σ X W t)
    atTop (fun ω => X t ω - X 0 ω)

def zone (X W : ℝ≥0 → Ω → State d) (μ : State d → State d) (σ : State d → Op d)
    (A : Ω → Op d) (h : ℝ≥0) (k : ℕ) (C K ρ : ℝ) : Set Ω :=
  {ω | (∀ t ∈ Icc (atGrid h k) (atGrid h (k+1)), ‖μ (X t ω)‖ ≤ C) ∧
    (∀ t ∈ Icc (atGrid h k) (atGrid h (k+1)), ‖σ (X t ω) - A ω‖ ≤ K) ∧
    3*C*h + (d:ℝ)^2*ρ < ‖residual X W A (atGrid h k) h ω‖}

def noiseEvent (W : ℝ≥0 → Ω → State d) (δ : ℝ≥0) (L : ℕ → Ω → Op d)
    (n : ℕ) (V ρ : ℝ) : Set Ω :=
  {ω | varianceBound δ L n ω ≤ V ∧ (d:ℝ)^2*ρ < ‖noise W δ L n ω‖}

def fineEvent (X W : ℝ≥0 → Ω → State d) (σ : State d → Op d)
    (A : Ω → Op d) (h : ℝ≥0) (k : ℕ) (K ρ : ℝ) (p : ℕ) : Set Ω :=
  let N : ℕ := 2^p
  let δ := h / N
  noiseEvent W δ (contrast X σ δ k N A) ((k+1)*N) (8*K^2*h) ρ

lemma zone_transfer {ω : Ω} (hc : Continuous fun t => X t ω)
    (hμ : Continuous μ) (hσ : Continuous σ) (hC : 0 < C) (hK : 0 < K)
    (hω : ω ∈ zone X W μ σ A h k C K ρ) :
    ∀ᶠ p in atTop, 3*C*h + (d:ℝ)^2*ρ <
      ‖approxResidual X W μ σ A (atGrid h k) h p ω‖ → ω ∈ fineEvent X W σ A h k K ρ p := by
  have h1 := uniform_contrast hμ hc (h := h) (k := k) (a := fun _ => 0)
    hC (by simpa using hω.1)
  have h2 := uniform_contrast hσ hc hK hω.2.1
  filter_upwards [h1,h2] with p hp hq
  intro he
  let N : ℕ := 2^p
  have hN : 0 < N := by unfold N; positivity
  rw [residual_refine] at he
  have hb := drift_bound (h := h) hN hC hp
  refine ⟨variance_bound (h := h) hN hK hq, ?_⟩
  apply lt_of_add_lt_add_left (a := 3*C*h)
  exact (he.trans_le (norm_add_le _ _)).trans_le (add_le_add hb le_rfl)

lemma residual_subseq (hS : Dynamics P F W X μ σ) (u h : ℝ≥0) (A : Ω → Op d) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ ∀ᵐ ω ∂P,
      Tendsto (fun i => approxResidual X W μ σ A u h (n i) ω) atTop
        (𝓝 (residual X W A u h ω)) := by
  obtain ⟨a,ha,h₁⟩ := (hS.law u).exists_seq_tendsto_ae'
  obtain ⟨b,hb,h₂⟩ := ((hS.law (u+h)).comp ha).exists_seq_tendsto_ae'
  refine ⟨a ∘ b,ha.comp hb,?_⟩
  filter_upwards [h₁,h₂] with ω h₁ h₂
  have ht := (h₂.sub (h₁.comp hb)).sub_const (A ω (inc W u h ω))
  rw [sub_sub_sub_cancel_right] at ht
  exact ht

end

-- Transfer the probability bound to the actual increment, with no exceptional set of times fixed here.
section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {d : ℕ} {W X : ℝ≥0 → Ω → State d}
  {μ : State d → State d} {σ : State d → Op d} {A : Ω → Op d}
  {h : ℝ≥0} {k : ℕ} {C K ρ : ℝ}

lemma lower_limit_bound {Y : Type*} [MeasurableSpace Y] {Q : Measure Y} {A : Set Y}
    {E : ℕ → Set Y} {b : ℝ≥0∞} (hE : ∀ n, Q (E n) ≤ b)
    (ha : ∀ᵐ ω ∂Q, ω ∈ A → ∀ᶠ n in atTop, ω ∈ E n) : Q A ≤ b := by
  let U := fun i => {ω | ∀ n ≥ i, ω ∈ E n}
  have hm : Monotone U := fun _ _ hi _ hω n hn => hω n (hi.trans hn)
  have hsub : A ≤ᵐ[Q] ⋃ i, U i := by
    filter_upwards [ha] with ω hω
    intro h
    obtain ⟨i,hi⟩ := eventually_atTop.mp (hω h)
    exact mem_iUnion.mpr ⟨i,hi⟩
  apply (measure_mono_ae hsub).trans
  rw [hm.measure_iUnion]
  exact iSup_le fun i => le_trans (measure_mono (fun _ hω => hω i le_rfl)) (hE i)

lemma fine_bound (hS : Dynamics P F W X μ σ) (hh : 0 < h) (hK : 0 < K) (hρ : 0 < ρ)
    (hA : Measurable[F (atGrid h k)] A) (p : ℕ) :
    P (fineEvent X W σ A h k K ρ p) ≤
      ENNReal.ofReal (2 * (d:ℝ)^2 * exp (-(ρ^2/(16*K^2*h)))) := by
  let N : ℕ := 2^p
  let δ := h / N
  have hN : 0 < N := by unfold N; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hm : Measurable[F (atGrid δ (k*N))] A := by
    unfold δ
    rwa [grid_subdiv _ hN]
  rw [show 16*K^2*(h:ℝ) = 2*(8*K^2*h) by ring]
  exact matrix_tail hS.bm hδ (contrast_meas hS.adapted hS.diffusion.measurable hm) _
    (by positivity) hρ

lemma zone_bound (hS : Dynamics P F W X μ σ) (hh : 0 < h)
    (hC : 0 < C) (hK : 0 < K) (hρ : 0 < ρ)
    (hA : Measurable[F (atGrid h k)] A) :
    P (zone X W μ σ A h k C K ρ) ≤
      ENNReal.ofReal (2 * (d:ℝ)^2 * exp (-(ρ^2/(16*K^2*h)))) := by
  obtain ⟨n,hn,hsub⟩ := residual_subseq hS (atGrid h k) h A
  apply lower_limit_bound (E := fun i => fineEvent X W σ A h k K ρ (n i))
    (fun i => fine_bound hS hh hK hρ hA (n i))
  filter_upwards [hS.cont,hsub] with ω hc ht
  intro hω
  have he := hn.eventually (zone_transfer hc hS.drift hS.diffusion hC hK hω)
  exact (ht.norm.eventually (lt_mem_nhds hω.2.2)).mp he

end

-- Time, oscillation and square-root scales, and a summable probability bound.
section

noncomputable def tick (j : ℕ) : ℝ≥0 := (1/64)^j

noncomputable def osc (j : ℕ) : ℝ := (1/4)^j

noncomputable def rootTick (j : ℕ) : ℝ := (1/8)^j

lemma tick_pos (j : ℕ) : 0 < tick j := by unfold tick; positivity

lemma osc_pos (j : ℕ) : 0 < osc j := by unfold osc; positivity

lemma root_pos (j : ℕ) : 0 < rootTick j := by unfold rootTick; positivity

lemma tick_coe (j : ℕ) : (tick j : ℝ) = (1/64)^j := by simp [tick]

lemma tick_sqrt (j : ℕ) : Real.sqrt (tick j) = rootTick j := by
  rw [tick_coe, rootTick, show (1/64:ℝ) = (1/8)^2 by norm_num,
    ← pow_mul, Nat.mul_comm 2 j, pow_mul, Real.sqrt_sq (by positivity)]

lemma tick_tendsto : Tendsto tick atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma tick_dom (j : ℕ) : (tick j : ℝ) ≤ osc j ^ 2 := by
  rw [tick_coe, osc, ← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma osc_mono : Antitone osc :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma osc_next (j : ℕ) : osc (j+1) = osc j / 4 := by
  rw [osc, osc, pow_succ]
  ring

lemma root_next (j : ℕ) : rootTick (j+1) = rootTick j / 8 := by
  rw [rootTick, rootTick, pow_succ]
  ring

lemma osc_ratio (j : ℕ) : osc j ^ 2 / rootTick j = (1/2)^j := by
  rw [osc, rootTick, ← pow_mul, Nat.mul_comm, pow_mul, ← div_pow]
  norm_num

lemma scale_ratio {K : ℝ} (hK : 0 < K) (j : ℕ) :
    (K * osc j)^2 / (16*K^2*tick j) = 4^j / 16 := by
  rw [tick_coe, mul_pow, osc, ← pow_mul, Nat.mul_comm j, pow_mul]
  have he : ((1/4:ℝ)^2)^j = (4:ℝ)^j * (1/64)^j := by rw [← mul_pow]; norm_num
  rw [he]
  field_simp

lemma decay_large (j : ℕ) (hj : 8 ≤ j) : 8 * (j:ℝ) ≤ 4^j / 16 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ]
    push_cast
    have : (8:ℝ) ≤ j := by exact_mod_cast hj
    linarith

lemma decay (j : ℕ) :
    (64:ℝ)^j * exp (-(4^j/16)) ≤ exp 64 * osc j := by
  have he : -(4^j/16:ℝ) ≤ 64 + j*(-8) := by
    by_cases hj : 8 ≤ j
    · linarith [decay_large j hj]
    have hj' : (j:ℝ) ≤ 8 := by exact_mod_cast le_of_not_ge hj
    linarith [show (0:ℝ) ≤ 4^j by positivity]
  have hs : exp (-8) ≤ 1/256 := by
    rw [exp_neg, inv_eq_one_div]
    have hm := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show (2:ℝ) ≤ exp 1 by linarith [Real.add_one_le_exp 1]) 8
    rw [← Real.exp_nat_mul] at hm
    norm_num at hm
    gcongr
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity : (0:ℝ) ≤ 64^j)).trans
  rw [exp_add, Real.exp_nat_mul, mul_left_comm, ← mul_pow, osc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (exp_pos _).le

end

-- With probability one, eventually no bad edge occurs on any fixed compact interval.
section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {d : ℕ} {W X : ℝ≥0 → Ω → State d}
  {μ : State d → State d} {σ : State d → Op d} {A : Ω → Op d}
  {h : ℝ≥0} {k : ℕ} {C K ρ : ℝ}

lemma ae_grid {Y : Type*} [MeasurableSpace Y] {Q : Measure Y} (L : ℕ) (E : ℕ → ℕ → Set Y)
    {c : ℝ} (hc : 0 ≤ c) (he : ∀ j k, Q (E j k) ≤ ENNReal.ofReal (c * exp (-(4^j/16)))) :
    ∀ᵐ ω ∂Q, ∀ᶠ j in atTop, ∀ k < L*64^j, ω ∉ E j k := by
  let U := fun j => ⋃ i : Fin (L*64^j), E j i.val
  let b := fun j => L * c * exp 64 * osc j
  have hb : ∀ j, Q (U j) ≤ ENNReal.ofReal (b j) := by
    intro j
    apply le_trans (finite_cover (Q := Q) (A := U j)
      (fun i : Fin (L*64^j) => E j i.val)
      (show 0 ≤ c * exp (-(4^j/16)) by positivity)
      (fun _ hω => mem_iUnion.mp hω) (fun i => he j i.val))
    apply ENNReal.ofReal_le_ofReal
    rw [Fintype.card_fin]
    push_cast
    unfold b
    apply le_trans (le_of_eq (show (L:ℝ) * 64^j * (c * exp (-(4^j/16))) =
      L*c * (64^j * exp (-(4^j/16))) by ring))
    rw [mul_assoc ((L:ℝ)*c) (exp 64)]
    exact mul_le_mul_of_nonneg_left (decay j) (by positivity)
  have hs : Summable b := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have ht := ENNReal.tsum_le_tsum hb
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by unfold b osc; positivity) hs] at ht
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht)]
    with ω hω
  exact hω.mono fun j hj k hk hmem => hj (mem_iUnion.mpr ⟨⟨k,hk⟩,hmem⟩)

lemma grid_control (hS : Dynamics P F W X μ σ) (hC : 0 < C) (L : ℕ)
    (B : ℕ → ℕ → Ω → Op d) (hB : ∀ j k, Measurable[F (atGrid (tick j) k)] (B j k))
    (g : ℕ → ℝ) (hg : ∀ j, 0 < g j) :
    ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ∀ k < L*64^j,
      (∀ t ∈ Icc (atGrid (tick j) k) (atGrid (tick j) (k+1)), ‖μ (X t ω)‖ ≤ C) →
      (∀ t ∈ Icc (atGrid (tick j) k) (atGrid (tick j) (k+1)),
        ‖σ (X t ω) - B j k ω‖ ≤ g j) →
      ‖residual X W (B j k) (atGrid (tick j) k) (tick j) ω‖ ≤
        3*C*tick j + (d:ℝ)^2*(g j * osc j) := by
  let E := fun j k => zone X W μ σ (B j k) (tick j) k C (g j) (g j * osc j)
  have he : ∀ j k, P (E j k) ≤ ENNReal.ofReal (2 * (d:ℝ)^2 * exp (-(4^j/16))) := by
    intro j k
    have hb := zone_bound hS (tick_pos j) hC (hg j) (mul_pos (hg j) (osc_pos j)) (hB j k)
    rwa [scale_ratio (hg j)] at hb
  filter_upwards [ae_grid L E (by positivity) he] with ω hω
  exact hω.mono fun j hj k hk h₁ h₂ => le_of_not_gt fun h => hj k hk ⟨h₁,h₂,h⟩

end

-- Brownian motion itself satisfies the identity equation.
section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {d : ℕ} {W X : ℝ≥0 → Ω → State d}
  {μ : State d → State d} {σ : State d → Op d} {A : Ω → Op d}
  {h : ℝ≥0} {k : ℕ} {C K ρ : ℝ}

lemma identity_dyn (hW : IsBrownianInFiltration P F W) :
    Dynamics P F W W (fun _ => 0) (fun _ => ContinuousLinearMap.id ℝ (State d)) := by
  refine ⟨hW,hW.1,?_,continuous_const,continuous_const,?_⟩
  · have hb := ae_all_iff.mpr fun i => (hW.2.1 i).cont
    filter_upwards [hb] with ω hω
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
      ((continuous_pi_iff (f := fun t i => W t ω i)).mpr hω)
  intro t
  have he : sdeSum (fun _ => 0) (fun _ => ContinuousLinearMap.id ℝ (State d)) W W t =
      fun _ : ℕ => fun ω => W t ω - W 0 ω := by
    ext n ω i
    have hN : 0 < (2:ℕ)^n := by positivity
    have h1 : gridTime t (2^n) (2^n) = t := mul_div_cancel_right₀ _ (by positivity)
    have h0 : gridTime t (2^n) 0 = 0 := by simp [gridTime]
    have hv := Finset.sum_range_sub (fun j => W (gridTime t (2^n) j) ω) (2^n)
    rw [h1,h0] at hv
    simpa only [sdeSum, smul_zero, zero_add, ContinuousLinearMap.id_apply] using
      congrArg (fun x : State d => x i) hv
  rw [he]
  exact tendstoInMeasure_of_tendsto_ae
    (fun _ => (hW.1.measurable.sub hW.1.measurable).aestronglyMeasurable)
    (Eventually.of_forall fun _ => tendsto_const_nhds)

noncomputable def point (j k : ℕ) := atGrid (tick j) k

lemma point_next (j k : ℕ) : point j (k+1) = point j k + tick j := grid_next _ _

lemma point_mono (j : ℕ) : Monotone (point j) := grid_mono _

lemma level_end (L j : ℕ) : point j (L*64^j) = L := by
  unfold point atGrid tick
  push_cast
  rw [div_pow, one_pow]
  field_simp

lemma cell_le {L j k : ℕ} (hk : k < L*64^j) {t : ℝ≥0}
    (ht : t ∈ Icc (point j k) (point j (k+1))) : t ≤ L :=
  ht.2.trans (((point_mono j hk)).trans (level_end L j).le)

def EdgeControl (x : ℝ≥0 → State d) (L : ℕ) (B : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ k < L*64^j, dist (x (point j (k+1))) (x (point j k)) ≤ B * osc j

lemma compact_bound {Y : Type*} [NormedAddCommGroup Y] {g : ℝ≥0 → Y}
    (hg : Continuous g) (L : ℕ) : ∃ c : ℕ, ∀ t ≤ (L:ℝ≥0), ‖g t‖ ≤ (c:ℝ)+1 := by
  obtain ⟨b,hb⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := (L:ℝ≥0))).image hg.norm |>.bddAbove
  obtain ⟨c,hc⟩ := exists_nat_gt b
  exact ⟨c, fun t ht => (hb (mem_image_of_mem _ (show t ∈ Icc 0 (L:ℝ≥0) from ⟨zero_le,ht⟩))).trans
    (by linarith)⟩

end

-- First control the uncorrected increments on the grid.
section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {d : ℕ} {W X : ℝ≥0 → Ω → State d}
  {μ : State d → State d} {σ : State d → Op d} {A : Ω → Op d}
  {h : ℝ≥0} {k : ℕ} {C K ρ : ℝ}

lemma osc_one (j : ℕ) : osc j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma tick_le_osc (j : ℕ) : (tick j : ℝ) ≤ osc j :=
  (tick_dom j).trans (by rw [sq]; exact mul_le_of_le_one_right (osc_pos j).le (osc_one j))

lemma ae_edges (hS : Dynamics P F W X μ σ) (L : ℕ) :
    ∀ᵐ ω ∂P, ∃ B : ℝ, 0 < B ∧ EdgeControl (fun t => X t ω) L B := by
  have hg := ae_all_iff.mpr fun c : ℕ => ae_all_iff.mpr fun b : ℕ =>
    grid_control hS (show 0 < (c:ℝ)+1 by positivity) L (fun _ _ _ => 0)
      (fun _ _ => measurable_const) (fun _ => (b:ℝ)+1) (fun _ => by positivity)
  filter_upwards [hS.cont,hg] with ω hω hg
  obtain ⟨c,hc⟩ := compact_bound (hS.drift.comp hω) L
  obtain ⟨b,hb⟩ := compact_bound (hS.diffusion.comp hω) L
  refine ⟨3*((c:ℝ)+1) + (d:ℝ)^2*((b:ℝ)+1), by positivity, ?_⟩
  filter_upwards [hg c b] with j hj
  intro k hk
  have he := hj k hk (fun _ ht => hc _ (cell_le hk ht))
    (fun _ ht => by rw [sub_zero]; exact hb _ (cell_le hk ht))
  rw [dist_eq_norm, point_next]
  simp only [residual, inc, zero_apply, sub_zero] at he
  apply he.trans
  rw [add_mul (3*((c:ℝ)+1)), mul_assoc ((d:ℝ)^2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (tick_le_osc j) (by positivity)) le_rfl

lemma point_finer (j k : ℕ) : point (j+1) (k*64) = point j k := by
  unfold point atGrid tick
  push_cast
  rw [pow_succ]
  ring

noncomputable def digit (t : ℝ≥0) (j : ℕ) := ⌊t / tick j⌋₊

lemma digit_lower (t : ℝ≥0) (j : ℕ) : point j (digit t j) ≤ t :=
  (le_div_iff₀ (tick_pos j)).mp (Nat.floor_le zero_le)

lemma digit_upper (t : ℝ≥0) (j : ℕ) : t < point j (digit t j + 1) := by
  have he := (div_lt_iff₀ (tick_pos j)).mp (Nat.lt_floor_add_one (t / tick j))
  simpa only [point, atGrid, digit, Nat.cast_add, Nat.cast_one] using he

lemma point_le_iff {i j k : ℕ} : point j i ≤ point j k ↔ i ≤ k :=
  (mul_le_mul_iff_left₀ (tick_pos j)).trans Nat.cast_le

lemma digit_nested (t : ℝ≥0) (j : ℕ) :
    digit t j * 64 ≤ digit t (j+1) ∧ digit t (j+1) < digit t j * 64 + 64 := by
  constructor
  · by_contra! hn
    have he := (digit_upper t (j+1)).trans_le (point_mono (j+1) hn)
    rw [point_finer] at he
    exact (digit_lower _ _).not_gt he
  · rw [← Nat.succ_mul]
    by_contra! hn
    have he := (point_mono (j+1) hn).trans (digit_lower t _)
    rw [point_finer] at he
    exact (digit_upper _ _).not_ge he

lemma digit_limit (t : ℝ≥0) : Tendsto (fun j => point j (digit t j)) atTop (𝓝 t) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/64 by norm_num)
    (by norm_num)).eventually (gt_mem_nhds hε)
  filter_upwards [he] with j hj
  have hu := digit_upper t j
  rw [point_next] at hu
  have hu' := NNReal.coe_lt_coe.mpr hu
  rw [NNReal.coe_add, tick_coe] at hu'
  have hl := NNReal.coe_le_coe.mpr (digit_lower t j)
  rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

end

-- Chain estimates from nested grid points to all points in one or two adjacent cells.
section

variable {d : ℕ} {x : ℝ≥0 → State d} {a b t : ℝ≥0} {i k j : ℕ} {B : ℝ}

def controls (x : ℝ≥0 → State d) (a b : ℝ≥0) (j : ℕ) (B : ℝ) : Prop :=
  ∀ n ≥ j, ∀ r, a ≤ point n r → point n (r+1) ≤ b →
    dist (x (point n (r+1))) (x (point n r)) ≤ B * osc n

lemma walk_grid (hc : controls x a b j B) {n : ℕ} (hn : j ≤ n) (hik : i ≤ k)
    (hi : a ≤ point n i) (hk : point n k ≤ b) :
    dist (x (point n k)) (x (point n i)) ≤ ((k:ℝ)-i) * (B * osc n) := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ k h ik =>
    have he := hc n hn k (hi.trans (point_mono n h)) hk
    have hs := ik ((point_mono n (Nat.le_succ k)).trans hk)
    exact (dist_triangle _ (x (point n k)) _).trans ((add_le_add he hs).trans
      (le_of_eq (by push_cast; ring)))

lemma near_grid (hc : controls x a b j B) (hB : 0 < B) {n : ℕ} (hn : j ≤ n)
    (hik : i ≤ k) (hgap : k ≤ i+64) (hi : a ≤ point n i) (hk : point n k ≤ b) :
    dist (x (point n k)) (x (point n i)) ≤ 64 * B * osc n := by
  apply (walk_grid hc hn hik hi hk).trans
  have he : (k:ℝ) ≤ i+64 := by exact_mod_cast hgap
  rw [mul_assoc 64]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_pos hB (osc_pos n)).le

lemma point_digit_mono (t : ℝ≥0) : Monotone fun j => point j (digit t j) := by
  apply monotone_nat_of_le_succ
  intro j
  exact (point_finer j (digit t j)).ge.trans (point_mono _ (digit_nested t j).1)

lemma digit_approx (hc : controls x a b j B) (hB : 0 < B)
    (ht : a ≤ point j (digit t j)) (hb : t ≤ b) (n : ℕ) (hn : j ≤ n) :
    dist (x (point n (digit t n))) (x (point j (digit t j))) + 64 * B * osc n ≤
      64 * B * osc j := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨h₁,h₂⟩ := digit_nested t n
    have ha : a ≤ point (n+1) (digit t n * 64) := by
      rw [point_finer]
      exact ht.trans (point_digit_mono t hn)
    have he := near_grid hc hB (Nat.le_succ_of_le hn) h₁ h₂.le ha ((digit_lower t _).trans hb)
    rw [point_finer] at he
    have hd := (dist_triangle _ (x (point n (digit t n))) (x (point j (digit t j)))).trans
      (add_le_add he le_rfl)
    have hp := mul_pos hB (osc_pos n)
    rw [osc_next] at hd ⊢
    linarith

lemma window_bound (hx : Continuous x) (hc : controls x a b j B) (hB : 0 < B)
    (ha : a ≤ point j i) (ht : point j i ≤ t) (hu : t ≤ point j (i+2)) (hb : t ≤ b) :
    dist (x t) (x (point j i)) ≤ 128 * B * osc j := by
  have hi : i ≤ digit t j := by
    by_contra! hn
    exact (digit_upper t j).not_ge ((point_mono _ hn).trans ht)
  have hi' : digit t j ≤ i+2 := point_le_iff.mp ((digit_lower t j).trans hu)
  have he := near_grid hc hB le_rfl hi (by omega) ha ((digit_lower t j).trans hb)
  have hd : dist (x t) (x (point j (digit t j))) ≤ 64 * B * osc j := by
    apply le_of_tendsto ((hx.continuousAt.tendsto.comp (digit_limit t)).dist tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop j] with n hn
    exact le_trans (le_add_of_nonneg_right
      (show 0 ≤ 64*B*osc n by have := osc_pos n; positivity))
      (digit_approx hc hB (ha.trans (point_mono _ hi)) hb n hn)
  exact (dist_triangle _ _ _).trans ((add_le_add hd he).trans (le_of_eq (by ring)))

lemma edge_window {L : ℕ} (he : EdgeControl x L B) :
    ∀ᶠ j in atTop, controls x 0 L j B := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop j] with n hn
  intro m hm r _ hr
  rw [← level_end L m] at hr
  exact hj m (hn.trans hm) r (point_le_iff.mp hr)

end

-- Freeze the diffusion at each left endpoint and control the residual.
section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {d : ℕ} {W X : ℝ≥0 → Ω → State d}
  {μ : State d → State d} {σ : State d → Op d} {A : Ω → Op d}
  {h : ℝ≥0} {k : ℕ} {C K ρ : ℝ}

noncomputable def step (x : ℝ≥0 → State d) (j k : ℕ) :=
  x (point j (k+1)) - x (point j k)

def Expansion (x w : ℝ≥0 → State d) (σ : State d → Op d) (L : ℕ) (B : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ k < L*64^j,
    ‖step x j k - σ (x (point j k)) (step w j k)‖ ≤ B * osc j ^ 2

lemma ae_expansion (hS : Dynamics P F W X μ σ) {M : ℝ≥0} (hσ : LipschitzWith M σ) (L : ℕ) :
    ∀ᵐ ω ∂P, ∃ B : ℝ, 0 < B ∧ Expansion (fun t => X t ω) (fun t => W t ω) σ L B := by
  let B := fun j k ω => σ (X (point j k) ω)
  have hB : ∀ j k, Measurable[F (atGrid (tick j) k)] (B j k) :=
    fun _ _ => hS.diffusion.measurable.comp (hS.adapted _)
  have hg := ae_all_iff.mpr fun c : ℕ => ae_all_iff.mpr fun b : ℕ =>
    grid_control hS (show 0 < (c:ℝ)+1 by positivity) L B hB
      (fun j => ((b:ℝ)+1) * osc j) (fun j => mul_pos (by positivity) (osc_pos j))
  filter_upwards [hS.cont, ae_edges hS L, hg] with ω hω hE hg
  obtain ⟨D,hD,hd⟩ := hE
  obtain ⟨c,hc⟩ := compact_bound (hS.drift.comp hω) L
  obtain ⟨b,hb⟩ := exists_nat_gt ((M:ℝ) * (128 * D))
  refine ⟨3*((c:ℝ)+1) + (d:ℝ)^2*((b:ℝ)+1), by positivity, ?_⟩
  filter_upwards [edge_window hd, hg c b] with j hj hg
  intro k hk
  have hs : ∀ t ∈ Icc (point j k) (point j (k+1)),
      ‖σ (X t ω) - B j k ω‖ ≤ ((b:ℝ)+1) * osc j := by
    intro t ht
    rw [← dist_eq_norm]
    apply (hσ.dist_le_mul _ (X (point j k) ω)).trans
    have hw := window_bound hω hj hD zero_le ht.1
      (ht.2.trans (point_mono _ (by omega))) (cell_le hk ht)
    apply (mul_le_mul_of_nonneg_left hw M.coe_nonneg).trans
    rw [← mul_assoc _ (128*D)]
    exact mul_le_mul_of_nonneg_right (by linarith) (osc_pos j).le
  have he := hg k hk (fun _ ht => hc _ (cell_le hk ht)) hs
  unfold step
  rw [point_next]
  apply he.trans
  rw [add_mul (3*((c:ℝ)+1)), mul_assoc ((b:ℝ)+1), ← sq, mul_assoc ((d:ℝ)^2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (tick_dom j) (by positivity)) le_rfl

end

-- At a zero of the diffusion the improved bound propagates to every finer edge nearby.
section

variable {d : ℕ} {x w : ℝ≥0 → State d} {σ : State d → Op d}
  {t M : ℝ≥0} {i j L : ℕ} {B D E : ℝ}

lemma local_distance (hx : Continuous x) (hB : 0 < B) {a b : ℝ≥0}
    (hc : controls x a b j B) (ha : a ≤ point j i) (hb : point j (i+2) ≤ b)
    {u v : ℝ≥0} (hu : u ∈ Icc (point j i) (point j (i+2)))
    (hv : v ∈ Icc (point j i) (point j (i+2))) :
    dist (x u) (x v) ≤ 256 * B * osc j := by
  have h₁ := window_bound hx hc hB ha hu.1 hu.2 (hu.2.trans hb)
  have h₂ := window_bound hx hc hB ha hv.1 hv.2 (hv.2.trans hb)
  apply (dist_triangle_right _ _ _).trans
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

lemma zero_window (hx : Continuous x) (hσ : LipschitzWith M σ)
    (hB : 0 < B) (_hD : 0 < D) (hE : 0 < E)
    (he : Expansion x w σ L E) (hz : σ (x t) = 0) :
    ∀ᶠ j in atTop, ∀ i : ℕ, t ∈ Icc (point j i) (point j (i+2)) →
    point j (i+2) ≤ L → controls x 0 L j B → controls w 0 L j D →
      controls x (point j i) (point j (i+2)) j ((E + M * (256 * B) * D) * osc j) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop J] with j hj
  intro i ht hl h₁ h₂ n hn k ha hb
  have hk : k < L*64^n := by
    have hle := hb.trans hl
    rw [← level_end L n] at hle
    exact point_le_iff.mp hle
  have hu : point n k ∈ Icc (point j i) (point j (i+2)) :=
    ⟨ha,(point_mono n (Nat.le_succ _)).trans hb⟩
  have hs := (hσ.dist_le_mul (x (point n k)) (x t)).trans
    (mul_le_mul_of_nonneg_left (local_distance hx hB h₁ zero_le hl hu ht) M.coe_nonneg)
  rw [hz, dist_zero_right] at hs
  have hw : ‖step w n k‖ ≤ D * osc n := by
    rw [step, ← dist_eq_norm]
    exact h₂ n hn k zero_le (hb.trans hl)
  have he' := hJ n (hj.trans hn) k hk
  have hop := (σ (x (point n k))).le_opNorm (step w n k)
  have hm := hop.trans (mul_le_mul hs hw (norm_nonneg _) (le_trans (norm_nonneg _) hs))
  have hq : E * osc n ^ 2 ≤ E * (osc j * osc n) :=
    by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (osc_mono hn) (osc_pos n).le) hE.le
  rw [dist_eq_norm]
  apply (norm_le_norm_sub_add _ _).trans
  exact (add_le_add (he'.trans hq) hm).trans (le_of_eq (by ring))

lemma zero_modulus (hx : Continuous x) (hσ : LipschitzWith M σ)
    (hB : 0 < B) (hD : 0 < D) (hE : 0 < E)
    (h₁ : EdgeControl x L B) (h₂ : EdgeControl w L D) (he : Expansion x w σ L E)
    (hz : σ (x t) = 0) (ht : t < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ s ∈ Ioc t (t + tick j), dist (x s) (x t) ≤ C * osc j^2 := by
  let C : ℝ := E + M * (256 * B) * D
  have hC : 0 < C := by unfold C; positivity
  refine ⟨256*C,by positivity,?_⟩
  have hl := ((tick_tendsto.const_add t).add tick_tendsto)
  rw [add_zero,add_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds ht), edge_window h₁, edge_window h₂,
    zero_window hx hσ hB hD hE he hz] with j hj hc₁ hc₂ hc
  intro s hs
  let i := digit t j
  have ht' : point j i ≤ t := digit_lower _ _
  have hl' : point j (i+2) ≤ L := by
    rw [point_next, point_next]
    exact le_trans (add_le_add_left (add_le_add_left ht' _) _) hj.le
  have hs' : s ≤ point j (i+2) := by
    rw [point_next]
    exact hs.2.trans (add_le_add_left (digit_upper t j).le _)
  have ht'' : t ∈ Icc (point j i) (point j (i+2)) := ⟨ht',hs.1.le.trans hs'⟩
  have hh : controls x (point j i) (point j (i+2)) j (C * osc j) :=
    hc i ht'' hl' hc₁ hc₂
  exact (local_distance hx (mul_pos hC (osc_pos j)) hh le_rfl le_rfl
    ⟨ht'.trans hs.1.le,hs'⟩ ht'').trans (le_of_eq (by ring))

end

-- Pass from the improved modulus to the right-hand limit.
section

variable {d : ℕ} {x w : ℝ≥0 → State d} {σ : State d → Op d}
  {t M : ℝ≥0} {i j L : ℕ} {B D E : ℝ}

lemma bracket {s : ℝ≥0} {J : ℕ} (hs : s ∈ Ioc t (t + tick J)) :
    ∃ j ≥ J, s ≤ t + tick j ∧ (tick (j+1) : ℝ) < (s:ℝ) - t := by
  have hp : 0 < (s:ℝ) - t := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs.1)
  have hle : (s:ℝ)-t ≤ tick J := by
    rw [sub_le_iff_le_add']
    exact NNReal.coe_le_coe.mpr hs.2
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near_of_lt_one hp
    (hle.trans ((tick_le_osc J).trans (osc_one J)))
    (show (0:ℝ) < 1/64 by norm_num) (by norm_num)
  refine ⟨j,?_,?_,by rwa [tick_coe]⟩
  · by_contra! hn
    rw [tick_coe] at hle
    exact hj.not_ge (hle.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn))
  rw [← NNReal.coe_le_coe, NNReal.coe_add, tick_coe]
  exact sub_le_iff_le_add'.mp hj'

lemma slow_of_modulus {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ j in atTop, ∀ s ∈ Ioc t (t + tick j), dist (x s) (x t) ≤ C * osc j^2) :
    IsSlowPoint x t := by
  rw [IsSlowPoint, Metric.tendsto_nhds]
  intro ε hε
  have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).const_mul (8*C)
  rw [mul_zero] at hs
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (h.and (hs.eventually (gt_mem_nhds hε)))
  filter_upwards [Ioc_mem_nhdsGT (lt_add_of_pos_right t (tick_pos J))] with s hs'
  obtain ⟨j,hj,hu,hl⟩ := bracket hs'
  obtain ⟨hb,he⟩ := hJ j hj
  have hstep := hb s ⟨hs'.1,hu⟩
  have hroot := Real.sqrt_le_sqrt hl.le
  rw [tick_sqrt] at hroot
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), ← dist_eq_norm]
  apply lt_of_le_of_lt _ he
  calc
    _ ≤ C * osc j ^ 2 / rootTick (j+1) :=
      div_le_div₀ (by positivity) hstep (root_pos _) hroot
    _ = 8*C * (1/2:ℝ)^j := by
      rw [root_next, ← osc_ratio]
      ring

end

-- Normalized Brownian increments hit every fixed ball with uniformly positive probability.
section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ} {W X : ℝ≥0 → Ω → State d}
  {z : State d} {ε : ℝ} {u δ : ℝ≥0}

noncomputable def scaledInc (W : ℝ≥0 → Ω → State d) (u δ : ℝ≥0) (ω : Ω) :=
  (Real.sqrt (δ:ℝ))⁻¹ • inc W u δ ω

def hit (W : ℝ≥0 → Ω → State d) (z : State d) (ε : ℝ) (u δ : ℝ≥0) : Set Ω :=
  (scaledInc W u δ) ⁻¹' Metric.ball z ε

lemma hit_meas (hW : Adapted F W) (z : State d) (ε : ℝ) (u δ : ℝ≥0) :
    MeasurableSet[F (u+δ)] (hit W z ε u δ) := by
  have hm : Measurable[F (u+δ)] (scaledInc W u δ) :=
    (inc_meas hW u δ).const_smul (Real.sqrt (δ:ℝ))⁻¹
  exact hm Metric.isOpen_ball.measurableSet

lemma scaled_law (hW : IsBrownianInFiltration P F W) (u : ℝ≥0) (hδ : 0 < δ) (i : Fin d) :
    P.map (fun ω => scaledInc W u δ ω i) = gaussianReal 0 1 := by
  have hm := ((((hW.2.1 i).shift u).smul hδ.ne').hasLaw_eval 1).map_eq
  rw [mul_one] at hm
  exact hm

lemma scaled_indep (hW : IsBrownianInFiltration P F W) (u δ : ℝ≥0) :
    iIndepFun (fun (i : Fin d) ω => scaledInc W u δ ω i) P := by
  exact hW.2.2.1.comp (fun _ (w : ℝ≥0 → ℝ) => (Real.sqrt (δ:ℝ))⁻¹ * (w (u+δ) - w u))
    (fun _ => measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _)))

lemma box_inside {v z : State d} (hε : 0 < ε)
    (h : ∀ i, v i ∈ Metric.ball (z i) (ε/((d:ℝ)+1))) : v ∈ Metric.ball z ε := by
  rw [Metric.mem_ball, dist_eq_norm]
  apply (norm_sum_coords _).trans_lt
  apply lt_of_le_of_lt (b := ∑ _i : Fin d, ε/((d:ℝ)+1))
  · apply Finset.sum_le_sum
    intro i _
    have hi := h i
    rw [Metric.mem_ball, Real.dist_eq] at hi
    exact hi.le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
    div_lt_iff₀ (by positivity)]
  linarith

noncomputable def boxMass (z : State d) (ε : ℝ) :=
  ∏ i, gaussianReal 0 1 (Metric.ball (z i) (ε / ((d:ℝ)+1)))

lemma box_positive (z : State d) (hε : 0 < ε) : 0 < (boxMass z ε).toReal := by
  rw [boxMass, ENNReal.toReal_prod]
  apply Finset.prod_pos
  intro i _
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hn
  have hz := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero hn
  exact (Metric.isOpen_ball.measure_pos volume
    (Metric.nonempty_ball.mpr (by positivity))).ne' hz

lemma hit_mass (hW : IsBrownianInFiltration P F W) (z : State d) (hε : 0 < ε)
    (u : ℝ≥0) (hδ : 0 < δ) : boxMass z ε ≤ P (hit W z ε u δ) := by
  let A := fun i : Fin d => Metric.ball (z i) (ε / ((d:ℝ)+1))
  let Y := fun (i : Fin d) ω => scaledInc W u δ ω i
  let D := fun i => Y i ⁻¹' A i
  have hmeas : ∀ i, Measurable (Y i) := fun i => (coord_meas i).comp
    (((inc_meas hW.1 u δ).mono (F.le _) le_rfl).const_smul (Real.sqrt (δ:ℝ))⁻¹)
  have hi : P (⋂ i, D i) = ∏ i, P (D i) :=
    (scaled_indep hW u δ).meas_iInter (fun i => ⟨A i,Metric.isOpen_ball.measurableSet,rfl⟩)
  apply le_trans (b := P (⋂ i, D i))
  · rw [hi]
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro i _
    exact ((Measure.map_apply (μ := P) (hmeas i)
      (show MeasurableSet (A i) from Metric.isOpen_ball.measurableSet)).symm.trans
        (congrArg (fun Q : Measure ℝ => Q (A i)) (scaled_law hW u hδ i))).symm
  apply measure_mono
  intro ω hω
  have hcoord : ∀ i, ω ∈ D i := mem_iInter.mp hω
  exact box_inside hε hcoord

end

-- Estimate the conditional probability of missing such a ball on a whole block.
section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ} {W X : ℝ≥0 → Ω → State d}
  {z : State d} {ε : ℝ} {u δ : ℝ≥0}

noncomputable def missRate (z : State d) (ε : ℝ) := 1 - (boxMass z ε).toReal

lemma rate_lt (z : State d) (hε : 0 < ε) : missRate z ε < 1 :=
  sub_lt_self _ (box_positive z hε)

lemma rate_nonneg [IsProbabilityMeasure P] (hW : IsBrownianInFiltration P F W) (z : State d)
    (hε : 0 < ε) : 0 ≤ missRate z ε :=
  sub_nonneg.mpr ((ENNReal.toReal_mono (measure_ne_top _ _)
    (hit_mass hW z hε 0 one_pos)).trans measureReal_le_one)

lemma miss_bound [IsProbabilityMeasure P] (hW : IsBrownianInFiltration P F W) (z : State d)
    (hε : 0 < ε) (hδ : 0 < δ) {A : Set Ω} (hA : MeasurableSet[F u] A) :
    P.real (A ∩ (hit W z ε u δ)ᶜ) ≤ P.real A * missRate z ε := by
  have hI := hW.2.2.2 u (u+δ) (lt_add_of_pos_right _ hδ)
  rw [← BorelSpace.measurable_eq] at hI
  have hH : MeasurableSet[MeasurableSpace.comap (inc W u δ) inferInstance]
      (hit W z ε u δ)ᶜ := by
    apply MeasurableSet.compl
    refine ⟨(fun x : State d => (Real.sqrt (δ:ℝ))⁻¹ • x) ⁻¹' Metric.ball z ε, ?_, rfl⟩
    have hm : Measurable (fun x : State d => (Real.sqrt (δ:ℝ))⁻¹ • x) := by fun_prop
    exact hm Metric.isOpen_ball.measurableSet
  have he := (Indep_iff _ _ _).mp hI A _ hA hH
  have hg : MeasurableSet (hit W z ε u δ) := F.le _ _ (hit_meas hW.1 z ε u δ)
  have hh : (boxMass z ε).toReal ≤ P.real (hit W z ε u δ) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hit_mass hW z hε u hδ)
  rw [measureReal_def, he, ENNReal.toReal_mul]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  change P.real (hit W z ε u δ)ᶜ ≤ missRate z ε
  rw [measureReal_compl hg, missRate, measureReal_def P univ, measure_univ, ENNReal.toReal_one]
  exact sub_le_sub_left hh _

def misses (W : ℝ≥0 → Ω → State d) (z : State d) (ε : ℝ) (j k n : ℕ) : Set Ω :=
  {ω | ∀ r < n, ω ∉ hit W z ε (point j (k+r)) (tick j)}

lemma misses_succ (W : ℝ≥0 → Ω → State d) (z : State d) (ε : ℝ) (j k n : ℕ) :
    misses W z ε j k (n+1) =
      misses W z ε j k n ∩ (hit W z ε (point j (k+n)) (tick j))ᶜ := by
  ext ω
  constructor
  · intro h
    exact ⟨fun r hr => h r (by omega),h n (by omega)⟩
  rintro ⟨h₁,h₂⟩ r hr
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hl|rfl
  · exact h₁ r hl
  exact h₂

lemma misses_meas (hW : Adapted F W) (z : State d) (ε : ℝ) (j k n : ℕ) :
    MeasurableSet[F (point j (k+n))] (misses W z ε j k n) := by
  induction n with
  | zero => simp [misses]
  | succ n ih =>
    rw [misses_succ, ← Nat.add_assoc, point_next]
    exact (F.mono le_self_add _ ih).inter (hit_meas hW _ _ _ _).compl

lemma misses_bound [IsProbabilityMeasure P] (hW : IsBrownianInFiltration P F W) (z : State d)
    (hε : 0 < ε) (j k n : ℕ) {A : Set Ω} (hA : MeasurableSet[F (point j k)] A) :
    P.real (A ∩ misses W z ε j k n) ≤ P.real A * missRate z ε ^ n := by
  induction n with
  | zero => simp [misses]
  | succ n ih =>
    rw [misses_succ, ← inter_assoc, pow_succ, ← mul_assoc]
    have hA' : MeasurableSet[F (point j (k+n))] A :=
      F.mono (point_mono _ (Nat.le_add_right _ _)) _ hA
    apply (miss_bound hW z hε (tick_pos j) (hA'.inter (misses_meas hW.1 z ε j k n))).trans
    exact mul_le_mul_of_nonneg_right ih (rate_nonneg hW z hε)

end

-- Put successive blocks in disjoint time windows.
section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ} {W X : ℝ≥0 → Ω → State d}
  {z : State d} {ε : ℝ} {u δ : ℝ≥0}

noncomputable def firstEdge (t : ℝ≥0) (m j : ℕ) := digit t j + 1 + m

lemma block_gap (t : ℝ≥0) (m j : ℕ) :
    point (j+1) (firstEdge t m (j+1) + m) ≤ point j (firstEdge t m j) := by
  rw [← point_finer j (firstEdge t m j)]
  apply point_mono
  unfold firstEdge
  have := (digit_nested t j).2
  omega

def failed (W : ℝ≥0 → Ω → State d) (z : State d) (ε : ℝ) (t : ℝ≥0)
    (m j n : ℕ) : Set Ω :=
  {ω | ∀ r < n, ω ∈ misses W z ε (j+r) (firstEdge t m (j+r)) m}

lemma failed_succ (W : ℝ≥0 → Ω → State d) (z : State d) (ε : ℝ) (t : ℝ≥0)
    (m j n : ℕ) :
    failed W z ε t m j (n+1) = failed W z ε t m (j+1) n ∩
      misses W z ε j (firstEdge t m j) m := by
  ext ω
  constructor
  · intro h
    refine ⟨fun r hr => ?_,h 0 (by omega)⟩
    rw [show j+1+r = j+(r+1) by omega]
    exact h _ (by omega)
  rintro ⟨h₁,h₂⟩ r hr
  cases r with
  | zero => exact h₂
  | succ r =>
    rw [show j+(r+1) = j+1+r by omega]
    exact h₁ _ (by omega)

lemma failed_meas (hW : Adapted F W) (z : State d) (ε : ℝ) (t : ℝ≥0)
    (b j n : ℕ) :
    MeasurableSet[F (point j (firstEdge t b j + b))] (failed W z ε t b j n) := by
  induction n generalizing j with
  | zero => simp [failed]
  | succ n ih =>
    rw [failed_succ]
    exact (F.mono ((block_gap t b j).trans (point_mono _ (Nat.le_add_right _ _)))
      _ (ih (j+1))).inter (misses_meas hW _ _ _ _ _)

lemma failed_bound [IsProbabilityMeasure P] (hW : IsBrownianInFiltration P F W)
    (z : State d) (hε : 0 < ε) (t : ℝ≥0) (b j n : ℕ) :
    P.real (failed W z ε t b j n) ≤ (missRate z ε ^ b)^n := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero]
    exact measureReal_le_one
  | succ n ih =>
    rw [failed_succ, pow_succ]
    have hm : MeasurableSet[F (point j (firstEdge t b j))] (failed W z ε t b (j+1) n) :=
      F.mono (block_gap t b j) _ (failed_meas hW.1 _ _ _ _ _ _)
    exact (misses_bound hW z hε _ _ _ hm).trans
      (mul_le_mul_of_nonneg_right (ih _) (pow_nonneg (rate_nonneg hW z hε) _))

end

-- Count distinct block histories up to a fixed resolution.
section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ} {W X : ℝ≥0 → Ω → State d}
  {z : State d} {ε : ℝ} {u δ : ℝ≥0}

lemma digit_trunc (t : ℝ≥0) {j n : ℕ} (h : j ≤ n) :
    digit (point n (digit t n)) j = digit t j := by
  apply le_antisymm
  · by_contra! hn
    have he := (point_mono _ hn).trans (digit_lower (point n (digit t n)) j)
    exact (digit_upper t j).not_ge (he.trans (digit_lower t n))
  by_contra! hn
  have he := (digit_upper (point n (digit t n)) j).trans_le (point_mono _ hn)
  exact he.not_ge (point_digit_mono t h)

def foreverMiss (W : ℝ≥0 → Ω → State d) (z : State d) (ε : ℝ) (b L J : ℕ) : Set Ω :=
  {ω | ∃ t : ℝ≥0, t < L ∧ ∀ j ≥ J, ω ∈ misses W z ε j (firstEdge t b j) b}

lemma forever_cover (W : ℝ≥0 → Ω → State d) (z : State d) (ε : ℝ) (b L J n : ℕ) :
    foreverMiss W z ε b L J ⊆ ⋃ i : Fin (L*64^(J+n)),
      failed W z ε (point (J+n) i.val) b J (n+1) := by
  rintro ω ⟨t,ht,hω⟩
  have hi : digit t (J+n) < L*64^(J+n) := by
    by_contra! hn
    have he := (point_mono _ hn).trans (digit_lower t (J+n))
    rw [level_end] at he
    exact ht.not_ge he
  apply mem_iUnion.mpr
  refine ⟨⟨_,hi⟩, ?_⟩
  intro r hr
  change ω ∈ misses W z ε (J+r) (firstEdge (point (J+n) (digit t (J+n))) b (J+r)) b
  rw [firstEdge, digit_trunc t (show J+r ≤ J+n by omega)]
  exact hω _ (by omega)

lemma forever_null [IsProbabilityMeasure P] (hW : IsBrownianInFiltration P F W) (z : State d)
    (hε : 0 < ε) {b : ℕ} (hb : 64 * missRate z ε ^ b < 1) (L J : ℕ) :
    P (foreverMiss W z ε b L J) = 0 := by
  let q := missRate z ε ^ b
  have hq : 0 ≤ q := pow_nonneg (rate_nonneg hW z hε) _
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 64*q by positivity) hb).const_mul
    ((L:ℝ)*64^J*q)
  rw [mul_zero] at ht
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto ht
  filter_upwards with n
  apply (measureReal_mono (μ := P) (forever_cover W z ε b L J n)).trans
  apply (measureReal_iUnion_fintype_le _).trans
  apply le_trans (b := ∑ _i : Fin (L*64^(J+n)), q^(n+1))
  · exact Finset.sum_le_sum fun i _ => failed_bound hW z hε _ _ _ _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by rw [pow_add, pow_succ, mul_pow]; ring)

end

-- Almost surely, every time sees arbitrarily fine normalized steps close to every coordinate axis.
section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ} {W X : ℝ≥0 → Ω → State d}
  {z : State d} {ε : ℝ} {u δ : ℝ≥0}

noncomputable def scaledStep (w : ℝ≥0 → State d) (j k : ℕ) :=
  (rootTick j)⁻¹ • step w j k

def Visits (w : ℝ≥0 → State d) (z : State d) (ε : ℝ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ t : ℝ≥0, ∀ J : ℕ, ∃ j ≥ J, ∃ k : ℕ,
    t < point j k ∧ point j (k+1) ≤ t + b * tick j ∧ dist (scaledStep w j k) z < ε

lemma visit_index (t : ℝ≥0) (j b : ℕ) {r : ℕ} (hr : r < b) :
    t < point j (firstEdge t b j + r) ∧
      point j (firstEdge t b j + r + 1) ≤ t + ((2*b+1:ℕ):ℝ≥0) * tick j := by
  unfold firstEdge
  constructor
  · exact (digit_upper t j).trans_le (point_mono _ (by omega))
  apply (point_mono j (show digit t j + 1 + b + r + 1 ≤ digit t j + (2*b+1) by omega)).trans
  rw [point, grid_add]
  exact add_le_add (digit_lower t j) le_rfl

lemma visits_ae [IsProbabilityMeasure P] (hW : IsBrownianInFiltration P F W)
    (z : State d) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, Visits (fun t => W t ω) z ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (rate_nonneg hW z hε)
    (rate_lt z hε)).const_mul 64
  rw [mul_zero] at ht
  obtain ⟨b,hb⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
  have h := ae_all_iff.mpr fun L : ℕ => ae_all_iff.mpr fun J : ℕ =>
    measure_eq_zero_iff_ae_notMem.mp (forever_null hW z hε hb L J)
  filter_upwards [h] with ω hω
  refine ⟨2*b+1,by omega,fun t J => ?_⟩
  obtain ⟨L,hL⟩ := exists_nat_gt t
  by_contra! hn
  apply hω L J
  refine ⟨t,hL,fun j hj r hr => ?_⟩
  obtain ⟨hl,hu⟩ := visit_index t j b hr
  intro hhit
  apply (hn j hj _ hl hu).not_gt
  change scaledInc W (point j (firstEdge t b j + r)) (tick j) ω ∈ Metric.ball z ε at hhit
  rw [Metric.mem_ball, scaledInc, tick_sqrt, inc] at hhit
  rw [scaledStep, step, point_next]
  exact hhit

def Rich (w : ℝ≥0 → State d) : Prop :=
  ∀ i : Fin d, ∀ n : ℕ, Visits w (axis i) (1 / ((n:ℝ)+1))

lemma rich_ae [IsProbabilityMeasure P] (hW : IsBrownianInFiltration P F W) :
    ∀ᵐ ω ∂P, Rich (fun t => W t ω) :=
  ae_all_iff.mpr fun i => ae_all_iff.mpr fun n =>
    visits_ae hW (axis i) (show 0 < 1/((n:ℝ)+1) by positivity)

end

-- Consequences of slow variation and nonzero diffusion on a shrinking window.
section

variable {d : ℕ} {x w : ℝ≥0 → State d} {σ : State d → Op d}
  {t M : ℝ≥0} {i j L : ℕ} {B D E : ℝ}

lemma slow_window (hs : IsSlowPoint x t) {b : ℕ} (hb : 0 < b) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ j in atTop, ∀ s ∈ Ioc t (t + b * tick j), dist (x s) (x t) ≤ c * rootTick j := by
  have hb' : 0 < Real.sqrt b := by positivity
  have he := hs.eventually (gt_mem_nhds (show 0 < c / Real.sqrt b by positivity))
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  have ht := (tick_tendsto.const_mul (b:ℝ≥0)).const_add t
  rw [mul_zero,add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (mem_Ioi.mp hu))] with j hj
  intro s hs
  have hr : 0 < Real.sqrt ((s:ℝ) - t) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs.1))
  have hg : ‖x s - x t‖ / Real.sqrt ((s:ℝ)-t) < c / Real.sqrt b :=
    hsub (show s ∈ Ioc t u from ⟨hs.1,hs.2.trans hj.le⟩)
  have hd : (s:ℝ)-t ≤ b * (tick j : ℝ) := by
    have hh := NNReal.coe_le_coe.mpr hs.2
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast] at hh
    exact sub_le_iff_le_add'.mpr hh
  have hq := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_mul (by positivity),tick_sqrt] at hq
  rw [dist_eq_norm]
  apply ((div_lt_iff₀ hr).mp hg).le.trans
  apply (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ c / Real.sqrt b)).trans
  rw [← mul_assoc,div_mul_cancel₀ _ hb'.ne']

lemma live_axis (hx : Continuous x) (hσ : Continuous σ) (hz : σ (x t) ≠ 0) :
    ∃ i : Fin d, ∃ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ u : ℝ≥0, dist u t < δ → ∀ v : State d, dist v (axis i) < 1/((n:ℝ)+1) →
        c ≤ ‖σ (x u) v‖ := by
  obtain ⟨i,hi⟩ := has_axis hz
  have hp := norm_pos_iff.mpr hi
  let g := fun z : ℝ≥0 × State d => ‖σ (x z.1) z.2‖
  have hg : Continuous g := ((hσ.comp (hx.comp continuous_fst)).clm_apply continuous_snd).norm
  obtain ⟨δ,hδ,hm⟩ := (Metric.continuousAt_iff.mp (hg.continuousAt (x := (t,axis i))))
    _ (half_pos hp)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨i,n,_,half_pos hp,δ,hδ,?_⟩
  intro u hu v hv
  have he := hm (x := (u,v)) (by rw [Prod.dist_eq]; exact max_lt hu (hv.trans hn))
  rw [Real.dist_eq] at he
  have hl := (abs_lt.mp he).1
  change -(‖σ (x t) (axis i)‖ / 2) < ‖σ (x u) v‖ - ‖σ (x t) (axis i)‖ at hl
  linarith

lemma soon_after (t : ℝ≥0) (b : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ s ∈ Ioc t (t + b * tick j), dist s t < δ := by
  have hp := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/64 by norm_num) (by norm_num)).const_mul (b:ℝ))
  rw [mul_zero] at hp
  filter_upwards [hp.eventually (gt_mem_nhds hδ)] with j hj
  intro s hs
  have he := NNReal.coe_le_coe.mpr hs.2
  rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,tick_coe] at he
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le))]
  linarith

end

-- A slow point cannot carry a nonzero diffusion coefficient.
section

variable {d : ℕ} {x w : ℝ≥0 → State d} {σ : State d → Op d}
  {t M : ℝ≥0} {i j L : ℕ} {B D E : ℝ}

lemma scaled_lower {A : Op d} {j k : ℕ} {c : ℝ}
    (he : c ≤ ‖A (scaledStep w j k)‖) : c * rootTick j ≤ ‖A (step w j k)‖ := by
  have hp := root_pos j
  rw [scaledStep, map_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div] at he
  exact (le_div_iff₀ hp).mp he

lemma slow_zero (hx : Continuous x) (hσ : Continuous σ) (hw : Rich w)
    (he : Expansion x w σ L E) (ht : t < L) (hs : IsSlowPoint x t) :
    σ (x t) = 0 := by
  by_contra hn
  obtain ⟨i,n,c,hc,δ,hδ,hdir⟩ := live_axis hx hσ hn
  obtain ⟨b,hb,hv⟩ := hw i n
  have h₁ := slow_window hs hb (show 0 < c/4 by positivity)
  have h₂ := soon_after t b hδ
  have h₃ := (tick_tendsto.const_mul (b:ℝ≥0)).const_add t
  rw [mul_zero,add_zero] at h₃
  have h₄ := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).const_mul E
  rw [mul_zero] at h₄
  obtain ⟨J,hJ⟩ := eventually_atTop.mp <| h₁.and <| h₂.and <| he.and <|
    (h₃.eventually (gt_mem_nhds ht)).and
      (h₄.eventually (gt_mem_nhds (show 0 < c/4 by positivity)))
  obtain ⟨j,hj,k,hk,hu,hw'⟩ := hv t J
  obtain ⟨hs',hd,hr,hL,herr⟩ := hJ j hj
  have hle := point_mono j (Nat.le_succ k)
  have hm : point j k ∈ Ioc t (t + b * tick j) := ⟨hk,hle.trans hu⟩
  have hm' : point j (k+1) ∈ Ioc t (t + b * tick j) := ⟨hk.trans_le hle,hu⟩
  have hmin := scaled_lower (hdir _ (hd _ hm) _ hw')
  have hmax : ‖step x j k‖ ≤ c/4 * rootTick j + c/4 * rootTick j := by
    rw [step, ← dist_eq_norm]
    exact (dist_triangle_right _ _ _).trans (add_le_add (hs' _ hm') (hs' _ hm))
  have hidx : k < L*64^j := by
    have hl := hu.trans hL.le
    rw [← level_end L j] at hl
    exact point_le_iff.mp hl
  have hbnd := hr k hidx
  have hp := root_pos j
  rw [← osc_ratio, ← mul_div_assoc] at herr
  have he' := (div_lt_iff₀ hp).mp herr
  have hf := norm_le_norm_sub_add (σ (x (point j k)) (step w j k)) (step x j k)
  rw [norm_sub_rev] at hf
  nlinarith [mul_pos hc hp]

end

end OMA.S_mo_463905

open OMA.S_mo_463905

theorem OMA.solution : type_of% @OMA.S_mo_463905.main := by
  intro Ω m P _ F d W X μ σ Lμ Lσ hW hX hc hμ hσ he
  have hS : Dynamics P F W X μ σ := ⟨hW,hX,hc,hμ.continuous,hσ.continuous,he⟩
  have h₁ := ae_all_iff.mpr (ae_edges hS)
  have h₂ := ae_all_iff.mpr (ae_edges (identity_dyn hW))
  have h₃ := ae_all_iff.mpr (ae_expansion hS hσ)
  filter_upwards [hc,h₁,h₂,h₃,rich_ae hW] with ω hω hx hw hE hr
  intro t
  obtain ⟨L,hL⟩ := exists_nat_gt t
  obtain ⟨B,hB,hb⟩ := hx L
  obtain ⟨D,hD,hd⟩ := hw L
  obtain ⟨E,hE,he⟩ := hE L
  refine ⟨slow_zero hω hσ.continuous hr he hL, ?_⟩
  intro hz
  obtain ⟨C,hC,hstep⟩ := zero_modulus hω hσ hB hD hE hb hd he hz hL
  exact slow_of_modulus hC hstep
