import OMAStatements.S_mo_138619

/-!
# Boundary law and simultaneous localization of one-sided Gaussian noise

Source: https://mathoverflow.net/questions/138619
Credit: @asieke. The classical background on Gaussian analytic functions
and white noise is cited in the statement. We use the strong law and
Fernique's exponential integrability theorem from Mathlib.

For fixed lag, products become independent after splitting into residue
classes with modulus exceeding that lag. A strong law for an exponential
of the squares gives a bound on every translated mean square, logarithmic
in the shift. The resulting bound on all correlations permits dominated
summation on a single event for the entire weighted test class.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Real ComplexConjugate
open OMA.S_mo_138619

noncomputable section
namespace AnalyticNoise

variable {a : ℕ → ℝ} {b : Test} {N n m k r : ℕ} {i j : ℤ} {C K L : ℝ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}

def avg (v : ℕ → ℝ) (n : ℕ) := (∑ i ∈ range n, v i) / (n:ℝ)

def len (k n r : ℕ) := n/k + if r < n%k then 1 else 0

lemma blocks (v : ℕ → ℝ) (k m : ℕ) :
    (∑ i ∈ range (k*m), v i) = ∑ r ∈ range k, ∑ j ∈ range m, v (k*j+r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ (fun j => v (k*j+_)) m]
    rw [sum_add_distrib]

lemma decompose (v : ℕ → ℝ) (hk : 0 < k) (n : ℕ) :
    (∑ i ∈ range n, v i) = ∑ r ∈ range k, ∑ j ∈ range (len k n r), v (k*j+r) := by
  have hsub : (range k).filter (fun r => r < n%k) = range (n%k) := by
    ext r
    simp only [Finset.mem_range, mem_filter]
    exact and_iff_right_of_imp fun h => h.trans (Nat.mod_lt _ hk)
  have hsplit (r : ℕ) :
      (∑ j ∈ range (len k n r), v (k*j+r)) =
      (∑ j ∈ range (n/k), v (k*j+r)) + if r < n%k then v (k*(n/k)+r) else 0 := by
    unfold len
    split <;> simp [sum_range_succ]
  simp_rw [hsplit]
  rw [sum_add_distrib, ← sum_filter, hsub, ← blocks, ← sum_range_add, Nat.div_add_mod]

lemma len_large (hk : 0 < k) (r : ℕ) : Tendsto (fun n => len k n r) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (m*k)] with n hn
  exact (Nat.le_div_iff_mul_le hk).mpr hn |>.trans (Nat.le_add_right _ _)

lemma merge_residues (v : ℕ → ℝ) (hk : 0 < k)
    (h : ∀ r : ℕ, Tendsto (avg (fun j => v (k*j+r))) atTop (𝓝 0)) :
    Tendsto (avg v) atTop (𝓝 0) := by
  let u (r n : ℕ) := (∑ j ∈ range (len k n r), v (k*j+r)) / (n:ℝ)
  have hu (r : ℕ) : Tendsto (u r) atTop (𝓝 0) := by
    have hl := len_large hk r
    have ht : Tendsto (fun n => 2 * |avg (fun j => v (k*j+r)) (len k n r)|)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((h r).comp hl).abs.const_mul 2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [eventually_gt_atTop (0:ℕ),hl.eventually (eventually_gt_atTop 0)]
      with n hn hm
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hm' : 0 < (len k n r : ℝ) := by exact_mod_cast hm
    have hbound : (len k n r : ℝ) ≤ 2 * (n:ℝ) := by
      have hle : len k n r ≤ 2 * n := by
        have := Nat.div_le_self n k
        unfold len
        split <;> omega
      exact_mod_cast hle
    unfold u
    rw [sub_zero, Real.norm_eq_abs, avg, abs_div, abs_of_pos hn', abs_div, abs_of_pos hm', ← mul_div_assoc,
      div_le_div_iff₀ hn' hm', mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
  have ht := tendsto_finsetSum (f := u) (a := fun _ => (0:ℝ)) (range k) (fun r _ => hu r)
  unfold avg
  simpa [decompose v hk, sum_div, u] using ht

lemma avg_shift (u : ℕ → ℝ) (r : ℕ) (x : ℝ) :
    Tendsto (avg u) atTop (𝓝 x) ↔
    Tendsto (avg (fun n => u (r+n))) atTop (𝓝 x) := by
  let S := ∑ i ∈ range r, u i
  let c (n : ℕ) := (n:ℝ)/((n:ℝ)+r)
  let e (n : ℕ) := S / ((n:ℝ)+r)
  have hc : Tendsto c atTop (𝓝 1) := tendsto_natCast_div_add_atTop (r:ℝ)
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (a := (n:ℝ)) (Nat.cast_nonneg r)) tendsto_natCast_atTop_atTop)
  have heq (n : ℕ) (hn : 0 < n) :
      avg u (n+r) = e n + c n * avg (fun i => u (r+i)) n := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold avg e c S
    rw [Nat.add_comm n r, sum_range_add, Nat.cast_add]
    field_simp
    ring
  rw [← tendsto_add_atTop_iff_nat r]
  constructor
  · intro h
    have hlim := (h.sub he).div hc one_ne_zero
    rw [sub_zero, div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hc' : c n ≠ 0 := by unfold c; positivity
    simp only [Pi.div_apply]
    rw [heq n hn, add_sub_cancel_left, mul_div_cancel_left₀ _ hc']
  · intro h
    have hlim := he.add (hc.mul h)
    rw [one_mul,zero_add] at hlim
    exact hlim.congr' ((eventually_gt_atTop (0:ℕ)).mono fun n hn => (heq n hn).symm)

def White (a : ℕ → ℝ) : Prop :=
  ∀ h : ℕ, Tendsto (avg (fun n => a n * a (n+h))) atTop (𝓝 (if h = 0 then 1 else 0))

def offset (a : ℕ → ℝ) (i : ℤ) (n : ℕ) := coeff a (n+i)

def corr (a : ℕ → ℝ) (i j : ℤ) := avg fun n => offset a i n * offset a j n

lemma forward (ha : White a) (h : i ≤ j) :
    Tendsto (corr a i j) atTop (𝓝 (if i = j then 1 else 0)) := by
  let r := i.natAbs
  let s := ((r:ℤ)+i).toNat
  let u := (j-i).toNat
  have he : u = 0 ↔ i = j := by unfold u; omega
  have hl := (avg_shift (fun n => a n * a (n+u)) s _).mp (ha u)
  rw [if_congr he rfl rfl] at hl
  apply (avg_shift _ r _).mpr
  refine hl.congr fun n => ?_
  have hr : 0 ≤ (r:ℤ)+i := by unfold r; omega
  unfold avg
  apply congrArg (· / (n:ℝ))
  refine sum_congr rfl fun m _ => ?_
  have hi : 0 ≤ ((r+m:ℕ):ℤ)+i := by omega
  have hj : 0 ≤ ((r+m:ℕ):ℤ)+j := by omega
  have hmi : (((r+m:ℕ):ℤ)+i).toNat = s+m := by unfold s; omega
  have hmj : (((r+m:ℕ):ℤ)+j).toNat = s+m+u := by unfold u s; omega
  simp only [offset, coeff, if_pos hi, if_pos hj, hmi, hmj]

lemma correlations (ha : White a) (i j : ℤ) :
    Tendsto (corr a i j) atTop (𝓝 (if i = j then 1 else 0)) := by
  rcases le_total i j with h|h
  · exact forward ha h
  · rw [show corr a i j = corr a j i by unfold corr; simp_rw [mul_comm (offset a i _)],
      if_congr (eq_comm (a := i) (b := j)) rfl rfl]
    exact forward ha h

abbrev normal : Measure ℝ := gaussianReal 0 1

variable (hi : iIndepFun X μ) (hl : ∀ n, HasLaw (X n) normal μ)

include hi hl in
omit [IsProbabilityMeasure μ] in
lemma observable (g : ℝ → ℝ) (hg : Measurable g) (hint : Integrable g normal) :
    ∀ᵐ ω ∂μ, Tendsto (avg (fun j => g (X j ω))) atTop (𝓝 (∫ t, g t ∂normal)) := by
  have hid : IdentDistrib (g ∘ X 0) g μ normal :=
    ((hl 0).identDistrib HasLaw.id).comp hg
  rw [← hid.integral_eq]
  exact strong_law_ae_real (fun j => g ∘ X j) (hid.integrable_iff.mpr hint)
    (fun _ _ h => (hi.indepFun h).comp hg hg) (fun j => ((hl j).identDistrib (hl 0)).comp hg)

include hi hl in
omit [IsProbabilityMeasure μ] in
lemma diagonal : ∀ᵐ ω ∂μ, Tendsto (avg (fun j => X j ω ^ 2)) atTop (𝓝 1) := by
  have h2 : MemLp id 2 normal := memLp_id_gaussianReal' _ (by norm_num)
  have he : (∫ t, t ^ 2 ∂normal) = 1 := by
    have he' := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at he'
    simpa [normal,integral_id_gaussianReal] using he'
  rw [← he]
  exact observable hi hl (fun x => x^2) (by fun_prop) h2.integrable_sq

include hi hl in
lemma residue_law (k r : ℕ) (hk : 0 < k) :
    ∀ᵐ ω ∂μ, Tendsto (avg (fun j =>
      X ((k+1)*j+r) ω * X ((k+1)*j+r+k) ω)) atTop (𝓝 0) := by
  let t := fun j => (k+1)*j+r
  let Y := fun j => X (t j) * X (t j+k)
  have hm (j : ℕ) := (hl j).aemeasurable
  have hint (j : ℕ) : Integrable (X j) μ :=
    ((hl j).identDistrib HasLaw.id).integrable_iff.mpr
      ((memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num))
  have hpair (j : ℕ) : IndepFun (X (t j)) (X (t j+k)) μ :=
    hi.indepFun (by omega)
  have hdist (j : ℕ) : IdentDistrib (Y j) (Y 0) μ μ :=
    (((hl (t j)).identDistrib (hl (t 0))).prodMk
      ((hl (t j+k)).identDistrib (hl (t 0+k))) (hpair j) (hpair 0)).comp
        (show Measurable (fun p : ℝ × ℝ => p.1 * p.2) by fun_prop)
  have hsep {m n : ℕ} (h : m < n) : t m+k < t n := by
    have h' := Nat.mul_le_mul_left (k+1) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at h'
    unfold t
    omega
  have hind : Pairwise (fun m n => IndepFun (Y m) (Y n) μ) := by
    intro m n h
    have hs : t m+k < t n ∨ t n+k < t m := (lt_or_gt_of_ne h).imp hsep hsep
    exact hi.indepFun_mul_mul₀ hm _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have hmean (j : ℕ) : ∫ ω, X j ω ∂μ = 0 :=
    (hl j).integral_eq.trans integral_id_gaussianReal
  have he : (∫ ω, Y 0 ω ∂μ) = 0 := by
    unfold Y
    rw [(hpair 0).integral_mul_eq_mul_integral (hint _).aestronglyMeasurable
      (hint _).aestronglyMeasurable, hmean, zero_mul]
  rw [← he]
  exact strong_law_ae_real Y ((hpair 0).integrable_mul (hint _) (hint _)) hind hdist

include hi hl in
lemma white_ae : ∀ᵐ ω ∂μ, White (fun j => X j ω) := by
  apply ae_all_iff.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    simpa only [Nat.add_zero, if_true, sq] using diagonal hi hl
  · rw [if_neg hk]
    have hall := ae_all_iff.mpr (fun r => residue_law hi hl k r (Nat.pos_of_ne_zero hk))
    exact hall.mono fun ω h => merge_residues _ (Nat.succ_pos k) h

def penalty (K x : ℝ) := Real.exp (K*x^2) - 1

def Growth (a : ℕ → ℝ) : Prop :=
  ∃ K L : ℝ, 0 < K ∧ 0 < L ∧ ∀ N : ℕ,
    ∑ n ∈ range N, penalty K (a n) ≤ L * (N:ℝ)

lemma penalty_nn (hK : 0 < K) (x : ℝ) : 0 ≤ penalty K x :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))

omit [IsProbabilityMeasure μ] in
lemma growth_ae (hi : iIndepFun X μ) (hl : ∀ n, HasLaw (X n) normal μ) :
    ∀ᵐ ω ∂μ, Growth (fun n => X n ω) := by
  obtain ⟨K,hK,hint⟩ := IsGaussian.exists_integrable_exp_sq normal
  have hi' : Integrable (penalty K) normal := by
    convert hint.sub (integrable_const 1) using 1
    funext t
    simp [penalty,Real.norm_eq_abs]
  have h := observable hi hl (penalty K) (by unfold penalty; fun_prop) hi'
  filter_upwards [h] with ω hω
  obtain ⟨L,hL⟩ := hω.bddAbove_range
  refine ⟨K,max L 1,hK,lt_of_lt_of_le one_pos (le_max_right _ _),fun N => ?_⟩
  rcases N.eq_zero_or_pos with h0|hp
  · simp [h0]
  · exact (div_le_iff₀ (by positivity : (0:ℝ) < N)).mp
      ((hL (Set.mem_range_self N)).trans (le_max_left _ _))

lemma shifted_cap (hK : 0 < K) (h : ∀ N : ℕ,
    ∑ n ∈ range N, penalty K (a n) ≤ L * (N:ℝ)) (N : ℕ) (i : ℤ) :
    ∑ n ∈ range N, penalty K (offset a i n) ≤ L * ((N:ℝ) + i.natAbs) := by
  let I := (range N).filter fun n : ℕ => 0 ≤ (n:ℤ)+i
  let u (n : ℕ) := ((n:ℤ)+i).toNat
  have he : Set.InjOn u (I : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    unfold u at hxy
    omega
  have hs : I.image u ⊆ range (N+i.natAbs) := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    have hn' := Finset.mem_range.mp (mem_filter.mp hn).1
    apply Finset.mem_range.mpr
    unfold u
    omega
  calc
    _ = ∑ n ∈ I, penalty K (a (u n)) := by
      unfold I
      rw [sum_filter]
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : (0:ℤ) ≤ n+i <;> simp [u,offset,coeff,penalty,hn]
    _ = ∑ k ∈ I.image u, penalty K (a k) := (sum_image (f := fun k => penalty K (a k)) he).symm
    _ ≤ ∑ k ∈ range (N+i.natAbs), penalty K (a k) :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => penalty_nn hK _
    _ ≤ _ := by simpa using h (N + i.natAbs)

lemma log_nn (i : ℤ) : 0 ≤ Real.log (1 + (i.natAbs:ℝ)) :=
  Real.log_nonneg (by simp)

lemma w_sq (i : ℤ) : (weight i)^2 = 1 + Real.log (1 + (i.natAbs:ℝ)) :=
  Real.sq_sqrt (add_nonneg zero_le_one (log_nn i))

lemma w_ge (i : ℤ) : 1 ≤ weight i := by
  have hp : 0 ≤ weight i := Real.sqrt_nonneg _
  nlinarith [w_sq i,log_nn i]

lemma w_pos (i : ℤ) : 0 < weight i := one_pos.trans_le (w_ge i)

lemma exp_bound (x K A : ℝ) (h : 1 ≤ A) :
    K * x^2 ≤ Real.log A + penalty K x / A := by
  have ha := zero_lt_one.trans_le h
  have he := Real.add_one_le_exp (K*x^2 - Real.log A)
  rw [Real.exp_sub, Real.exp_log ha, le_div_iff₀ ha] at he
  rw [← sub_le_iff_le_add', le_div_iff₀ ha,penalty]
  linarith

def SquareBound (a : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ (i : ℤ) (N : ℕ), ∑ n ∈ range N, (offset a i n)^2 ≤ C * (weight i)^2 * N

lemma square_bound (h : Growth a) : ∃ C : ℝ, 0 < C ∧ SquareBound a C := by
  obtain ⟨K,L,hK,hL,h⟩ := h
  refine ⟨(1+L)/K,by positivity,fun i N => ?_⟩
  rcases N.eq_zero_or_pos with h0|hp
  · simp [h0]
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hp
  let A := 1 + (i.natAbs:ℝ)
  have ha : 1 ≤ A := by unfold A; simp
  have ha' := zero_lt_one.trans_le ha
  have he : (∑ n ∈ range N, penalty K (offset a i n)) / A ≤ L * N := by
    rw [div_le_iff₀ ha']
    refine (shifted_cap hK h N i).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hL.le
    unfold A
    nlinarith [(Nat.cast_nonneg (α := ℝ) i.natAbs)]
  apply le_of_mul_le_mul_left _ hK
  rw [mul_sum]
  calc
    _ ≤ ∑ n ∈ range N, (Real.log A + penalty K (offset a i n) / A) :=
      sum_le_sum fun n _ => exp_bound _ _ _ ha
    _ ≤ (N:ℝ)*Real.log A + L * N := by
      rw [sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul]
      exact add_le_add le_rfl he
    _ ≤ _ := by
      have hi : 0 ≤ Real.log A := Real.log_nonneg ha
      rw [w_sq, show 1 + (i.natAbs:ℝ) = A from rfl]
      field_simp
      nlinarith [mul_nonneg (mul_nonneg hL.le hi) (Nat.cast_nonneg (α := ℝ) N)]

lemma offset_bound (hC : 0 < C) (hs : SquareBound a C) (n : ℕ) (i : ℤ) :
    |offset a i n| ≤ Real.sqrt (C*(n+1)) * weight i := by
  have hw := w_pos i
  have h₁ : (offset a i n)^2 ≤ C * (weight i)^2 * (n+1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
    exact (single_le_sum (f := fun j => (offset a i j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (hs i _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  rwa [mul_right_comm C]

lemma corr_bound (hC : 0 < C) (hs : SquareBound a C) (i j : ℤ) (N : ℕ) :
    |corr a i j N| ≤ C * weight i * weight j := by
  have hi := w_pos i
  have hj := w_pos j
  rw [corr,avg,abs_div,Nat.abs_cast]
  rcases N.eq_zero_or_pos with h|h
  · simp [h]
    positivity
  have hn : 0 < (N:ℝ) := by exact_mod_cast h
  apply (div_le_iff₀ hn).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact (sum_mul_sq_le_sq_mul_sq (range N) (offset a i) (offset a j)).trans
    ((mul_le_mul (hs i N) (hs j N) (by positivity) (by positivity)).trans_eq (by ring))

def atom (a : ℕ → ℝ) (b : Test) (n : ℕ) (i : ℤ) : ℂ :=
  b i * (offset a i n : ℂ)

def entry (a : ℕ → ℝ) (b : Test) (N : ℕ) (i j : ℤ) : ℂ :=
  b i * conj (b j) * (corr a i j N : ℂ)

def mass (b : Test) (i : ℤ) : ℝ := weight i * ‖b i‖

lemma mass_nn (b : Test) (i : ℤ) : 0 ≤ mass b i :=
  mul_nonneg (w_pos i).le (norm_nonneg _)

lemma atom_sum (hC : 0 < C) (hs : SquareBound a C) (hb : Good b) (n : ℕ) :
    Summable (atom a b n) := by
  change Summable (mass b) at hb
  apply Summable.of_norm_bounded (hb.mul_left (Real.sqrt (C*(n+1))))
  intro j
  rw [atom,norm_mul,Complex.norm_real,Real.norm_eq_abs,mass,← mul_assoc,mul_comm _ ‖b j‖]
  exact mul_le_mul_of_nonneg_left (offset_bound hC hs n j) (norm_nonneg _)

lemma entry_bound (hC : 0 < C) (hs : SquareBound a C) (b : Test) (N : ℕ) (i j : ℤ) :
    ‖entry a b N i j‖ ≤ C * mass b i * mass b j := by
  rw [entry,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (corr_bound hC hs i j N) (by positivity)).trans_eq
    (by unfold mass; ring)

lemma entry_limit (ha : White a) (b : Test) (i j : ℤ) :
    Tendsto (fun N => entry a b N i j) atTop
      (𝓝 (if i = j then (↑(‖b i‖^2 : ℝ) : ℂ) else 0)) := by
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (correlations ha i j)).const_mul (b i * conj (b j))
  by_cases hij : i = j
  · subst j
    simpa [Function.comp_def,entry,Complex.sq_norm,Complex.mul_conj] using h
  · simpa [Function.comp_def,entry,hij] using h

lemma row_limit (ha : White a) (hC : 0 < C) (hs : SquareBound a C)
    (hb : Good b) (i : ℤ) :
    Tendsto (fun N => ∑' j, entry a b N i j) atTop (𝓝 (↑(‖b i‖^2 : ℝ) : ℂ)) := by
  change Summable (mass b) at hb
  have h := tendsto_tsum_of_dominated_convergence (hb.mul_left (C*mass b i))
    (entry_limit ha b i) (Eventually.of_forall fun N j => entry_bound hC hs b N i j)
  simpa using h

lemma full_limit (ha : White a) (hC : 0 < C) (hs : SquareBound a C)
    (hb : Good b) :
    Tendsto (fun N => ∑' i, ∑' j, entry a b N i j) atTop (𝓝 (↑(∑' i, ‖b i‖^2 : ℝ) : ℂ)) := by
  change Summable (mass b) at hb
  rw [Complex.ofReal_tsum]
  refine tendsto_tsum_of_dominated_convergence
    ((hb.mul_left C).mul_right (∑' j, mass b j)) (row_limit ha hC hs hb) ?_
  exact Eventually.of_forall fun N i =>
    tsum_of_norm_bounded (hb.hasSum.mul_left (C*mass b i)) (entry_bound hC hs b N i)

lemma entry_eq (a : ℕ → ℝ) (b : Test) (N : ℕ) (i j : ℤ) :
    entry a b N i j = ∑ n ∈ range N, atom a b n i * conj (atom a b n j) / N := by
  rw [entry,corr,avg,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,
    ← mul_div_assoc, mul_sum,sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [Complex.ofReal_mul,atom,atom,map_mul,Complex.conj_ofReal]
  ring

lemma row_eq (hs : ∀ n, Summable (atom a b n)) (N : ℕ) (i : ℤ) :
    (∑' j, entry a b N i j) =
      ∑ n ∈ range N, atom a b n i * conj (localized a b n) / N := by
  simp_rw [entry_eq]
  have h (n : ℕ) (_ : n ∈ range N) :
      Summable (fun j => atom a b n i * conj (atom a b n j) / (N:ℂ)) :=
    ((Complex.summable_conj.mpr (hs n)).mul_left _).div_const _
  rw [Summable.tsum_finsetSum h]
  refine sum_congr rfl fun n _ => ?_
  rw [tsum_div_const, tsum_mul_left, ← Complex.conj_tsum]
  rfl

lemma all_eq (hs : ∀ n, Summable (atom a b n)) (N : ℕ) :
    (∑' i, ∑' j, entry a b N i j) =
      (↑((∑ n ∈ range N, ‖localized a b n‖^2) / (N:ℝ)) : ℂ) := by
  simp_rw [row_eq hs]
  have h (n : ℕ) (_ : n ∈ range N) :
      Summable (fun i => atom a b n i * conj (localized a b n) / (N:ℂ)) :=
    ((hs n).mul_right _).div_const _
  rw [Summable.tsum_finsetSum h,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [tsum_div_const, tsum_mul_right, Complex.sq_norm, ← Complex.mul_conj]
  rfl

lemma local_law (ha : White a) (hC : 0 < C) (hs : SquareBound a C) (hb : Good b) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, ‖localized a b n‖^2) / (N:ℝ))
      atTop (𝓝 (∑' j, ‖b j‖^2)) := by
  have h := full_limit ha hC hs hb
  simp_rw [all_eq (atom_sum hC hs hb)] at h
  simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.continuousAt.tendsto.comp h

lemma norm_test (hb : Good b) : Summable (fun i => ‖b i‖) := by
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => le_mul_of_one_le_left (norm_nonneg (b i)) (w_ge i)) hb

lemma square_test (hb : Good b) : Summable (fun i => ‖b i‖^2) := by
  have h := norm_test hb
  have hp : 0 ≤ (fun i => ‖b i‖) := fun i => norm_nonneg (b i)
  have hi : Function.Injective (fun i : ℤ => (i,i)) := fun i j h => (Prod.mk.inj h).1
  simpa only [Function.comp_def,sq] using (h.mul_of_nonneg h hp hp).comp_injective hi

lemma re_square (hb : Good b) : Summable (fun n : ℕ => (b n).re^2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => sq_le_sq.mpr ((Complex.abs_re_le_norm (b n)).trans (le_abs_self _)))
    ((square_test hb).comp_injective Int.ofNat_injective)

lemma action_sum (hC : 0 < C) (hs : SquareBound a C) (hb : Good b) :
    Summable (fun n : ℕ => (a n : ℂ) * b n) := by
  have h := (atom_sum hC hs hb 0).comp_injective Int.ofNat_injective
  simpa [Function.comp_def, atom,offset,coeff,mul_comm] using h

lemma radial (hs : Summable (fun n : ℕ => (a n : ℂ) * b n)) :
    Tendsto (pairingAt a b) (𝓝[<] 1) (𝓝 (action a b)) := by
  unfold pairingAt action
  refine tendsto_tsum_of_dominated_convergence hs.norm (fun k => ?_) ?_
  · have h : Tendsto (fun r : ℝ => (r:ℂ)^k * ((a k:ℂ) * b k)) (𝓝 1)
        (𝓝 ((1:ℂ)^k * ((a k:ℂ) * b k))) := by
      simpa only [Complex.ofReal_one] using
        (show Continuous (fun r : ℝ => (r:ℂ)^k * ((a k:ℂ) * b k)) by fun_prop).tendsto 1
    simpa using h.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds zero_lt_one)] with r hr hr'
    intro k
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr']
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr'.le hr.le)

lemma ordinary_fails (ha : White a) (t : ℝ) :
    ¬ ∃ z : ℂ, Tendsto (fun N => ∑ n ∈ range N, circleTerm a t n)
      atTop (𝓝 z) := by
  rintro ⟨z,hz⟩
  have ht : Tendsto (circleTerm a t) atTop (𝓝 0) := by
    have h := (hz.comp (tendsto_add_atTop_nat 1)).sub hz
    simpa [Function.comp_def, sum_range_succ] using h
  have hs : Tendsto (fun n => a n * a n) atTop (𝓝 0) := by
    have hm (n : ℕ) : ‖circleTerm a t n‖^2 = a n * a n := by
      rw [circleTerm, norm_mul, Complex.norm_exp]
      simp [sq]
    simpa only [hm, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] using ht.norm.pow 2
  have hzero : Tendsto (avg (fun n => a n * a n)) atTop (𝓝 0) := by
    unfold avg
    simpa only [div_eq_inv_mul] using hs.cesaro
  have hone : Tendsto (avg (fun n => a n * a n)) atTop (𝓝 1) := by
    simpa using ha 0
  exact zero_ne_one (tendsto_nhds_unique hzero hone)

lemma size (hC : 0 < C) (hs : SquareBound a C) (n : ℕ) :
    |a n| ≤ Real.sqrt C * ((n:ℝ)+1) := by
  have h : |a n| ≤ Real.sqrt (C * (n+1)) := by
    simpa [offset,coeff,weight] using offset_bound hC hs n 0
  refine h.trans ?_
  rw [Real.sqrt_mul hC.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩

lemma series_majorant (hC : 0 < C) (hs : SquareBound a C) {r : ℝ} (hr : 0 < r)
    (hr' : r < 1) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n : ℕ, ∀ z ∈ Metric.ball (0:ℂ) r, ‖(a n:ℂ) * z^n‖ ≤ u n := by
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
    (by rwa [Real.norm_eq_abs, abs_of_pos hr] : ‖r‖ < 1)
  have h₂ := summable_geometric_of_lt_one hr.le hr'
  refine ⟨_,(h₁.add h₂).mul_left (Real.sqrt C),fun n z hz => ?_⟩
  rw [Metric.mem_ball,dist_zero_right] at hz
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,pow_one]
  refine (mul_le_mul (size hC hs n) (pow_le_pow_left₀ (norm_nonneg _) hz.le n)
    (by positivity) (by positivity)).trans_eq ?_
  ring

lemma on_disk (hC : 0 < C) (hs : SquareBound a C) (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n => (a n : ℂ) * z^n) ∧ DifferentiableAt ℂ (powerSeries a) z := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  obtain ⟨u,hu,hbound⟩ := series_majorant hC hs ((norm_nonneg z).trans_lt hr) hr'
  have hzr : z ∈ Metric.ball (0:ℂ) r := by rwa [Metric.mem_ball,dist_zero_right]
  refine ⟨Summable.of_norm_bounded hu (fun n => hbound n z hzr), ?_⟩
  have hd : DifferentiableOn ℂ (powerSeries a) (Metric.ball 0 r) :=
    Complex.differentiableOn_tsum_of_summable_norm (F := fun n z => (a n:ℂ)*z^n) hu
      (fun n => by fun_prop) Metric.isOpen_ball hbound
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds hzr)

lemma boundary (ha : White a) (hg : Growth a) : Boundary a := by
  obtain ⟨C,hC,hs⟩ := square_bound hg
  refine ⟨fun z hz => (on_disk hC hs z hz).1, ?_,ordinary_fails ha,?_⟩
  · intro z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    exact (on_disk hC hs z hz).2.differentiableWithinAt
  · intro b hb
    have hsum := action_sum hC hs hb
    exact ⟨hsum,radial hsum,atom_sum hC hs hb,local_law ha hC hs hb⟩

def partialRe (X : ℕ → Ω → ℝ) (b : Test) (N : ℕ) (ω : Ω) :=
  ∑ n ∈ range N, (b n).re * X n ω

omit [IsProbabilityMeasure μ] in
lemma partial_meas (hl : ∀ n, HasLaw (X n) normal μ) (b : Test) (N : ℕ) :
    AEMeasurable (partialRe X b N) μ :=
  Finset.aemeasurable_fun_sum _ fun n _ => (hl n).aemeasurable.const_mul _

omit [IsProbabilityMeasure μ] in
lemma partial_char (hi : iIndepFun X μ) (hl : ∀ n, HasLaw (X n) normal μ)
    (b : Test) (N : ℕ) (t : ℝ) :
    charFun (μ.map (partialRe X b N)) t =
      Complex.exp (-(↑(∑ n ∈ range N, (b n).re^2 : ℝ) : ℂ) * t^2 / 2) := by
  let Y (n : ℕ) (ω : Ω) := (b n).re * X n ω
  have hm (n : ℕ) : AEMeasurable (Y n) μ := (hl n).aemeasurable.const_mul _
  have hy : iIndepFun Y μ := hi.comp₀ (fun n x => (b n).re * x)
    (fun n => (hl n).aemeasurable) (fun n => by fun_prop)
  change charFun (μ.map (fun ω => ∑ n ∈ range N, Y n ω)) t = _
  rw [(hy.restrict _).charFun_map_fun_finsetSum_eq_prod (fun n _ => hm n),
    prod_apply, Complex.ofReal_sum, ← sum_neg_distrib, sum_mul, sum_div, Complex.exp_sum]
  refine prod_congr rfl fun n _ => ?_
  unfold Y
  rw [charFun_map_mul_comp (hl n).aemeasurable, (hl n).map_eq,normal,charFun_gaussianReal]
  congr 1
  push_cast
  ring

omit [IsProbabilityMeasure μ] in
lemma limit_char {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hY : ∀ n, AEMeasurable (Y n) μ)
    (hZ : AEMeasurable Z μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω)))
    (hint : Integrable (fun _ : Ω => (1:ℝ)) μ) (t : ℝ) :
    Tendsto (fun n => charFun (μ.map (Y n)) t) atTop (𝓝 (charFun (μ.map Z) t)) := by
  let f (x : ℝ) := Complex.exp ((t:ℂ)*x*Complex.I)
  have hcont : Continuous f := by unfold f; fun_prop
  have hid {U : Ω → ℝ} (hu : AEMeasurable U μ) :
      charFun (μ.map U) t = ∫ ω, f (U ω) ∂μ := by
    rw [charFun_apply_real, integral_map hu hcont.aestronglyMeasurable]
  simp_rw [hid hZ, hid (hY _)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) _ hint
  · intro n
    exact Eventually.of_forall fun ω => by simp [f,Complex.norm_exp]
  · exact hlim.mono fun ω hω => (hcont.tendsto _).comp hω
  · exact fun n => (hcont.measurable.comp_aemeasurable (hY n)).aestronglyMeasurable

lemma test_law (hi : iIndepFun X μ) (hl : ∀ n, HasLaw (X n) normal μ)
    (ha : ∀ᵐ ω ∂μ, Boundary (fun n => X n ω)) (hb : Good b) :
    HasLaw (fun ω => (action (fun n => X n ω) b).re)
      (gaussianReal 0 (∑' n : ℕ, (b n).re ^ 2).toNNReal) μ := by
  let Z := fun ω => (action (fun n => X n ω) b).re
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun N => partialRe X b N ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [ha] with ω hω
    have hs := (hω.2.2.2 b hb).1.hasSum.tendsto_sum_nat
    have hh := Complex.continuous_re.continuousAt.tendsto.comp hs
    simpa only [partialRe, action, Z, Function.comp_def, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm (X _ ω)] using hh
  have hz : AEMeasurable Z μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop (partial_meas hl b) ht
  refine ⟨hz, Measure.ext_of_charFun (funext fun t => ?_)⟩
  have h₁ := limit_char (partial_meas hl b) hz ht (integrable_const 1) t
  simp_rw [partial_char hi hl] at h₁
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (tsum_nonneg fun _ => sq_nonneg _)]
  apply tendsto_nhds_unique h₁
  let F := fun x : ℝ => Complex.exp (-(x:ℂ) * t^2 / 2)
  have hc : Continuous F := by unfold F; fun_prop
  have h₂ := (hc.tendsto _).comp (re_square hb).hasSum.tendsto_sum_nat
  simpa [Function.comp_def,F,neg_div] using h₂


end AnalyticNoise
end

open AnalyticNoise

theorem OMA.solution : type_of% @OMA.S_mo_138619.main := by
  intro Ω _ μ _ X hi hl
  have ha : ∀ᵐ ω ∂μ, Boundary (fun n => X n ω) := by
    filter_upwards [white_ae hi hl,growth_ae hi hl] with ω hw hg
    exact boundary hw hg
  exact ⟨ha,fun b hb => test_law hi hl ha hb⟩
