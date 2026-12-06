import OMAStatements.S_mo_273710
open scoped ENNReal

namespace MO273710

lemma memlp_comp {p : ℝ≥0∞} (hp : 1 ≤ p) {σ : ℕ → ℕ} (hσ : Function.Injective σ)
    {f : ℕ → ℂ} (hf : Memℓp f p) : Memℓp (fun n => f (σ n)) p := by
  rcases p.trichotomy with h | h | h
  · subst h; simp at hp
  · subst h
    rw [memℓp_infty_iff] at hf ⊢
    obtain ⟨C, hC⟩ := hf
    exact ⟨C, by rintro _ ⟨n, rfl⟩; exact hC ⟨σ n, rfl⟩⟩
  · exact memℓp_gen ((hf.summable h).comp_injective hσ)

lemma memlp_ext {p : ℝ≥0∞} (hp : 1 ≤ p) {σ : ℕ → ℕ} (hσ : Function.Injective σ)
    {f : ℕ → ℂ} (hf : Memℓp f p) : Memℓp (Function.extend σ f 0) p := by
  rcases p.trichotomy with h | h | h
  · subst h; simp at hp
  · subst h
    rw [memℓp_infty_iff] at hf ⊢
    obtain ⟨C, hC⟩ := hf
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨m, rfl⟩
    show ‖Function.extend σ f 0 m‖ ≤ _
    by_cases hm : ∃ n, σ n = m
    · obtain ⟨n, rfl⟩ := hm
      rw [hσ.extend_apply]
      exact le_max_of_le_left (hC ⟨n, rfl⟩)
    · rw [Function.extend_apply' _ _ _ hm]; simp
  · apply memℓp_gen
    have := (hf.summable h)
    have h2 : Summable (Function.extend σ (fun n => ‖f n‖ ^ p.toReal) 0) :=
      (summable_extend_zero hσ).2 this
    refine h2.congr (fun m => ?_)
    by_cases hm : ∃ n, σ n = m
    · obtain ⟨n, rfl⟩ := hm
      rw [hσ.extend_apply, hσ.extend_apply]
    · rw [Function.extend_apply' _ _ _ hm, Function.extend_apply' _ _ _ hm]
      simp [h.ne']

lemma norm_le_comp {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℕ → ℕ} (hσ : Function.Injective σ)
    (f g : lp (fun _ : ℕ => ℂ) p) (h : ∀ n, g n = f (σ n)) : ‖g‖ ≤ ‖f‖ := by
  have hp : 1 ≤ p := Fact.out
  rcases p.trichotomy with h0 | h0 | h0
  · subst h0; simp at hp
  · subst h0
    refine lp.norm_le_of_forall_le (norm_nonneg f) (fun n => ?_)
    rw [h n]; exact lp.norm_apply_le_norm (by simp) f _
  · refine lp.norm_le_of_tsum_le h0 (norm_nonneg f) ?_
    calc ∑' i, ‖g i‖ ^ p.toReal = ∑' i, ‖f (σ i)‖ ^ p.toReal := by simp only [h]
      _ ≤ ∑' i, ‖f i‖ ^ p.toReal :=
        tsum_comp_le_tsum_of_inj ((lp.memℓp f).summable h0) (fun _ => by positivity) hσ
      _ = ‖f‖ ^ p.toReal := (lp.norm_rpow_eq_tsum h0 f).symm

lemma norm_le_ext {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℕ → ℕ} (hσ : Function.Injective σ)
    (f g : lp (fun _ : ℕ => ℂ) p) (h : ∀ n, g (σ n) = f n)
    (h' : ∀ m, (¬ ∃ n, σ n = m) → g m = 0) : ‖g‖ ≤ ‖f‖ := by
  have hp : 1 ≤ p := Fact.out
  rcases p.trichotomy with h0 | h0 | h0
  · subst h0; simp at hp
  · subst h0
    refine lp.norm_le_of_forall_le (norm_nonneg f) (fun m => ?_)
    by_cases hm : ∃ n, σ n = m
    · obtain ⟨n, rfl⟩ := hm
      rw [h n]; exact lp.norm_apply_le_norm (by simp) f _
    · rw [h' m hm]; simpa using norm_nonneg f
  · refine lp.norm_le_of_tsum_le h0 (norm_nonneg f) (le_of_eq ?_)
    calc ∑' i, ‖g i‖ ^ p.toReal
        = ∑' i, Function.extend σ (fun n => ‖f n‖ ^ p.toReal) 0 i := by
          refine tsum_congr (fun m => ?_)
          by_cases hm : ∃ n, σ n = m
          · obtain ⟨n, rfl⟩ := hm
            rw [hσ.extend_apply, h n]
          · rw [Function.extend_apply' _ _ _ hm, h' m hm]
            simp [h0.ne']
      _ = ∑' i, ‖f i‖ ^ p.toReal := tsum_extend_zero hσ _
      _ = ‖f‖ ^ p.toReal := (lp.norm_rpow_eq_tsum h0 f).symm

lemma extend_add_zero {σ : ℕ → ℕ} (hσ : Function.Injective σ) (f g : ℕ → ℂ) :
    Function.extend σ (f + g) 0 = Function.extend σ f 0 + Function.extend σ g 0 := by
  funext m
  by_cases hm : ∃ n, σ n = m
  · obtain ⟨n, rfl⟩ := hm
    simp [hσ.extend_apply]
  · simp [Function.extend_apply' _ _ _ hm]

lemma extend_smul_zero {σ : ℕ → ℕ} (hσ : Function.Injective σ) (c : ℂ) (f : ℕ → ℂ) :
    Function.extend σ (c • f) 0 = c • Function.extend σ f 0 := by
  funext m
  by_cases hm : ∃ n, σ n = m
  · obtain ⟨n, rfl⟩ := hm
    simp [hσ.extend_apply]
  · simp [Function.extend_apply' _ _ _ hm]

noncomputable def compCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : ℕ → ℕ) (hσ : Function.Injective σ) :
    lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun n => f (σ n), memlp_comp Fact.out hσ (lp.memℓp f)⟩
      map_add' := fun f g => by ext n; rfl
      map_smul' := fun c f => by ext n; rfl } 1
    (fun f => by
      rw [one_mul]
      exact norm_le_comp hσ f _ (fun n => rfl))

noncomputable def extCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : ℕ → ℕ) (hσ : Function.Injective σ) :
    lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨Function.extend σ f 0, memlp_ext Fact.out hσ (lp.memℓp f)⟩
      map_add' := fun f g => by
        ext m
        exact congrFun (extend_add_zero hσ f g) m
      map_smul' := fun c f => by
        ext m
        exact congrFun (extend_smul_zero hσ c f) m } 1
    (fun f => by
      rw [one_mul]
      refine norm_le_ext hσ f _ (fun n => ?_) (fun m hm => ?_)
      · simp [hσ.extend_apply]
      · simp [Function.extend_apply' _ _ _ hm])

def sg (j : Fin 3) (n : ℕ) : ℕ := 3 * n + (j : ℕ) + 1

lemma sg_inj (j : Fin 3) : Function.Injective (sg j) := by
  intro a b h
  simp only [sg] at h
  omega

noncomputable def Fn (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j : Fin 3, (u (sg j n) + Function.extend (sg j) u 0 n)

noncomputable def Tp (p : ℝ≥0∞) [Fact (1 ≤ p)] : lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p :=
  ∑ j : Fin 3, (compCLM p (sg j) (sg_inj j) + extCLM p (sg j) (sg_inj j))

lemma Tp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : lp (fun _ : ℕ => ℂ) p) (n : ℕ) :
    Tp p f n = Fn f n := by
  unfold Tp Fn
  rw [ContinuousLinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => rfl)

lemma mul_norm_le : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ (1 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)
  simp [norm_mul]

lemma summable_mul_hold {p q : ℝ≥0∞} (hpq : p⁻¹ + q⁻¹ = 1) {f g : ℕ → ℂ}
    (hf : Memℓp f p) (hg : Memℓp g q) : Summable (fun n => f n * g n) := by
  have : p.HolderTriple q 1 := ENNReal.holderConjugate_iff.2 hpq
  have h1 : Memℓp (fun i : ℕ => ContinuousLinearMap.mul ℂ ℂ (f i) (g i)) 1 :=
    Memℓp.holder (E := fun _ : ℕ => ℂ) (F := fun _ : ℕ => ℂ) (G := fun _ : ℕ => ℂ)
      (𝕜 := ℂ) 1 hf hg (fun _ => ContinuousLinearMap.mul ℂ ℂ) (K := 1) (fun _ => mul_norm_le)
  have h2 := h1.summable (by simp)
  simp only [ENNReal.toReal_one, Real.rpow_one] at h2
  exact h2.of_norm

lemma pair1 (j : Fin 3) (f g : ℕ → ℂ) :
    ∑' n, f (sg j n) * g n = ∑' m, f m * Function.extend (sg j) g 0 m := by
  have hσ := sg_inj j
  rw [← tsum_extend_zero hσ (fun n => f (sg j n) * g n)]
  refine tsum_congr (fun m => ?_)
  by_cases hm : ∃ n, sg j n = m
  · obtain ⟨n, rfl⟩ := hm
    rw [hσ.extend_apply, hσ.extend_apply]
  · rw [Function.extend_apply' _ _ _ hm, Function.extend_apply' _ _ _ hm]
    simp

lemma pair_j {p q : ℝ≥0∞} (hpq : p⁻¹ + q⁻¹ = 1) (hp : 1 ≤ p) (j : Fin 3) {f g : ℕ → ℂ}
    (hf : Memℓp f p) (hg : Memℓp g q) :
    ∑' n, (f (sg j n) + Function.extend (sg j) f 0 n) * g n
      = ∑' n, f n * (g (sg j n) + Function.extend (sg j) g 0 n) := by
  have hq : 1 ≤ q := ENNReal.inv_le_one.1 (le_trans le_add_self hpq.le)
  have hσ := sg_inj j
  have s1 : Summable (fun n => f (sg j n) * g n) :=
    summable_mul_hold hpq (memlp_comp hp hσ hf) hg
  have s2 : Summable (fun n => Function.extend (sg j) f 0 n * g n) :=
    summable_mul_hold hpq (memlp_ext hp hσ hf) hg
  have s3 : Summable (fun n => f n * g (sg j n)) :=
    summable_mul_hold hpq hf (memlp_comp hq hσ hg)
  have s4 : Summable (fun n => f n * Function.extend (sg j) g 0 n) :=
    summable_mul_hold hpq hf (memlp_ext hq hσ hg)
  simp_rw [add_mul, mul_add]
  rw [s1.tsum_add s2, s3.tsum_add s4, pair1 j f g]
  have := pair1 j g f
  simp_rw [mul_comm (g _)] at this
  rw [this]
  ring

lemma pairing {p q : ℝ≥0∞} (hpq : p⁻¹ + q⁻¹ = 1) (hp : 1 ≤ p) {f g : ℕ → ℂ}
    (hf : Memℓp f p) (hg : Memℓp g q) :
    ∑' n, Fn f n * g n = ∑' n, f n * Fn g n := by
  have hq : 1 ≤ q := ENNReal.inv_le_one.1 (le_trans le_add_self hpq.le)
  have e1 : ∀ n, Fn f n * g n = ∑ j : Fin 3, (f (sg j n) + Function.extend (sg j) f 0 n) * g n :=
    fun n => by simp [Fn, Finset.sum_mul]
  have e2 : ∀ n, f n * Fn g n = ∑ j : Fin 3, f n * (g (sg j n) + Function.extend (sg j) g 0 n) :=
    fun n => by simp [Fn, Finset.mul_sum]
  simp_rw [e1, e2]
  have sm : ∀ j : Fin 3, Summable (fun n => (f (sg j n) + Function.extend (sg j) f 0 n) * g n) :=
    fun j => by
      simp_rw [add_mul]
      exact (summable_mul_hold hpq (memlp_comp hp (sg_inj j) hf) hg).add
        (summable_mul_hold hpq (memlp_ext hp (sg_inj j) hf) hg)
  have sm2 : ∀ j : Fin 3, Summable (fun n => f n * (g (sg j n) + Function.extend (sg j) g 0 n)) :=
    fun j => by
      simp_rw [mul_add]
      exact (summable_mul_hold hpq hf (memlp_comp hq (sg_inj j) hg)).add
        (summable_mul_hold hpq hf (memlp_ext hq (sg_inj j) hg))
  rw [Summable.tsum_finsetSum (fun j _ => sm j), Summable.tsum_finsetSum (fun j _ => sm2 j)]
  exact Finset.sum_congr rfl (fun j _ => pair_j hpq hp j hf hg)

lemma Fn_eq (u : ℕ → ℂ) :
    Fn u = ∑ j : Fin 3, ((fun n => u (sg j n)) + Function.extend (sg j) u 0) := by
  funext n
  simp [Fn, Finset.sum_apply]

lemma memlp_Fn {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℕ → ℂ} (hu : Memℓp u p) : Memℓp (Fn u) p := by
  rw [Fn_eq]
  have h : ∀ j : Fin 3, Memℓp ((fun n => u (sg j n)) + Function.extend (sg j) u 0) p :=
    fun j => Memℓp.add (memlp_comp hp (sg_inj j) hu) (memlp_ext hp (sg_inj j) hu)
  exact Memℓp.finsetSum (E := fun _ : ℕ => ℂ) (p := p) (Finset.univ : Finset (Fin 3))
    (f := fun j => ((fun n => u (sg j n)) + Function.extend (sg j) u 0)) (fun j _ => h j)

lemma Fn_conj (u : ℕ → ℂ) (n : ℕ) :
    Fn (fun n => starRingEnd ℂ (u n)) n = starRingEnd ℂ (Fn u n) := by
  simp only [Fn, map_sum, map_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  by_cases hm : ∃ m, sg j m = n
  · obtain ⟨m, rfl⟩ := hm
    rw [(sg_inj j).extend_apply, (sg_inj j).extend_apply]
  · rw [Function.extend_apply' _ _ _ hm, Function.extend_apply' _ _ _ hm]
    simp

def dep : ℕ → ℕ
  | 0 => 0
  | n + 1 => dep (n / 3) + 1
termination_by n => n
decreasing_by omega

lemma dep_sg (j : Fin 3) (n : ℕ) : dep (sg j n) = dep n + 1 := by
  have h : sg j n = (3 * n + (j : ℕ)) + 1 := rfl
  rw [h, dep]
  have : (3 * n + (j : ℕ)) / 3 = n := by omega
  rw [this]

noncomputable def ww : ℕ → ℂ
  | 0 => 1
  | 1 => Complex.I / 3
  | (k + 2) => (Complex.I * ww (k + 1) - ww k) / 3

lemma ww_bound (k : ℕ) : ‖ww k‖ ≤ 1 ∧ ‖ww (k + 1)‖ ≤ 1 := by
  induction k with
  | zero =>
    refine ⟨by simp [ww], ?_⟩
    simp [ww, norm_div]
    norm_num
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have : ww (k + 2) = (Complex.I * ww (k + 1) - ww k) / 3 := rfl
    rw [this, norm_div]
    have h3 : ‖(3 : ℂ)‖ = 3 := by simp
    rw [h3, div_le_one (by norm_num)]
    calc ‖Complex.I * ww (k + 1) - ww k‖ ≤ ‖Complex.I * ww (k + 1)‖ + ‖ww k‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact add_le_add ih.2 ih.1
      _ ≤ 3 := by norm_num

noncomputable def vv (n : ℕ) : ℂ := ww (dep n)

lemma Fn_vv (n : ℕ) : Fn vv n = Complex.I * vv n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ j : Fin 3, vv (sg j 0) = Complex.I / 3 := fun j => by
      simp only [vv, dep_sg]
      simp [dep, ww]
    have h1 : ∀ j : Fin 3, Function.extend (sg j) vv 0 0 = 0 := fun j => by
      apply Function.extend_apply'
      rintro ⟨m, hm⟩
      simp [sg] at hm
    simp only [Fn, h0, h1, add_zero]
    simp [vv, dep, ww]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    set a := k / 3 with ha
    set r : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩ with hr
    have hn : k + 1 = sg r a := by
      simp only [sg, hr, ha]; omega
    have hd : dep (k + 1) = dep a + 1 := by
      rw [hn, dep_sg]
    have h0 : ∀ j : Fin 3, vv (sg j (k + 1)) = ww (dep a + 2) := fun j => by
      simp only [vv, dep_sg, hd]
    have h1 : ∀ j : Fin 3, Function.extend (sg j) vv 0 (k + 1) = if j = r then vv a else 0 := fun j => by
      by_cases hj : j = r
      · subst hj
        rw [if_pos rfl, hn, (sg_inj _).extend_apply]
      · rw [if_neg hj]
        apply Function.extend_apply'
        rintro ⟨m, hm⟩
        apply hj
        have : (j : ℕ) = k % 3 := by
          simp only [sg] at hm; omega
        exact Fin.ext this
    simp only [Fn, h0, h1, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    have e : vv (k + 1) = ww (dep a + 1) := by simp only [vv, hd]
    rw [e]
    have e2 : ww (dep a + 2) = (Complex.I * ww (dep a + 1) - ww (dep a)) / 3 := rfl
    rw [e2]
    simp only [vv]
    simp
    ring

lemma vv_mem : Memℓp vv ∞ :=
  memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; exact (ww_bound _).1⟩

lemma I_mem_spec : Complex.I ∈ spectrum ℂ (Tp ∞) := by
  rw [spectrum.mem_iff]
  intro hu
  let V : lp (fun _ : ℕ => ℂ) ∞ := ⟨vv, vv_mem⟩
  have hV : (algebraMap ℂ (lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] lp (fun _ : ℕ => ℂ) ∞) Complex.I
      - Tp ∞) V = 0 := by
    ext n
    simp only [ContinuousLinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, lp.coeFn_sub,
      lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, Tp_apply, smul_eq_mul]
    show Complex.I * vv n - Fn vv n = 0
    rw [Fn_vv]; ring
  obtain ⟨b, hb⟩ := hu.exists_left_inv
  have h1 : V = 0 := by
    calc V = (b * (algebraMap ℂ (lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] lp (fun _ : ℕ => ℂ) ∞) Complex.I
      - Tp ∞)) V := by rw [hb]; rfl
      _ = 0 := by rw [ContinuousLinearMap.mul_apply, hV, map_zero]
  have h2 := congrFun (congrArg (fun x : lp (fun _ : ℕ => ℂ) ∞ => (x : ℕ → ℂ)) h1) 0
  simp [V, vv, dep, ww] at h2

end MO273710

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273710.main) := by
  intro h
  refine absurd (h (MO273710.Tp ∞) ?_ ?_ ?_ ?_ ∞ (by simp) (MO273710.Tp ∞) ?_ Complex.I
    MO273710.I_mem_spec) (by simp)
  · intro p hp f hf
    have h1 : ((MO273710.Tp ∞ f : lp (fun _ : ℕ => ℂ) ∞) : ℕ → ℂ) = MO273710.Fn f :=
      funext (MO273710.Tp_apply ∞ f)
    rw [h1]
    exact MO273710.memlp_Fn hp hf
  · intro p _
    refine ⟨MO273710.Tp p, fun f g hfg n => ?_⟩
    have hg : (g : ℕ → ℂ) = f := funext hfg
    rw [MO273710.Tp_apply, MO273710.Tp_apply, hg]
  · intro p q hp _ hpq f g hf hg
    simp only [MO273710.Tp_apply]
    exact MO273710.pairing hpq hp hf hg
  · intro f g hfg n
    have hg : (g : ℕ → ℂ) = fun n => starRingEnd ℂ (f n) := funext hfg
    rw [MO273710.Tp_apply, MO273710.Tp_apply, hg]
    exact MO273710.Fn_conj _ n
  · intro f g hfg n
    have hg : (g : ℕ → ℂ) = f := funext hfg
    rw [MO273710.Tp_apply, MO273710.Tp_apply, hg]
