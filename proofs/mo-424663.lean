import OMAStatements.S_mo_424663

namespace OMA.S_mo_424663

open MeasureTheory Set Real
open scoped ENNReal

variable {f ψ g k : ℝ → ℝ} {s x y t : ℝ}

lemma prim_nonneg (hf : LocalData f) (t : ℝ) : 0 ≤ prim f t :=
  setIntegral_nonneg measurableSet_Ioc fun u hu => hf.2.1 u hu.1

lemma prim_mono (hf : LocalData f) (hxy : x ≤ y) (hy : 0 < y) :
    prim f x ≤ prim f y :=
  setIntegral_mono_set (hf.2.2 y hy)
    ((ae_restrict_iff' measurableSet_Ioc).2 <| .of_forall fun u hu => hf.2.1 u hu.1)
    (.of_forall <| Ioc_subset_Ioc le_rfl hxy)

lemma prim_low (hf : LocalData f) (hm : MonotoneOn f (Ioi 0)) (hx : 0 < x) :
    x/2 * f (x/2) ≤ prim f x := by
  have hp : 0 < x/2 := by positivity
  calc
    _ = ∫ _u in Ioc (x/2) x, f (x/2) := by
      rw [setIntegral_const, smul_eq_mul, volume_real_Ioc, max_eq_left (by linarith)]
      ring
    _ ≤ ∫ u in Ioc (x/2) x, f u := by
      apply setIntegral_mono_on ((integrableOn_const (by simp [volume_Ioc]))) ((hf.2.2 x hx).mono_set
        (Ioc_subset_Ioc hp.le le_rfl)) measurableSet_Ioc
      exact fun u hu => hm hp (hp.trans hu.1) hu.1.le
    _ ≤ prim f x := setIntegral_mono_set (hf.2.2 x hx)
      ((ae_restrict_iff' measurableSet_Ioc).2 <| .of_forall fun u hu => hf.2.1 u hu.1)
      (.of_forall <| Ioc_subset_Ioc hp.le le_rfl)

lemma prim_high (hf : LocalData f) (hm : MonotoneOn f (Ioi 0)) (hx : 0 < x) :
    prim f x ≤ x * f x := by
  calc
    _ ≤ ∫ _u in Ioc 0 x, f x :=
      setIntegral_mono_on (hf.2.2 x hx) (integrableOn_const (by simp [volume_Ioc])) measurableSet_Ioc
        fun u hu => hm hu.1 hx hu.2
    _ = _ := by rw [setIntegral_const, smul_eq_mul, volume_real_Ioc, sub_zero, max_eq_left hx.le]

noncomputable def entropy (x : ℝ) : ℝ := x * log (1 + x)

lemma entropy_nn (hx : 0 ≤ x) : 0 ≤ entropy x :=
  mul_nonneg hx (log_nonneg (by linarith))

lemma entropy_mono (hx : 0 ≤ x) (hxy : x ≤ y) : entropy x ≤ entropy y :=
  mul_le_mul hxy (log_le_log (by linarith) (by linarith)) (log_nonneg (by linarith))
    (hx.trans hxy)

lemma entropy_scale (n : ℕ) (hx : 0 ≤ x) :
    entropy (n*x) ≤ (n:ℝ)^2 * entropy x := by
  have hl := log_le_log (show 0 < 1 + (n:ℝ)*x by positivity)
    (one_add_mul_le_pow (by linarith : -2 ≤ x) n)
  rw [log_pow] at hl
  unfold entropy
  exact (mul_le_mul_of_nonneg_left hl (show 0 ≤ (n:ℝ)*x by positivity)).trans_eq (by ring)

lemma entropy_add (hx : 0 ≤ x) (hy : 0 ≤ y) :
    entropy (x+y) ≤ 4 * (entropy x + entropy y) := by
  have h (z : ℝ) (hz : 0 ≤ z) : entropy (2*z) ≤ 4 * entropy z := by
    have hh := entropy_scale 2 hz
    norm_num at hh
    exact hh
  rcases le_total x y with hxy | hyx
  · exact (entropy_mono (add_nonneg hx hy) (show x+y ≤ 2*y by linarith)).trans
      ((h y hy).trans <| by linarith [entropy_nn hx])
  · exact (entropy_mono (add_nonneg hx hy) (show x+y ≤ 2*x by linarith)).trans
      ((h x hx).trans <| by linarith [entropy_nn hy])

lemma log_data : LocalData (fun u => log (1+u)) := by
  refine ⟨by fun_prop, fun u hu => log_nonneg (by linarith), fun r _ => ?_⟩
  have h : ContinuousOn (fun u => log (1+u)) (Icc (0:ℝ) r) :=
    (continuousOn_const.add continuousOn_id).log fun u hu => by
      change 1 + u ≠ 0
      linarith [hu.1]
  exact (h.integrableOn_Icc).mono_set Ioc_subset_Icc_self

lemma log_mono : MonotoneOn (fun u => log (1+u)) (Ioi 0) := by
  intro a ha b _ hab
  exact log_le_log (by linarith [show 0 < a from ha]) (by linarith)

lemma phi_high (hx : 0 ≤ x) : Phi x ≤ entropy x := by
  rcases hx.eq_or_lt with rfl | h
  · simp [Phi, entropy]
  exact prim_high log_data log_mono h

lemma phi_low (hx : 0 ≤ x) : entropy x ≤ 4 * Phi x := by
  rcases hx.eq_or_lt with rfl | hh
  · simp [Phi, entropy]
  have h := entropy_scale 2 (show 0 ≤ x/2 by linarith)
  norm_num at h
  rw [show 2*(x/2) = x by ring] at h
  exact h.trans (mul_le_mul_of_nonneg_left (prim_low log_data log_mono hh) (by norm_num))

/-- Uniform logarithmic bounds allow arbitrary interpolation in the middle. -/
lemma log_psi (hm : MonotoneOn ψ (Ioi 0))
    (hsml : ∃ a > (0 : ℝ), ∀ u ∈ Ioc 0 a, ψ u = exp (-1/u))
    (hbig : ∃ b > (0 : ℝ), ∀ u ≥ b, ψ u = exp u) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u > 0, 0 < ψ u ∧
      u - u⁻¹ - A ≤ log (ψ u) ∧ log (ψ u) ≤ u - u⁻¹ + A := by
  obtain ⟨a, ha, h1⟩ := hsml
  obtain ⟨b, hb, h2⟩ := hbig
  refine ⟨a + a⁻¹ + b, by positivity, fun u hu => ?_⟩
  rcases le_total u a with h | h
  · rw [h1 u ⟨hu,h⟩, log_exp, neg_div, one_div]
    exact ⟨exp_pos _, by linarith [inv_pos.mpr ha], by linarith [inv_pos.mpr ha]⟩
  have hia := one_div_le_one_div_of_le ha h
  simp only [one_div] at hia
  rcases le_total b u with h' | h'
  · rw [h2 u h', log_exp]
    exact ⟨exp_pos _, by linarith [inv_pos.mpr hu], by linarith⟩
  have hl := hm (show a ∈ Ioi (0:ℝ) from ha) hu h
  have hh := hm (show u ∈ Ioi (0:ℝ) from hu) hb h'
  rw [h1 a ⟨ha, le_rfl⟩] at hl
  rw [h2 b le_rfl] at hh
  have hp := (exp_pos _).trans_le hl
  have hL := log_le_log (exp_pos _) hl
  have hH := log_le_log hp hh
  rw [log_exp, neg_div, one_div] at hL
  rw [log_exp] at hH
  exact ⟨hp, by linarith [inv_pos.mpr hu], by linarith⟩

lemma log_prim {A : ℝ} (hψ : LocalData ψ) (hm : MonotoneOn ψ (Ioi 0))
    (hA : ∀ u > 0, 0 < ψ u ∧
      u - u⁻¹ - A ≤ log (ψ u) ∧ log (ψ u) ≤ u - u⁻¹ + A)
    (hx : 0 < x) :
    x/2 - 4*x⁻¹ - A ≤ log (prim ψ x) ∧ log (prim ψ x) ≤ 2*x - x⁻¹ + A := by
  have hp : 0 < x/2 := by positivity
  have hL := prim_low hψ hm hx
  have hh := mul_pos hp (hA _ hp).1
  have h1 := log_le_log hh hL
  have h2 := log_le_log (hh.trans_le hL) (prim_high hψ hm hx)
  rw [log_mul hp.ne' (hA _ hp).1.ne'] at h1
  rw [log_mul hx.ne' (hA _ hx).1.ne'] at h2
  have h3 := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h3
  have h4 := (hA _ hp).2.1
  rw [inv_div, div_eq_mul_inv 2 x] at h3 h4
  exact ⟨by linarith, by linarith [(hA _ hx).2.2, log_le_sub_one_of_pos hx]⟩

lemma weight_pos (t : ℝ) : 0 < weight t := by
  unfold weight
  positivity

lemma weight_log (t : ℝ) :
    log t - 1 ≤ weight t - (weight t)⁻¹ ∧ weight t - (weight t)⁻¹ ≤ log t + 1 := by
  unfold weight
  rcases le_total 0 (log t) with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, div_one]
    have hp : 1 ≤ 1 + log t := by linarith
    constructor <;> linarith [inv_le_one_of_one_le₀ hp, inv_pos.mpr (show 0 < 1 + log t by linarith)]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), add_zero, one_div, inv_inv]
    have hp : 1 ≤ 1 + -log t := by linarith
    constructor <;> linarith [inv_le_one_of_one_le₀ hp, inv_pos.mpr (show 0 < 1 + -log t by linarith)]

lemma ratio_bound {A C : ℝ} (hx : 0 < x) (_hy : 0 < y)
    (hc : 4 + (A+1)^2 ≤ C)
    (h : y - y⁻¹ ≤ 4*x - x⁻¹/2 + A + 1) : y ≤ C * x := by
  have hc4 : 4 ≤ C := by linarith [sq_nonneg (A+1)]
  have hp : 0 < C := by linarith
  have hi : (C*x)⁻¹ ≤ x⁻¹/4 := by
    rw [mul_inv, ← one_div C]
    linarith [mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hc4) (inv_pos.mpr hx).le]
  have hh : 4*x - x⁻¹/2 + A + 1 ≤ C*x - x⁻¹/4 := by
    apply le_of_mul_le_mul_right _ hx
    have hi' := inv_mul_cancel₀ hx.ne'
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg x), sq_nonneg (2*(A+1)*x-1)]
  by_contra! hy'
  have hi' := one_div_le_one_div_of_le (mul_pos hp hx) hy'.le
  simp only [one_div] at hi'
  linarith

lemma compare_weight (hψ : LocalData ψ) (hm : MonotoneOn ψ (Ioi 0))
    (hsml : ∃ a > (0 : ℝ), ∀ u ∈ Ioc 0 a, ψ u = exp (-1/u))
    (hbig : ∃ b > (0 : ℝ), ∀ u ≥ b, ψ u = exp u)
    (hg : LocalData g) (hQ : ∀ t > 0, prim ψ (prim g t)⁻¹ = t⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ t > 0, weight t ≤ C * prim g t ∧ prim g t ≤ C * weight t := by
  obtain ⟨A,_,hA⟩ := log_psi hm hsml hbig
  refine ⟨4 + (A+1)^2, by positivity, fun t ht => ?_⟩
  have hp : 0 < prim g t := by
    refine (prim_nonneg hg t).lt_of_ne fun he => ?_
    have hq := hQ t ht
    rw [← he] at hq
    simp [prim] at hq
    exact ht.ne hq
  have h := log_prim hψ hm hA (inv_pos.mpr hp)
  rw [hQ t ht, log_inv, inv_inv] at h
  have hw := weight_log t
  refine ⟨ratio_bound hp (weight_pos t) le_rfl (by linarith [h.1,hw.2]), ?_⟩
  have h' := ratio_bound (A := A) (inv_pos.mpr hp) (inv_pos.mpr (weight_pos t)) le_rfl
  rw [inv_inv, inv_inv] at h'
  have h'' := h' (by linarith [h.2,hw.1,inv_pos.mpr hp])
  rw [← one_div, ← one_div (prim g t), ← div_eq_mul_one_div] at h''
  simpa [mul_comm] using (div_le_div_iff₀ (weight_pos t) hp).mp h''

noncomputable def first (k g : ℝ → ℝ) (s t : ℝ) : ℝ := s * (prim g t * avgK k t)
noncomputable def full (k g : ℝ → ℝ) (s : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  s * (prim g t * avgK k t + tail k g n t)

lemma avg_nn (hk : LocalData k) (ht : 0 < t) : 0 ≤ avgK k t :=
  div_nonneg (prim_nonneg hk t) ht.le

lemma first_nn (hg : LocalData g) (hk : LocalData k) (hs : 0 < s) (ht : 0 < t) :
    0 ≤ first k g s t :=
  mul_nonneg hs.le (mul_nonneg (prim_nonneg hg t) (avg_nn hk ht))

lemma tail_int (hg : LocalData g) (hk : LocalData k) (hdec : AntitoneOn k (Ioi 0))
    (ht : 0 < t) (hy : t ≤ y) :
    IntegrableOn (fun u => k u * g u) (Ioc t y) := by
  have hgi := (hg.2.2 y (ht.trans_le hy)).mono_set (Ioc_subset_Ioc ht.le le_rfl)
  apply Integrable.bdd_mul (c := k t) hgi hk.1.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
  rw [Real.norm_of_nonneg (hk.2.1 _ (ht.trans hu.1))]
  exact hdec ht (ht.trans hu.1) hu.1.le

lemma tail_mono (hg : LocalData g) (hk : LocalData k) (hdec : AntitoneOn k (Ioi 0))
    (t : ℝ) : Monotone fun n => tail k g n t := by
  intro m n hmn
  rcases le_or_gt t 0 with ht | ht
  · have h (i : ℕ) : tail k g i t = 0 := by
      have hle : (16:ℝ)^i * t ≤ t := by
        simpa using mul_le_mul_of_nonpos_right (one_le_pow₀ (show (1:ℝ) ≤ 16 by norm_num) (n := i)) ht
      simp [tail, Ioc_eq_empty_of_le hle]
    simp [h]
  have hle : t ≤ 16^n*t := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
  apply setIntegral_mono_set (tail_int hg hk hdec ht hle)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    exact mul_nonneg (hk.2.1 _ (ht.trans hu.1)) (hg.2.1 _ (ht.trans hu.1))
  · exact .of_forall <| Ioc_subset_Ioc le_rfl
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmn) ht.le)

lemma full_zero (k g : ℝ → ℝ) (s t : ℝ) : full k g s 0 t = first k g s t := by
  simp [first, full, tail]

lemma full_mono (hg : LocalData g) (hk : LocalData k) (hdec : AntitoneOn k (Ioi 0))
    (hs : 0 < s) (t : ℝ) : Monotone fun n => full k g s n t :=
  fun _ _ h => mul_le_mul_of_nonneg_left (add_le_add le_rfl (tail_mono hg hk hdec t h)) hs.le

lemma full_nn (hg : LocalData g) (hk : LocalData k) (hdec : AntitoneOn k (Ioi 0))
    (hs : 0 < s) (n : ℕ) (ht : 0 < t) : 0 ≤ full k g s n t :=
  (first_nn hg hk hs ht).trans ((full_zero k g s t).symm.le.trans
    (full_mono hg hk hdec hs t (Nat.zero_le n)))

/-- A single shell is controlled by the first term at its right endpoint. -/
lemma shell (hg : LocalData g) (hk : LocalData k) (hdec : AntitoneOn k (Ioi 0))
    (ht : 0 < t) :
    (∫ u in Ioc t (16*t), k u * g u) ≤ 16 * (prim g (16*t) * avgK k (16*t)) := by
  have hle : t ≤ 16*t := by linarith
  have hp := ht.trans_le hle
  have hgi := hg.2.2 _ hp
  have hgi' := hgi.mono_set (Ioc_subset_Ioc ht.le le_rfl)
  have hk' : t * k t ≤ prim k (16*t) := by
    calc
      _ = ∫ _u in Ioc 0 t, k t := by
        rw [setIntegral_const, smul_eq_mul, volume_real_Ioc, sub_zero, max_eq_left ht.le]
      _ ≤ prim k t := setIntegral_mono_on (integrableOn_const (by simp [volume_Ioc]))
        (hk.2.2 t ht) measurableSet_Ioc fun _ hu => hdec hu.1 ht hu.2
      _ ≤ prim k (16*t) := prim_mono hk hle hp
  calc
    _ ≤ ∫ u in Ioc t (16*t), k t * g u := by
      refine setIntegral_mono_on (tail_int hg hk hdec ht hle) (hgi'.const_mul _) measurableSet_Ioc
        fun u hu => ?_
      exact mul_le_mul_of_nonneg_right (hdec ht (ht.trans hu.1) hu.1.le)
        (hg.2.1 _ (ht.trans hu.1))
    _ ≤ k t * prim g (16*t) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hgi
        ((ae_restrict_iff' measurableSet_Ioc).2 <| .of_forall fun u hu => hg.2.1 u hu.1)
        (.of_forall <| Ioc_subset_Ioc ht.le le_rfl)) (hk.2.1 _ ht)
    _ ≤ _ := by
      unfold avgK
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hk' (prim_nonneg hg (16*t))]

lemma full_step (hg : LocalData g) (hk : LocalData k) (hdec : AntitoneOn k (Ioi 0))
    (hs : 0 < s) (n : ℕ) (ht : 0 < t) :
    full k g s (n+1) t ≤
      (first k g s t + 16 * first k g s (16*t)) + full k g s n (16*t) := by
  have h₀ : t ≤ 16*t := by linarith
  have h₁ : 16*t ≤ 16^n*(16*t) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have he : tail k g (n+1) t =
      (∫ u in Ioc t (16*t), k u * g u) + tail k g n (16*t) := by
    unfold tail
    rw [pow_succ, mul_assoc, ← Ioc_union_Ioc_eq_Ioc h₀ h₁]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (tail_int hg hk hdec ht h₀) (tail_int hg hk hdec (ht.trans_le h₀) h₁)
  have hn := first_nn hg hk hs (ht.trans_le h₀)
  unfold full first at *
  rw [he]
  linarith [mul_le_mul_of_nonneg_left (shell hg hk hdec ht) hs.le]

lemma measurable_between {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hf : Measurable f) : Measurable (fun t => ∫ u in Ioc (a t) (b t), f u) := by
  let F : ℝ × ℝ → ℝ := fun p => (Ioc (a p.1) (b p.1)).indicator f p.2
  have hF : Measurable F := by
    change Measurable ({p : ℝ × ℝ | a p.1 < p.2 ∧ p.2 ≤ b p.1}.indicator (fun p => f p.2))
    exact (hf.comp measurable_snd).indicator
      ((measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hb.comp measurable_fst)))
  simpa only [F, integral_indicator measurableSet_Ioc] using
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma prim_meas (hf : LocalData f) : Measurable (prim f) :=
  measurable_between measurable_const measurable_id hf.1

lemma first_meas (hg : LocalData g) (hk : LocalData k) (s : ℝ) :
    Measurable (first k g s) :=
  measurable_const.mul ((prim_meas hg).mul ((prim_meas hk).div measurable_id))

lemma full_meas (hg : LocalData g) (hk : LocalData k) (s : ℝ) (n : ℕ) :
    Measurable (full k g s n) :=
  measurable_const.mul (((prim_meas hg).mul ((prim_meas hk).div measurable_id)).add
    (measurable_between measurable_id (measurable_const.mul measurable_id) (hk.1.mul hg.1)))

lemma en_meas (hf : Measurable f) : Measurable fun t => entropy (f t) := by
  unfold entropy
  fun_prop

noncomputable def mass (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (f t)

lemma mass_mono (h : ∀ t > 0, f t ≤ g t) : mass f ≤ mass g :=
  setLIntegral_mono' measurableSet_Ioi fun t ht => ENNReal.ofReal_le_ofReal (h t ht)

lemma mass_mul (hf : Measurable f) (hx : 0 ≤ x) :
    mass (fun t => x * f t) = ENNReal.ofReal x * mass f := by
  unfold mass
  simp_rw [ENNReal.ofReal_mul hx]
  exact lintegral_const_mul _ hf.ennreal_ofReal

lemma mass_add (hf : Measurable f) (g : ℝ → ℝ) :
    mass (fun t => f t + g t) ≤ mass f + mass g := by
  unfold mass
  rw [← lintegral_add_left hf.ennreal_ofReal]
  exact lintegral_mono fun _ => ENNReal.ofReal_add_le

lemma mass_shift (hf : Measurable f) :
    mass (fun t => f (16*t)) = ENNReal.ofReal (1/16) * mass f := by
  let D : ℝ → ℝ := fun t => 16*t
  have hd : Measurable D := measurable_const.mul measurable_id
  have he : D ⁻¹' Ioi (0:ℝ) = Ioi 0 := by
    ext x
    change 0 < 16*x ↔ 0 < x
    constructor <;> intro h <;> linarith
  have h := Measure.restrict_map (μ := volume) hd (measurableSet_Ioi (a := 0))
  rw [he] at h
  have hD : Measure.map D volume = ENNReal.ofReal (1/16) • volume := by
    unfold D
    rw [map_volume_mul_left (by norm_num : (16:ℝ) ≠ 0)]
    rw [abs_of_pos (by norm_num : (0:ℝ) < (16:ℝ)⁻¹), one_div]
  unfold mass
  change (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (f (D t))) = _
  rw [← lintegral_map hf.ennreal_ofReal hd, ← h, hD, Measure.restrict_smul,
    lintegral_smul_measure]
  rfl

lemma scale_finite {C : ℝ} (hg : Measurable g) (hf0 : ∀ t > 0, 0 ≤ f t)
    (hg0 : ∀ t > 0, 0 ≤ g t) (h : ∀ t > 0, f t ≤ C * g t)
    (hfin : mass (fun t => entropy (g t)) < ⊤) :
    mass (fun t => entropy (f t)) < ⊤ := by
  obtain ⟨n,hn⟩ := exists_nat_gt C
  apply lt_of_le_of_lt (b := mass (fun t => (n:ℝ)^2 * entropy (g t)))
  · exact mass_mono fun t ht =>
      (entropy_mono (hf0 t ht) ((h t ht).trans (mul_le_mul_of_nonneg_right hn.le (hg0 t ht)))).trans
        (entropy_scale n (hg0 t ht))
  · rw [mass_mul (en_meas hg) (sq_nonneg _)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

lemma tail_step_est (hg : LocalData g) (hk : LocalData k) (hdec : AntitoneOn k (Ioi 0))
    (hs : 0 < s) (n : ℕ) (ht : 0 < t) :
    entropy (full k g s (n+1) t) ≤
      16 * entropy (first k g s t) +
        (4096 * entropy (first k g s (16*t)) + 4 * entropy (full k g s n (16*t))) := by
  have hp : 0 < 16*t := by positivity
  have h1 := first_nn hg hk hs ht
  have h2 := first_nn hg hk hs hp
  have h3 := full_nn hg hk hdec hs n hp
  have h4 := entropy_scale 16 h2
  norm_num at h4
  have h5 : 0 ≤ 16 * first k g s (16*t) := by positivity
  apply (entropy_mono (full_nn hg hk hdec hs _ ht) (full_step hg hk hdec hs n ht)).trans
  linarith [entropy_add (add_nonneg h1 h5) h3, entropy_add h1 h5]

lemma absorb {u v : ℝ≥0∞} (ih : v ≤ ENNReal.ofReal 400 * u) :
    ENNReal.ofReal 16 * u +
      (ENNReal.ofReal 4096 * (ENNReal.ofReal (1/16) * u) +
       ENNReal.ofReal 4 * (ENNReal.ofReal (1/16) * v)) ≤ ENNReal.ofReal 400 * u := by
  apply le_trans (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (bot_le (a := ENNReal.ofReal (1/16))))
      (bot_le (a := ENNReal.ofReal 4)))))
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

lemma tail_est (hg : LocalData g) (hk : LocalData k) (hdec : AntitoneOn k (Ioi 0))
    (hs : 0 < s) (n : ℕ) :
    mass (fun t => entropy (full k g s n t)) ≤
      ENNReal.ofReal 400 * mass (fun t => entropy (first k g s t)) := by
  induction n with
  | zero =>
      simp only [full_zero]
      exact le_mul_of_one_le_left' (by norm_num)
  | succ n ih =>
      apply (mass_mono (g := fun t => 16 * entropy (first k g s t) +
        (4096 * entropy (first k g s (16*t)) + 4 * entropy (full k g s n (16*t))))
          (f := fun t => entropy (full k g s (n+1) t))
          fun t ht => tail_step_est hg hk hdec hs n ht).trans
      have hm := en_meas (first_meas hg hk s)
      have hm' := en_meas (full_meas hg hk s n)
      have hh : Measurable (fun t => entropy (first k g s (16*t))) :=
        hm.comp (measurable_const.mul measurable_id)
      have hh' : Measurable (fun t => entropy (full k g s n (16*t))) :=
        hm'.comp (measurable_const.mul measurable_id)
      apply (mass_add (f := fun t => 16 * entropy (first k g s t))
        (measurable_const.mul hm) _).trans
      apply (add_le_add le_rfl (mass_add (f := fun t => 4096 * entropy (first k g s (16*t)))
        (measurable_const.mul hh) _)).trans
      rw [mass_mul hm (by norm_num), mass_mul hh (by norm_num), mass_mul hh' (by norm_num)]
      rw [mass_shift hm, mass_shift hm']
      exact absorb ih

lemma source_lower (hg : LocalData g) (hk : LocalData k) (hs : 0 < s) :
    mass (fun t => entropy (first k g s t)) ≤ ENNReal.ofReal 4 * source k g s := by
  have hφ : Measurable Phi := prim_meas log_data
  have hm : Measurable (fun t => Phi (first k g s t)) := hφ.comp (first_meas hg hk s)
  apply (mass_mono (f := fun t => entropy (first k g s t))
    (g := fun t => 4 * Phi (first k g s t)) fun t ht => phi_low (first_nn hg hk hs ht)).trans
  rw [mass_mul hm (by norm_num)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setLIntegral_mono' measurableSet_Ioi fun t _ =>
    le_iSup_of_le 0 (by simp [first, tail])

lemma source_upper (hg : LocalData g) (hk : LocalData k) (hdec : AntitoneOn k (Ioi 0))
    (hs : 0 < s) : source k g s ≤
      ENNReal.ofReal 400 * mass (fun t => entropy (first k g s t)) := by
  have hφ : Measurable Phi := prim_meas log_data
  let F (n : ℕ) (t : ℝ) := ENNReal.ofReal (Phi (full k g s n t))
  have hm : ∀ n, Measurable (F n) :=
    fun n => (hφ.comp (full_meas hg hk s n)).ennreal_ofReal
  have hmono : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), Monotone fun n => F n t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    intro i j h
    have hle : full k g s i t ≤ full k g s j t := full_mono hg hk hdec hs t h
    apply ENNReal.ofReal_le_ofReal
    rcases (full_nn hg hk hdec hs j ht).eq_or_lt with he | hp
    · have hi := le_antisymm (hle.trans_eq he.symm) (full_nn hg hk hdec hs i ht)
      rw [← he, hi]
    exact prim_mono log_data hle hp
  change (∫⁻ t in Ioi (0:ℝ), ⨆ n, F n t) ≤ _
  rw [lintegral_iSup' (fun n => (hm n).aemeasurable) hmono]
  refine iSup_le fun n => ?_
  exact le_trans (mass_mono (f := fun t => Phi (full k g s n t))
      (g := fun t => entropy (full k g s n t))
      fun t ht => phi_high (full_nn hg hk hdec hs n ht)) (tail_est hg hk hdec hs n)

end OMA.S_mo_424663

open OMA.S_mo_424663
open Set Real MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_424663.main := by
  intro ψ g k s hs hψ hm hsml hbig hg hQ hk hdec
  obtain ⟨C,_,hC⟩ := compare_weight hψ hm hsml hbig hg hQ
  let R (t : ℝ) := weight t * avgK k t
  have hR : Measurable R := by
    have hw : Measurable weight := by unfold weight; fun_prop
    exact hw.mul ((prim_meas hk).div measurable_id)
  have hR0 : ∀ t > 0, 0 ≤ R t :=
    fun t ht => mul_nonneg (weight_pos t).le (avg_nn hk ht)
  have hF0 : ∀ t > 0, 0 ≤ first k g s t := fun t ht => first_nn hg hk hs ht
  change source k g s < ⊤ ↔ mass (fun t => entropy (R t)) < ⊤
  constructor
  · intro hfin
    refine scale_finite (C := C/s) (first_meas hg hk s) hR0 hF0
      (fun t ht => ?_) ((source_lower hg hk hs).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))
    calc
      _ ≤ C * prim g t * avgK k t :=
        mul_le_mul_of_nonneg_right (hC t ht).1 (avg_nn hk ht)
      _ = _ := by unfold first; field_simp
  · intro hfin
    refine (source_upper hg hk hdec hs).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (scale_finite (C := s*C) hR hF0 hR0 (fun t ht => ?_) hfin))
    calc
      _ ≤ s * (C * weight t * avgK k t) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hC t ht).2 (avg_nn hk ht)) hs.le
      _ = _ := by unfold R; ring
