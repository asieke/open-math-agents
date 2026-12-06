import OMAStatements.S_mo_449753

namespace OMA.P449753
open Set MeasureTheory OMA.S_mo_449753
open scoped BoundedContinuousFunction

lemma l2sq {f : ℝ → ℝ} {μ : Measure ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ t, f t ^ 2 ∂μ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have h0 : 0 ≤ ∫ t, f t ^ 2 ∂μ := integral_nonneg (fun t => sq_nonneg _)
  have : (fun t => ‖f t‖ ^ (ENNReal.toReal 2)) = fun t => f t ^ 2 := by
    funext t; simp [Real.norm_eq_abs, sq_abs]
  rw [this, ENNReal.toReal_ofReal (by positivity)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

lemma w_lip {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |(1 + y)⁻¹ - (1 + x)⁻¹| ≤ y - x := by
  rw [abs_sub_comm, abs_of_nonneg (by
    have := inv_anti₀ (by linarith : (0:ℝ) < 1 + x) (by linarith : 1 + x ≤ 1 + y); linarith)]
  rw [inv_sub_inv (by linarith) (by linarith)]
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hxy) (by nlinarith : (0:ℝ) ≤ (1+x)*(1+y) - 1)]

lemma int_bound {g : ℝ → ℝ} (hg : MemLp g 2 halfVolume) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) {a : ℝ} (ha : 0 < a) :
    |∫ t in x..y, g t| ≤ a * (y - x) / 2 + (eLpNorm g 2 halfVolume).toReal ^ 2 / (2 * a) := by
  have hsq : IntegrableOn (fun t => g t ^ 2) (Ioi 0) := hg.integrable_sq
  have hsub : Ioc x y ⊆ Ioi 0 := fun t ht => lt_of_le_of_lt hx ht.1
  have hsq' : IntegrableOn (fun t => g t ^ 2) (Ioc x y) := hsq.mono_set hsub
  have hmeas : AEStronglyMeasurable g (volume.restrict (Ioc x y)) :=
    hg.1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hdom : IntegrableOn (fun t => a / 2 + g t ^ 2 / (2 * a)) (Ioc x y) :=
    (integrableOn_const (by simp)).add (hsq'.div_const _)
  have hpt : ∀ t, |g t| ≤ a / 2 + g t ^ 2 / (2 * a) := by
    intro t
    have : 2 * a * |g t| ≤ a ^ 2 + g t ^ 2 := by
      nlinarith [sq_nonneg (|g t| - a), sq_abs (g t)]
    rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  have hgi : IntegrableOn g (Ioc x y) :=
    Integrable.mono' hdom hmeas (ae_of_all _ (fun t => by simpa [Real.norm_eq_abs] using hpt t))
  have hgabs : IntegrableOn (fun t => |g t|) (Ioc x y) := hgi.abs
  calc |∫ t in x..y, g t| ≤ ∫ t in x..y, |g t| := intervalIntegral.abs_integral_le_integral_abs hxy
    _ ≤ ∫ t in x..y, (a / 2 + g t ^ 2 / (2 * a)) := by
        apply intervalIntegral.integral_mono_on hxy
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2 hgabs)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2 hdom)
        intro t _; exact hpt t
    _ = a / 2 * (y - x) + (∫ t in Ioc x y, g t ^ 2) / (2 * a) := by
        rw [intervalIntegral.integral_of_le hxy, integral_add (integrable_const _)
          (hsq'.div_const _), setIntegral_const, integral_div]
        simp [hxy]; ring
    _ ≤ a / 2 * (y - x) + (∫ t in Ioi 0, g t ^ 2) / (2 * a) := by
        have h := setIntegral_mono_set (s := Ioc x y) hsq (ae_of_all _ (fun t => sq_nonneg (g t)))
          (Filter.Eventually.of_forall (fun t (ht : t ∈ Ioc x y) => hsub ht))
        have := div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2 * a)
        linarith
    _ = a * (y - x) / 2 + (eLpNorm g 2 halfVolume).toReal ^ 2 / (2 * a) := by
        rw [l2sq hg]; unfold halfVolume; ring

lemma exists_small {u : HalfLine → ℝ} {g : ℝ → ℝ} (hp : SobolevPair u g) (x : HalfLine)
    {η : ℝ} (hη : 0 < η) : ∃ y : HalfLine, x ≤ y ∧ (y : ℝ) ≤ x + 1 ∧
      |u y| ≤ (eLpNorm (extendZero u) 2 halfVolume).toReal + η := by
  set A := (eLpNorm (extendZero u) 2 halfVolume).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  by_contra h
  push Not at h
  have hF : IntegrableOn (fun t => extendZero u t ^ 2) (Ioi 0) := hp.1.integrable_sq
  have hx0 : (0:ℝ) ≤ x := x.2
  have hsub : Ioc (x:ℝ) (x + 1) ⊆ Ioi 0 := fun t ht => lt_of_le_of_lt hx0 ht.1
  have hb : ∀ t ∈ Ioc (x:ℝ) (x + 1), (A + η) ^ 2 ≤ extendZero u t ^ 2 := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt (hsub ht)
    have hlt := h ⟨t, ht0⟩ (by show (x:ℝ) ≤ t; exact le_of_lt ht.1) ht.2
    have : extendZero u t = u ⟨t, ht0⟩ := by simp [extendZero, ht0]
    rw [this, ← sq_abs (u _)]
    exact pow_le_pow_left₀ (by positivity) hlt.le 2
  have h1 := setIntegral_ge_of_const_le_real measurableSet_Ioc (by simp) hb (hF.mono_set hsub)
  have h2 := setIntegral_mono_set (s := Ioc (x:ℝ) (x + 1)) hF
    (ae_of_all _ (fun t => sq_nonneg (extendZero u t)))
    (Filter.Eventually.of_forall (fun t (ht : t ∈ Ioc (x:ℝ) (x + 1)) => hsub ht))
  have h3 := l2sq hp.1
  have hvol : volume.real (Ioc (x:ℝ) (x + 1)) = 1 := by simp [Measure.real]
  rw [hvol] at h1
  have : ∫ t, extendZero u t ^ 2 ∂halfVolume = ∫ t in Ioi 0, extendZero u t ^ 2 := rfl
  nlinarith

lemma u_diff {u : HalfLine → ℝ} {g : ℝ → ℝ} (hp : SobolevPair u g) (x y : HalfLine)
    (hxy : x ≤ y) {a : ℝ} (ha : 0 < a) :
    |u y - u x| ≤ a * ((y:ℝ) - x) / 2 + (eLpNorm g 2 halfVolume).toReal ^ 2 / (2 * a) := by
  rw [hp.2.2 x y hxy]
  exact int_bound hp.2.1 x.2 hxy ha

lemma u_bound {u : HalfLine → ℝ} {g : ℝ → ℝ} (hp : SobolevPair u g) (x : HalfLine) :
    |u x| ≤ sobolevNorm u g := by
  unfold sobolevNorm
  set A := (eLpNorm (extendZero u) 2 halfVolume).toReal
  set G := (eLpNorm g 2 halfVolume).toReal
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨y, hxy, hy1, hy⟩ := exists_small hp x (half_pos hε)
  have hd := u_diff hp x y hxy (a := G + ε / 2) (by positivity)
  have hyx : (0:ℝ) ≤ (y:ℝ) - x := sub_nonneg.2 hxy
  have k1 : (G + ε / 2) * ((y:ℝ) - x) / 2 ≤ (G + ε / 2) / 2 := by
    have : (G + ε / 2) * ((y:ℝ) - x) ≤ (G + ε / 2) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have k2 : G ^ 2 / (2 * (G + ε / 2)) ≤ (G + ε / 2) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have := abs_sub_abs_le_abs_sub (u x) (u y)
  rw [abs_sub_comm (u x)] at this
  linarith

lemma u_unif {u : HalfLine → ℝ} {g : ℝ → ℝ} (hp : SobolevPair u g) {R : ℝ}
    (hR : (eLpNorm g 2 halfVolume).toReal ≤ R) {ε : ℝ} (hε : 0 < ε) (x y : HalfLine)
    (hxy : x ≤ y) (hd : (y:ℝ) - x ≤ ε / ((R ^ 2 + 1) / ε + 1)) : |u y - u x| < ε := by
  set G := (eLpNorm g 2 halfVolume).toReal
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  set a := (R ^ 2 + 1) / ε with ha_def
  have ha : 0 < a := by positivity
  have h := u_diff hp x y hxy ha
  have hyx : (0:ℝ) ≤ (y:ℝ) - x := sub_nonneg.2 hxy
  have k1 : a * ((y:ℝ) - x) / 2 < ε / 2 := by
    have : a * ((y:ℝ) - x) ≤ a * (ε / (a + 1)) := mul_le_mul_of_nonneg_left hd ha.le
    have h2 : a * (ε / (a + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have k2 : G ^ 2 / (2 * a) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity), ha_def]
    have : G ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hG hR 2
    rw [show ε / 2 * (2 * ((R ^ 2 + 1) / ε)) = R ^ 2 + 1 by field_simp]
    linarith
  linarith

lemma u_cont {u : HalfLine → ℝ} {g : ℝ → ℝ} (hp : SobolevPair u g) : Continuous u := by
  rw [Metric.continuous_iff]
  intro b ε hε
  set R := (eLpNorm g 2 halfVolume).toReal
  refine ⟨ε / ((R ^ 2 + 1) / ε + 1), by positivity, fun a hab => ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hab
  rw [Real.dist_eq]
  rcases le_total a b with h | h
  · rw [abs_sub_comm]
    exact u_unif hp le_rfl hε a b h (by rw [abs_sub_comm] at hab; have := le_abs_self ((b:ℝ) - a); linarith)
  · exact u_unif hp le_rfl hε b a h (by have := le_abs_self ((a:ℝ) - b); linarith)

lemma floor_close {a b δ : ℝ} (hδ : 0 < δ) (h : ⌊a / δ⌋ = ⌊b / δ⌋) : |a - b| < δ := by
  have := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at this
  exact this

lemma tb (s : Set (HalfLine →ᵇ ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (h1 : ∀ f ∈ s, ∀ x : HalfLine, |f x| ≤ C * (1 + (x:ℝ))⁻¹)
    (h2 : ∀ ε > 0, ∃ δ > 0, ∀ f ∈ s, ∀ x y : HalfLine, x ≤ y → (y:ℝ) - x ≤ δ →
      |f y - f x| ≤ ε) : TotallyBounded s := by
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  obtain ⟨h, hh, hmod⟩ := h2 (ε / 8) (by positivity)
  set δ := ε / 8 with hδdef
  have hδ : 0 < δ := by positivity
  set M := 4 * C / ε with hM
  set K := ⌊M / h⌋₊ + 1
  set B := ⌈C / δ⌉₊ + 1
  set L := 2 * B + 1
  let pt : Fin K → HalfLine := fun i => ⟨(i : ℝ) * h, Set.mem_Ici.2 (by positivity)⟩
  let F : s → (Fin K → Fin L) := fun f i =>
    ⟨(⌊f.1 (pt i) / δ⌋ + B).toNat % L, Nat.mod_lt _ (by omega)⟩
  refine ⟨Fin K → Fin L, inferInstance, F, ?_⟩
  -- bounds on floors
  have hfl : ∀ f ∈ s, ∀ x : HalfLine, 0 ≤ ⌊f x / δ⌋ + B ∧ (⌊f x / δ⌋ + B).toNat < L := by
    intro f hf x
    have hb : |f x| ≤ C := by
      have := h1 f hf x
      have hw : C * (1 + (x:ℝ))⁻¹ ≤ C * 1 :=
        mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Set.mem_Ici.1 x.2))) hC
      linarith
    have hc := Nat.le_ceil (C / δ)
    have hlo : -(C / δ) ≤ f x / δ := by
      rw [neg_div', div_le_div_iff_of_pos_right hδ]; linarith [neg_abs_le (f x)]
    have hhi : f x / δ ≤ C / δ := by
      rw [div_le_div_iff_of_pos_right hδ]; linarith [le_abs_self (f x)]
    have k1 : (f x / δ - 1 : ℝ) < ⌊f x / δ⌋ := Int.sub_one_lt_floor _
    have k2 : (⌊f x / δ⌋ : ℝ) ≤ f x / δ := Int.floor_le _
    have e1 : (0:ℝ) < (⌊f x / δ⌋ : ℝ) + ((⌈C / δ⌉₊ : ℕ) : ℝ) + 1 := by linarith
    have e2 : (⌊f x / δ⌋ : ℝ) ≤ ((⌈C / δ⌉₊ : ℕ) : ℝ) := by linarith
    have e1' : 0 < ⌊f x / δ⌋ + ((⌈C / δ⌉₊ : ℕ) : ℤ) + 1 := by exact_mod_cast e1
    have e2' : ⌊f x / δ⌋ ≤ ((⌈C / δ⌉₊ : ℕ) : ℤ) := by exact_mod_cast e2
    refine ⟨by push_cast [B]; omega, ?_⟩
    have : ⌊f x / δ⌋ + (B:ℤ) < (L:ℤ) := by push_cast [B, L]; omega
    omega
  intro f g hfg
  have hpt : ∀ i : Fin K, |f.1 (pt i) - g.1 (pt i)| < δ := by
    intro i
    have e := congrArg Fin.val (congrFun hfg i)
    simp only [F] at e
    obtain ⟨a1, a2⟩ := hfl f.1 f.2 (pt i)
    obtain ⟨b1, b2⟩ := hfl g.1 g.2 (pt i)
    rw [Nat.mod_eq_of_lt a2, Nat.mod_eq_of_lt b2] at e
    apply floor_close hδ
    have := congrArg (fun n : ℕ => (n : ℤ)) e
    simp only [Int.toNat_of_nonneg a1, Int.toNat_of_nonneg b1] at this
    omega
  have hlt : ε / 2 < ε := by linarith
  refine lt_of_le_of_lt ?_ hlt
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro x
  rw [Real.dist_eq]
  have hx0 : (0:ℝ) ≤ x := x.2
  by_cases hxM : M ≤ x
  · have a1 := h1 f.1 f.2 x
    have a2 := h1 g.1 g.2 x
    have : C * (1 + (x:ℝ))⁻¹ ≤ ε / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      have : 4 * C ≤ ε * x := by
        have := mul_le_mul_of_nonneg_left hxM hε.le
        rw [hM, mul_div_cancel₀ _ hε.ne'] at this; linarith
      nlinarith
    have := abs_sub (f.1 x) (g.1 x)
    linarith
  · push Not at hxM
    set i := ⌊(x:ℝ) / h⌋₊
    have hiK : i < K := by
      have : i ≤ ⌊M / h⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right hxM.le hh.le)
      omega
    have k1 : (i:ℝ) ≤ x / h := Nat.floor_le (by positivity)
    have k2 : x / h < (i:ℝ) + 1 := Nat.lt_floor_add_one _
    have p1 : (i:ℝ) * h ≤ x := by rwa [le_div_iff₀ hh] at k1
    have p2 : (x:ℝ) - i * h ≤ h := by
      rw [div_lt_iff₀ hh] at k2; nlinarith
    have hle : pt ⟨i, hiK⟩ ≤ x := by show (i:ℝ) * h ≤ x; exact p1
    have q1 := hmod f.1 f.2 (pt ⟨i, hiK⟩) x hle p2
    have q2 := hmod g.1 g.2 (pt ⟨i, hiK⟩) x hle p2
    have q3 := hpt ⟨i, hiK⟩
    have := abs_sub_le (f.1 x) (f.1 (pt ⟨i, hiK⟩)) (g.1 x)
    have := abs_sub_le (f.1 (pt ⟨i, hiK⟩)) (g.1 (pt ⟨i, hiK⟩)) (g.1 x)
    rw [abs_sub_comm] at q2
    linarith


end OMA.P449753

open Set MeasureTheory OMA.S_mo_449753 OMA.P449753
open scoped BoundedContinuousFunction

theorem OMA.solution : type_of% @OMA.S_mo_449753.main := by
  classical
  let w : HalfLine → ℝ := fun x => (1 + (x:ℝ))⁻¹
  have hpos : ∀ x : HalfLine, (0:ℝ) < 1 + (x:ℝ) := fun x => by linarith [Set.mem_Ici.1 x.2]
  have hw0 : ∀ x : HalfLine, 0 < w x := fun x => inv_pos.2 (hpos x)
  have hw1 : ∀ x : HalfLine, w x ≤ 1 := fun x =>
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Set.mem_Ici.1 x.2))
  have hwc : Continuous w :=
    (continuous_const.add continuous_subtype_val).inv₀ (fun x => (hpos x).ne')
  have key : ∀ (u : HalfLine → ℝ) (g : ℝ → ℝ), SobolevPair u g →
      ∀ x, ‖w x * u x‖ ≤ sobolevNorm u g := by
    intro u g hp x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw0 x)]
    have := u_bound hp x
    have h0 : 0 ≤ |u x| := abs_nonneg _
    nlinarith [hw1 x, hw0 x]
  let J : Sobolev → HalfLine →ᵇ ℝ := fun u =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => w x * u.1 x)
      (hwc.mul (u_cont u.2.choose_spec)) _ (key u.1 _ u.2.choose_spec)
  refine ⟨w, J, hwc, hw0, fun u x => rfl, ?_, ?_, ?_⟩
  · intro u v huv
    apply Subtype.ext
    funext x
    have h := congrArg (fun f : HalfLine →ᵇ ℝ => f x) huv
    have h' : w x * u.1 x = w x * v.1 x := h
    exact (mul_right_inj' (hw0 x).ne').1 h'
  · intro u g hp
    have h0 : 0 ≤ sobolevNorm u.1 g := (abs_nonneg _).trans (u_bound hp ⟨0, Set.mem_Ici.2 le_rfl⟩)
    rw [BoundedContinuousFunction.norm_le h0]
    exact key u.1 g hp
  · intro R
    apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
    apply TotallyBounded.closure
    apply tb _ (max R 0) (le_max_right _ _)
    · rintro f ⟨u, ⟨g, hp, hN⟩, rfl⟩ x
      show |w x * u.1 x| ≤ _
      rw [abs_mul, abs_of_pos (hw0 x), mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((u_bound hp x).trans (hN.trans (le_max_left _ _))) (hw0 x).le
    · intro ε hε
      set C := max R 0 with hCdef
      have hC0 : 0 ≤ C := le_max_right _ _
      refine ⟨min (ε / 2 / ((C ^ 2 + 1) / (ε / 2) + 1)) (ε / (2 * (C + 1))), by positivity, ?_⟩
      rintro f ⟨u, ⟨g, hp, hN⟩, rfl⟩ x y hxy hd
      show |w y * u.1 y - w x * u.1 x| ≤ ε
      have hA : 0 ≤ (eLpNorm (extendZero u.1) 2 halfVolume).toReal := ENNReal.toReal_nonneg
      have hGC : (eLpNorm g 2 halfVolume).toReal ≤ C := by
        unfold sobolevNorm at hN; linarith [le_max_left R 0]
      have e1 := u_unif hp hGC (half_pos hε) x y hxy (hd.trans (min_le_left _ _))
      have e2 : |u.1 x| ≤ C := (u_bound hp x).trans (hN.trans (le_max_left _ _))
      have e3 := w_lip (Set.mem_Ici.1 x.2) hxy
      have hd2 : (y:ℝ) - x ≤ ε / (2 * (C + 1)) := hd.trans (min_le_right _ _)
      have e4 : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      have hyx : (0:ℝ) ≤ (y:ℝ) - x := sub_nonneg.2 hxy
      have : w y * u.1 y - w x * u.1 x = w y * (u.1 y - u.1 x) + u.1 x * (w y - w x) := by ring
      rw [this]
      have t1 : |w y * (u.1 y - u.1 x)| ≤ ε / 2 := by
        rw [abs_mul, abs_of_pos (hw0 y)]
        have := abs_nonneg (u.1 y - u.1 x)
        nlinarith [hw1 y]
      have t2 : |u.1 x * (w y - w x)| ≤ ε / 2 := by
        rw [abs_mul]
        have h3 : |w y - w x| ≤ ε / (2 * (C + 1)) := e3.trans hd2
        have := mul_le_mul e2 h3 (abs_nonneg _) hC0
        linarith
      linarith [abs_add_le (w y * (u.1 y - u.1 x)) (u.1 x * (w y - w x))]
