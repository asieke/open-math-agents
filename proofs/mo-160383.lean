import OMAStatements.S_mo_160383

/-!
# Recovering the full intrinsic-volume profile from countably many dilations

Source https://mathoverflow.net/questions/160383

For earlier results using convolution inequalities, see V. Jog,
*Convex Geometric Tools in Information Theory*, Berkeley EECS-2015-192,
chapters 2 and 4. On the integral representation and normalization see
Alonso-Gutiérrez, Hernández Cifre and Yepes Nicolás,
*Further inequalities for the (generalized) Wills functional*,
https://arxiv.org/abs/1912.07993.

The argument works one row at a time. Log-concavity supplies a supporting
slope for any given interior coefficient. A nearby rational tilt makes
the normalized logarithm of the integral approximate precisely this
coefficient after the linear term is removed. In the converse direction,
chord inequalities control even maximizers tending to an endpoint where
the limiting profile may jump.
-/

open Set Filter Topology OMA.S_mo_160383
namespace IntrinsicRates
noncomputable section
variable {n j : ℕ} {θ : ℝ}

def posn (n j : ℕ) := (j : ℝ) / n

theorem posn_mem (hj : j ≤ n) : posn n j ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by unfold posn; positivity, ?_⟩
  by_cases h : n = 0
  · simp [posn,h]
  · exact (div_le_one (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hj)

theorem posn_zero (n : ℕ) : posn n 0 = 0 := by simp [posn]
theorem posn_end (hn : 0 < n) : posn n n = 1 := div_self (by positivity : (n : ℝ) ≠ 0)

theorem near_le (n : ℕ) (h : θ ∈ Icc (0 : ℝ) 1) : nearest n θ ≤ n := by
  have ht := h.1
  apply Nat.le_of_lt_succ
  rw [nearest, Nat.floor_lt (by positivity), Nat.cast_succ]
  nlinarith [mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α := ℝ) n)]

theorem near_zero (n : ℕ) : nearest n 0 = 0 := by
  rw [nearest, Nat.floor_eq_iff (by positivity)]
  norm_num

theorem near_one (n : ℕ) : nearest n 1 = n := by
  rw [nearest, Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

theorem near_limit (hθ : 0 ≤ θ) :
    Tendsto (fun n => posn n (nearest n θ)) atTop (𝓝 θ) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (1/2)
  have hl : Tendsto (fun n : ℕ => θ - (1/2) / (n : ℝ)) atTop (𝓝 θ) := by
    simpa using (tendsto_const_nhds (x := θ)).sub h
  have hu : Tendsto (fun n : ℕ => θ + (1/2) / (n : ℝ)) atTop (𝓝 θ) := by
    simpa using (tendsto_const_nhds (x := θ)).add h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [posn, nearest, le_div_iff₀ (by positivity : (0 : ℝ) < n)]
    rw [sub_mul, div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    linarith [Nat.lt_floor_add_one ((n : ℝ) * θ + 1/2)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [posn, nearest, div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    rw [add_mul, div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    linarith [Nat.floor_le (by positivity : 0 ≤ (n : ℝ) * θ + 1/2)]

def err (n : ℕ) := Real.log ((n : ℝ)+1) / n

theorem err_limit : Tendsto err atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have h' := h.comp (tendsto_atTop_mono (g := fun n : ℕ => (n : ℝ) + 1)
    (fun n => by simp) tendsto_natCast_atTop_atTop)
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
  rw [← zero_mul (1+(0:ℝ))]
  refine (h'.mul hh).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [err, Function.comp_apply]
  field_simp

end

/-! ## Single-term and sum bounds -/

noncomputable section
variable {K : Bodies} {V : ArrayV} {n j : ℕ} {t b : ℝ}

def press (K : Bodies) (n : ℕ) (t : ℝ) := Real.log (wills K n t) / n
def tilt (V : ArrayV) (n j : ℕ) (t : ℝ) := score V n j + posn n j * t
def term (V : ArrayV) (n j : ℕ) (t : ℝ) := V n j * Real.exp ((j : ℝ) * t)

theorem score_zero (hi : intrinsic K V) (hn : 0 < n) : score V n 0 = 0 := by
  rw [score, (hi n hn).2.2.2.1, Real.log_one, zero_div]

theorem end_limit (hi : intrinsic K V) {a : ℝ} :
    volumeRate K a ↔ Tendsto (fun n => score V n n) atTop (𝓝 a) := by
  have he : (fun n : ℕ => Real.log (MeasureTheory.volume (K n)).toReal / n)
      =ᶠ[atTop] (fun n => score V n n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [score, (hi n hn).2.2.2.2.1]
  exact tendsto_congr' he

theorem row (hi : intrinsic K V) (hn : 0 < n) (t : ℝ) :
    wills K n t = ∑ j ∈ Finset.range (n+1), term V n j t :=
  (hi n hn).2.2.2.2.2 t

theorem term_pos (hc : logConcave V) (hn : 0 < n) (hj : j ≤ n) (t : ℝ) :
    0 < term V n j t := mul_pos ((hc n hn).1 j hj) (Real.exp_pos _)

theorem term_log (hc : logConcave V) (hn : 0 < n) (hj : j ≤ n) (t : ℝ) :
    Real.log (term V n j t) = (n : ℝ) * tilt V n j t := by
  rw [term,Real.log_mul ((hc n hn).1 j hj).ne' (Real.exp_pos _).ne',Real.log_exp]
  unfold tilt score posn
  field_simp

theorem term_le (hi : intrinsic K V) (hc : logConcave V)
    (hn : 0 < n) (hj : j ≤ n) (t : ℝ) : term V n j t ≤ wills K n t := by
  rw [row hi hn]
  exact Finset.single_le_sum (f := fun a => term V n a t)
    (fun a ha => (term_pos hc hn (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) t).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem tilt_le (hi : intrinsic K V) (hc : logConcave V)
    (hn : 0 < n) (hj : j ≤ n) (t : ℝ) : tilt V n j t ≤ press K n t := by
  rw [press, le_div_iff₀ (by positivity : (0:ℝ) < n), mul_comm, ← term_log hc hn hj]
  exact Real.log_le_log (term_pos hc hn hj _) (term_le hi hc hn hj _)

theorem press_upper (hi : intrinsic K V) (hc : logConcave V) (hn : 0 < n)
    (h : ∀ j ≤ n, tilt V n j t ≤ b) : press K n t ≤ b + err n := by
  have hp : 0 < wills K n t :=
    (term_pos hc hn (le_refl n) _).trans_le (term_le hi hc hn (le_refl n) _)
  have hu : wills K n t ≤ ((n : ℝ)+1) * Real.exp (n*b) := by
    rw [row hi hn]
    calc
      _ ≤ ∑ _j ∈ Finset.range (n+1), Real.exp (n*b) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [← Real.log_le_log_iff (term_pos hc hn hj' _) (Real.exp_pos _),
          Real.log_exp, term_log hc hn hj']
        exact mul_le_mul_of_nonneg_left (h j hj') (by positivity)
      _ = _ := by simp
  have hh := Real.log_le_log hp hu
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at hh
  rw [press, err, div_le_iff₀ (by positivity : (0:ℝ) < n),add_mul,
    div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  linarith

end

/-! ## Supporting slopes from adjacent inequalities -/

noncomputable section
variable {V : ArrayV} {n i j k : ℕ}

def slope (V : ArrayV) (n k : ℕ) := Real.log (V n (k+1)) - Real.log (V n k)

theorem slope_step (hc : logConcave V) (hj : j + 2 ≤ n) :
    slope V n (j+1) ≤ slope V n j := by
  obtain ⟨hp,hd⟩ := hc n (by omega)
  have he := Real.log_le_log (mul_pos (hp j (by omega)) (hp (j+2) hj)) (hd j hj)
  rw [Real.log_mul (hp _ (by omega)).ne' (hp _ hj).ne', Real.log_pow] at he
  norm_num at he
  unfold slope
  linarith

theorem slope_anti (hc : logConcave V) (h : i ≤ j) (hj : j < n) :
    slope V n j ≤ slope V n i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (slope_step hc (by omega)).trans (ih (by omega))

theorem support_log (hc : logConcave V) (hk : k < n) (hj : j ≤ n) :
    Real.log (V n j) - Real.log (V n k) ≤ ((j : ℝ) - k) * slope V n k := by
  rcases le_total k j with h | h
  · rw [← Finset.sum_Ico_sub (fun i => Real.log (V n i)) h]
    calc
      _ ≤ ∑ _i ∈ Finset.Ico k j, slope V n k := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
        exact slope_anti hc hl (hu.trans_le hj)
      _ = _ := by rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub h]
  · have hl : ((k : ℝ) - j) * slope V n k ≤ Real.log (V n k) - Real.log (V n j) := by
      rw [← Finset.sum_Ico_sub (fun i => Real.log (V n i)) h]
      calc
        _ = ∑ _i ∈ Finset.Ico j k, slope V n k := by
          rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub h]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          exact slope_anti hc (Finset.mem_Ico.mp hi).2.le hk
    linarith

theorem support (hc : logConcave V) (hk : k < n) (hj : j ≤ n) :
    score V n j ≤ score V n k + (posn n j - posn n k) * slope V n k := by
  have hn : 0 < n := by omega
  have hh := div_le_div_of_nonneg_right (support_log hc hk hj) (Nat.cast_nonneg (α := ℝ) n)
  unfold score posn
  rw [sub_div,mul_div_right_comm,sub_div] at hh
  exact sub_le_iff_le_add'.mp hh

theorem support_tilt (hc : logConcave V) (hk : k < n) (hj : j ≤ n) (t : ℝ) :
    tilt V n j t ≤ tilt V n k t + (posn n j - posn n k) * (slope V n k + t) := by
  unfold tilt
  linarith [support hc hk hj]

theorem chord_left (hc : logConcave V) (hk : k < n) (hj : j ≤ n)
    (h : posn n k ≤ posn n j) (t : ℝ) :
    posn n k * tilt V n j t ≤ posn n j * tilt V n k t -
      (posn n j - posn n k) * tilt V n 0 t := by
  have hh := support_tilt hc hk (Nat.zero_le n) t
  rw [posn_zero] at hh
  linarith [mul_le_mul_of_nonneg_left (support_tilt hc hk hj t) (posn_mem hk.le).1,
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h)]

theorem chord_right (hc : logConcave V) (hk : k < n) (hj : j ≤ n)
    (h : posn n j ≤ posn n k) (t : ℝ) :
    (1-posn n k) * tilt V n j t ≤ (1-posn n j) * tilt V n k t -
      (posn n k - posn n j) * tilt V n n t := by
  have hh := support_tilt hc hk (le_refl n) t
  rw [posn_end (by omega)] at hh
  linarith [mul_le_mul_of_nonneg_left (support_tilt hc hk hj t)
      (sub_nonneg.mpr (posn_mem hk.le).2), mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h)]

end

/-! ## Bounds at interior proportions -/

noncomputable section
variable {K : Bodies} {V : ArrayV} {n j k : ℕ} {θ a C : ℝ}

theorem move_le (hj : j ≤ n) (hk : k ≤ n) (r : ℝ) :
    (posn n j - posn n k) * r ≤ |r| := by
  have h : |posn n j - posn n k| ≤ 1 := by
    obtain ⟨h1,h2⟩ := posn_mem hj
    obtain ⟨h3,h4⟩ := posn_mem hk
    rw [abs_le]
    constructor <;> linarith
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h

theorem inside {i : ℕ → ℕ} (hi : ∀ n, i n ≤ n)
    (h : Tendsto (fun n => posn n (i n)) atTop (𝓝 θ)) (ht : θ < 1) :
    ∀ᶠ n in atTop, i n < n := by
  filter_upwards [h.eventually_lt_const ht, eventually_gt_atTop 0] with n hh hn
  apply lt_of_le_of_ne (hi _)
  intro he
  rw [he, posn_end hn] at hh
  exact lt_irrefl _ hh

/-- A bound at a single interior proportion controls slopes there, hence
upper bounds for the whole row. -/
theorem slope_bounds (hi : intrinsic K V) (hc : logConcave V)
    (ha : volumeRate K a) {i : ℕ → ℕ} (hj : ∀ n, i n ≤ n)
    (ht : θ ∈ Ioo (0 : ℝ) 1) (hx : Tendsto (fun n => posn n (i n)) atTop (𝓝 θ))
    (hu : ∀ᶠ n in atTop, score V n (i n) ≤ C) :
    ∃ L U : ℝ, ∀ᶠ n in atTop, slope V n (i n) ∈ Icc L U := by
  have h1 := (tendsto_const_nhds (x := C)).div hx ht.1.ne'
  have h2 := (((end_limit hi).mp ha).sub (tendsto_const_nhds (x := C))).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub hx) (sub_pos.mpr ht.2).ne'
  refine ⟨(a-C)/(1-θ)-1, C/θ+1, ?_⟩
  filter_upwards [hu, inside hj hx ht.2, hx.eventually_const_lt ht.1, hx.eventually_lt_const ht.2,
    h1.eventually_le_const (lt_add_one _), h2.eventually_const_le (sub_one_lt _)]
    with n hnk hk hp hm hH hL
  have hn : 0 < n := by omega
  have h0 := support hc hk (Nat.zero_le n)
  have he := support hc hk (le_refl n)
  rw [score_zero hi hn,posn_zero] at h0
  rw [posn_end hn] at he
  refine ⟨hL.trans ((div_le_iff₀ (sub_pos.mpr hm)).mpr ?_),
    le_trans ((le_div_iff₀ hp).mpr ?_) hH⟩ <;> linarith

theorem slope_abs {s : ℕ → ℝ}
    (hs : ∃ L U : ℝ, ∀ᶠ n in atTop, s n ∈ Icc L U) :
    ∃ B : ℝ, ∀ᶠ n in atTop, |s n| ≤ B := by
  obtain ⟨L,U,h⟩ := hs
  refine ⟨max (-L) U, ?_⟩
  filter_upwards [h] with n hn
  exact abs_le.mpr ⟨neg_le.mp (le_max_left _ _) |>.trans hn.1, hn.2.trans (le_max_right _ _)⟩

theorem pair_cluster {u v : ℕ → ℝ} {a b c d : ℝ} {g : ℕ → ℕ}
    (hu : ∀ᶠ n in atTop, u n ∈ Icc a b) (hv : ∀ᶠ n in atTop, v n ∈ Icc c d)
    (hg : Tendsto g atTop atTop) :
    ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧ ∃ x ∈ Icc a b, ∃ y ∈ Icc c d,
      Tendsto (fun m => u (g (p m))) atTop (𝓝 x) ∧
      Tendsto (fun m => v (g (p m))) atTop (𝓝 y) := by
  have he : ∀ᶠ n in atTop, (u (g n), v (g n)) ∈ Icc a b ×ˢ Icc c d :=
    hg.eventually (hu.and hv)
  obtain ⟨⟨x,y⟩,hxy,p,hp,h⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq'
    (x := fun n => (u (g n),v (g n))) he.frequently
  rw [nhds_prod_eq] at h
  exact ⟨p,hp.tendsto_atTop,x,hxy.1,y,hxy.2,h.fst,h.snd⟩

end

/-! ## Recovery by rational tilts -/

noncomputable section
variable {K : Bodies} {V : ArrayV} {P : ℚ → ℝ} {a θ y s : ℝ} {i g : ℕ → ℕ}

theorem cluster_formula (hi : intrinsic K V) (hc : logConcave V) (hP : scaleRates K P)
    (hj : ∀ n, i n ≤ n) (ht : θ < 1) (hx : Tendsto (fun n => posn n (i n)) atTop (𝓝 θ))
    (hg : Tendsto g atTop atTop)
    (hy : Tendsto (fun m => score V (g m) (i (g m))) atTop (𝓝 y))
    (hs : Tendsto (fun m => slope V (g m) (i (g m))) atTop (𝓝 s)) :
    recover P θ = y := by
  have hp (q : ℚ) : Tendsto (fun m => press K (g m) q) atTop (𝓝 (P q)) := (hP q).comp hg
  have hd (q : ℚ) : Tendsto (fun m => tilt V (g m) (i (g m)) q) atTop (𝓝 (y + θ * q)) :=
    hy.add ((hx.comp hg).mul_const _)
  have hl (q : ℚ) : y + θ * q ≤ P q := by
    apply le_of_tendsto_of_tendsto (hd q) (hp q)
    filter_upwards [hg.eventually (eventually_gt_atTop 0)] with m hm
    exact tilt_le hi hc hm (hj _) _
  have hu (q : ℚ) : P q ≤ y + θ * q + |s + q| + 0 := by
    apply le_of_tendsto_of_tendsto (hp q)
      (((hd q).add (hs.add_const (q : ℝ)).abs).add (err_limit.comp hg))
    filter_upwards [hg.eventually (inside hj hx ht)] with m hm
    refine press_upper hi hc (Nat.zero_lt_of_lt hm) fun j h => ?_
    exact (support_tilt hc hm h q).trans (add_le_add le_rfl (move_le h hm.le _))
  unfold recover
  refine IsGLB.csInf_eq ?_ ⟨_,mem_range_self (0:ℚ)⟩
  constructor
  · rintro _ ⟨q,rfl⟩
    exact le_sub_iff_add_le.mpr (hl q)
  · intro z hz
    by_contra! hzy
    obtain ⟨q,h1,h2⟩ := exists_rat_btwn (show -s < -s+(z-y) by linarith)
    have hc' : z ≤ P q - θ * q := hz (mem_range_self q)
    have he := hu q
    rw [abs_of_pos (by linarith : 0 < s + (q:ℝ))] at he
    linarith

/-- Recover an arbitrary moving interior coefficient. -/
theorem recover_limit (hi : intrinsic K V) (hc : logConcave V)
    (ha : volumeRate K a) (hP : scaleRates K P) (ht : θ ∈ Ioo (0 : ℝ) 1)
    (hj : ∀ n, i n ≤ n) (hx : Tendsto (fun n => posn n (i n)) atTop (𝓝 θ)) :
    Tendsto (fun n => score V n (i n)) atTop (𝓝 (recover P θ)) := by
  have hu : ∀ᶠ n in atTop, score V n (i n) ≤ P 0 + 1 := by
    filter_upwards [(hP 0).eventually_le_const (lt_add_one _), eventually_gt_atTop 0]
      with n hn hn'
    have he := (tilt_le hi hc hn' (hj n) ((0:ℚ) : ℝ)).trans hn
    simpa [tilt] using he
  obtain ⟨B,hB⟩ := slope_abs (s := fun n => slope V n (i n))
    (slope_bounds hi hc ha hj ht hx hu)
  have hy : ∀ᶠ n in atTop, score V n (i n) ∈ Icc (-B) (P 0 + 1) := by
    filter_upwards [hB,hu,inside hj hx ht.2] with n hb hu' hk
    have h := support hc hk (Nat.zero_le n)
    rw [score_zero hi (Nat.zero_lt_of_lt hk)] at h
    have h' := (move_le (Nat.zero_le n) hk.le (slope V n (i n))).trans hb
    exact ⟨by linarith,hu'⟩
  have hs : ∀ᶠ n in atTop, slope V n (i n) ∈ Icc (-B) B :=
    hB.mono fun _ h => abs_le.mp h
  apply tendsto_of_subseq_tendsto
  intro g hg
  obtain ⟨p,hp,y,_,s,_,hy',hs'⟩ := pair_cluster hy hs hg
  have h := cluster_formula hi hc hP hj ht.2 hx (hg.comp hp) hy' hs'
  exact ⟨p,h.symm ▸ hy'⟩

end

/-! ## Maximizing indices -/

noncomputable section
variable {K : Bodies} {V : ArrayV} {v : ℝ → ℝ} {t θ : ℝ} {i : ℕ → ℕ}

def Profile (V : ArrayV) (v : ℝ → ℝ) :=
  ∀ θ ∈ Icc (0:ℝ) 1, Tendsto (fun n => score V n (nearest n θ)) atTop (𝓝 (v θ))

theorem profile_end (hi : intrinsic K V) (hv : Profile V v) : volumeRate K (v 1) := by
  apply (end_limit hi).mpr
  simpa only [near_one] using hv 1 (right_mem_Icc.mpr zero_le_one)

def tilted (v : ℝ → ℝ) (t θ : ℝ) := v θ + θ * t

theorem tilted_nearest (hv : Profile V v) (hθ : θ ∈ Icc (0:ℝ) 1) (t : ℝ) :
    Tendsto (fun n => tilt V n (nearest n θ) t) atTop (𝓝 (tilted v t θ)) :=
  (hv θ hθ).add ((near_limit hθ.1).mul_const _)

theorem tilted_zero (hv : Profile V v) (t : ℝ) :
    Tendsto (fun n => tilt V n 0 t) atTop (𝓝 (tilted v t 0)) := by
  simpa only [near_zero] using tilted_nearest hv (left_mem_Icc.mpr zero_le_one) t

theorem tilted_one (hv : Profile V v) (t : ℝ) :
    Tendsto (fun n => tilt V n n t) atTop (𝓝 (tilted v t 1)) := by
  simpa only [near_one] using tilted_nearest hv (right_mem_Icc.mpr zero_le_one) t

def Best (V : ArrayV) (i : ℕ → ℕ) (t : ℝ) :=
  ∀ n, i n ≤ n ∧ ∀ j ≤ n, tilt V n j t ≤ tilt V n (i n) t

theorem best_exists (V : ArrayV) (t : ℝ) : ∃ i, Best V i t := by
  have h (n : ℕ) : ∃ k, k ≤ n ∧ ∀ j ≤ n, tilt V n j t ≤ tilt V n k t := by
    obtain ⟨k,hk,he⟩ := (Finset.range (n+1)).exists_max_image
      (fun j => tilt V n j t) ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
    exact ⟨k,Nat.le_of_lt_succ (Finset.mem_range.mp hk),
      fun j hj => he j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  choose i hi using h
  exact ⟨i,hi⟩

theorem best_bound (hi : intrinsic K V) (hc : logConcave V) (hv : Profile V v)
    (hb : Best V i t) : ∃ C : ℝ, ∀ᶠ n in atTop, tilt V n (i n) t ∈ Icc (0:ℝ) C := by
  let y := (1:ℝ)/2
  have hy : y ∈ Ioo (0:ℝ) 1 := by unfold y; constructor <;> norm_num
  have hy' := Ioo_subset_Icc_self hy
  let k := fun n => nearest n y
  have hk : ∀ n, k n ≤ n := fun n => near_le n hy'
  have hx : Tendsto (fun n => posn n (k n)) atTop (𝓝 y) := near_limit hy.1.le
  have hu := (hv y hy').eventually_le_const (lt_add_one _)
  obtain ⟨B,hB⟩ := slope_abs (s := fun n => slope V n (k n))
    (slope_bounds hi hc (profile_end hi hv) hk hy hx hu)
  refine ⟨v y + 1 + B + |t|, ?_⟩
  filter_upwards [inside hk hx hy.2,hB,hu] with n hkn hs hu'
  obtain ⟨hj,hm⟩ := hb n
  have hl := hm 0 (Nat.zero_le n)
  rw [tilt, score_zero hi (Nat.zero_lt_of_lt hkn),posn_zero, zero_mul, add_zero] at hl
  refine ⟨hl, ?_⟩
  have hrow := (support hc hkn hj).trans (add_le_add
    (show score V n (k n) ≤ v y + 1 from hu') ((move_le hj hkn.le _).trans hs))
  have hterm := move_le hj (Nat.zero_le n) t
  rw [posn_zero, sub_zero] at hterm
  exact add_le_add hrow hterm

end

/-! ## Limits at the edge of the profile -/

noncomputable section
variable {V : ArrayV} {v : ℝ → ℝ} {t x L : ℝ} {i g : ℕ → ℕ}

/-- A maximizer need not have an interior limit. In the chord estimate
we fix a strictly interior sample first, then approach the limiting
position from the side of the opposite endpoint. -/
theorem best_cluster (hc : logConcave V) (hv : Profile V v) (hb : Best V i t)
    (hg : Tendsto g atTop atTop) (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : Tendsto (fun m => posn (g m) (i (g m))) atTop (𝓝 x))
    (hl : Tendsto (fun m => tilt V (g m) (i (g m)) t) atTop (𝓝 L)) :
    IsLUB (tilted v t '' Icc (0 : ℝ) 1) L := by
  constructor
  · rintro _ ⟨y,hy,rfl⟩
    exact le_of_tendsto_of_tendsto' ((tilted_nearest hv hy t).comp hg) hl
      (fun m => (hb _).2 _ (near_le (g m) hy))
  · intro c hc'
    have hu (z) (hz : z ∈ Icc (0 : ℝ) 1) : tilted v t z ≤ c := hc' (mem_image_of_mem _ hz)
    rcases hx.1.eq_or_lt with h0 | h0
    · subst x
      have hy0 : Tendsto (fun y : ℝ => y) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have hh : (1-0)*L ≤ c - 0*tilted v t 1 := by
        apply le_of_tendsto_of_tendsto ((hy0.const_sub 1).mul_const L)
          ((hy0.mul_const (tilted v t 1)).const_sub c)
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
        have hy' := Ioo_subset_Icc_self hy
        have hn := near_limit hy.1.le
        have hc'' : (1-y)*L ≤ (1-0)*tilted v t y - (y-0)*tilted v t 1 := by
          apply le_of_tendsto_of_tendsto (((hn.comp hg).const_sub 1).mul hl)
            (((hx'.const_sub 1).mul ((tilted_nearest hv hy' t).comp hg)).sub
              (((hn.comp hg).sub hx').mul ((tilted_one hv t).comp hg)))
          filter_upwards [hg.eventually (inside (fun n => near_le n hy') hn hy.2),
            hx'.eventually_lt_const (show 0 < y/2 by linarith [hy.1]),
            (hn.comp hg).eventually_const_lt (show y/2 < y by linarith [hy.1])]
            with m hnear h1 h2
          exact chord_right hc hnear (hb (g m)).1 (h1.trans h2).le t
        linarith [hu y hy']
      simpa using hh
    · have hyx : Tendsto (fun y : ℝ => y) (𝓝[<] x) (𝓝 x) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have hh : x * L ≤ x*c - (x-x)*tilted v t 0 := by
        apply le_of_tendsto_of_tendsto (hyx.mul_const L)
          (((hyx.const_sub x).mul_const (tilted v t 0)).const_sub (x*c))
        filter_upwards [Ioo_mem_nhdsLT h0] with y hy
        have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2.le.trans hx.2⟩
        have hn := near_limit hy.1.le
        have hc'' : y*L ≤ x*tilted v t y - (x-y)*tilted v t 0 := by
          apply le_of_tendsto_of_tendsto ((hn.comp hg).mul hl)
            ((hx'.mul ((tilted_nearest hv hy' t).comp hg)).sub
              ((hx'.sub (hn.comp hg)).mul ((tilted_zero hv t).comp hg)))
          obtain ⟨d,hd,hd'⟩ := exists_between hy.2
          filter_upwards [hg.eventually (inside (fun n => near_le n hy') hn
              (hy.2.trans_le hx.2)),hx'.eventually_const_lt hd',
            (hn.comp hg).eventually_lt_const hd] with m hnear h1 h2
          exact chord_left hc hnear (hb (g m)).1 (h2.trans h1).le t
        exact hc''.trans (sub_le_sub (mul_le_mul_of_nonneg_left (hu y hy') hx.1) le_rfl)
      rw [sub_self,zero_mul,sub_zero] at hh
      exact le_of_mul_le_mul_left hh h0

end

/-! ## The two-way criterion -/

noncomputable section
variable {K : Bodies} {V : ArrayV} {v : ℝ → ℝ}

/-- The converse transform holds at every real tilt. -/
theorem scale_limit (hi : intrinsic K V) (hc : logConcave V) (hv : Profile V v) (t : ℝ) :
    Tendsto (fun n => press K n t) atTop (𝓝 (sSup (tilted v t '' Icc (0 : ℝ) 1))) := by
  obtain ⟨i,hb⟩ := best_exists V t
  obtain ⟨C,hC⟩ := best_bound hi hc hv hb
  have hx : ∀ᶠ n in atTop, posn n (i n) ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall (fun n => posn_mem (hb n).1)
  have hm : Tendsto (fun n => tilt V n (i n) t) atTop
      (𝓝 (sSup (tilted v t '' Icc (0 : ℝ) 1))) := by
    apply tendsto_of_subseq_tendsto
    intro g hg
    obtain ⟨p,hp,x,hx',L,_,hx'',hl⟩ := pair_cluster hx hC hg
    have he := (best_cluster hc hv hb (hg.comp hp) hx' hx'' hl).csSup_eq
      ⟨_,mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)⟩
    exact ⟨p, he.symm ▸ hl⟩
  have hm' := hm.add err_limit
  rw [add_zero] at hm'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hm' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact tilt_le hi hc hn (hb n).1 t
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact press_upper hi hc hn (hb n).2

theorem characterization (hi : intrinsic K V) (hc : logConcave V) :
    hasProfile V ↔ (∃ a, volumeRate K a) ∧ (∃ P, scaleRates K P) := by
  constructor
  · intro h
    unfold hasProfile at h
    choose! v hv using h
    exact ⟨⟨v 1, profile_end hi hv⟩,
      ⟨fun t => sSup (tilted v t '' Icc (0 : ℝ) 1),fun t => scale_limit hi hc hv t⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨P,hP⟩⟩ θ hθ
    rcases hθ.1.eq_or_lt with he | h0
    · subst θ
      refine ⟨0, (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [near_zero,score_zero hi hn]
    rcases hθ.2.eq_or_lt with he | h1
    · subst θ
      exact ⟨a, by simpa only [near_one] using (end_limit hi).mp ha⟩
    exact ⟨recover P θ, recover_limit hi hc ha hP ⟨h0,h1⟩
      (i := fun n => nearest n θ) (fun n => near_le n hθ) (near_limit hθ.1)⟩

end
end IntrinsicRates

open IntrinsicRates

theorem OMA.solution : type_of% @OMA.S_mo_160383.main := by
  intro K V hi hc
  exact ⟨characterization hi hc, fun _ _ ha hp _ ht _ hj hx =>
    recover_limit hi hc ha hp ht hj hx⟩
