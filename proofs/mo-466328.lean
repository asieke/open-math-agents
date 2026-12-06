import OMAStatements.S_mo_466328

open MeasureTheory Set Filter Topology InnerProductSpace

namespace OMA466328

theorem cocycle_split (c : ℝ → ℝ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (h1 : ∀ x y, |x| < ρ → |y| < ρ → ‖c x y‖ = 1 ∧ 0 < (c x y).re)
    (h2 : ∀ x y z, |x| < ρ → |y| < ρ → |z| < ρ → |x + y| < ρ → |y + z| < ρ →
      c x y * c (x + y) z = c y z * c x (y + z))
    (h3 : ∀ x y, |x| < ρ → |y| < ρ →
      ContinuousAt (fun r => c x r) y ∧ ContinuousAt (fun r => c r x) y) :
    ∃ β : ℝ → ℝ, ContinuousAt β 0 ∧ ∀ s t, |s| < ρ / 4 → |t| < ρ / 4 →
      Complex.exp (β (s + t) * Complex.I) =
        Complex.exp (β s * Complex.I) * Complex.exp (β t * Complex.I) * c s t := by
  set γ : ℝ → ℝ → ℝ := fun x y => Complex.arg (c x y) with hγ
  have hc : ∀ x y, |x| < ρ → |y| < ρ → c x y = Complex.exp (γ x y * Complex.I) := by
    intro x y hx hy
    have := Complex.norm_mul_exp_arg_mul_I (c x y)
    rw [(h1 x y hx hy).1] at this
    simpa using this.symm
  have hγlt : ∀ x y, |x| < ρ → |y| < ρ → |γ x y| < Real.pi / 2 := by
    intro x y hx hy
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (h1 x y hx hy).2)
  have hadd : ∀ x y z, |x| < ρ → |y| < ρ → |z| < ρ → |x + y| < ρ → |y + z| < ρ →
      γ x y + γ (x + y) z = γ y z + γ x (y + z) := by
    intro x y z hx hy hz hxy hyz
    have e := h2 x y z hx hy hz hxy hyz
    rw [hc x y hx hy, hc (x+y) z hxy hz, hc y z hy hz, hc x (y+z) hx hyz,
      ← Complex.exp_add, ← Complex.exp_add] at e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
    have hre : γ x y + γ (x + y) z = γ y z + γ x (y + z) + n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simpa using this
    have b1 := abs_lt.mp (hγlt x y hx hy)
    have b2 := abs_lt.mp (hγlt (x+y) z hxy hz)
    have b3 := abs_lt.mp (hγlt y z hy hz)
    have b4 := abs_lt.mp (hγlt x (y+z) hx hyz)
    have hpi := Real.pi_pos
    have hn0 : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
        nlinarith
    rw [hn0] at hre
    simpa using hre
  have hcont2 : ∀ x y, |x| < ρ → |y| < ρ → ContinuousAt (fun r => γ x r) y := by
    intro x y hx hy
    have hm : c x y ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (h1 x y hx hy).2)
    exact (Complex.continuousAt_arg hm).comp (h3 x y hx hy).1
  have hcont1 : ∀ x y, |x| < ρ → |y| < ρ → ContinuousAt (fun r => γ r x) y := by
    intro x y hx hy
    have hm : c y x ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (h1 y x hy hx).2)
    exact ContinuousAt.comp (f := fun r => c r x) (g := Complex.arg) (Complex.continuousAt_arg hm)
      (h3 x y hx hy).2
  have habs' : ∀ (b : ℝ) u v r, |u| < b → |v| < b → r ∈ uIcc u v → |r| < b := by
    intro b u v r hu hv hr
    rw [abs_lt] at *
    rcases mem_uIcc.mp hr with h | h <;> constructor <;> linarith [h.1, h.2]
  have habs : ∀ u v r, |u| < ρ → |v| < ρ → r ∈ uIcc u v → |r| < ρ := by
    intro u v r hu hv hr
    rw [abs_lt] at *
    rcases mem_uIcc.mp hr with h | h <;> constructor <;> linarith [h.1, h.2]
  have hint2 : ∀ x u v, |x| < ρ → |u| < ρ → |v| < ρ →
      IntervalIntegrable (fun r => γ x r) volume u v := by
    intro x u v hx hu hv
    apply ContinuousOn.intervalIntegrable
    intro r hr
    exact (hcont2 x r hx (habs u v r hu hv hr)).continuousWithinAt
  have hint1 : ∀ x u v, |x| < ρ → |u| < ρ → |v| < ρ →
      IntervalIntegrable (fun r => γ r x) volume u v := by
    intro x u v hx hu hv
    apply ContinuousOn.intervalIntegrable
    intro r hr
    exact (hcont1 x r hx (habs u v r hu hv hr)).continuousWithinAt
  set a : ℝ := ρ / 4 with ha
  have ha0 : 0 < a := by positivity
  have haρ : |a| < ρ := by rw [abs_of_pos ha0]; linarith
  have h0ρ : |(0:ℝ)| < ρ := by simpa using hρ
  set G : ℝ → ℝ := fun x => ∫ r in (0:ℝ)..a, γ x r with hG
  set L : ℝ → ℝ := fun x => ∫ r in (0:ℝ)..x, γ r a with hL
  refine ⟨fun x => (L x - G x) / a, ?_, ?_⟩
  · -- continuity at 0
    have hLc : ContinuousAt L 0 := by
      have hi : IntervalIntegrable (fun r => γ r a) volume (-a) a :=
        hint1 a (-a) a haρ (by rw [abs_neg]; exact haρ) haρ
      have hmem : (0:ℝ) ∈ uIcc (-a) a := by
        rw [uIcc_of_le (by linarith)]; constructor <;> linarith
      have := intervalIntegral.continuousOn_primitive_interval' hi hmem
      apply this.continuousAt
      rw [uIcc_of_le (by linarith)]
      exact Icc_mem_nhds (by linarith) (by linarith)
    have hGc : ContinuousAt G 0 := by
      have hnb : ∀ᶠ x in 𝓝 (0:ℝ), |x| < ρ := by
        have : Ioo (-ρ) ρ ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith) hρ
        filter_upwards [this] with x hx
        exact abs_lt.mpr ⟨hx.1, hx.2⟩
      have hsub : ∀ r, r ∈ uIoc (0:ℝ) a → |r| < ρ := by
        intro r hr
        rw [uIoc_of_le ha0.le] at hr
        rw [abs_lt]; constructor <;> linarith [hr.1, hr.2]
      apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => Real.pi)
      · filter_upwards [hnb] with x hx
        apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
        intro r hr
        exact (hcont2 x r hx (hsub r hr)).continuousWithinAt
      · filter_upwards [hnb] with x hx
        refine Eventually.of_forall (fun r _ => ?_)
        rw [Real.norm_eq_abs]
        exact Complex.abs_arg_le_pi _
      · exact intervalIntegrable_const
      · refine Eventually.of_forall (fun r hr => ?_)
        exact hcont1 r 0 (hsub r hr) h0ρ
    exact (hLc.sub hGc).div_const a
  · intro s t hs ht
    have hsl := abs_lt.mp hs
    have htl := abs_lt.mp ht
    have hsρ : |s| < ρ := by rw [abs_lt]; constructor <;> linarith
    have htρ : |t| < ρ := by rw [abs_lt]; constructor <;> linarith
    have hstρ : |s + t| < ρ := by rw [abs_lt]; constructor <;> linarith
    have htaρ : |t + a| < ρ := by rw [abs_lt]; constructor <;> linarith
    -- step 1
    have e1 : (∫ r in (0:ℝ)..a, (γ s t + γ (s + t) r)) = ∫ r in (0:ℝ)..a, (γ t r + γ s (t + r)) := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hrρ := habs 0 a r h0ρ haρ hr
      rw [uIcc_of_le ha0.le] at hr
      have : |t + r| < ρ := by rw [abs_lt]; constructor <;> linarith [hr.1, hr.2]
      exact hadd s t r hsρ htρ hrρ hstρ this
    have e1l : (∫ r in (0:ℝ)..a, (γ s t + γ (s + t) r)) = a * γ s t + G (s + t) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hint2 (s+t) 0 a hstρ h0ρ haρ)]
      simp [hG]
    have i_shift : IntervalIntegrable (fun r => γ s (t + r)) volume 0 a := by
      apply ContinuousOn.intervalIntegrable
      intro r hr
      rw [uIcc_of_le ha0.le] at hr
      have : |t + r| < ρ := by rw [abs_lt]; constructor <;> linarith [hr.1, hr.2]
      exact (ContinuousAt.comp (f := fun r => t + r) (g := fun r => γ s r) (hcont2 s (t + r) hsρ this)
        (continuous_const.add continuous_id).continuousAt).continuousWithinAt
    have e1r : (∫ r in (0:ℝ)..a, (γ t r + γ s (t + r))) = G t + ∫ r in t..(t + a), γ s r := by
      rw [intervalIntegral.integral_add (hint2 t 0 a htρ h0ρ haρ) i_shift]
      rw [intervalIntegral.integral_comp_add_left (fun r => γ s r) t]
      simp [hG]
    -- step 3
    have e3 : (∫ r in t..(t + a), γ s r) =
        (∫ r in (0:ℝ)..a, γ s r) + (∫ r in a..(t + a), γ s r) - ∫ r in (0:ℝ)..t, γ s r := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint2 s 0 a hsρ h0ρ haρ)
        (hint2 s a (t + a) hsρ haρ htaρ)]
      rw [intervalIntegral.integral_interval_sub_left (hint2 s 0 (t + a) hsρ h0ρ htaρ)
        (hint2 s 0 t hsρ h0ρ htρ)]
    have e4 : (∫ r in a..(t + a), γ s r) = ∫ r in (0:ℝ)..t, γ s (r + a) := by
      rw [intervalIntegral.integral_comp_add_right (fun r => γ s r) a]
      simp
    have e5 : (∫ r in (0:ℝ)..t, γ s (r + a)) =
        ∫ r in (0:ℝ)..t, (γ s r + γ (s + r) a - γ r a) := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hrρ := habs 0 t r h0ρ htρ hr
      have hr' : |r| < ρ / 4 := habs' (ρ / 4) 0 t r (by rw [abs_zero]; exact ha0) ht hr
      have hrl := abs_lt.mp hr'
      have h5 : |s + r| < ρ := by rw [abs_lt]; constructor <;> linarith
      have h6 : |r + a| < ρ := by rw [abs_lt]; constructor <;> linarith
      have := hadd s r a hsρ hrρ haρ h5 h6
      simp only
      linarith
    have i_shift2 : IntervalIntegrable (fun r => γ (s + r) a) volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      intro r hr
      have hr' : |r| < ρ / 4 := habs' (ρ / 4) 0 t r (by rw [abs_zero]; exact ha0) ht hr
      have hrl := abs_lt.mp hr'
      have h5 : |s + r| < ρ := by rw [abs_lt]; constructor <;> linarith
      exact (ContinuousAt.comp (f := fun r => s + r) (g := fun r => γ r a) (hcont1 a (s + r) haρ h5)
        (continuous_const.add continuous_id).continuousAt).continuousWithinAt
    have e6 : (∫ r in (0:ℝ)..t, (γ s r + γ (s + r) a - γ r a)) =
        (∫ r in (0:ℝ)..t, γ s r) + (L (s + t) - L s) - L t := by
      rw [intervalIntegral.integral_sub ((hint2 s 0 t hsρ h0ρ htρ).add i_shift2)
        (hint1 a 0 t haρ h0ρ htρ)]
      rw [intervalIntegral.integral_add (hint2 s 0 t hsρ h0ρ htρ) i_shift2]
      rw [intervalIntegral.integral_comp_add_left (fun r => γ r a) s]
      rw [intervalIntegral.integral_interval_sub_left (hint1 a 0 (s + t) haρ h0ρ hstρ)
        (hint1 a 0 s haρ h0ρ hsρ)]
      simp [hL]
    have key : a * γ s t = G t + G s - G (s + t) + L (s + t) - L s - L t := by
      have hGs : (∫ r in (0:ℝ)..a, γ s r) = G s := rfl
      have := e1l.symm.trans (e1.trans e1r)
      rw [e3, e4, e5, e6, hGs] at this
      linarith
    have hβ : (L (s + t) - G (s + t)) / a = (L s - G s) / a + (L t - G t) / a + γ s t := by
      field_simp
      linarith
    show Complex.exp (((L (s + t) - G (s + t)) / a : ℝ) * Complex.I) =
      Complex.exp (((L s - G s) / a : ℝ) * Complex.I) *
        Complex.exp (((L t - G t) / a : ℝ) * Complex.I) * c s t
    rw [hβ, hc s t hsρ htρ, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem local_hom_extend {M : Type*} [Monoid M] (h : ℝ → M) (δ : ℝ) (hδ : 0 < δ)
    (hh : ∀ s t, |s| < δ → |t| < δ → h (s + t) = h s * h t) :
    ∃ U : ℝ → M, (∀ s t, U (s + t) = U s * U t) ∧ (∀ t, |t| < δ → U t = h t) ∧
      ∀ t, ∃ N : ℕ, 0 < N ∧ |t / (N : ℝ)| < δ ∧ U t = h (t / (N : ℝ)) ^ N := by
  have hP : ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, |(m : ℝ) * x| < δ → h x ^ m = h ((m : ℝ) * x) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro x _; simp
    | succ m hm ih =>
      intro x hx
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hmx : |(m : ℝ) * x| < δ := by
        refine lt_of_le_of_lt ?_ hx
        rw [abs_mul, abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg x)
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        push_cast; linarith
      have hx1 : |x| < δ := by
        refine lt_of_le_of_lt ?_ hmx
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ m)]
        nlinarith [abs_nonneg x]
      rw [pow_succ, ih x hmx, ← hh _ _ hmx hx1]
      congr 1
      push_cast; ring
  have hK : ∀ (t : ℝ) (n m : ℕ), 0 < n → 0 < m → |t / n| < δ → |t / m| < δ →
      h (t / n) ^ n = h (t / m) ^ m := by
    intro t n m hn hm htn htm
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have hm' : (m : ℝ) ≠ 0 := by positivity
    have e1 : h (t / n) = h (t / (n * m)) ^ m := by
      rw [hP m hm (t / (n * m))]
      · congr 1; field_simp
      · have : (m : ℝ) * (t / (n * m)) = t / n := by field_simp
        rw [this]; exact htn
    have e2 : h (t / m) = h (t / (n * m)) ^ n := by
      rw [hP n hn (t / (n * m))]
      · congr 1; field_simp
      · have : (n : ℝ) * (t / (n * m)) = t / m := by field_simp
        rw [this]; exact htm
    rw [e1, e2, ← pow_mul, ← pow_mul, Nat.mul_comm m n]
  set N : ℝ → ℕ := fun t => ⌊|t| / δ⌋₊ + 1 with hN
  have hNpos : ∀ t, 0 < N t := fun t => Nat.succ_pos _
  have hNb : ∀ (t : ℝ) (n : ℕ), N t ≤ n → |t / n| < δ := by
    intro t n hn
    have h1 : |t| / δ < N t := by
      have := Nat.lt_floor_add_one (|t| / δ)
      simpa [hN] using this
    have h2 : (N t : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by exact_mod_cast hNpos t) h2
    rw [abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hδ] at h1
    nlinarith
  have hU : ∀ (t : ℝ) (n : ℕ), N t ≤ n → h (t / N t) ^ N t = h (t / n) ^ n := by
    intro t n hn
    exact hK t (N t) n (hNpos t) (lt_of_lt_of_le (hNpos t) hn) (hNb t _ le_rfl) (hNb t n hn)
  refine ⟨fun t => h (t / N t) ^ N t, ?_, ?_, ?_⟩
  · intro s t
    set n := N s + N t + N (s + t) with hn
    have hs := hNb s n (by omega)
    have ht := hNb t n (by omega)
    show h ((s + t) / N (s + t)) ^ N (s + t) = h (s / N s) ^ N s * h (t / N t) ^ N t
    rw [hU s n (by omega), hU t n (by omega), hU (s + t) n (by omega)]
    have e : h ((s + t) / n) = h (s / n) * h (t / n) := by
      rw [← hh _ _ hs ht]; congr 1; ring
    have hcomm : Commute (h (s / n)) (h (t / n)) := by
      show h (s / n) * h (t / n) = h (t / n) * h (s / n)
      rw [← hh _ _ hs ht, ← hh _ _ ht hs, add_comm]
    rw [e, hcomm.mul_pow]
  · intro t ht
    have := hK t (N t) 1 (hNpos t) one_pos (hNb t _ le_rfl) (by simpa using ht)
    simpa using this
  · intro t
    exact ⟨N t, hNpos t, hNb t _ le_rfl, rfl⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem cm (A B : H →L[ℂ] H) (x : H) : (A * B) x = A (B x) := rfl

theorem cs (c : ℂ) (A : H →L[ℂ] H) (x : H) : (c • A) x = c • A x := rfl

variable [CompleteSpace H]

theorem aS (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (A : H →L[ℂ] H) : α (star A) = star (α A) :=
  map_star α A

theorem aM (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (A B : H →L[ℂ] H) : α (A * B) = α A * α B :=
  map_mul α A B

theorem aC (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (c : ℂ) (A : H →L[ℂ] H) :
    α (c • A) = c • α A :=
  map_smul α c A

theorem aN (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (A : H →L[ℂ] H) : ‖α A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map α A

theorem T_inner (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e ξ η : H) :
    inner ℂ (α (rankOne ℂ ξ e) e) (α (rankOne ℂ η e) e) =
      inner ℂ ξ η * inner ℂ e (α (rankOne ℂ e e) e) := by
  rw [← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, ← cm, ← aS, ← aM]
  have : star (rankOne ℂ ξ e) * rankOne ℂ η e = inner ℂ ξ η • rankOne ℂ e e := by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne, ContinuousLinearMap.mul_def,
      rankOne_comp_rankOne]
  rw [this, aC, cs, inner_smul_right]

theorem T_comp (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e ξ : H) (A : H →L[ℂ] H) :
    α (rankOne ℂ (A ξ) e) e = α A (α (rankOne ℂ ξ e) e) := by
  rw [← cm, ← aM, ContinuousLinearMap.mul_def, comp_rankOne]

/-- `⟨e, Q e⟩ = ‖Q e‖²` for the projection `Q = α (|e><e|)`. -/
theorem proj_inner (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (he : ‖e‖ = 1) :
    inner ℂ e (α (rankOne ℂ e e) e) = ((‖α (rankOne ℂ e e) e‖ : ℝ) : ℂ) ^ 2 := by
  have hP : star (rankOne ℂ e e) * rankOne ℂ e e = rankOne ℂ e e := by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne, ContinuousLinearMap.mul_def,
      rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, he]
    simp
  have hQ : star (α (rankOne ℂ e e)) * α (rankOne ℂ e e) = α (rankOne ℂ e e) := by
    rw [← aS, ← aM, hP]
  conv_lhs => rw [← hQ]
  rw [cm, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  rfl

theorem T_surj (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (η : H) :
    ∃ ξ, α (rankOne ℂ ξ e) e = (((‖α (rankOne ℂ e e) e‖ : ℝ) : ℂ) ^ 2) • η := by
  refine ⟨α.symm (rankOne ℂ η (α (rankOne ℂ e e) e)) e, ?_⟩
  have : rankOne ℂ (α.symm (rankOne ℂ η (α (rankOne ℂ e e) e)) e) e =
      α.symm (rankOne ℂ η (α (rankOne ℂ e e) e)) * rankOne ℂ e e := by
    rw [ContinuousLinearMap.mul_def, comp_rankOne]
  rw [this, aM, StarAlgEquiv.apply_symm_apply, cm, rankOne_apply,
    inner_self_eq_norm_sq_to_K]
  rfl

/-- `u` is the normalised implementer `ξ ↦ α (|ξ><e|) e / ‖α (|e><e|) e‖`. -/
def IsImpl (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (u : H →L[ℂ] H) : Prop :=
  ∀ ξ, u ξ = (((‖α (rankOne ℂ e e) e‖ : ℝ) : ℂ)⁻¹) • α (rankOne ℂ ξ e) e

theorem exU (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) : ∃ u : H →L[ℂ] H, IsImpl α e u := by
  refine ⟨(((‖α (rankOne ℂ e e) e‖ : ℝ) : ℂ)⁻¹) • LinearMap.mkContinuous
    { toFun := fun ξ => α (rankOne ℂ ξ e) e
      map_add' := by intro x y; simp [map_add]
      map_smul' := by intro c x; simp [map_smul] }
    (‖e‖ * ‖e‖) ?_, fun ξ => rfl⟩
  intro ξ
  show ‖α (rankOne ℂ ξ e) e‖ ≤ ‖e‖ * ‖e‖ * ‖ξ‖
  calc ‖α (rankOne ℂ ξ e) e‖ ≤ ‖α (rankOne ℂ ξ e)‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖e‖ * ‖e‖ * ‖ξ‖ := by rw [aN, norm_rankOne]; ring

theorem uu_inner (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (he : ‖e‖ = 1)
    (hn : α (rankOne ℂ e e) e ≠ 0) (u : H →L[ℂ] H) (hu : IsImpl α e u) (ξ η : H) :
    inner ℂ (u ξ) (u η) = inner ℂ ξ η := by
  have hn' : ((‖α (rankOne ℂ e e) e‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr hn)
  rw [hu ξ, hu η]
  simp only [inner_smul_left, inner_smul_right, T_inner,
    proj_inner α e he, map_inv₀, Complex.conj_ofReal]
  field_simp

theorem uu_norm (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (he : ‖e‖ = 1)
    (hn : α (rankOne ℂ e e) e ≠ 0) (u : H →L[ℂ] H) (hu : IsImpl α e u) (ξ : H) :
    ‖u ξ‖ = ‖ξ‖ := by
  have h := uu_inner α e he hn u hu ξ ξ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖u ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

theorem uu_comm (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (u : H →L[ℂ] H)
    (hu : IsImpl α e u) (A : H →L[ℂ] H) : u * A = α A * u := by
  ext ξ
  rw [cm, cm, hu (A ξ), hu ξ, T_comp, map_smul]

theorem uu_unitary (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (he : ‖e‖ = 1)
    (hn : α (rankOne ℂ e e) e ≠ 0) (u : H →L[ℂ] H) (hu : IsImpl α e u) :
    u ∈ unitary (H →L[ℂ] H) := by
  have hn' : ((‖α (rankOne ℂ e e) e‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr hn)
  have h1 : star u * u = 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
    exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (uu_norm α e he hn u hu)
  refine Unitary.mem_iff.mpr ⟨h1, ?_⟩
  ext η
  obtain ⟨ξ₀, hξ₀⟩ := T_surj α e η
  have hη : u ((((‖α (rankOne ℂ e e) e‖ : ℝ) : ℂ)⁻¹) • ξ₀) = η := by
    rw [map_smul, hu ξ₀, hξ₀, smul_smul, smul_smul]
    have : ((‖α (rankOne ℂ e e) e‖ : ℝ) : ℂ)⁻¹ * ((‖α (rankOne ℂ e e) e‖ : ℝ) : ℂ)⁻¹ *
        ((‖α (rankOne ℂ e e) e‖ : ℝ) : ℂ) ^ 2 = 1 := by field_simp
    rw [this, one_smul]
  have h2 : (u * (star u * u)) ((((‖α (rankOne ℂ e e) e‖ : ℝ) : ℂ)⁻¹) • ξ₀) =
      u ((((‖α (rankOne ℂ e e) e‖ : ℝ) : ℂ)⁻¹) • ξ₀) := by rw [h1, mul_one]
  rw [cm, cm, hη] at h2
  rw [cm, h2]
  rfl

/-- Two implementers of the same automorphism differ by a scalar. -/
theorem impl_scalar (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (he : ‖e‖ = 1)
    (V W : H →L[ℂ] H) (hV : ∀ A, V * A = α A * V) (hW : ∀ A, W * A = α A * W)
    (hWu : W ∈ unitary (H →L[ℂ] H)) : V = inner ℂ (W e) (V e) • W := by
  have hZ : ∀ A : H →L[ℂ] H, (star W * V) * A = A * (star W * V) := by
    intro A
    have h1 : A * star W = star W * α A := by
      have := congrArg star (hW (star A))
      rw [star_mul, star_mul, star_star, aS, star_star] at this
      exact this
    rw [mul_assoc, hV A, ← mul_assoc, ← h1, mul_assoc]
  have hZs : ∀ ξ : H, (star W * V) ξ = inner ℂ e ((star W * V) e) • ξ := by
    intro ξ
    have h1 : rankOne ℂ ξ e e = ξ := by
      rw [rankOne_apply, inner_self_eq_norm_sq_to_K, he]; simp
    have h2 := congrArg (fun B : H →L[ℂ] H => B e) (hZ (rankOne ℂ ξ e))
    simp only [cm] at h2
    rw [h1] at h2
    rw [cm, h2, rankOne_apply]
    rfl
  have hWW : W * star W = 1 := (Unitary.mem_iff.mp hWu).2
  ext ξ
  have h3 : V ξ = W ((star W * V) ξ) := by
    rw [← cm, ← mul_assoc, hWW, one_mul]
  rw [h3, hZs ξ, map_smul, cs]
  congr 1
  rw [cm, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem smul_unitary (z : ℂ) (hz : ‖z‖ = 1) (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H)) :
    z • u ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff] at *
  have hz' : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz]; simp
  have hz'' : z * star z = 1 := by rw [mul_comm]; exact hz'
  constructor
  · rw [star_smul, smul_mul_smul_comm, hu.1, hz', one_smul]
  · rw [star_smul, smul_mul_smul_comm, hu.2, hz'', one_smul]

section family

variable (σ : ℝ → (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (u : ℝ → H →L[ℂ] H)

theorem sigma_zero (hσ : ∀ (s t : ℝ) (A : H →L[ℂ] H), σ (s + t) A = σ s (σ t A))
    (A : H →L[ℂ] H) : σ 0 A = A := by
  have h := hσ 0 0 A
  rw [add_zero] at h
  exact ((EquivLike.injective (σ 0)) h).symm

theorem norm_cont (he : ‖e‖ = 1)
    (hc : ∀ (A : H →L[ℂ] H) (ξ η : H), Continuous fun t : ℝ => inner ℂ (σ t A ξ) η) :
    Continuous (fun t => ‖σ t (rankOne ℂ e e) e‖) := by
  have h : ∀ t, ‖σ t (rankOne ℂ e e) e‖ =
      Real.sqrt (Complex.re (inner ℂ (σ t (rankOne ℂ e e) e) e)) := by
    intro t
    have h1 := proj_inner (σ t) e he
    have h2 : inner ℂ (σ t (rankOne ℂ e e) e) e =
        ((‖σ t (rankOne ℂ e e) e‖ : ℝ) : ℂ) ^ 2 := by
      rw [← inner_conj_symm, h1]; simp
    rw [h2, ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
  have h' : (fun t => ‖σ t (rankOne ℂ e e) e‖) =
      fun t => Real.sqrt (Complex.re (inner ℂ (σ t (rankOne ℂ e e) e) e)) := funext h
  rw [h']
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp (hc _ e e))

theorem u_zero (hσ : ∀ (s t : ℝ) (A : H →L[ℂ] H), σ (s + t) A = σ s (σ t A)) (he : ‖e‖ = 1)
    (hu : ∀ t, IsImpl (σ t) e (u t)) : u 0 = 1 := by
  ext ξ
  rw [hu 0 ξ]
  simp [sigma_zero σ hσ, rankOne_apply, inner_self_eq_norm_sq_to_K, he]

theorem good_zero (hσ : ∀ (s t : ℝ) (A : H →L[ℂ] H), σ (s + t) A = σ s (σ t A)) (he : ‖e‖ = 1) :
    σ 0 (rankOne ℂ e e) e ≠ 0 := by
  rw [sigma_zero σ hσ, rankOne_apply, inner_self_eq_norm_sq_to_K, he]
  intro h0
  have h1 : e = 0 := by simpa using h0
  rw [h1, norm_zero] at he
  exact zero_ne_one he

theorem weak_cont (he : ‖e‖ = 1)
    (hc : ∀ (A : H →L[ℂ] H) (ξ η : H), Continuous fun t : ℝ => inner ℂ (σ t A ξ) η)
    (hu : ∀ t, IsImpl (σ t) e (u t))
    (t : ℝ) (ht : σ t (rankOne ℂ e e) e ≠ 0) (ξ η : H) :
    ContinuousAt (fun s => inner ℂ (u s ξ) η) t := by
  have h' : (fun s => inner ℂ (u s ξ) η) =
      fun s => (((‖σ s (rankOne ℂ e e) e‖ : ℝ) : ℂ)⁻¹) * inner ℂ (σ s (rankOne ℂ ξ e) e) η := by
    funext s
    rw [hu s ξ, inner_smul_left, map_inv₀, Complex.conj_ofReal]
  rw [h']
  have hn' : ((‖σ t (rankOne ℂ e e) e‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr ht)
  exact ((Complex.continuous_ofReal.comp (norm_cont σ e he hc)).continuousAt.inv₀ hn').mul
    (hc _ _ _).continuousAt

theorem good_ev (he : ‖e‖ = 1)
    (hc : ∀ (A : H →L[ℂ] H) (ξ η : H), Continuous fun t : ℝ => inner ℂ (σ t A ξ) η)
    (t : ℝ) (ht : σ t (rankOne ℂ e e) e ≠ 0) :
    ∀ᶠ s in 𝓝 t, σ s (rankOne ℂ e e) e ≠ 0 := by
  have := (norm_cont σ e he hc).continuousAt.eventually_ne (norm_ne_zero_iff.mpr ht)
  filter_upwards [this] with s hs
  exact norm_ne_zero_iff.mp hs

theorem strong_cont (he : ‖e‖ = 1)
    (hc : ∀ (A : H →L[ℂ] H) (ξ η : H), Continuous fun t : ℝ => inner ℂ (σ t A ξ) η)
    (hu : ∀ t, IsImpl (σ t) e (u t))
    (t : ℝ) (ht : σ t (rankOne ℂ e e) e ≠ 0) (ξ : H) :
    ContinuousAt (fun s => u s ξ) t := by
  have hw := weak_cont σ e u he hc hu t ht ξ (u t ξ)
  have hlim : Tendsto (fun s => ‖ξ‖ ^ 2 - 2 * Complex.re (inner ℂ (u s ξ) (u t ξ))
      + ‖ξ‖ ^ 2) (𝓝 t) (𝓝 0) := by
    have h1 := ((Complex.continuous_re.continuousAt.comp hw).tendsto.const_mul 2)
    have h2 := (tendsto_const_nhds (x := ‖ξ‖ ^ 2) (f := 𝓝 t)).sub h1
    have h3 := h2.add (tendsto_const_nhds (x := ‖ξ‖ ^ 2) (f := 𝓝 t))
    have h4 : ‖ξ‖ ^ 2 - 2 * (Complex.re ∘ fun s => inner ℂ (u s ξ) (u t ξ)) t
        + ‖ξ‖ ^ 2 = 0 := by
      simp only [Function.comp_apply]
      have h5 : inner ℂ ξ ξ = ((‖ξ‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K ξ
      rw [uu_inner (σ t) e he ht (u t) (hu t), h5, ← Complex.ofReal_pow, Complex.ofReal_re]
      ring
    rw [h4] at h3
    exact h3
  have hsq : Tendsto (fun s => ‖u s ξ - u t ξ‖ ^ 2) (𝓝 t) (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [good_ev σ e he hc t ht] with s hs
    rw [@norm_sub_sq ℂ, uu_norm (σ s) e he hs (u s) (hu s), uu_norm (σ t) e he ht (u t) (hu t)]
    rfl
  have hn : Tendsto (fun s => ‖u s ξ - u t ξ‖) (𝓝 t) (𝓝 0) := by
    have h6 := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at h6
    refine h6.congr (fun s => ?_)
    simp only [Function.comp_apply]
    exact Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

theorem cc_spec (hσ : ∀ (s t : ℝ) (A : H →L[ℂ] H), σ (s + t) A = σ s (σ t A)) (he : ‖e‖ = 1)
    (hu : ∀ t, IsImpl (σ t) e (u t))
    (s t : ℝ) (hst : σ (s + t) (rankOne ℂ e e) e ≠ 0) :
    u s * u t = inner ℂ (u (s + t) e) (u s (u t e)) • u (s + t) := by
  refine impl_scalar (σ (s + t)) e he (u s * u t) (u (s + t)) ?_
    (uu_comm _ e _ (hu _)) (uu_unitary _ e he hst _ (hu _))
  intro A
  rw [mul_assoc, uu_comm (σ t) e (u t) (hu t) A, ← mul_assoc,
    uu_comm (σ s) e (u s) (hu s) (σ t A), hσ, mul_assoc]

theorem cc_norm (hσ : ∀ (s t : ℝ) (A : H →L[ℂ] H), σ (s + t) A = σ s (σ t A)) (he : ‖e‖ = 1)
    (hu : ∀ t, IsImpl (σ t) e (u t))
    (s t : ℝ) (hs : σ s (rankOne ℂ e e) e ≠ 0) (ht : σ t (rankOne ℂ e e) e ≠ 0)
    (hst : σ (s + t) (rankOne ℂ e e) e ≠ 0) : ‖inner ℂ (u (s + t) e) (u s (u t e))‖ = 1 := by
  have h := congrArg (fun B : H →L[ℂ] H => ‖B e‖) (cc_spec σ e u hσ he hu s t hst)
  simp only [cm, cs, norm_smul] at h
  rw [uu_norm _ e he hs _ (hu s), uu_norm _ e he ht _ (hu t), uu_norm _ e he hst _ (hu _), he,
    mul_one] at h
  exact h.symm

theorem cc_cocycle (hσ : ∀ (s t : ℝ) (A : H →L[ℂ] H), σ (s + t) A = σ s (σ t A)) (he : ‖e‖ = 1)
    (hu : ∀ t, IsImpl (σ t) e (u t))
    (s t r : ℝ) (hst : σ (s + t) (rankOne ℂ e e) e ≠ 0)
    (htr : σ (t + r) (rankOne ℂ e e) e ≠ 0) (hstr : σ (s + t + r) (rankOne ℂ e e) e ≠ 0) :
    inner ℂ (u (s + t) e) (u s (u t e)) * inner ℂ (u ((s + t) + r) e) (u (s + t) (u r e)) = inner ℂ (u (t + r) e) (u t (u r e)) * inner ℂ (u (s + (t + r)) e) (u s (u (t + r) e)) := by
  have h1 : (u s * u t) * u r = (inner ℂ (u (s + t) e) (u s (u t e)) * inner ℂ (u ((s + t) + r) e) (u (s + t) (u r e))) • u (s + t + r) := by
    rw [cc_spec σ e u hσ he hu s t hst, smul_mul_assoc, cc_spec σ e u hσ he hu (s + t) r hstr,
      smul_smul]
  have hstr' : σ (s + (t + r)) (rankOne ℂ e e) e ≠ 0 := by rw [← add_assoc]; exact hstr
  have h2 : u s * (u t * u r) = (inner ℂ (u (t + r) e) (u t (u r e)) * inner ℂ (u (s + (t + r)) e) (u s (u (t + r) e))) • u (s + t + r) := by
    rw [cc_spec σ e u hσ he hu t r htr, mul_smul_comm, cc_spec σ e u hσ he hu s (t + r) hstr',
      smul_smul, add_assoc]
  rw [mul_assoc, h2] at h1
  have h3 := congrArg (fun B : H →L[ℂ] H => B e) h1
  simp only [cs] at h3
  have hne : u (s + t + r) e ≠ 0 := by
    rw [← norm_ne_zero_iff, uu_norm _ e he hstr _ (hu _), he]; exact one_ne_zero
  exact (smul_left_injective ℂ hne h3).symm

theorem cc_cont_right (he : ‖e‖ = 1)
    (hc : ∀ (A : H →L[ℂ] H) (ξ η : H), Continuous fun t : ℝ => inner ℂ (σ t A ξ) η)
    (hu : ∀ t, IsImpl (σ t) e (u t))
    (x y : ℝ) (hy : σ y (rankOne ℂ e e) e ≠ 0) (hxy : σ (x + y) (rankOne ℂ e e) e ≠ 0) :
    ContinuousAt (fun r => inner ℂ (u (x + r) e) (u x (u r e))) y := by
  have h1 : ContinuousAt (fun r : ℝ => u (x + r) e) y :=
    ContinuousAt.comp (g := fun s : ℝ => u s e) (f := fun r : ℝ => x + r)
      (strong_cont σ e u he hc hu (x + y) hxy e) (continuous_const.add continuous_id).continuousAt
  have h2 : ContinuousAt (fun r : ℝ => u x (u r e)) y :=
    ContinuousAt.comp (g := fun v : H => u x v) (f := fun r : ℝ => u r e)
      (u x).continuous.continuousAt (strong_cont σ e u he hc hu y hy e)
  exact h1.inner h2

theorem cc_cont_left (he : ‖e‖ = 1)
    (hc : ∀ (A : H →L[ℂ] H) (ξ η : H), Continuous fun t : ℝ => inner ℂ (σ t A ξ) η)
    (hu : ∀ t, IsImpl (σ t) e (u t))
    (x y : ℝ) (hy : σ y (rankOne ℂ e e) e ≠ 0) (hxy : σ (y + x) (rankOne ℂ e e) e ≠ 0) :
    ContinuousAt (fun r => inner ℂ (u (r + x) e) (u r (u x e))) y := by
  have h1 : ContinuousAt (fun r : ℝ => u (r + x) e) y :=
    ContinuousAt.comp (g := fun s : ℝ => u s e) (f := fun r : ℝ => r + x)
      (strong_cont σ e u he hc hu (y + x) hxy e) (continuous_id.add continuous_const).continuousAt
  have h2 : ContinuousAt (fun r : ℝ => u r (u x e)) y :=
    strong_cont σ e u he hc hu y hy (u x e)
  exact h1.inner h2

theorem cc_re (he : ‖e‖ = 1) (hu : ∀ t, IsImpl (σ t) e (u t)) (x y : ℝ)
    (hx : σ x (rankOne ℂ e e) e ≠ 0) (hy : σ y (rankOne ℂ e e) e ≠ 0)
    (h1 : ‖u x e - e‖ < 1 / 4) (h2 : ‖u y e - e‖ < 1 / 4)
    (h3 : ‖u (x + y) e - e‖ < 1 / 4) : 0 < (inner ℂ (u (x + y) e) (u x (u y e))).re := by
  set a := u (x + y) e with ha
  set b := u x (u y e) with hb
  have hbn : ‖b‖ = 1 := by
    rw [hb, uu_norm _ e he hx _ (hu x), uu_norm _ e he hy _ (hu y), he]
  have hbe : ‖b - e‖ < 1 / 2 := by
    have : b - e = u x (u y e - e) + (u x e - e) := by
      rw [hb, map_sub]; abel
    rw [this]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [uu_norm _ e he hx _ (hu x)]
    linarith
  have hab : inner ℂ a b - 1 = inner ℂ (a - e) b + inner ℂ e (b - e) := by
    rw [inner_sub_left, inner_sub_right, inner_self_eq_norm_sq_to_K, he]
    simp
  have hle : ‖inner ℂ a b - 1‖ ≤ ‖a - e‖ * ‖b‖ + ‖e‖ * ‖b - e‖ := by
    rw [hab]
    exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  rw [hbn, he] at hle
  have hre : |(inner ℂ a b - 1).re| ≤ ‖inner ℂ a b - 1‖ := Complex.abs_re_le_norm _
  have hre2 : (inner ℂ a b - 1).re = (inner ℂ a b).re - 1 := by simp
  rw [hre2] at hre
  have := abs_le.mp hre
  show 0 < (inner ℂ a b).re
  linarith [this.1]

theorem main_aux (hσ : ∀ (s t : ℝ) (A : H →L[ℂ] H), σ (s + t) A = σ s (σ t A))
    (hc : ∀ (A : H →L[ℂ] H) (ξ η : H), Continuous fun t : ℝ => inner ℂ (σ t A ξ) η)
    (he : ‖e‖ = 1) :
    ∃ U : ℝ → H →L[ℂ] H,
        (∀ t : ℝ, U t ∈ unitary (H →L[ℂ] H)) ∧
        (∀ s t : ℝ, U (s + t) = U s * U t) ∧
        (∀ ξ : H, Continuous fun t : ℝ => U t ξ) ∧
        ∀ (t : ℝ) (A : H →L[ℂ] H), σ t A = U t * A * star (U t) := by
  choose u hu using fun t => exU (σ t) e
  have hG0 := good_zero σ e hσ he
  have hu0 : u 0 e = e := by rw [u_zero σ e u hσ he hu]; rfl
  have ev1 : ∀ᶠ s in 𝓝 (0:ℝ), ‖u s e - e‖ < 1 / 4 := by
    have hcont0 := strong_cont σ e u he hc hu 0 hG0 e
    have := hcont0.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1 / 4))
    filter_upwards [this] with s hs
    rw [dist_eq_norm, hu0] at hs
    exact hs
  have ev2 := good_ev σ e he hc 0 hG0
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff.mp (ev1.and ev2)
  have hgood : ∀ t : ℝ, |t| < ρ₁ → ‖u t e - e‖ < 1 / 4 ∧ σ t (rankOne ℂ e e) e ≠ 0 := by
    intro t ht
    apply hball
    rw [Real.dist_eq, sub_zero]; exact ht
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ρ₁ / 3 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hs1 : ∀ x : ℝ, |x| < ρ → |x| < ρ₁ := by
    intro x hx
    rw [abs_lt] at *
    constructor <;> linarith [hx.1, hx.2]
  have hs2 : ∀ x y : ℝ, |x| < ρ → |y| < ρ → |x + y| < ρ₁ := by
    intro x y hx hy
    rw [abs_lt] at *
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hs3 : ∀ x y z : ℝ, |x| < ρ → |y| < ρ → |z| < ρ → |x + y + z| < ρ₁ := by
    intro x y z hx hy hz
    rw [abs_lt] at *
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]
  obtain ⟨β, hβc, hβ⟩ := cocycle_split (fun s t => inner ℂ (u (s + t) e) (u s (u t e))) ρ hρ
    (fun x y hx hy => ⟨cc_norm σ e u hσ he hu x y (hgood x (hs1 x hx)).2 (hgood y (hs1 y hy)).2
        (hgood (x + y) (hs2 x y hx hy)).2,
      cc_re σ e u he hu x y (hgood x (hs1 x hx)).2 (hgood y (hs1 y hy)).2
        (hgood x (hs1 x hx)).1 (hgood y (hs1 y hy)).1 (hgood (x + y) (hs2 x y hx hy)).1⟩)
    (fun x y z hx hy hz _ _ => cc_cocycle σ e u hσ he hu x y z (hgood (x + y) (hs2 x y hx hy)).2
      (hgood (y + z) (hs2 y z hy hz)).2 (hgood (x + y + z) (hs3 x y z hx hy hz)).2)
    (fun x y hx hy => ⟨cc_cont_right σ e u he hc hu x y (hgood y (hs1 y hy)).2
        (hgood (x + y) (hs2 x y hx hy)).2,
      cc_cont_left σ e u he hc hu x y (hgood y (hs1 y hy)).2
        (hgood (y + x) (hs2 y x hy hx)).2⟩)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ρ / 4 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  rw [← hδdef] at hβ
  have hδ1 : ∀ x : ℝ, |x| < δ → |x| < ρ₁ := by
    intro x hx
    rw [abs_lt] at *
    constructor <;> linarith [hx.1, hx.2]
  have hδ2 : ∀ x y : ℝ, |x| < δ → |y| < δ → |x + y| < ρ₁ := by
    intro x y hx hy
    rw [abs_lt] at *
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  obtain ⟨h, hdef⟩ : ∃ h : ℝ → H →L[ℂ] H, ∀ t, h t = Complex.exp (β t * Complex.I) • u t :=
    ⟨_, fun _ => rfl⟩
  have hh : ∀ s t, |s| < δ → |t| < δ → h (s + t) = h s * h t := by
    intro s t hs ht
    rw [hdef, hdef, hdef, smul_mul_smul_comm,
      cc_spec σ e u hσ he hu s t (hgood _ (hδ2 s t hs ht)).2, smul_smul, hβ s t hs ht]
  obtain ⟨U, hU1, hU2, hU3⟩ := local_hom_extend h δ hδ hh
  have hunit : ∀ x, |x| < δ → h x ∈ unitary (H →L[ℂ] H) := by
    intro x hx
    rw [hdef]
    exact smul_unitary _ (Complex.norm_exp_ofReal_mul_I _) _
      (uu_unitary _ e he (hgood x (hδ1 x hx)).2 _ (hu x))
  have hcomm : ∀ (x : ℝ) (A : H →L[ℂ] H), h x * A = σ x A * h x := by
    intro x A
    rw [hdef, smul_mul_assoc, mul_smul_comm, uu_comm (σ x) e (u x) (hu x) A]
  have hpow : ∀ (x : ℝ) (m : ℕ) (A : H →L[ℂ] H),
      h x ^ m * A = σ ((m : ℝ) * x) A * h x ^ m := by
    intro x m
    induction m with
    | zero => intro A; simp [sigma_zero σ hσ]
    | succ m ih =>
      intro A
      have e1 : ((m + 1 : ℕ) : ℝ) * x = (m : ℝ) * x + x := by push_cast; ring
      rw [pow_succ, mul_assoc, hcomm x A, ← mul_assoc, ih (σ x A), mul_assoc, e1, hσ]
  have hUcomm : ∀ (t : ℝ) (A : H →L[ℂ] H), U t * A = σ t A * U t := by
    intro t A
    obtain ⟨N, hN, hlt, hUt⟩ := hU3 t
    have h1 := hpow (t / N) N A
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have e1 : (N : ℝ) * (t / N) = t := by field_simp
    rw [e1] at h1
    rw [hUt]; exact h1
  have hUunit : ∀ t, U t ∈ unitary (H →L[ℂ] H) := by
    intro t
    obtain ⟨N, hN, hlt, hUt⟩ := hU3 t
    rw [hUt]
    exact pow_mem (hunit _ hlt) N
  refine ⟨U, hUunit, hU1, ?_, ?_⟩
  · intro ξ
    have hU0 : ContinuousAt (fun s => U s ξ) 0 := by
      have hh0 : ContinuousAt (fun s => h s ξ) 0 := by
        have h1 : ContinuousAt (fun s => Complex.exp (β s * Complex.I)) 0 :=
          ContinuousAt.comp (g := Complex.exp) (f := fun s => (β s : ℂ) * Complex.I)
            Complex.continuous_exp.continuousAt
            ((ContinuousAt.comp (g := fun r : ℝ => (r : ℂ)) (f := β)
              Complex.continuous_ofReal.continuousAt hβc).mul continuousAt_const)
        have h2 := h1.smul (strong_cont σ e u he hc hu 0 hG0 ξ)
        have h3 : (fun s => h s ξ) = fun s => Complex.exp (β s * Complex.I) • u s ξ := by
          funext s; rw [hdef]; rfl
        rw [h3]; exact h2
      refine hh0.congr ?_
      have hnb : ∀ᶠ s in 𝓝 (0:ℝ), |s| < δ := by
        have : Ioo (-δ) δ ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith) hδ
        filter_upwards [this] with x hx
        exact abs_lt.mpr ⟨hx.1, hx.2⟩
      filter_upwards [hnb] with s hs
      rw [hU2 s hs]
    rw [continuous_iff_continuousAt]
    intro t₀
    have e1 : (fun t => U t ξ) = fun t => U t₀ (U (t - t₀) ξ) := by
      funext t
      have h1 : U t = U t₀ * U (t - t₀) := by
        rw [← hU1]; congr 1; ring
      rw [h1]; rfl
    rw [e1]
    have h2 : ContinuousAt (fun t : ℝ => U (t - t₀) ξ) t₀ := by
      have h3 : ContinuousAt (fun s => U s ξ) (t₀ - t₀) := by rw [sub_self]; exact hU0
      exact ContinuousAt.comp (g := fun s => U s ξ) (f := fun t : ℝ => t - t₀) h3
        (continuous_id.sub continuous_const).continuousAt
    exact ContinuousAt.comp (g := fun v => U t₀ v) (f := fun t : ℝ => U (t - t₀) ξ)
      (U t₀).continuous.continuousAt h2
  · intro t A
    have h1 := (Unitary.mem_iff.mp (hUunit t)).2
    rw [hUcomm t A, mul_assoc, h1, mul_one]

end family

end OMA466328

theorem OMA.solution : type_of% @OMA.S_mo_466328.main := by
  intro H _ _ _ σ hσ hc
  by_cases hH : Nontrivial H
  · obtain ⟨x, hx⟩ := exists_ne (0 : H)
    obtain ⟨e, he⟩ : ∃ e : H, ‖e‖ = 1 := ⟨_, norm_smul_inv_norm (𝕜 := ℂ) hx⟩
    exact OMA466328.main_aux σ e hσ hc he
  · rw [not_nontrivial_iff_subsingleton] at hH
    refine ⟨fun _ => 1, fun _ => one_mem _, fun _ _ => (one_mul 1).symm,
      fun ξ => continuous_const, fun t A => ?_⟩
    ext x
    exact Subsingleton.elim _ _
