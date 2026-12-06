import OMAStatements.S_mo_152746

open OMA.S_mo_152746

namespace OMA.P152746

@[simp] lemma point_zero (x y : ℝ) : (point x y) 0 = x := by
  simp [point]

@[simp] lemma point_one (x y : ℝ) : (point x y) 1 = y := by
  simp [point]

lemma dist_sq (p q : Point) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma lin_le_dist (p q : Point) (w0 w1 : ℝ) (hw : w0 ^ 2 + w1 ^ 2 ≤ 1) :
    w0 * (q 0 - p 0) + w1 * (q 1 - p 1) ≤ dist p q := by
  have h := dist_sq p q
  have hd : 0 ≤ dist p q := dist_nonneg
  by_contra hc
  rw [not_le] at hc
  nlinarith [sq_nonneg (w0 * (q 1 - p 1) - w1 * (q 0 - p 0)), sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1),
    mul_nonneg (sub_nonneg.mpr hw) (add_nonneg (sq_nonneg (q 0 - p 0)) (sq_nonneg (q 1 - p 1)))]

lemma cont0 (g : ℝ → Point) (S : Set ℝ) (hc : ContinuousOn g S) : ContinuousOn (fun r => g r 0) S := by
  fun_prop

lemma cont1 (g : ℝ → Point) (S : Set ℝ) (hc : ContinuousOn g S) : ContinuousOn (fun r => g r 1) S := by
  fun_prop

lemma free_sq (p : Point) (hp : Free p) (i j : ℤ) :
    1 ≤ (p 0 - (2 * (i : ℝ) + (j : ℝ))) ^ 2 + (p 1 - Real.sqrt 3 * (j : ℝ)) ^ 2 := by
  have h := hp i j
  have h2 := dist_sq p (center i j)
  have e0 : (center i j) 0 = 2 * (i : ℝ) + (j : ℝ) := by simp [center]
  have e1 : (center i j) 1 = Real.sqrt 3 * (j : ℝ) := by simp [center]
  rw [e0, e1] at h2
  rw [← h2]
  nlinarith [h]


/-- lower bound predicate for the variation on a subinterval -/
def LB (g : ℝ → Point) (s t c : ℝ) : Prop :=
  ENNReal.ofReal c ≤ eVariationOn g (Set.Icc s t)

lemma LB.mono {g : ℝ → Point} {s t c c' : ℝ} (h : LB g s t c) (hc : c' ≤ c) : LB g s t c' :=
  le_trans (ENNReal.ofReal_le_ofReal hc) h

lemma LB.add {g : ℝ → Point} {s t u c1 c2 : ℝ} (hst : s ≤ t) (htu : t ≤ u)
    (h1 : LB g s t c1) (h2 : LB g t u c2) : LB g s u (c1 + c2) := by
  unfold LB at *
  have h := eVariationOn.Icc_add_Icc g (s := Set.univ) hst htu (Set.mem_univ t)
  simp only [Set.univ_inter] at h
  rw [← h]
  exact le_trans ENNReal.ofReal_add_le (add_le_add h1 h2)

lemma LB.dist (g : ℝ → Point) {s t : ℝ} (hst : s ≤ t) : LB g s t (dist (g s) (g t)) := by
  unfold LB
  rw [← edist_dist]
  exact eVariationOn.edist_le g (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst)

lemma LB.lin (g : ℝ → Point) {s t : ℝ} (hst : s ≤ t) {x1 y1 x2 y2 : ℝ}
    (hs0 : g s 0 = x1) (hs1 : g s 1 = y1) (ht0 : g t 0 = x2) (ht1 : g t 1 = y2)
    (w0 w1 c : ℝ) (hw : w0 ^ 2 + w1 ^ 2 ≤ 1) (hc : c ≤ w0 * (x2 - x1) + w1 * (y2 - y1)) :
    LB g s t c := by
  refine (LB.dist g hst).mono (le_trans hc ?_)
  have := lin_le_dist (g s) (g t) w0 w1 hw
  rw [hs0, hs1, ht0, ht1] at this
  exact this


lemma twopt (x1 y1 x2 y2 p0 p1 θ1 θ2 ρ1 ρ2 : ℝ) (hp : p0 ^ 2 + p1 ^ 2 = 1)
    (hρ1 : 1 ≤ ρ1) (hρ2 : 1 ≤ ρ2) (e1 : x1 ^ 2 + y1 ^ 2 = ρ1 ^ 2) (e2 : x2 ^ 2 + y2 ^ 2 = ρ2 ^ 2)
    (h1 : p0 * x1 + p1 * y1 = ρ1 * Real.cos θ1) (h2 : p0 * x2 + p1 * y2 = ρ2 * Real.cos θ2)
    (hs1 : 0 ≤ Real.sin θ1) (hs2 : 0 ≤ Real.sin θ2) :
    2 - 2 * Real.cos (θ2 - θ1) ≤ (x1 - x2) ^ 2 + (y1 - y2) ^ 2 := by
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℝ, B1 = -p1 * x1 + p0 * y1 := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℝ, B2 = -p1 * x2 + p0 * y2 := ⟨_, rfl⟩
  have hB1sq : B1 ^ 2 = (ρ1 * Real.sin θ1) ^ 2 := by
    have h : (p0 * x1 + p1 * y1) ^ 2 + B1 ^ 2 = (p0 ^ 2 + p1 ^ 2) * (x1 ^ 2 + y1 ^ 2) := by
      rw [hB1]; ring
    rw [h1, hp, e1] at h
    have hsc := Real.sin_sq_add_cos_sq θ1
    nlinarith
  have hB2sq : B2 ^ 2 = (ρ2 * Real.sin θ2) ^ 2 := by
    have h : (p0 * x2 + p1 * y2) ^ 2 + B2 ^ 2 = (p0 ^ 2 + p1 ^ 2) * (x2 ^ 2 + y2 ^ 2) := by
      rw [hB2]; ring
    rw [h2, hp, e2] at h
    have hsc := Real.sin_sq_add_cos_sq θ2
    nlinarith
  have hnn1 : 0 ≤ ρ1 * Real.sin θ1 := mul_nonneg (by linarith) hs1
  have hnn2 : 0 ≤ ρ2 * Real.sin θ2 := mul_nonneg (by linarith) hs2
  have a1 : |B1| = ρ1 * Real.sin θ1 := by
    rw [← abs_of_nonneg hnn1]; exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hB1sq
  have a2 : |B2| = ρ2 * Real.sin θ2 := by
    rw [← abs_of_nonneg hnn2]; exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hB2sq
  have hBB : B1 * B2 ≤ (ρ1 * Real.sin θ1) * (ρ2 * Real.sin θ2) := by
    calc B1 * B2 ≤ |B1 * B2| := le_abs_self _
      _ = |B1| * |B2| := abs_mul _ _
      _ = _ := by rw [a1, a2]
  have hxy : x1 * x2 + y1 * y2 = (p0 * x1 + p1 * y1) * (p0 * x2 + p1 * y2) + B1 * B2 := by
    have h : x1 * x2 + y1 * y2 = (p0 ^ 2 + p1 ^ 2) * (x1 * x2 + y1 * y2) := by rw [hp]; ring
    rw [h, hB1, hB2]; ring
  rw [h1, h2] at hxy
  have key : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = ρ1 ^ 2 + ρ2 ^ 2 - 2 * (x1 * x2 + y1 * y2) := by
    rw [← e1, ← e2]; ring
  have hc1 : Real.cos (θ2 - θ1) ≤ 1 := Real.cos_le_one _
  rw [key, hxy]
  rw [Real.cos_sub] at hc1 ⊢
  have hprod : 0 ≤ ρ1 * ρ2 - 1 := by nlinarith
  nlinarith [sq_nonneg (ρ1 - ρ2), mul_nonneg hprod (sub_nonneg.mpr hc1)]

lemma lb_limit (V : ENNReal) (α : ℝ) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi)
    (h : ∀ n : ℕ, 0 < n → ENNReal.ofReal ((n : ℝ) * (2 * Real.sin (α / n / 2))) ≤ V) :
    ENNReal.ofReal α ≤ V := by
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / (δ : ℝ))
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast hnpos
  have h3n : 3 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hnpos]; rw [div_lt_iff₀ hδ'] at hn; linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = α / (2 * n) := ⟨_, rfl⟩
  have hαx : α = 2 * n * x := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hsin : x - x ^ 3 / 6 ≤ Real.sin x := by
    rcases eq_or_lt_of_le hx0 with h0 | h0
    · rw [← h0]; simp
    · exact (Real.sin_gt_sub_cube h0).le
  have hLB := h n hn0
  rw [show α / (n : ℝ) / 2 = x by rw [hx]; field_simp] at hLB
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hnx : (n : ℝ) * x ≤ 2 := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hnx0 : 0 ≤ (n : ℝ) * x := by positivity
  have hx2 : x ≤ 2 := by
    have h7 : 0 ≤ ((n : ℝ) - 1) * x := mul_nonneg (by linarith) hx0
    have h8 : ((n : ℝ) - 1) * x = n * x - x := by ring
    linarith
  have hcube : (n : ℝ) * (n * x ^ 3) ≤ 8 := by
    have e : (n : ℝ) * (n * x ^ 3) = (n * x) ^ 2 * x := by ring
    rw [e]
    have h9 : ((n : ℝ) * x) ^ 2 ≤ 4 := by nlinarith
    calc ((n : ℝ) * x) ^ 2 * x ≤ 4 * x := mul_le_mul_of_nonneg_right h9 hx0
      _ ≤ 8 := by linarith
  have h4 : (n : ℝ) * (x ^ 3 / 3) ≤ 3 / n := by
    rw [le_div_iff₀ hnpos]
    have e : (n : ℝ) * (x ^ 3 / 3) * n = (n * (n * x ^ 3)) / 3 := by ring
    rw [e]; linarith
  have h5 : (n : ℝ) * (2 * (x - x ^ 3 / 6)) ≤ n * (2 * Real.sin x) :=
    mul_le_mul_of_nonneg_left (by linarith) hnpos.le
  have h6 : (n : ℝ) * (2 * (x - x ^ 3 / 6)) = α - n * (x ^ 3 / 3) := by rw [hαx]; ring
  have hbound : α - 3 / (n : ℝ) ≤ (n : ℝ) * (2 * Real.sin x) := by linarith
  have hLB' : ENNReal.ofReal (α - 3 / (n : ℝ)) ≤ V :=
    le_trans (ENNReal.ofReal_le_ofReal hbound) hLB
  calc ENNReal.ofReal α = ENNReal.ofReal ((α - 3 / (n : ℝ)) + 3 / (n : ℝ)) := by ring_nf
    _ ≤ ENNReal.ofReal (α - 3 / (n : ℝ)) + ENNReal.ofReal (3 / (n : ℝ)) := ENNReal.ofReal_add_le
    _ ≤ V + δ := by
      refine add_le_add hLB' ?_
      rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
      simpa using h3n.le

lemma arc_lb (g : ℝ → Point) (s t : ℝ) (hst : s ≤ t) (hc : ContinuousOn g (Set.Icc s t))
    (C0 C1 : ℝ) (hout : ∀ r ∈ Set.Icc s t, 1 ≤ (g r 0 - C0) ^ 2 + (g r 1 - C1) ^ 2)
    (p0 p1 q0 q1 α : ℝ) (hp : p0 ^ 2 + p1 ^ 2 = 1) (hq : q0 ^ 2 + q1 ^ 2 = 1)
    (hs0 : g s 0 = C0 + p0) (hs1 : g s 1 = C1 + p1) (ht0 : g t 0 = C0 + q0)
    (ht1 : g t 1 = C1 + q1)
    (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) (hcos : p0 * q0 + p1 * q1 = Real.cos α) : LB g s t α := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ∀ r, ρ r = Real.sqrt ((g r 0 - C0) ^ 2 + (g r 1 - C1) ^ 2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, ∀ r, Φ r =
      Real.arccos ((p0 * (g r 0 - C0) + p1 * (g r 1 - C1)) / ρ r) := ⟨_, fun _ => rfl⟩
  have hρ1 : ∀ r ∈ Set.Icc s t, 1 ≤ ρ r := fun r hr => by
    rw [hρ, show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (hout r hr)
  have hρsq : ∀ r, (g r 0 - C0) ^ 2 + (g r 1 - C1) ^ 2 = ρ r ^ 2 := fun r => by
    rw [hρ, Real.sq_sqrt (by positivity)]
  have hg0 := cont0 g _ hc
  have hg1 := cont1 g _ hc
  have hcontρ : ContinuousOn ρ (Set.Icc s t) := by
    have : ρ = fun r => Real.sqrt ((g r 0 - C0) ^ 2 + (g r 1 - C1) ^ 2) := funext hρ
    rw [this]
    fun_prop
  have hcontΦ : ContinuousOn Φ (Set.Icc s t) := by
    have : Φ = fun r => Real.arccos ((p0 * (g r 0 - C0) + p1 * (g r 1 - C1)) / ρ r) := funext hΦ
    rw [this]
    apply Real.continuous_arccos.comp_continuousOn
    apply ContinuousOn.div
    · fun_prop
    · exact hcontρ
    · intro r hr; have := hρ1 r hr; linarith
  have hA : ∀ r ∈ Set.Icc s t,
      p0 * (g r 0 - C0) + p1 * (g r 1 - C1) = ρ r * Real.cos (Φ r) := by
    intro r hr
    have h1 := hρ1 r hr
    have hpos : 0 < ρ r := by linarith
    have hsq : (p0 * (g r 0 - C0) + p1 * (g r 1 - C1)) ^ 2 ≤ ρ r ^ 2 := by
      rw [← hρsq r]
      nlinarith [sq_nonneg (p0 * (g r 1 - C1) - p1 * (g r 0 - C0))]
    have habs := abs_le_of_sq_le_sq' hsq hpos.le
    rw [hΦ, Real.cos_arccos (by rw [le_div_iff₀ hpos]; linarith [habs.1])
      (by rw [div_le_iff₀ hpos]; linarith [habs.2])]
    field_simp
  have hS : ∀ r, 0 ≤ Real.sin (Φ r) := fun r => by
    rw [hΦ, Real.sin_arccos]; exact Real.sqrt_nonneg _
  have h2pt : ∀ r1 ∈ Set.Icc s t, ∀ r2 ∈ Set.Icc s t, r1 ≤ r2 →
      LB g r1 r2 (2 * Real.sin ((Φ r2 - Φ r1) / 2)) := by
    intro r1 hr1 r2 hr2 h12
    refine (LB.dist g h12).mono ?_
    have hd := dist_sq (g r1) (g r2)
    have h := twopt (g r1 0 - C0) (g r1 1 - C1) (g r2 0 - C0) (g r2 1 - C1) p0 p1 (Φ r1) (Φ r2)
      (ρ r1) (ρ r2) hp (hρ1 r1 hr1) (hρ1 r2 hr2) (hρsq r1) (hρsq r2) (hA r1 hr1) (hA r2 hr2)
      (hS r1) (hS r2)
    have e : (g r1 0 - C0 - (g r2 0 - C0)) ^ 2 + (g r1 1 - C1 - (g r2 1 - C1)) ^ 2
        = dist (g r1) (g r2) ^ 2 := by rw [hd]; ring
    rw [e] at h
    have hcos2 : Real.cos (Φ r2 - Φ r1) = 1 - 2 * Real.sin ((Φ r2 - Φ r1) / 2) ^ 2 := by
      have h4 := Real.cos_two_mul ((Φ r2 - Φ r1) / 2)
      have h3 := Real.sin_sq_add_cos_sq ((Φ r2 - Φ r1) / 2)
      rw [show 2 * ((Φ r2 - Φ r1) / 2) = Φ r2 - Φ r1 by ring] at h4
      linarith
    rw [hcos2] at h
    have hd0 : 0 ≤ dist (g r1) (g r2) := dist_nonneg
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  have hind : ∀ β : ℝ, 0 ≤ β → ∀ n : ℕ, ∀ r ∈ Set.Icc s t, (n : ℝ) * β ≤ Φ t - Φ r →
      LB g r t ((n : ℝ) * (2 * Real.sin (β / 2))) := by
    intro β hβ n
    induction n with
    | zero => intro r hr _; unfold LB; simp
    | succ n ih =>
      intro r hr hn
      push_cast at hn
      have hnβ : 0 ≤ (n : ℝ) * β := mul_nonneg (Nat.cast_nonneg n) hβ
      have hle : Φ r + β ≤ Φ t := by linarith
      have hcont' : ContinuousOn Φ (Set.Icc r t) := hcontΦ.mono (Set.Icc_subset_Icc hr.1 le_rfl)
      obtain ⟨r', hr', hΦr'⟩ := intermediate_value_Icc hr.2 hcont' ⟨by linarith, hle⟩
      have hr'st : r' ∈ Set.Icc s t := ⟨le_trans hr.1 hr'.1, hr'.2⟩
      have h1 := h2pt r hr r' hr'st hr'.1
      rw [hΦr', show Φ r + β - Φ r = β by ring] at h1
      have h2 := ih r' hr'st (by rw [hΦr']; linarith)
      refine (LB.add hr'.1 hr'.2 h1 h2).mono ?_
      push_cast
      linarith
  have hΦs : Φ s = 0 := by
    have hρs : ρ s = 1 := by
      rw [hρ, hs0, hs1, show (C0 + p0 - C0) ^ 2 + (C1 + p1 - C1) ^ 2 = 1 by linear_combination hp]
      simp
    rw [hΦ, hρs, hs0, hs1, show (p0 * (C0 + p0 - C0) + p1 * (C1 + p1 - C1)) / 1 = 1 by
      rw [div_one]; linear_combination hp]
    simp
  have hΦt : Φ t = α := by
    have hρt : ρ t = 1 := by
      rw [hρ, ht0, ht1, show (C0 + q0 - C0) ^ 2 + (C1 + q1 - C1) ^ 2 = 1 by linear_combination hq]
      simp
    rw [hΦ, hρt, ht0, ht1, show (p0 * (C0 + q0 - C0) + p1 * (C1 + q1 - C1)) / 1 = Real.cos α by
      rw [div_one]; linear_combination hcos]
    exact Real.arccos_cos hα0 hαπ
  apply lb_limit _ α hα0 hαπ
  intro n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  exact hind (α / n) (by positivity) n s (Set.left_mem_Icc.mpr hst)
    (by rw [hΦs, hΦt]; field_simp; linarith)

lemma LB.sub {g : ℝ → Point} {s t s' t' c : ℝ} (h : LB g s' t' c) (hs : s ≤ s') (ht : t' ≤ t) :
    LB g s t c :=
  le_trans h (eVariationOn.mono g (Set.Icc_subset_Icc hs ht))

/-- g is continuous and free on [s,t] -/
def Adm (g : ℝ → Point) (s t : ℝ) : Prop :=
  s ≤ t ∧ ContinuousOn g (Set.Icc s t) ∧ ∀ r ∈ Set.Icc s t, Free (g r)

lemma Adm.sub {g : ℝ → Point} {s t s' t' : ℝ} (h : Adm g s t) (h1 : s ≤ s') (h2 : s' ≤ t')
    (h3 : t' ≤ t) : Adm g s' t' :=
  ⟨h2, h.2.1.mono (Set.Icc_subset_Icc h1 h3),
    fun r hr => h.2.2 r ⟨le_trans h1 hr.1, le_trans hr.2 h3⟩⟩

lemma Adm.cross {g : ℝ → Point} {s t : ℝ} (h : Adm g s t) (c0 c1 v : ℝ)
    (h1 : c0 * g s 0 + c1 * g s 1 ≤ v) (h2 : v ≤ c0 * g t 0 + c1 * g t 1) :
    ∃ r ∈ Set.Icc s t, c0 * g r 0 + c1 * g r 1 = v := by
  have hg0 := cont0 g _ h.2.1
  have hg1 := cont1 g _ h.2.1
  have hc : ContinuousOn (fun r => c0 * g r 0 + c1 * g r 1) (Set.Icc s t) := by fun_prop
  exact intermediate_value_Icc h.1 hc ⟨h1, h2⟩

lemma Adm.arc {g : ℝ → Point} {s t : ℝ} (h : Adm g s t) (i j : ℤ) (C0 C1 : ℝ)
    (hC0 : C0 = 2 * (i : ℝ) + (j : ℝ)) (hC1 : C1 = Real.sqrt 3 * (j : ℝ))
    (p0 p1 q0 q1 α : ℝ) (hp : p0 ^ 2 + p1 ^ 2 = 1) (hq : q0 ^ 2 + q1 ^ 2 = 1)
    (hs0 : g s 0 = C0 + p0) (hs1 : g s 1 = C1 + p1) (ht0 : g t 0 = C0 + q0)
    (ht1 : g t 1 = C1 + q1)
    (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) (hcos : p0 * q0 + p1 * q1 = Real.cos α) : LB g s t α :=
  arc_lb g s t h.1 h.2.1 C0 C1 (fun r hr => by rw [hC0, hC1]; exact free_sq _ (h.2.2 r hr) i j)
    p0 p1 q0 q1 α hp hq hs0 hs1 ht0 ht1 hα0 hαπ hcos

lemma half_gap (y : ℝ) (h : 1 ≤ (2 * y) ^ 2) : y ≤ -1 / 2 ∨ 1 / 2 ≤ y := by
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  nlinarith

lemma gaps (x c : ℝ) (h0 : 1 ≤ (2 * (x - c)) ^ 2) (h1 : 1 ≤ (2 * (x - (c + 1))) ^ 2)
    (h2 : 1 ≤ (2 * (x - (c + 2))) ^ 2) (h3 : 1 ≤ (2 * (x - (c + 3))) ^ 2) :
    x ≤ c - 1 / 2 ∨ x = c + 1 / 2 ∨ x = c + 3 / 2 ∨ x = c + 5 / 2 ∨ c + 7 / 2 ≤ x := by
  rcases half_gap _ h0 with a0 | a0
  · left; linarith
  rcases half_gap _ h1 with a1 | a1
  · right; left; linarith
  rcases half_gap _ h2 with a2 | a2
  · right; right; left; linarith
  rcases half_gap _ h3 with a3 | a3
  · right; right; right; left; linarith
  · right; right; right; right; linarith

lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma sqrt3_lo : (1.732 : ℝ) < Real.sqrt 3 := by
  have h := sqrt3_sq
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  by_contra hc
  rw [not_lt] at hc
  nlinarith

lemma sqrt3_hi : Real.sqrt 3 < (1.7321 : ℝ) := by
  have h := sqrt3_sq
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  by_contra hc
  rw [not_lt] at hc
  nlinarith

/-- free points on the x-axis -/
lemma gapsX (p : Point) (hp : Free p) (hy : p 1 = 0) :
    p 0 ≤ -3 ∨ p 0 = -1 ∨ p 0 = 1 ∨ p 0 = 3 ∨ 5 ≤ p 0 := by
  have f0 := free_sq p hp (-1) 0
  have f1 := free_sq p hp 0 0
  have f2 := free_sq p hp 1 0
  have f3 := free_sq p hp 2 0
  rw [hy] at f0 f1 f2 f3
  push_cast at f0 f1 f2 f3
  have := gaps (p 0 / 2) (-1) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  rcases this with h | h | h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; left; linarith
  · right; right; right; right; linarith

/-- free points on the line through (0,0) and (1,√3) -/
lemma gapsOR (p : Point) (hp : Free p) (hy : p 1 = Real.sqrt 3 * p 0) :
    p 0 ≤ -3 / 2 ∨ p 0 = -1 / 2 ∨ p 0 = 1 / 2 ∨ p 0 = 3 / 2 ∨ 5 / 2 ≤ p 0 := by
  have h3 := sqrt3_sq
  have f0 := free_sq p hp 0 (-1)
  have f1 := free_sq p hp 0 0
  have f2 := free_sq p hp 0 1
  have f3 := free_sq p hp 0 2
  rw [hy] at f0 f1 f2 f3
  push_cast at f0 f1 f2 f3
  have := gaps (p 0) (-1) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  rcases this with h | h | h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; left; linarith
  · right; right; right; right; linarith

/-- free points on the line through (2,0) and (1,√3) -/
lemma gapsPR (p : Point) (hp : Free p) (hy : p 1 = Real.sqrt 3 * (2 - p 0)) :
    p 0 ≤ -1 / 2 ∨ p 0 = 1 / 2 ∨ p 0 = 3 / 2 ∨ p 0 = 5 / 2 ∨ 7 / 2 ≤ p 0 := by
  have h3 := sqrt3_sq
  have f0 := free_sq p hp (-1) 2
  have f1 := free_sq p hp 0 1
  have f2 := free_sq p hp 1 0
  have f3 := free_sq p hp 2 (-1)
  rw [hy] at f0 f1 f2 f3
  push_cast at f0 f1 f2 f3
  have := gaps (p 0) 0 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  rcases this with h | h | h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; left; linarith
  · right; right; right; right; linarith

lemma cos_two_pi_third : Real.cos (Real.pi - Real.pi / 3) = -1 / 2 := by
  rw [Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

lemma s3mul (u : ℝ) : Real.sqrt 3 / 2 * (Real.sqrt 3 * u) = 3 / 2 * u := by
  linear_combination (u / 2) * sqrt3_sq

lemma T3 (g : ℝ → Point) (s t : ℝ) (h : Adm g s t) (hs0 : g s 0 = 1 / 2)
    (hs1 : g s 1 = Real.sqrt 3 / 2) (ht0 : g t 0 = 5 / 2) (ht1 : g t 1 = Real.sqrt 3 / 2) :
    LB g s t (Real.pi / 3 + Real.pi / 3) := by
  have h3 := sqrt3_sq
  have hlo := sqrt3_lo
  have hhi := sqrt3_hi
  have hpi := Real.pi_lt_d2
  obtain ⟨r, hr, hcr⟩ := h.cross (Real.sqrt 3) 1 (2 * Real.sqrt 3)
    (by rw [hs0, hs1]; nlinarith) (by rw [ht0, ht1]; nlinarith)
  have hy : g r 1 = Real.sqrt 3 * (2 - g r 0) := by linarith
  rcases gapsPR (g r) (h.2.2 r hr) hy with hx | hx | hx | hx | hx
  · refine (LB.lin g hr.1 hs0 hs1 rfl hy (-1 / 2) (Real.sqrt 3 / 2) _ (by nlinarith) ?_).sub
      le_rfl hr.2
    linarith [s3mul (2 - g r 0), h3]
  · rw [hx] at hy
    refine (LB.lin g hr.2 hx hy ht0 ht1 (3 / 4) (-13 / 20) _ (by norm_num) ?_).sub hr.1 le_rfl
    linarith
  · rw [hx] at hy
    have a1 := (h.sub le_rfl hr.1 hr.2).arc 0 1 1 (Real.sqrt 3) (by norm_num) (by norm_num)
      (-1 / 2) (-Real.sqrt 3 / 2) (1 / 2) (-Real.sqrt 3 / 2) (Real.pi / 3)
      (by nlinarith) (by nlinarith)
      (by rw [hs0]; norm_num) (by rw [hs1]; ring) (by rw [hx]; norm_num) (by rw [hy]; ring)
      (by positivity) (by linarith [Real.pi_pos]) (by rw [Real.cos_pi_div_three]; nlinarith)
    have a2 := (h.sub hr.1 hr.2 le_rfl).arc 1 0 2 0 (by norm_num) (by norm_num)
      (-1 / 2) (Real.sqrt 3 / 2) (1 / 2) (Real.sqrt 3 / 2) (Real.pi / 3)
      (by nlinarith) (by nlinarith)
      (by rw [hx]; norm_num) (by rw [hy]; ring) (by rw [ht0]; norm_num) (by rw [ht1]; ring)
      (by positivity) (by linarith [Real.pi_pos]) (by rw [Real.cos_pi_div_three]; nlinarith)
    exact LB.add hr.1 hr.2 a1 a2
  · rw [hx] at hy
    refine (LB.lin g hr.1 hs0 hs1 hx hy (3 / 4) (-13 / 20) _ (by norm_num) ?_).sub le_rfl hr.2
    linarith
  · refine (LB.lin g hr.1 hs0 hs1 rfl hy (1 / 2) (-Real.sqrt 3 / 2) _ (by nlinarith) ?_).sub
      le_rfl hr.2
    linarith [s3mul (2 - g r 0), h3]

lemma T2 (g : ℝ → Point) (s t : ℝ) (h : Adm g s t) (hs0 : g s 0 = -1) (hs1 : g s 1 = 0)
    (ht0 : g t 0 = 5 / 2) (ht1 : g t 1 = Real.sqrt 3 / 2) :
    LB g s t ((Real.pi - Real.pi / 3) + (Real.pi / 3 + Real.pi / 3)) := by
  have h3 := sqrt3_sq
  have hlo := sqrt3_lo
  have hhi := sqrt3_hi
  have hpi := Real.pi_lt_d2
  obtain ⟨r, hr, hcr⟩ := h.cross (Real.sqrt 3) (-1) 0
    (by rw [hs0, hs1]; nlinarith) (by rw [ht0, ht1]; nlinarith)
  have hy : g r 1 = Real.sqrt 3 * g r 0 := by linarith
  rcases gapsOR (g r) (h.2.2 r hr) hy with hx | hx | hx | hx | hx
  · refine (LB.lin g hr.2 rfl hy ht0 ht1 (1 / 2) (Real.sqrt 3 / 2) _ (by nlinarith) ?_).sub
      hr.1 le_rfl
    linarith [s3mul (g r 0), h3]
  · rw [hx] at hy
    have b1 := LB.lin g hr.1 hs0 hs1 hx hy (1 / 2) (-Real.sqrt 3 / 2) 1 (by nlinarith)
      (by nlinarith)
    have b2 := LB.lin g hr.2 hx hy ht0 ht1 (Real.sqrt 3 / 2) (1 / 2) (2 * Real.sqrt 3)
      (by nlinarith) (by nlinarith)
    exact (LB.add hr.1 hr.2 b1 b2).mono (by linarith)
  · rw [hx] at hy
    have a1 := (h.sub le_rfl hr.1 hr.2).arc 0 0 0 0 (by norm_num) (by norm_num)
      (-1) 0 (1 / 2) (Real.sqrt 3 / 2) (Real.pi - Real.pi / 3) (by norm_num) (by nlinarith)
      (by rw [hs0]; norm_num) (by rw [hs1]; norm_num) (by rw [hx]; norm_num) (by rw [hy]; ring)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by rw [cos_two_pi_third]; norm_num)
    have a2 := T3 g r t (h.sub hr.1 hr.2 le_rfl) hx (by rw [hy]; ring) ht0 ht1
    exact LB.add hr.1 hr.2 a1 a2
  · rw [hx] at hy
    have b1 := LB.lin g hr.1 hs0 hs1 hx hy (1 / 2) (Real.sqrt 3 / 2) (7 / 2) (by nlinarith)
      (by nlinarith)
    have b2 := LB.lin g hr.2 hx hy ht0 ht1 (1 / 2) (-Real.sqrt 3 / 2) 2 (by nlinarith)
      (by nlinarith)
    exact (LB.add hr.1 hr.2 b1 b2).mono (by linarith)
  · refine (LB.lin g hr.1 hs0 hs1 rfl hy (1 / 2) (Real.sqrt 3 / 2) _ (by nlinarith) ?_).sub
      le_rfl hr.2
    linarith [s3mul (g r 0), h3]

lemma T1 (g : ℝ → Point) (h : Adm g 0 1) (ε : ℝ) (hε0 : 0 ≤ ε) (hε6 : ε < Real.pi / 6)
    (hcε : Real.cos ε = 15 / 17)
    (hs0 : g 0 0 = -15 / 17) (hs1 : g 0 1 = -8 / 17) (ht0 : g 1 0 = 5 / 2)
    (ht1 : g 1 1 = Real.sqrt 3 / 2) :
    (∃ r ∈ Set.Icc (0 : ℝ) 1, g r 0 = -1 ∧ g r 1 = 0 ∧ LB g 0 1 (4 * Real.pi / 3 + ε)) ∨
    (∃ L' : ℝ, 4 * Real.pi / 3 + ε < L' ∧ LB g 0 1 L') := by
  have h3 := sqrt3_sq
  have hlo := sqrt3_lo
  have hhi := sqrt3_hi
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_d2
  obtain ⟨r, hr, hcr⟩ := h.cross 0 1 0 (by rw [hs0, hs1]; norm_num)
    (by rw [ht0, ht1]; nlinarith)
  have hy : g r 1 = 0 := by linarith
  rcases gapsX (g r) (h.2.2 r hr) hy with hx | hx | hx | hx | hx
  · right
    refine ⟨5, by linarith, ?_⟩
    have b1 := LB.lin g hr.1 hs0 hs1 rfl hy (-1) 0 2 (by norm_num) (by linarith)
    have b2 := LB.lin g hr.2 rfl hy ht0 ht1 1 0 5 (by norm_num) (by linarith)
    exact (LB.add hr.1 hr.2 b1 b2).mono (by norm_num)
  · left
    refine ⟨r, hr, hx, hy, ?_⟩
    have a1 := (h.sub le_rfl hr.1 hr.2).arc 0 0 0 0 (by norm_num) (by norm_num)
      (-15 / 17) (-8 / 17) (-1) 0 ε (by norm_num) (by norm_num)
      (by rw [hs0]; norm_num) (by rw [hs1]; norm_num) (by rw [hx]; norm_num)
      (by rw [hy]; norm_num)
      hε0 (by linarith [Real.pi_pos]) (by rw [hcε]; norm_num)
    have a2 := T2 g r 1 (h.sub hr.1 hr.2 le_rfl) hx hy ht0 ht1
    exact (LB.add hr.1 hr.2 a1 a2).mono (by linarith)
  · right
    refine ⟨(Real.pi - ε) + (Real.pi - Real.pi / 3), by linarith, ?_⟩
    have a1 := (h.sub le_rfl hr.1 hr.2).arc 0 0 0 0 (by norm_num) (by norm_num)
      (-15 / 17) (-8 / 17) 1 0 (Real.pi - ε) (by norm_num) (by norm_num)
      (by rw [hs0]; norm_num) (by rw [hs1]; norm_num) (by rw [hx]; norm_num)
      (by rw [hy]; norm_num)
      (by linarith [Real.pi_pos]) (by linarith) (by rw [Real.cos_pi_sub, hcε]; norm_num)
    have a2 := (h.sub hr.1 hr.2 le_rfl).arc 1 0 2 0 (by norm_num) (by norm_num)
      (-1) 0 (1 / 2) (Real.sqrt 3 / 2) (Real.pi - Real.pi / 3) (by norm_num) (by nlinarith)
      (by rw [hx]; norm_num) (by rw [hy]; norm_num) (by rw [ht0]; norm_num) (by rw [ht1]; ring)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by rw [cos_two_pi_third]; norm_num)
    exact LB.add hr.1 hr.2 a1 a2
  · right
    refine ⟨389 / 100 + 1, by linarith, ?_⟩
    have b1 := LB.lin g hr.1 hs0 hs1 hx hy (99 / 100) (3 / 25) (389 / 100) (by norm_num)
      (by norm_num)
    have b2 := LB.lin g hr.2 hx hy ht0 ht1 (-1 / 2) (Real.sqrt 3 / 2) 1 (by nlinarith)
      (by nlinarith)
    exact LB.add hr.1 hr.2 b1 b2
  · right
    refine ⟨5, by linarith, ?_⟩
    exact (LB.lin g hr.1 hs0 hs1 rfl hy 1 0 5 (by norm_num) (by linarith)).sub le_rfl hr.2

lemma int_lattice (m n : ℤ) (h : ¬ (m = 0 ∧ n = 0)) : 4 ≤ (2 * m + n) ^ 2 + 3 * n ^ 2 := by
  have hn : n ≤ -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  rcases hn with hn | hn | hn | hn | hn
  · nlinarith [sq_nonneg (2 * m + n)]
  · subst hn
    have : 2 * m + -1 ≤ -1 ∨ 1 ≤ 2 * m + -1 := by omega
    rcases this with h1 | h1 <;> nlinarith
  · subst hn
    have hm : m ≠ 0 := fun h0 => h ⟨h0, rfl⟩
    have : m ≤ -1 ∨ 1 ≤ m := by omega
    rcases this with h1 | h1 <;> nlinarith
  · subst hn
    have : 2 * m + 1 ≤ -1 ∨ 1 ≤ 2 * m + 1 := by omega
    rcases this with h1 | h1 <;> nlinarith
  · nlinarith [sq_nonneg (2 * m + n)]

lemma free_circle (i j : ℤ) (C0 C1 θ : ℝ) (hC0 : C0 = 2 * (i : ℝ) + (j : ℝ))
    (hC1 : C1 = Real.sqrt 3 * (j : ℝ)) :
    Free (point (C0 + Real.cos θ) (C1 + Real.sin θ)) := by
  subst hC0 hC1
  intro i' j'
  have hd := dist_sq (point (2 * (i : ℝ) + (j : ℝ) + Real.cos θ)
    (Real.sqrt 3 * (j : ℝ) + Real.sin θ)) (center i' j')
  have e0 : (center i' j') 0 = 2 * (i' : ℝ) + (j' : ℝ) := by simp [center]
  have e1 : (center i' j') 1 = Real.sqrt 3 * (j' : ℝ) := by simp [center]
  rw [e0, e1, point_zero, point_one] at hd
  have hcs := Real.sin_sq_add_cos_sq θ
  have h3 := sqrt3_sq
  have hd0 : 0 ≤ dist (point (2 * (i : ℝ) + (j : ℝ) + Real.cos θ)
    (Real.sqrt 3 * (j : ℝ) + Real.sin θ)) (center i' j') := dist_nonneg
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * ((i : ℝ) - i') + ((j : ℝ) - j') := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.sqrt 3 * ((j : ℝ) - j') := ⟨_, rfl⟩
  have hd' : dist (point (2 * (i : ℝ) + (j : ℝ) + Real.cos θ)
      (Real.sqrt 3 * (j : ℝ) + Real.sin θ)) (center i' j') ^ 2
      = (A + Real.cos θ) ^ 2 + (B + Real.sin θ) ^ 2 := by
    rw [hd, hA, hB]; ring
  have hge : 1 ≤ (A + Real.cos θ) ^ 2 + (B + Real.sin θ) ^ 2 := by
    by_cases hmn : i - i' = 0 ∧ j - j' = 0
    · have hi : (i : ℝ) - i' = 0 := by exact_mod_cast hmn.1
      have hj : (j : ℝ) - j' = 0 := by exact_mod_cast hmn.2
      have hA0 : A = 0 := by rw [hA, hi, hj]; ring
      have hB0 : B = 0 := by rw [hB, hj]; ring
      rw [hA0, hB0, zero_add, zero_add]
      linarith
    · have hN := int_lattice (i - i') (j - j') hmn
      have hN' : (4 : ℝ) ≤ (2 * ((i : ℝ) - i') + ((j : ℝ) - j')) ^ 2 + 3 * ((j : ℝ) - j') ^ 2 := by
        exact_mod_cast hN
      obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = A ^ 2 + B ^ 2 := ⟨_, rfl⟩
      obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = A * Real.cos θ + B * Real.sin θ := ⟨_, rfl⟩
      have hNAB : 4 ≤ N := by
        have e : N = (2 * ((i : ℝ) - i') + ((j : ℝ) - j')) ^ 2 + 3 * ((j : ℝ) - j') ^ 2 := by
          rw [hNdef, hA, hB]; linear_combination ((j : ℝ) - j') ^ 2 * h3
        rw [e]; exact hN'
      have hX : X ^ 2 ≤ N := by
        have e : X ^ 2 + (A * Real.sin θ - B * Real.cos θ) ^ 2 = N := by
          rw [hXdef, hNdef]; linear_combination (A ^ 2 + B ^ 2) * hcs
        linarith [sq_nonneg (A * Real.sin θ - B * Real.cos θ)]
      have expand : (A + Real.cos θ) ^ 2 + (B + Real.sin θ) ^ 2 = N + 2 * X + 1 := by
        rw [hNdef, hXdef]; linear_combination hcs
      rw [expand]
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [mul_pos (by linarith : 0 < -2 * X - N) (by linarith : 0 < -2 * X + N),
        mul_nonneg (by linarith : 0 ≤ N) (by linarith : 0 ≤ N - 4)]
  rw [← hd'] at hge
  by_contra hcon
  rw [not_le] at hcon
  nlinarith

lemma arc_dist (C0 C1 u v : ℝ) :
    dist (point (C0 + Real.cos u) (C1 + Real.sin u)) (point (C0 + Real.cos v) (C1 + Real.sin v))
      ≤ |u - v| := by
  have h := dist_sq (point (C0 + Real.cos u) (C1 + Real.sin u))
    (point (C0 + Real.cos v) (C1 + Real.sin v))
  rw [point_zero, point_one, point_zero, point_one] at h
  have hc := Real.one_sub_sq_div_two_le_cos (x := u - v)
  rw [Real.cos_sub] at hc
  have h1 := Real.sin_sq_add_cos_sq u
  have h2 := Real.sin_sq_add_cos_sq v
  have hd0 : 0 ≤ dist (point (C0 + Real.cos u) (C1 + Real.sin u))
    (point (C0 + Real.cos v) (C1 + Real.sin v)) := dist_nonneg
  have habs := sq_abs (u - v)
  have habs0 := abs_nonneg (u - v)
  by_contra hcon
  rw [not_le] at hcon
  nlinarith

lemma arc_var (C0 C1 θ0 ω s t : ℝ) :
    eVariationOn (fun r : ℝ => point (C0 + Real.cos (θ0 + ω * r)) (C1 + Real.sin (θ0 + ω * r)))
      (Set.Icc s t) ≤ ENNReal.ofReal (|ω| * (t - s)) := by
  have hL : LipschitzWith (Real.nnabs ω)
      (fun r : ℝ => point (C0 + Real.cos (θ0 + ω * r)) (C1 + Real.sin (θ0 + ω * r))) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    refine le_trans (arc_dist C0 C1 _ _) ?_
    rw [Real.coe_nnabs, Real.dist_eq, ← abs_mul]
    apply le_of_eq
    congr 1
    ring
  have h1 := (hL.lipschitzOnWith (s := Set.univ)).comp_eVariationOn_le (g := fun r : ℝ => r)
    (s := Set.Icc s t) (fun _ _ => Set.mem_univ _)
  have hm : MonotoneOn (fun r : ℝ => r) Set.univ := fun _ _ _ _ hab => hab
  have h2 := hm.eVariationOn_eq (a := s) (b := t) (Set.mem_univ _) (Set.mem_univ _)
  rw [Set.univ_inter] at h2
  rw [h2] at h1
  refine le_trans h1 (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (abs_nonneg ω)]
  congr 1
  rw [← Real.coe_nnabs, ENNReal.ofReal_coe_nnreal]

lemma arc_cont (C0 C1 θ0 ω : ℝ) :
    Continuous (fun r : ℝ => point (C0 + Real.cos (θ0 + ω * r)) (C1 + Real.sin (θ0 + ω * r))) := by
  have hL : LipschitzWith (Real.nnabs ω)
      (fun r : ℝ => point (C0 + Real.cos (θ0 + ω * r)) (C1 + Real.sin (θ0 + ω * r))) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    refine le_trans (arc_dist C0 C1 _ _) ?_
    rw [Real.coe_nnabs, Real.dist_eq, ← abs_mul]
    apply le_of_eq
    congr 1
    ring
  exact hL.continuous

lemma path_exists (ε : ℝ) (hε0 : 0 ≤ ε) (hcε : Real.cos ε = 15 / 17) (hsε : Real.sin ε = 8 / 17) :
    ∃ f : ℝ → Point,
      AllowedPath (point (-15 / 17) (-8 / 17)) (point (5 / 2) (Real.sqrt 3 / 2)) f ∧
      pathLength f ≤ ENNReal.ofReal (4 * Real.pi / 3 + ε) := by
  obtain ⟨A1, hA1⟩ : ∃ A1 : ℝ → Point, ∀ r, A1 r =
      point (0 + Real.cos (Real.pi + ε + (-(2 * Real.pi + 3 * ε)) * r))
        (0 + Real.sin (Real.pi + ε + (-(2 * Real.pi + 3 * ε)) * r)) := ⟨_, fun _ => rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2 : ℝ → Point, ∀ r, A2 r =
      point (1 + Real.cos (Real.pi + Real.pi * r))
        (Real.sqrt 3 + Real.sin (Real.pi + Real.pi * r)) := ⟨_, fun _ => rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A3 : ℝ → Point, ∀ r, A3 r =
      point (2 + Real.cos (4 * Real.pi / 3 + (-Real.pi) * r))
        (0 + Real.sin (4 * Real.pi / 3 + (-Real.pi) * r)) := ⟨_, fun _ => rfl⟩
  have hc1 : Continuous A1 := by
    rw [funext hA1]; exact arc_cont _ _ _ _
  have hc2 : Continuous A2 := by
    rw [funext hA2]; exact arc_cont _ _ _ _
  have hc3 : Continuous A3 := by
    rw [funext hA3]; exact arc_cont _ _ _ _
  have j12 : A1 (1 / 3) = A2 (1 / 3) := by
    rw [hA1, hA2]
    have e1 : Real.pi + ε + (-(2 * Real.pi + 3 * ε)) * (1 / 3) = Real.pi / 3 := by ring
    have e2 : Real.pi + Real.pi * (1 / 3) = Real.pi / 3 + Real.pi := by ring
    rw [e1, e2, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    congr 1 <;> ring
  have j23 : A2 (2 / 3) = A3 (2 / 3) := by
    rw [hA2, hA3]
    have e1 : Real.pi + Real.pi * (2 / 3) = 2 * Real.pi - Real.pi / 3 := by ring
    have e2 : 4 * Real.pi / 3 + (-Real.pi) * (2 / 3) = Real.pi - Real.pi / 3 := by ring
    rw [e1, e2, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    congr 1 <;> ring
  obtain ⟨F, hF⟩ : ∃ F : ℝ → Point, ∀ t, F t =
      if t ≤ 1 / 3 then A1 t else if t ≤ 2 / 3 then A2 t else A3 t := ⟨_, fun _ => rfl⟩
  have hF1 : ∀ t, t ≤ 1 / 3 → F t = A1 t := fun t ht => by rw [hF, if_pos ht]
  have hF2 : ∀ t, 1 / 3 ≤ t → t ≤ 2 / 3 → F t = A2 t := fun t ht ht' => by
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h, hF1 _ le_rfl, j12]
    · rw [hF, if_neg (not_le.mpr h), if_pos ht']
  have hF3 : ∀ t, 2 / 3 ≤ t → F t = A3 t := fun t ht => by
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h, hF2 _ (by norm_num) le_rfl, j23]
    · rw [hF, if_neg (not_le.mpr (by linarith)), if_neg (not_le.mpr h)]
  refine ⟨F, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply Continuous.continuousOn
    rw [funext hF]
    refine Continuous.if_le hc1 (Continuous.if_le hc2 hc3 continuous_id continuous_const ?_)
      continuous_id continuous_const ?_
    · intro x hx
      rw [hx]; exact j23
    · intro x hx
      rw [hx, if_pos (by norm_num)]; exact j12
  · rw [hF1 0 (by norm_num), hA1]
    have e1 : Real.pi + ε + (-(2 * Real.pi + 3 * ε)) * 0 = ε + Real.pi := by ring
    rw [e1, Real.cos_add_pi, Real.sin_add_pi, hcε, hsε]
    congr 1 <;> norm_num
  · rw [hF3 1 (by norm_num), hA3]
    have e1 : 4 * Real.pi / 3 + (-Real.pi) * 1 = Real.pi / 3 := by ring
    rw [e1, Real.cos_pi_div_three, Real.sin_pi_div_three]
    congr 1 <;> norm_num
  · intro t ht
    by_cases h1 : t ≤ 1 / 3
    · rw [hF1 t h1, hA1]
      exact free_circle 0 0 0 0 _ (by norm_num) (by norm_num)
    · rw [not_le] at h1
      by_cases h2 : t ≤ 2 / 3
      · rw [hF2 t h1.le h2, hA2]
        exact free_circle 0 1 1 (Real.sqrt 3) _ (by norm_num) (by norm_num)
      · rw [not_le] at h2
        rw [hF3 t h2.le, hA3]
        exact free_circle 1 0 2 0 _ (by norm_num) (by norm_num)
  · unfold pathLength interval
    have hpi := Real.pi_pos
    have b1 : eVariationOn F (Set.Icc 0 (1 / 3)) ≤ ENNReal.ofReal ((2 * Real.pi + 3 * ε) / 3) := by
      have e : eVariationOn F (Set.Icc 0 (1 / 3)) = eVariationOn A1 (Set.Icc 0 (1 / 3)) :=
        eVariationOn.eq_of_eqOn (fun t ht => hF1 t ht.2)
      rw [e, funext hA1]
      refine le_trans (arc_var _ _ _ _ _ _) (le_of_eq ?_)
      congr 1
      rw [abs_neg, abs_of_nonneg (by positivity)]
      ring
    have b2 : eVariationOn F (Set.Icc (1 / 3) (2 / 3)) ≤ ENNReal.ofReal (Real.pi / 3) := by
      have e : eVariationOn F (Set.Icc (1 / 3) (2 / 3)) = eVariationOn A2 (Set.Icc (1 / 3) (2 / 3)) :=
        eVariationOn.eq_of_eqOn (fun t ht => hF2 t ht.1 ht.2)
      rw [e, funext hA2]
      refine le_trans (arc_var _ _ _ _ _ _) (le_of_eq ?_)
      congr 1
      rw [abs_of_nonneg hpi.le]
      ring
    have b3 : eVariationOn F (Set.Icc (2 / 3) 1) ≤ ENNReal.ofReal (Real.pi / 3) := by
      have e : eVariationOn F (Set.Icc (2 / 3) 1) = eVariationOn A3 (Set.Icc (2 / 3) 1) :=
        eVariationOn.eq_of_eqOn (fun t ht => hF3 t ht.1)
      rw [e, funext hA3]
      refine le_trans (arc_var _ _ _ _ _ _) (le_of_eq ?_)
      congr 1
      rw [abs_neg, abs_of_nonneg hpi.le]
      ring
    have s1 := eVariationOn.Icc_add_Icc F (s := Set.univ) (a := 0) (b := 1 / 3) (c := 1)
      (by norm_num) (by norm_num) (Set.mem_univ _)
    have s2 := eVariationOn.Icc_add_Icc F (s := Set.univ) (a := 1 / 3) (b := 2 / 3) (c := 1)
      (by norm_num) (by norm_num) (Set.mem_univ _)
    simp only [Set.univ_inter] at s1 s2
    rw [← s1, ← s2]
    calc eVariationOn F (Set.Icc 0 (1 / 3)) +
          (eVariationOn F (Set.Icc (1 / 3) (2 / 3)) + eVariationOn F (Set.Icc (2 / 3) 1))
        ≤ ENNReal.ofReal ((2 * Real.pi + 3 * ε) / 3) +
          (ENNReal.ofReal (Real.pi / 3) + ENNReal.ofReal (Real.pi / 3)) :=
          add_le_add b1 (add_le_add b2 b3)
      _ = ENNReal.ofReal ((2 * Real.pi + 3 * ε) / 3 + (Real.pi / 3 + Real.pi / 3)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal (4 * Real.pi / 3 + ε) := by
          congr 1; ring

lemma reversal (g : ℝ → Point) (h : Adm g 0 1) (hs0 : g 0 0 = -15 / 17) (hs1 : g 0 1 = -8 / 17)
    (r1 : ℝ) (hr1 : r1 ∈ Set.Icc (0 : ℝ) 1) (hk0 : g r1 0 = -1) (hk1 : g r1 1 = 0) :
    ∃ s ∈ interval, ∃ t ∈ interval, s < t ∧
      projection (point (-15 / 17) (-8 / 17)) (point (5 / 2) (Real.sqrt 3 / 2)) (g t) <
      projection (point (-15 / 17) (-8 / 17)) (point (5 / 2) (Real.sqrt 3 / 2)) (g s) := by
  by_contra hno
  have hmono : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s < t →
      (5 / 2 - -15 / 17) * (g s 0 - -15 / 17) + (Real.sqrt 3 / 2 - -8 / 17) * (g s 1 - -8 / 17) ≤
      (5 / 2 - -15 / 17) * (g t 0 - -15 / 17) + (Real.sqrt 3 / 2 - -8 / 17) * (g t 1 - -8 / 17) := by
    intro s hs t ht hst
    by_contra hc
    rw [not_le] at hc
    apply hno
    refine ⟨s, hs, t, ht, hst, ?_⟩
    unfold projection
    rw [point_zero, point_one, point_zero, point_one]
    exact hc
  have hlo := sqrt3_lo
  have hhi := sqrt3_hi
  obtain ⟨r, hr, hcr⟩ := (h.sub le_rfl hr1.1 hr1.2).cross 0 1 (-9 / 25)
    (by rw [hs0, hs1]; norm_num) (by rw [hk0, hk1]; norm_num)
  have hy : g r 1 = -9 / 25 := by linarith
  have hr0 : 0 < r := by
    rcases eq_or_lt_of_le hr.1 with h0 | h0
    · rw [← h0, hs1] at hy; norm_num at hy
    · exact h0
  have hrr1 : r < r1 := by
    rcases eq_or_lt_of_le hr.2 with h0 | h0
    · rw [h0, hk1] at hy; norm_num at hy
    · exact h0
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, le_trans hr.2 hr1.2⟩
  have m1 := hmono 0 (Set.left_mem_Icc.mpr zero_le_one) r hrI hr0
  have m2 := hmono r hrI r1 hr1 hrr1
  rw [hs0, hs1, hy] at m1
  rw [hy, hk0, hk1] at m2
  have hfree := free_sq (g r) (h.2.2 r hrI) 0 0
  rw [hy] at hfree
  push_cast at hfree
  have hxlo : -9261 / 10000 ≤ g r 0 := by nlinarith
  have hxhi : g r 0 ≤ -857 / 1000 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hxlo) (sub_nonneg.mpr hxhi)]

end OMA.P152746

open OMA.P152746

theorem OMA.solution : type_of% @OMA.S_mo_152746.main := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Real.arcsin (8 / 17) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; exact Real.arcsin_nonneg.mpr (by norm_num)
  have hpi := Real.pi_pos
  have hε6 : ε < Real.pi / 6 := by
    rw [hε, Real.arcsin_lt_iff_lt_sin ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩, Real.sin_pi_div_six]
    norm_num
  have hsε : Real.sin ε = 8 / 17 := by
    rw [hε]; exact Real.sin_arcsin (by norm_num) (by norm_num)
  have hcε : Real.cos ε = 15 / 17 := by
    rw [hε, Real.cos_arcsin, show (1 : ℝ) - (8 / 17) ^ 2 = (15 / 17) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  obtain ⟨f, hf, hfL⟩ := path_exists ε hε0 hcε hsε
  have hL0 : 0 ≤ 4 * Real.pi / 3 + ε := by positivity
  have hlow : ∀ g : ℝ → Point,
      AllowedPath (point (-15 / 17) (-8 / 17)) (point (5 / 2) (Real.sqrt 3 / 2)) g →
      (∃ r ∈ Set.Icc (0 : ℝ) 1, g r 0 = -1 ∧ g r 1 = 0 ∧ LB g 0 1 (4 * Real.pi / 3 + ε)) ∨
      (∃ L' : ℝ, 4 * Real.pi / 3 + ε < L' ∧ LB g 0 1 L') := by
    intro g hg
    exact T1 g ⟨zero_le_one, hg.1, hg.2.2.2⟩ ε hε0 hε6 hcε
      (by rw [hg.2.1, point_zero]) (by rw [hg.2.1, point_one])
      (by rw [hg.2.2.1, point_zero]) (by rw [hg.2.2.1, point_one])
  refine ⟨point (-15 / 17) (-8 / 17), point (5 / 2) (Real.sqrt 3 / 2), ?_,
    ⟨f, hf, lt_of_le_of_lt hfL ENNReal.ofReal_lt_top, fun g hg => ?_⟩, fun g hg => ?_⟩
  · intro hab
    have h0 := congrArg (fun p : OMA.S_mo_152746.Point => p 0) hab
    simp only [point_zero] at h0
    norm_num at h0
  · rcases hlow g hg with ⟨r, hr, _, _, hLB⟩ | ⟨L', hL', hLB⟩
    · exact le_trans hfL hLB
    · exact le_trans hfL (hLB.mono hL'.le)
  · have hgA := hg.1
    rcases hlow g hgA with ⟨r, hr, h0, h1, _⟩ | ⟨L', hL', hLB⟩
    · exact reversal g ⟨zero_le_one, hgA.1, hgA.2.2.2⟩
        (by rw [hgA.2.1, point_zero]) (by rw [hgA.2.1, point_one]) r hr h0 h1
    · exfalso
      have h2 : OMA.S_mo_152746.pathLength g ≤ OMA.S_mo_152746.pathLength f := hg.2.2 f hf
      have h3 : ENNReal.ofReal L' ≤ ENNReal.ofReal (4 * Real.pi / 3 + ε) :=
        le_trans hLB (le_trans h2 hfL)
      rw [ENNReal.ofReal_le_ofReal_iff hL0] at h3
      linarith
