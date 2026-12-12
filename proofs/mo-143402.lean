import OMAStatements.S_mo_143402

/-!
The discussion at https://math.stackexchange.com/a/517366 suggests a
high-degree polynomial obstruction. Here the primal gauge itself is an
explicit radical expression. A corner of its unit ball has a support
value that directly recovers a non-radical quintic root. For the Galois
argument we follow the strategy of Thomas Browning's Mathlib
Archive/Wiedijk100Theorems/AbelRuffini.lean (Apache 2.0), with a different
polynomial and root calculation.
-/

namespace OMA.S_mo_143402

open Set Polynomial Polynomial.Gal

noncomputable def quint (R : Type) [CommRing R] : R[X] :=
  X ^ 5 + C 2 * X ^ 4 - C 24 * X ^ 3 + C 144 * X ^ 2 - C 432 * X + C 230

theorem degree_quint (R : Type) [CommRing R] [Nontrivial R] :
    (quint R).degree = 5 := by
  unfold quint
  compute_degree!

theorem nat_quint (R : Type) [CommRing R] [Nontrivial R] : (quint R).natDegree = 5 :=
  natDegree_eq_of_degree_eq_some (degree_quint R)

theorem monic_quint (R : Type) [CommRing R] [Nontrivial R] : (quint R).Monic := by
  rw [Monic, leadingCoeff, nat_quint]
  simp [quint, coeff_X_pow]

theorem irred_quint : Irreducible (quint ℚ) := by
  have hmap : (quint ℤ).map (Int.castRingHom ℚ) = quint ℚ := by simp [quint, map_ofNat]
  rw [← hmap, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (Monic.isPrimitive (monic_quint ℤ))]
  apply irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
  · rw [Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0), Int.prime_iff_natAbs_prime]
    decide
  · rw [(monic_quint ℤ).leadingCoeff, Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [degree_quint] at hn
    norm_cast at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [quint, coeff_X_pow, coeff_X]
  · rw [degree_quint]
    decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [quint, coeff_X_pow]
  · exact (monic_quint ℤ).isPrimitive

/-- There are at most two real critical points, hence at most three real roots. -/
theorem upper_roots : Fintype.card ((quint ℚ).rootSet ℝ) ≤ 3 := by
  classical
  have sub : ((quint ℚ).derivative).rootSet ℝ ⊆ (↑({-6, 2} : Finset ℝ) : Set ℝ) := by
    intro t ht
    have hz := (mem_rootSet.mp ht).2
    have he : (t + 6) * (t - 2) * (5 * t ^ 2 - 12 * t + 36) = 0 := by
      rw [← hz]
      norm_num [quint, derivative_X_pow, derivative_C_mul]
      ring
    have hp : 0 < 5 * t ^ 2 - 12 * t + 36 := by nlinarith [sq_nonneg (5 * t - 6)]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp.ne') with a | b
    · left; linarith
    · right; linarith
  have hcard := Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ sub)
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_insert_of_notMem
    (show (-6 : ℝ) ∉ ({2} : Finset ℝ) by simp; norm_num), Finset.card_singleton] at hcard
  exact (card_rootSet_le_derivative _).trans (Nat.succ_le_succ hcard)

theorem real_eval (t : ℝ) :
    aeval t (quint ℚ) = t ^ 5 + 2 * t ^ 4 - 24 * t ^ 3 + 144 * t ^ 2 - 432 * t + 230 := by
  norm_num [quint]

theorem real_root_pair :
    ∃ u t : ℝ, u < 3 ∧ 3 < t ∧ t ≤ 4 ∧ aeval u (quint ℚ) = 0 ∧ aeval t (quint ℚ) = 0 := by
  have hc : ∀ s : Set ℝ, ContinuousOn (fun x : ℝ => aeval x (quint ℚ)) s :=
    fun _ => (quint ℚ).continuousOn_aeval
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 3 by norm_num)
    (hc _) (show 0 ∈ Icc (aeval (3 : ℝ) (quint ℚ)) (aeval (0 : ℝ) (quint ℚ)) by
      norm_num [real_eval])
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (show (3 : ℝ) ≤ 4 by norm_num)
    (hc _) (show 0 ∈ Icc (aeval (3 : ℝ) (quint ℚ)) (aeval (4 : ℝ) (quint ℚ)) by
      norm_num [real_eval])
  have hn : aeval (3 : ℝ) (quint ℚ) ≠ 0 := by norm_num [real_eval]
  exact ⟨u, t, lt_of_le_of_ne hu.2 (by intro h; subst u; contradiction),
    lt_of_le_of_ne ht.1 (by intro h; subst t; contradiction), ht.2, hu', ht'⟩

theorem lower_roots : 2 ≤ Fintype.card ((quint ℚ).rootSet ℝ) := by
  classical
  obtain ⟨u, t, hu, ht, _, hf, hg⟩ := real_root_pair
  have sub : (↑({u, t} : Finset ℝ) : Set ℝ) ⊆ (quint ℚ).rootSet ℝ := by
    simp [Set.insert_subset, mem_rootSet_of_ne (monic_quint ℚ).ne_zero, hf, hg]
  have hcard := Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ sub)
  simpa only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_singleton,
    Finset.card_insert_of_notMem (show u ∉ ({t} : Finset ℝ) by simp [(hu.trans ht).ne])] using hcard

theorem quint_obstruction {t : ℝ} (ht : aeval t (quint ℚ) = 0) :
    (t : ℂ) ∉ solvableByRad ℚ ℂ := by
  have hs : Fact ((quint ℚ).map (algebraMap ℚ ℂ)).Splits := splits_ℚ_ℂ
  have hsize : Fintype.card ((quint ℚ).rootSet ℂ) = 5 :=
    (card_rootSet_eq_natDegree irred_quint.separable hs.out).trans (nat_quint ℚ)
  have hgal : Function.Bijective (galActionHom (quint ℚ) ℂ) := by
    apply galActionHom_bijective_of_prime_degree' irred_quint
    · rw [nat_quint]; decide
    · have := upper_roots
      omega
    · have := lower_roots
      omega
  have he : aeval (t : ℂ) (quint ℚ) = 0 := by
    rw [real_eval] at ht
    norm_num [quint]
    exact_mod_cast ht
  intro h
  have := isSolvable_gal_of_irreducible h irred_quint he
  refine Equiv.Perm.not_isSolvable _ (le_of_eq ?_) (Group.isSolvable_of_surjective hgal.2)
  rw_mod_cast [Cardinal.mk_fintype, hsize]

noncomputable def gauge (x : Plane) : ℝ :=
  ((|x.1| ^ 5 + 16 * |x.2| ^ 5) / 4326) ^ ((1 : ℝ) / 5)

theorem gauge_nonneg (x : Plane) : 0 ≤ gauge x := by unfold gauge; positivity

theorem gauge_pow (x : Plane) :
    gauge x ^ 5 = (|x.1| ^ 5 + 16 * |x.2| ^ 5) / 4326 := by
  unfold gauge
  simpa only [Nat.cast_ofNat, one_div] using Real.rpow_inv_natCast_pow
    (show 0 ≤ (|x.1| ^ 5 + 16 * |x.2| ^ 5) / 4326 by positivity) (show 5 ≠ (0 : ℕ) by decide)

theorem norm_nonnegative (x : Plane) : 0 ≤ exampleNorm x :=
  (gauge_nonneg x).trans (le_max_right _ _)

theorem norm_zero (x : Plane) : exampleNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hg := le_antisymm (show gauge x ≤ 0 from (le_max_right _ _).trans_eq h)
      (gauge_nonneg x)
    have hp := gauge_pow x
    rw [hg] at hp
    have ha : 0 ≤ |x.1| ^ 5 := by positivity
    have hb : 0 ≤ |x.2| ^ 5 := by positivity
    have hu : |x.1| ^ 5 = 0 := by linarith
    have hv : |x.2| ^ 5 = 0 := by linarith
    exact Prod.ext (by simpa using hu) (by simpa using hv)
  · rintro rfl
    norm_num [exampleNorm, Real.zero_rpow]

theorem norm_scale (a : ℝ) (x : Plane) : exampleNorm (a • x) = |a| * exampleNorm x := by
  have hg : gauge (a • x) = |a| * gauge x := by
    apply (pow_left_inj₀ (gauge_nonneg _) (mul_nonneg (abs_nonneg _) (gauge_nonneg _))
      (show 5 ≠ (0 : ℕ) by decide)).mp
    rw [gauge_pow, mul_pow, gauge_pow]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
    ring
  change max _ (gauge (a • x)) = |a| * max _ (gauge x)
  rw [hg, mul_max_of_nonneg _ _ (abs_nonneg a)]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_add, abs_mul, mul_div_assoc]

theorem unit_iff (x : Plane) : exampleNorm x ≤ 1 ↔
    |x.1 + x.2| ≤ 6 ∧ |x.1| ^ 5 + 16 * |x.2| ^ 5 ≤ 4326 := by
  change max _ (gauge x) ≤ 1 ↔ _
  rw [max_le_iff, ← pow_le_pow_iff_left₀ (gauge_nonneg x) zero_le_one
    (show 5 ≠ (0 : ℕ) by decide), gauge_pow, one_pow]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem weighted_abs (x y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a * x + b * y| ≤ a * |x| + b * |y| := by
  simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x) (b * y)

theorem weighted_pow (x y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    |a * x + b * y| ^ 5 ≤ a * |x| ^ 5 + b * |y| ^ 5 := by
  refine (pow_le_pow_left₀ (abs_nonneg _) (weighted_abs x y ha hb) 5).trans ?_
  exact (convexOn_pow (𝕜 := ℝ) 5).2 (abs_nonneg x) (abs_nonneg y) ha hb hab

theorem unit_convex {x y : Plane} (hx : exampleNorm x ≤ 1) (hy : exampleNorm y ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    exampleNorm (a • x + b • y) ≤ 1 := by
  obtain ⟨hx1, hx2⟩ := (unit_iff _).mp hx
  obtain ⟨hy1, hy2⟩ := (unit_iff _).mp hy
  rw [unit_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor
  · rw [show a * x.1 + b * y.1 + (a * x.2 + b * y.2) =
      a * (x.1 + x.2) + b * (y.1 + y.2) by ring]
    refine (weighted_abs _ _ ha hb).trans ?_
    linarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]
  · linarith [weighted_pow x.1 y.1 ha hb hab, weighted_pow x.2 y.2 ha hb hab,
      mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]

theorem triangle_norm (x y : Plane) : exampleNorm (x + y) ≤ exampleNorm x + exampleNorm y := by
  by_cases hx : x = 0
  · simp [hx, (norm_zero 0).mpr rfl]
  by_cases hy : y = 0
  · simp [hy, (norm_zero 0).mpr rfl]
  let a := exampleNorm x
  let b := exampleNorm y
  have ha : 0 < a := lt_of_le_of_ne (norm_nonnegative _) (Ne.symm (mt (norm_zero x).mp hx))
  have hb : 0 < b := lt_of_le_of_ne (norm_nonnegative _) (Ne.symm (mt (norm_zero y).mp hy))
  have hab := add_pos ha hb
  have h1 : exampleNorm (a⁻¹ • x) ≤ 1 := by
    rw [norm_scale, abs_of_pos (inv_pos.mpr ha)]
    exact (inv_mul_cancel₀ ha.ne').le
  have h2 : exampleNorm (b⁻¹ • y) ≤ 1 := by
    rw [norm_scale, abs_of_pos (inv_pos.mpr hb)]
    exact (inv_mul_cancel₀ hb.ne').le
  have he := unit_convex h1 h2 (div_pos ha hab).le (div_pos hb hab).le
    (by rw [← add_div, div_self hab.ne'])
  rw [smul_smul, smul_smul, show a / (a + b) * a⁻¹ = (a + b)⁻¹ by field_simp,
    show b / (a + b) * b⁻¹ = (a + b)⁻¹ by field_simp, ← smul_add, norm_scale,
    abs_of_pos (inv_pos.mpr hab), inv_mul_le_iff₀ hab, mul_one] at he
  exact he

theorem tangent5 (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    5 * u ^ 4 * x ≤ |x| ^ 5 + 4 * u ^ 5 := by
  have h : 0 ≤ (|x| - u)^2 * (|x|^3 + 2*u*|x|^2 + 3*u^2*|x| + 4*u^3) := by
    positivity
  calc
    _ ≤ 5 * u ^ 4 * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) (by positivity)
    _ ≤ _ := by linarith

/-- On the strip, only y > t needs the curved part of the boundary.
There the tangent at (u,t) bounds the linear objective. -/
theorem support_bound {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (hs : u + t = 6)
    (hc : u ^ 5 + 16 * t ^ 5 = 4326) {x y : ℝ} (hs' : x + y ≤ 6)
    (hc' : |x| ^ 5 + 16 * |y| ^ 5 ≤ 4326) : x + 2 * y ≤ 6 + t := by
  by_cases h : y ≤ t
  · linarith
  have hp : 0 < t := by linarith
  have hh : 0 < 80 * t ^ 4 - 10 * u ^ 4 := by
    linarith [pow_le_pow_left₀ hu hut 4, pow_pos hp 4]
  by_contra! hxy
  have hd : 0 ≤ 5 * u ^ 4 * (x + 2 * y - (6 + t)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hxy.le)
  have he : 0 < (80 * t ^ 4 - 10 * u ^ 4) * (y - t) :=
    mul_pos hh (sub_pos.mpr (not_le.mp h))
  have ha := tangent5 x hu
  have hb := tangent5 y hp.le
  linarith only [ha, hb, hc, hc', hd, he, congrArg (fun s => 5 * u ^ 4 * s) hs]

theorem value_at_corner {t : ℝ} (ht : 3 < t) (ht' : t ≤ 4)
    (h : aeval t (quint ℚ) = 0) : dual exampleNorm (1, 2) = 6 + t := by
  let u := 6 - t
  have hu : 0 ≤ u := by unfold u; linarith
  have hut : u ≤ t := by unfold u; linarith
  have hs : u + t = 6 := by unfold u; ring
  have hc : u ^ 5 + 16 * t ^ 5 = 4326 := by
    rw [real_eval] at h
    unfold u
    linarith
  have hz : exampleNorm (u, t) ≤ 1 := by
    rw [unit_iff]
    change |u + t| ≤ 6 ∧ |u| ^ 5 + 16 * |t| ^ 5 ≤ 4326
    rw [hs, abs_of_nonneg hu, abs_of_pos (show 0 < t by linarith), hc]
    norm_num
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨(u,t), hz, ?_⟩
    change 6 + t = |1 * u + 2 * t|
    rw [abs_of_pos (by linarith : 0 < 1 * u + 2 * t)]
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := (unit_iff x).mp hx
    change |1 * x.1 + 2 * x.2| ≤ 6 + t
    rw [one_mul]
    have hf := support_bound hu hut hs hc ((le_abs_self _).trans h1) h2
    have hg := support_bound hu hut hs hc (x := -x.1) (y := -x.2)
      (by linarith [(abs_le.mp h1).1]) (by simpa only [abs_neg] using h2)
    exact abs_le.mpr ⟨by linarith, hf⟩

theorem primal_radical : Radical exampleNorm := by
  have six : Radical (fun _ => 6) := by simpa using Radical.rational 6
  have sixteen : Radical (fun _ => 16) := by simpa using Radical.rational 16
  have big : Radical (fun _ => 4326) := by simpa using Radical.rational 4326
  have hg : Radical gauge :=
    Radical.root 5 (by decide)
      (.div (.add (.power 5 (.absolute .first)) (.mul sixteen (.power 5 (.absolute .second)))) big)
      gauge_pow
  exact .maximum (.div (.absolute (.add .first .second)) six) hg

theorem eval_radical {f : Plane → ℝ} (h : Radical f) :
    (f (1, 2) : ℂ) ∈ solvableByRad ℚ ℂ := by
  let K := solvableByRad ℚ ℂ
  induction h with
  | first => simp
  | second => simp
  | rational q => simp
  | add _ _ ih ik => rw [Complex.ofReal_add]; exact K.add_mem ih ik
  | sub _ _ ih ik => rw [Complex.ofReal_sub]; exact K.sub_mem ih ik
  | mul _ _ ih ik => rw [Complex.ofReal_mul]; exact K.mul_mem ih ik
  | div _ _ ih ik => rw [Complex.ofReal_div]; exact K.div_mem ih ik
  | power n _ ih => rw [Complex.ofReal_pow]; exact K.pow_mem ih n
  | @absolute f _ ih =>
    dsimp only
    rcases le_total 0 (f (1, 2)) with ha | ha
    · rwa [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha, Complex.ofReal_neg]
      exact K.neg_mem ih
  | @maximum f g _ _ ih ik =>
    dsimp only
    rcases le_total (f (1, 2)) (g (1, 2)) with ha | ha
    · rwa [max_eq_right ha]
    · rwa [max_eq_left ha]
  | root n hn _ he ih =>
    apply solvableByRad.rad_mem hn
    rw [← Complex.ofReal_pow, he]
    exact ih

theorem dual_obstruction : (dual exampleNorm (1, 2) : ℂ) ∉ solvableByRad ℚ ℂ := by
  obtain ⟨_, t, _, ht, ht', _, he⟩ := real_root_pair
  rw [value_at_corner ht ht' he, Complex.ofReal_add]
  intro h
  have h6 : ((6 : ℝ) : ℂ) ∈ solvableByRad ℚ ℂ := by
    simp
  exact quint_obstruction he (by simpa using (solvableByRad ℚ ℂ).sub_mem h h6)

end OMA.S_mo_143402

open OMA.S_mo_143402

theorem OMA.solution : type_of% @OMA.S_mo_143402.main := by
  exact ⟨⟨norm_nonnegative, norm_zero, norm_scale, triangle_norm⟩, primal_radical,
    dual_obstruction, fun h => dual_obstruction (eval_radical h)⟩
