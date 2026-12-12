import OMAStatements.S_mo_414581

namespace OMA.S_mo_414581

open Filter Metric Topology Set

variable {D : Type} [MetricSpace D] {e p : D} {G : D → D → ℝ} {B : ℝ}

lemma unit_value {u : D → ℝ} (h : UnitLip e u) (x : D) : |u x| ≤ dist x e := by
  simpa [h.1] using h.2 x e

lemma term_bound {u v : D → ℝ} {a : ℝ} (ha : 0 ≤ a) (hu : UnitLip e u)
    (hv : UnitLip e v) (x y : D) :
    |a * u x * v y| ≤ a * dist x e * dist y e := by
  rw [abs_mul, abs_mul, abs_of_nonneg ha]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (unit_value hu x) ha)
    (unit_value hv y) (abs_nonneg _) (by positivity)

lemma tests_of_projective (h : Projective e G B) : FiniteTests e G B := by
  obtain ⟨a,u,v,ha,hs,hB,hu,hv,hG⟩ := h
  refine ⟨a,ha,hs,hB,fun F N _ => ⟨u,v,?_,?_⟩⟩
  · exact fun n _ => ⟨(hu n).1,(hv n).1,fun x _ y _ => ⟨(hu n).2 x y,(hv n).2 x y⟩⟩
  intro x _ y _ m _
  refine le_of_tendsto_of_tendsto ((hG x y).tendsto_sum_nat.sub_const _).abs
    (((hs.hasSum.tendsto_sum_nat.sub_const _).mul_const _).mul_const _) ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  simp only [← Finset.sum_Ico_eq_sub _ hn, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => term_bound (ha i) (hu i) (hv i) x y)

abbrev Table (D : Type) := ℕ × D → ℝ × ℝ

lemma tests_limit (h : FiniteTests e G B) :
    ∃ (a : ℕ → ℝ) (u v : ℕ → D → ℝ),
      (∀ n, 0 ≤ a n) ∧ Summable a ∧ (∑' n, a n) ≤ B ∧
      (∀ n, UnitLip e (u n)) ∧ (∀ n, UnitLip e (v n)) ∧
      ∀ x y m, |G x y - ∑ n ∈ Finset.range m, a n * u n x * v n y| ≤
        ((∑' n, a n) - ∑ n ∈ Finset.range m, a n) * dist x e * dist y e := by
  classical
  obtain ⟨a,ha,hs,hB,h⟩ := h
  choose U V hUV hrem using fun i : Finset D × ℕ => h (insert e i.1) i.2 (by simp)
  let A : Finset D × ℕ → Table D := fun i j =>
    if j.1 < i.2 ∧ j.2 ∈ insert e i.1 then (U i j.1 j.2, V i j.1 j.2) else 0
  have happ (i : Finset D × ℕ) (n : ℕ) (x : D) (hn : n < i.2) (hx : x ∈ insert e i.1) :
      A i (n,x) = (U i n x,V i n x) := if_pos ⟨hn,hx⟩
  have hcl : ∃ W, MapClusterPt W atTop A := by
    let K (j : ℕ × D) := closedBall (0 : ℝ × ℝ) (dist j.2 e)
    have hK : IsCompact {W : Table D | ∀ j, W j ∈ K j} :=
      isCompact_pi_infinite fun _ => isCompact_closedBall _ _
    obtain ⟨W,_,hW⟩ := hK.exists_clusterPt (f := map A atTop) (by
      apply le_principal_iff.mpr
      refine mem_map.mpr <| Filter.Eventually.of_forall fun i => ?_
      intro j
      change A i j ∈ closedBall (0 : ℝ × ℝ) (dist j.2 e)
      unfold A
      split
      · rename_i h
        obtain ⟨hu,hv,hboth⟩ := hUV i j.1 h.1
        have hh := hboth j.2 h.2 e (by simp)
        simpa [mem_closedBall, Prod.dist_eq, Real.dist_eq, hu, hv] using hh
      · simp)
    exact ⟨W,hW⟩
  obtain ⟨W,hW⟩ := hcl
  have hzero (n : ℕ) : W (n,e) = 0 := by
    have hclosed : IsClosed {T : Table D | T (n,e) = 0} := isClosed_eq (by fun_prop) continuous_const
    apply hclosed.mem_of_mapClusterPt hW
    filter_upwards [eventually_ge_atTop ((∅ : Finset D), n+1)] with i hi
    have hn : n < i.2 := hi.2
    simp [happ i n e hn (by simp), (hUV i n hn).1, (hUV i n hn).2.1]
  have hlip (n : ℕ) (x y : D) : |(W (n,x)).1 - (W (n,y)).1| ≤ dist x y ∧
      |(W (n,x)).2 - (W (n,y)).2| ≤ dist x y := by
    have hclosed : IsClosed {T : Table D |
        |(T (n,x)).1 - (T (n,y)).1| ≤ dist x y ∧ |(T (n,x)).2 - (T (n,y)).2| ≤ dist x y} := by
      simp only [Set.ofPred_and]
      exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
    apply hclosed.mem_of_mapClusterPt hW
    filter_upwards [eventually_ge_atTop (({x,y} : Finset D), n+1)] with i hi
    have hn : n < i.2 := hi.2
    have hx : x ∈ insert e i.1 := Finset.mem_insert_of_mem (hi.1 (show x ∈ ({x,y}:Finset D) by simp))
    have hy : y ∈ insert e i.1 := Finset.mem_insert_of_mem (hi.1 (show y ∈ ({x,y}:Finset D) by simp))
    simpa only [happ i n x hn hx, happ i n y hn hy] using
      (hUV i n hn).2.2 x hx y hy
  refine ⟨a,fun n x => (W (n,x)).1,fun n x => (W (n,x)).2,ha,hs,hB,
    fun n => ⟨by simp [hzero],fun x y => (hlip n x y).1⟩,
    fun n => ⟨by simp [hzero],fun x y => (hlip n x y).2⟩,?_⟩
  intro x y m
  have hclosed : IsClosed {T : Table D |
      |G x y - ∑ n ∈ Finset.range m, a n * (T (n,x)).1 * (T (n,y)).2| ≤
        ((∑' n, a n) - ∑ n ∈ Finset.range m, a n) * dist x e * dist y e} :=
    isClosed_le (by fun_prop) continuous_const
  apply hclosed.mem_of_mapClusterPt hW
  filter_upwards [eventually_ge_atTop (({x,y} : Finset D),m)] with i hi
  have hx : x ∈ insert e i.1 := Finset.mem_insert_of_mem (hi.1 (show x ∈ ({x,y}:Finset D) by simp))
  have hy : y ∈ insert e i.1 := Finset.mem_insert_of_mem (hi.1 (show y ∈ ({x,y}:Finset D) by simp))
  convert hrem i x hx y hy m hi.2 using 3
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n < i.2 := (Finset.mem_range.mp hn).trans_le hi.2
  rw [happ i n x hn' hx, happ i n y hn' hy]

lemma projective_of_tests (h : FiniteTests e G B) : Projective e G B := by
  obtain ⟨a,u,v,ha,hs,hB,hu,hv,hG⟩ := tests_limit h
  refine ⟨a,u,v,ha,hs,hB,hu,hv,fun x y => ?_⟩
  have ht : Summable fun n => a n * u n x * v n y :=
    ((hs.mul_right (dist x e)).mul_right (dist y e)).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs]
      exact term_bound (ha n) (hu n) (hv n) x y
  have hh := le_of_tendsto_of_tendsto' (ht.hasSum.tendsto_sum_nat.const_sub (G x y)).abs
    ((hs.hasSum.tendsto_sum_nat.const_sub (∑' n, a n)).mul_const (dist x e) |>.mul_const
      (dist y e)) (hG x y)
  simp only [sub_self, zero_mul, abs_nonpos_iff, sub_eq_zero] at hh
  rw [hh]
  exact ht.hasSum

/-- An infinite diagonal with fixed positive normalized entries precludes
an absolutely summable factorization. -/
lemma diagonal_obstruction (X : ℕ → D) (hX : ∀ i, 0 < dist (X i) p)
    (hz : ∀ x, G x p = 0 ∧ G p x = 0)
    (hd : ∀ i, G (X i) (X i) = (dist (X i) p / 4)^2)
    (ho : ∀ i j, i ≠ j → G (X i) (X j) = 0) :
    ¬ ∃ B, Projective e G B := by
  rintro ⟨_,a,u,v,ha,hs,_,hu,hv,hG⟩
  let R (f : D → ℝ) (i : ℕ) := (f (X i) - f p) / dist (X i) p
  have hR (f : D → ℝ) (hf : UnitLip e f) (i : ℕ) : |R f i| ≤ 1 := by
    rw [show R f i = _ from rfl, abs_div, abs_of_pos (hX i)]
    exact (div_le_iff₀ (hX i)).2 (by simpa using hf.2 (X i) p)
  let T (i j n : ℕ) := a n * R (u n) i * R (v n) j
  have hT (i j : ℕ) : (∑' n, T i j n) = G (X i) (X j) / dist (X i) p / dist (X j) p := by
    have hh := ((((hG (X i) (X j)).sub (hG p (X j))).sub
      ((hG (X i) p).sub (hG p p))).div_const (dist (X i) p)).div_const (dist (X j) p)
    rw [(hz _).2, (hz _).1, (hz _).1, sub_zero, sub_zero, sub_zero] at hh
    refine (tsum_congr fun n => ?_).trans hh.tsum_eq
    unfold T R
    ring
  let A (i n : ℕ) := (R (u n) i, R (v n) i)
  obtain ⟨w,_,φ,hφ,hw⟩ := (isCompact_pi_infinite fun _ : ℕ =>
    isCompact_closedBall (0 : ℝ × ℝ) 1).tendsto_subseq (x := A) (fun i n => by
      simpa [mem_closedBall, Prod.dist_eq, Real.dist_eq, A] using
        And.intro (hR _ (hu n) i) (hR _ (hv n) i))
  let L := ∑' n, a n * (w n).1 * (w n).2
  have conv (r : ℕ) : Tendsto (fun i => ∑' n, T (φ i) (φ (i+r)) n) atTop (𝓝 L) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun n => ?_) (.of_forall fun i n => ?_)
    · have hlim := tendsto_pi_nhds.mp hw n
      exact ((continuous_fst.continuousAt.tendsto.comp hlim).const_mul (a n)).mul ((continuous_snd.continuousAt.tendsto.comp hlim).comp (tendsto_add_atTop_nat r))
    · rw [Real.norm_eq_abs]
      unfold T
      rw [abs_mul, abs_mul, abs_of_nonneg (ha n)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hR _ (hu n) _) (ha n))
        (hR _ (hv n) _) (abs_nonneg _) (by simp [ha])).trans_eq (by ring)
  have hd' : Tendsto (fun _ : ℕ => (1:ℝ)/16) atTop (𝓝 L) := by
    refine (conv 0).congr fun i => ?_
    rw [Nat.add_zero, hT, hd]
    field_simp [(hX _).ne']
    ring
  have ho' : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 L) := by
    refine (conv 1).congr fun i => ?_
    rw [hT, ho _ _ (hφ (Nat.lt_succ_self _)).ne, zero_div, zero_div]
  have hh : (1:ℝ)/16 = 0 :=
    (tendsto_nhds_unique tendsto_const_nhds hd').trans (tendsto_nhds_unique ho' tendsto_const_nhds)
  norm_num at hh

lemma separated [CompactSpace D] [Infinite D] (e : D) :
    ∃ (p : D) (X : ℕ → D),
      (∀ i, 0 < dist (X i) p) ∧
      (∀ i, dist (X i) p / 4 ≤ dist e (X i)) ∧
      ∀ i j, i ≠ j → dist (X i) p / 4 + dist (X j) p / 4 ≤ dist (X i) (X j) := by
  classical
  obtain ⟨p,hp⟩ := (Set.infinite_univ (α := D)).exists_accPt_principal
  have h (r : ℝ) (hr : 0 < r) : ∃ x : {x : D // 0 < dist x p}, dist x.val p < r := by
    obtain ⟨x,⟨hx,_⟩,hx'⟩ := ((accPt_iff_frequently.mp hp).and_eventually
      (ball_mem_nhds p hr)).exists
    exact ⟨⟨x,dist_pos.mpr hx⟩, hx'⟩
  choose next hnext using h
  let R : ℝ := if e = p then 1 else dist e p / 2
  have hR : 0 < R := by
    unfold R
    split
    · norm_num
    · exact half_pos (dist_pos.mpr ‹e ≠ p›)
  let Z : ℕ → {x : D // 0 < dist x p} := Nat.rec (next R hR)
    fun _ z => next (dist z.val p / 2) (half_pos z.property)
  let X (n : ℕ) := (Z n).val
  have hx (n : ℕ) : 0 < dist (X n) p := (Z n).property
  have hd (n : ℕ) : dist (X (n+1)) p < dist (X n) p / 2 :=
    hnext _ (half_pos (hx n))
  have hm : Antitone (fun n => dist (X n) p) :=
    antitone_nat_of_succ_le fun n => (hd n).le.trans (half_le_self (hx n).le)
  refine ⟨p,X,hx,fun i => ?_,?_⟩
  · have hb : dist (X i) p < R :=
      (hm (Nat.zero_le i)).trans_lt (show dist (X 0) p < R from hnext R hR)
    by_cases he : e = p
    · rw [he, dist_comm p]
      linarith [hx i]
    · rw [show R = dist e p / 2 from if_neg he] at hb
      linarith [dist_triangle e (X i) p, hx i]
  · have aux (i j : ℕ) (hij : i < j) :
        dist (X i) p / 4 + dist (X j) p / 4 ≤ dist (X i) (X j) := by
      have h₀ : dist (X j) p ≤ dist (X (i+1)) p := hm hij
      linarith [dist_triangle (X i) (X j) p, hx i, hd i]
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (aux i j) fun hji => by
      simpa only [dist_comm (X j) (X i), add_comm] using aux j i hji

lemma tents [CompactSpace D] [Infinite D] (e : D) :
    ∃ (p : D) (X : ℕ → D) (label : D → ℕ) (w : D → ℝ),
      (∀ i, 0 < dist (X i) p) ∧ (∀ i, label (X i) = i) ∧
      (∀ i, w (X i) = dist (X i) p / 4) ∧ w e = 0 ∧ w p = 0 ∧
      ∀ σ : ℕ → ℝ, (∀ n, |σ n| = 1) → UnitLip e (fun x => σ (label x) * w x) := by
  classical
  obtain ⟨p,X,hp,he,hsep⟩ := separated e
  let r (i : ℕ) := dist (X i) p / 4
  let b (i : ℕ) (x : D) := max (r i - dist x (X i)) 0
  have hnn (i : ℕ) (x : D) : 0 ≤ b i x := le_max_right _ _
  have hb (i : ℕ) (x y : D) : |b i x - b i y| ≤ dist x y := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_dist_sub_le _ _ _
  have cover (x : D) : ∃ i, ∀ j, 0 < b j x → j = i := by
    by_cases h : ∃ i, 0 < b i x
    · obtain ⟨i,hi⟩ := h
      refine ⟨i,fun j hj => ?_⟩
      by_contra hji
      simp only [b, lt_max_iff, lt_self_iff_false, or_false, r] at hi hj
      linarith [hsep j i hji, dist_triangle_left (X j) (X i) x]
    · exact ⟨0,fun j hj => (h ⟨j,hj⟩).elim⟩
  choose label hl using cover
  let w (x : D) := b (label x) x
  have hw0 (x : D) : 0 ≤ w x := hnn _ _
  have hw (i : ℕ) : b i (X i) = r i := by
    simp only [b, dist_self,sub_zero,max_eq_left (show 0 ≤ r i by unfold r; positivity)]
  have ht (i : ℕ) : label (X i) = i :=
    (hl _ i (by rw [hw]; exact div_pos (hp i) (by norm_num))).symm
  have hwe : w e = 0 := max_eq_right (sub_nonpos.mpr (he _))
  have hwp : w p = 0 := by
    unfold w b r
    rw [dist_comm p]
    exact max_eq_right (by linarith [hp (label p)])
  refine ⟨p,X,label,w,hp,ht,fun i => ?_,hwe,hwp,fun σ hσ => ?_⟩
  · unfold w
    rw [ht]
    exact hw i
  refine ⟨by simp [hwe],fun x y => ?_⟩
  change |σ (label x) * w x - σ (label y) * w y| ≤ dist x y
  by_cases h : label x = label y
  · rw [← h, ← mul_sub, abs_mul, hσ, one_mul]
    unfold w
    rw [← h]
    exact hb _ _ _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, hσ, hσ, one_mul,one_mul,abs_of_nonneg (hw0 _),abs_of_nonneg (hw0 _)]
  rcases (hw0 x).eq_or_lt with hx|hx
  · have hy := hb (label y) y x
    have hh : b (label y) x = 0 :=
      le_antisymm (le_of_not_gt fun hh => h (hl _ _ hh).symm) (hnn _ _)
    rw [hh,sub_zero,abs_of_nonneg (hnn _ _),dist_comm] at hy
    rw [← hx, zero_add]
    exact hy
  rcases (hw0 y).eq_or_lt with hy|hy
  · have hx' := hb (label x) x y
    have hh : b (label x) y = 0 :=
      le_antisymm (le_of_not_gt fun hh => h (hl _ _ hh)) (hnn _ _)
    rw [hh,sub_zero,abs_of_nonneg (hnn _ _)] at hx'
    rw [← hy, add_zero]
    exact hx'
  simp only [w,b,lt_max_iff,lt_self_iff_false,or_false,r] at hx hy
  unfold w b r
  rw [max_eq_left hx.le, max_eq_left hy.le]
  linarith [hsep _ _ h, dist_triangle4_left x y (X (label x)) (X (label y))]

noncomputable def signMean (I : Finset ℕ) (σ : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = j then 1 else if i ∈ I ∨ j ∈ I then 0 else σ i * σ j

lemma signMean_step (I : Finset ℕ) (σ : ℕ → ℝ) (m i j : ℕ) :
    signMean (insert m I) σ i j =
      (signMean I σ i j + signMean I (fun n => if n = m then -σ n else σ n) i j) / 2 := by
  by_cases hij : i = j
  · simp [hij,signMean]
  by_cases h : i ∈ I ∨ j ∈ I
  · have h' : i ∈ insert m I ∨ j ∈ insert m I :=
      h.imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
    simp only [signMean, if_neg hij, if_pos h, if_pos h', add_zero, zero_div]
  push Not at h
  rcases h with ⟨hi,hj⟩
  by_cases h1 : i = m
  · have h2 : j ≠ m := fun he => hij (h1.trans he.symm)
    simp [signMean, hj, h1, h2, h2.symm, show m ∉ I from h1 ▸ hi]
  by_cases h2 : j = m
  · simp [signMean, hi, h1, h2, show m ∉ I from h2 ▸ hj]
  simp [signMean,hij,hi,hj,h1,h2]

lemma finite_signs (label : D → ℕ) (w : D → ℝ)
    (h : ∀ σ : ℕ → ℝ, (∀ n, |σ n| = 1) → UnitLip e (fun x => σ (label x) * w x)) :
    FiniteUnitBound e (fun x y => if label x = label y then w x * w y else 0) := by
  classical
  let S := {Z : D → D → ℝ | ∃ u v, UnitLip e u ∧ UnitLip e v ∧ Z = fun x y => u x * v y}
  let Z (I : Finset ℕ) (σ : ℕ → ℝ) (x y : D) := signMean I σ (label x) (label y) * w x * w y
  have hZ (I : Finset ℕ) (σ : ℕ → ℝ) (hσ : ∀ n, |σ n| = 1) : Z I σ ∈ convexHull ℝ S := by
    induction I using Finset.induction_on generalizing σ with
    | empty =>
        apply subset_convexHull ℝ S
        refine ⟨_,_,h σ hσ,h σ hσ,?_⟩
        funext x y
        have he : signMean ∅ σ (label x) (label y) = σ (label x) * σ (label y) := by
          by_cases he : label x = label y
          · simp [signMean,he,← sq,← sq_abs (σ (label y)),hσ]
          · simp [signMean,he]
        unfold Z
        rw [he]
        ring
    | @insert m I _ ih =>
        let τ (n : ℕ) := if n = m then -σ n else σ n
        have hτ : ∀ n, |τ n| = 1 := by
          intro n
          unfold τ
          split <;> simp [hσ]
        have he : Z (insert m I) σ = (1/2:ℝ) • Z I σ + (1/2:ℝ) • Z I τ := by
          funext x y
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Z, signMean_step, τ]
          ring
        rw [he]
        exact convex_convexHull ℝ S (ih σ hσ) (ih τ hτ)
          (by norm_num) (by norm_num) (by norm_num)
  intro F
  refine ⟨_,hZ (F.image label) (fun _ => 1) (by simp),fun x hx y _ => ?_⟩
  have hx' := Finset.mem_image_of_mem label hx
  by_cases he : label x = label y <;> simp [Z, signMean, he, hx']

lemma mixed (h : FiniteUnitBound e G) (x x' y y' : D) :
    |G x y - G x' y - G x y' + G x' y'| ≤ dist x x' * dist y y' := by
  classical
  let T (K : D → D → ℝ) := K x y - K x' y - K x y' + K x' y'
  let M := dist x x' * dist y y'
  have hc : Convex ℝ {K | |T K| ≤ M} := by
    intro J hJ K hK a b ha hb hab
    change |T (a • J + b • K)| ≤ M
    change |T J| ≤ M at hJ
    change |T K| ≤ M at hK
    have he : T (a • J + b • K) = a * T J + b * T K := by
      simp only [T, Pi.add_apply, Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hJ ha)
      (mul_le_mul_of_nonneg_left hK hb)).trans_eq (by rw [← add_mul,hab,one_mul])
  obtain ⟨K,hK,hKG⟩ := h {x,x',y,y'}
  have hh : |T K| ≤ M := by
    refine convexHull_min ?_ hc hK
    rintro _ ⟨u,v,hu,hv,rfl⟩
    change |u x * v y - u x' * v y - u x * v y' + u x' * v y'| ≤ M
    rw [show u x * v y - u x' * v y - u x * v y' + u x' * v y' =
      (u x - u x') * (v y - v y') by ring,abs_mul]
    exact mul_le_mul (hu.2 x x') (hv.2 y y') (abs_nonneg _) dist_nonneg
  unfold T M at hh
  rwa [hKG x (by simp) y (by simp), hKG x' (by simp) y (by simp),
    hKG x (by simp) y' (by simp), hKG x' (by simp) y' (by simp)] at hh

lemma joint [CompactSpace D] (hB : 0 ≤ B)
    (h : ∀ x x' y y', |G x y - G x' y - G x y' + G x' y'| ≤ B * dist x x' * dist y y')
    (he : ∀ x, G x e = 0 ∧ G e x = 0) :
    ∃ L, LipschitzWith L (fun z : D × D => G z.1 z.2) := by
  obtain ⟨M,hM⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := D)).isBounded
  have hn : 0 ≤ M := dist_nonneg.trans (hM (mem_univ e) (mem_univ e))
  refine ⟨⟨2*B*M,by positivity⟩, LipschitzWith.of_dist_le_mul ?_⟩
  rintro ⟨x,y⟩ ⟨x',y'⟩
  change dist (G x y) (G x' y') ≤ 2*B*M * max (dist x x') (dist y y')
  have h1 := h x x' y e
  have h2 := h x' e y y'
  rw [(he x).1,(he x').1,sub_zero,add_zero] at h1
  rw [(he y).2,(he y').2,sub_zero,add_zero] at h2
  rw [Real.dist_eq]
  refine (abs_sub_le _ (G x' y) _).trans ?_
  calc
    _ ≤ B * max (dist x x') (dist y y') * M + B * M * max (dist x x') (dist y y') := by
      apply add_le_add
      · apply h1.trans
        have hm := hM (mem_univ y) (mem_univ e)
        gcongr
        exact le_max_left _ _
      · apply h2.trans
        have hm := hM (mem_univ x') (mem_univ e)
        gcongr
        exact le_max_right _ _
    _ = _ := by ring

lemma projective_lip [CompactSpace D] (h : Projective e G B) :
    (∃ L, LipschitzWith L (fun z : D × D => G z.1 z.2)) ∧
    ∀ x x' y y', |G x y - G x' y - G x y' + G x' y'| ≤ B * dist x x' * dist y y' := by
  obtain ⟨a,u,v,ha,hs,hB,hu,hv,hG⟩ := h
  have hz (x : D) : G x e = 0 ∧ G e x = 0 := by
    rw [← (hG x e).tsum_eq, ← (hG e x).tsum_eq]
    simp [show ∀ i, u i e = 0 from fun i => (hu i).1,
      show ∀ i, v i e = 0 from fun i => (hv i).1]
  suffices hh : ∀ x x' y y', |G x y - G x' y - G x y' + G x' y'| ≤ B * dist x x' * dist y y' from
    ⟨joint ((tsum_nonneg ha).trans hB) hh hz,hh⟩
  intro x x' y y'
  have hh := ((((hG x y).sub (hG x' y)).sub (hG x y')).add (hG x' y'))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (dist_nonneg (x := x) (y := x'))) (dist_nonneg (x := y) (y := y')))
  refine le_of_tendsto_of_tendsto' hh.tendsto_sum_nat.abs
    ((hs.hasSum.tendsto_sum_nat.mul_const _).mul_const _) (fun n => ?_)
  simp only [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ => ?_
  rw [show a i * u i x * v i y - a i * u i x' * v i y - a i * u i x * v i y' +
    a i * u i x' * v i y' = a i * (u i x - u i x') * (v i y - v i y') by ring,
    abs_mul,abs_mul,abs_of_nonneg (ha i)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((hu i).2 _ _) (ha i))
    ((hv i).2 _ _) (abs_nonneg _) (mul_nonneg (ha i) dist_nonneg)

end OMA.S_mo_414581

open OMA.S_mo_414581

theorem OMA.solution : type_of% @OMA.S_mo_414581.main := by
  intro D _ _ e
  refine ⟨fun _ _ => ⟨tests_of_projective,projective_of_tests⟩,fun _ _ => projective_lip,fun hD => ?_⟩
  obtain ⟨p,X,label,w,hp,ht,hw,he,hz,hσ⟩ := tents e
  let G (x y : D) := if label x = label y then w x * w y else 0
  have hF : FiniteUnitBound e G := finite_signs label w hσ
  have h0 : ∀ x, G x e = 0 ∧ G e x = 0 := by simp [G,he]
  refine ⟨G,h0,joint (B := 1) zero_le_one
    (by simpa only [one_mul] using mixed hF) h0,mixed hF,hF,diagonal_obstruction X hp ?_ ?_ ?_⟩
  · simp [G,hz]
  · intro i
    simp [G,hw,sq]
  · intro i j hij
    simp [G,ht,hij]
