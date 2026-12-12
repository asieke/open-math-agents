import OMAStatements.S_mo_204471

namespace OMA.S_mo_204471

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] {X Y Z : Curve E} {c : ℝ}

lemma period_pos : 0 < period := by unfold period; positivity

lemma first (s : Param) : start ≤ s := s.property.1

lemma last (s : Param) : s ≤ finish := s.property.2

lemma variation_bound (Y : Curve E) {L : Param → ℝ}
    (h : ∀ s t : Param, s ≤ t → dist (Y s) (Y t) ≤ L t - L s) :
    ∀ s t : Param, s ≤ t → eVariationOn Y (Icc s t) ≤ ENNReal.ofReal (L t - L s) := by
  have hm : Monotone L := fun s t hst => sub_nonneg.mp (dist_nonneg.trans (h s t hst))
  intro s t _
  apply iSup_le
  rintro ⟨n,u,hu,hst⟩
  change (∑ i ∈ Finset.range n, edist (Y (u (i+1))) (Y (u i))) ≤ _
  simp_rw [edist_dist]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => dist_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ Finset.range n, (L (u (i+1)) - L (u i)) :=
      Finset.sum_le_sum (fun i _ => by rw [dist_comm]; exact h _ _ (hu (Nat.le_succ i)))
    _ = _ := Finset.sum_range_sub (fun i => L (u i)) n
    _ ≤ _ := sub_le_sub (hm (hst n).2) (hm (hst 0).1)

lemma Band.relaxed (hX : Band c X) (hc : 0 ≤ c) : Relaxed c X := by
  refine ⟨hX.1,fun s t h => ?_⟩
  have hb : BoundedVariationOn X (Icc s t) := by
    rw [BoundedVariationOn,hX.2 _ _ h]
    exact ENNReal.ofReal_ne_top
  have hu := hb.dist_le (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)
  rwa [hX.2 _ _ h,ENNReal.toReal_ofReal (mul_nonneg hc (sub_nonneg.mpr h))] at hu

noncomputable def slack (c : ℝ) (Y : Curve E) (t : Param) : ℝ :=
  c * t.val - (eVariationOn Y (Icc start t)).toReal

lemma Relaxed.upper (hy : Relaxed c Y) (s t : Param) (hst : s ≤ t) :
    eVariationOn Y (Icc s t) ≤ ENNReal.ofReal (c * (t.val - s.val)) := by
  rw [mul_sub]
  exact variation_bound Y (L := fun u => c*u.val) (fun a b h => by rw [← mul_sub]; exact hy.2 a b h)
    s t hst

lemma Relaxed.finite (hy : Relaxed c Y) (s t : Param) (hst : s ≤ t) :
    BoundedVariationOn Y (Icc s t) :=
  ne_of_lt ((hy.upper _ _ hst).trans_lt ENNReal.ofReal_lt_top)

lemma slack_diff (hy : Relaxed c Y) (s t : Param) (h : s ≤ t) :
    slack c Y t - slack c Y s = c * (t.val-s.val) - (eVariationOn Y (Icc s t)).toReal := by
  have he : eVariationOn Y (Icc start s) + eVariationOn Y (Icc s t) =
      eVariationOn Y (Icc start t) := by
    simpa using eVariationOn.Icc_add_Icc Y (first s) h (mem_univ s)
  unfold slack
  rw [←he,ENNReal.toReal_add (hy.finite _ _ (first s)) (hy.finite _ _ h)]
  ring

lemma slack_mono (hy : Relaxed c Y) (hc : 0 ≤ c) : Monotone (slack c Y) := by
  intro s t h
  rw [← sub_nonneg,slack_diff hy s t h,sub_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hy.upper s t h)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hc (sub_nonneg.mpr h)))

lemma slack_estimate (hy : Relaxed c Y) (s t : Param) (h : s ≤ t) :
    dist (Y s) (Y t) + (slack c Y t - slack c Y s) ≤ c * (t.val - s.val) := by
  rw [slack_diff hy s t h]
  linarith [(hy.finite s t h).dist_le (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)]

lemma slack_continuous (hy : Relaxed c Y) (hc : 0 ≤ c) : Continuous (slack c Y) := by
  suffices LipschitzWith ⟨c,hc⟩ (slack c Y) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro s t
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm,dist_comm s t]; exact this t s (le_of_not_ge h)
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (slack_mono hy hc h)),
    dist_comm s t,Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ t.val from h))]
  exact le_trans (le_add_of_nonneg_left dist_nonneg) (slack_estimate hy s t h)

lemma clip_cont : Continuous clip := continuous_projIcc

lemma energy_cont (X : Curve E) : Continuous (energy X) := by
  have he : Continuous (fun p : Curve E × ℝ => p.1 (clip p.2)) :=
    continuous_eval.comp (continuous_fst.prodMk (clip_cont.comp continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun Y : Curve E => fun t => dist (X (clip t)) (Y (clip t))^2)
    (by
      change Continuous (fun p : Curve E × ℝ => dist (X (clip p.2)) (p.1 (clip p.2)) ^ 2)
      exact ((X.continuous.comp (clip_cont.comp continuous_snd)).dist he).pow 2) _ _

lemma energy_lt {A B C D : Curve E} (h : ∀ t, dist (A t) (B t) ≤ dist (C t) (D t))
    (hs : ∃ t, dist (A t) (B t) < dist (C t) (D t)) : energy A B < energy C D := by
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt period_pos
  · exact (((A.continuous.comp clip_cont).dist (B.continuous.comp clip_cont)).pow 2).continuousOn
  · exact (((C.continuous.comp clip_cont).dist (D.continuous.comp clip_cont)).pow 2).continuousOn
  · intro t _
    exact pow_le_pow_left₀ dist_nonneg (h _) _
  · obtain ⟨p,hp⟩ := hs
    refine ⟨p.val,p.property,?_⟩
    have he : clip p.val = p := Set.projIcc_of_mem _ p.property
    rw [he]
    exact pow_lt_pow_left₀ hp dist_nonneg (by decide)

lemma energy_self (X : Curve E) : energy X X = 0 := by simp [energy]

lemma relaxed_dist (hy : Relaxed c Y) (s t : Param) :
    dist (Y s) (Y t) ≤ c * dist s t := by
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm,dist_comm s t]; exact this t s (le_of_not_ge h)
  rw [dist_comm s t,Subtype.dist_eq,Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ t.val from h))]
  exact hy.2 s t h

lemma relaxed_closed (c : ℝ) : IsClosed {Y : Curve E | Relaxed c Y} := by
  unfold Relaxed
  rw [ofPred_and]
  apply IsClosed.inter (isClosed_eq (continuous_eval_const _) (continuous_eval_const _))
  simp only [ofPred_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le ((continuous_eval_const s).dist (continuous_eval_const t)) continuous_const

def Anchor (X Y : Curve E) : Prop := ∃ s, dist (X s) (Y s) ≤ dist (X s) ((0 : Curve E) s)

lemma energy_anchor (h : energy X Y ≤ energy X 0) : Anchor X Y := by
  unfold Anchor
  by_contra! he
  exact (not_lt.mpr h) (energy_lt (fun s => (he s).le) ⟨start,he _⟩)

lemma origin_bound (hc : 0 ≤ c) (hy : Relaxed c Y) (hh : Anchor X Y) (t : Param) :
    Y t ∈ closedBall (0:E) (c*period + 2*‖X‖) := by
  obtain ⟨s,hs⟩ := hh
  have hd : dist t s ≤ period := by
    rw [Subtype.dist_eq,Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨by linarith [t.property.2,s.property.1],
      by linarith [s.property.2,t.property.1]⟩
  change dist (X s) (Y s) ≤ dist (X s) 0 at hs
  rw [dist_zero_right] at hs
  rw [mem_closedBall]
  have he := dist_triangle (Y s) (X s) 0
  rw [dist_comm (Y s) (X s),dist_zero_right (X s)] at he
  linarith [dist_triangle (Y t) (Y s) 0, X.norm_coe_le_norm s,
    (relaxed_dist hy t s).trans (mul_le_mul_of_nonneg_left hd hc)]

lemma residual_bound (hc : 0 ≤ c) (hc' : c ≤ 1) (hy : Relaxed c Y) (hh : Anchor X Y) (t : Param) :
    dist (X t) (Y t) ≤ 3*‖X‖ + period := by
  have hb := mem_closedBall.mp (origin_bound hc hy hh t)
  have ht := dist_triangle (X t) 0 (Y t)
  rw [dist_zero_right,dist_comm 0] at ht
  linarith [X.norm_coe_le_norm t, mul_le_mul_of_nonneg_right hc' period_pos.le]

lemma zero_relaxed (hc : 0 ≤ c) : Relaxed c (0 : Curve E) := by
  refine ⟨rfl,fun s t h => ?_⟩
  change dist (0:E) 0 ≤ _
  rw [dist_self]
  exact mul_nonneg hc (sub_nonneg.mpr h)

lemma minimize [ProperSpace E] (X : Curve E) (hc : 0 ≤ c)
    (F : Curve E → ℝ) (hF : Continuous F) (hh : ∀ Y, F Y ≤ F 0 → Anchor X Y) :
    ∃ Y, Relaxed c Y ∧ ∀ Z, Relaxed c Z → F Y ≤ F Z := by
  let A := {Y : Curve E | Relaxed c Y} ∩ {Y | F Y ≤ F 0}
  have hclosed : IsClosed A := (relaxed_closed c).inter (isClosed_le hF continuous_const)
  have hzero : (0 : Curve E) ∈ A := ⟨zero_relaxed hc,show F 0 ≤ F 0 from le_rfl⟩
  have hbound (Y : Curve E) (t : Param) (hy : Y ∈ A) :
      Y t ∈ closedBall (0:E) (c*period + 2*‖X‖) := origin_bound hc hy.1 (hh _ hy.2) t
  have ha : IsCompact A := by
    refine BoundedContinuousFunction.arzela_ascoli₂ _ (isCompact_closedBall _ _) A
      hclosed hbound ?_
    apply Metric.equicontinuous_of_continuity_modulus (fun r => c*r)
      (by
        have hf : Continuous (fun r : ℝ => c*r) := by fun_prop
        simpa using hf.tendsto 0)
    exact fun s t Y => relaxed_dist Y.property.1 s t
  obtain ⟨Y,hy,hmin⟩ := ha.exists_isMinOn ⟨_,hzero⟩ hF.continuousOn
  refine ⟨Y,hy.1,fun Z hz => ?_⟩
  rcases le_total (F Z) (F 0) with h|h
  · exact hmin ⟨hz,h⟩
  · exact hy.2.trans h

lemma optimizer [ProperSpace E] (X : Curve E) (hc : 0 ≤ c) :
    ∃ Y, Relaxed c Y ∧ ∀ Z, Relaxed c Z → energy X Y ≤ energy X Z := by
  exact minimize X hc (energy X) (energy_cont X) (fun _ => energy_anchor)


/-- A displacement controlled by the available slack, supported inside
the chosen slack interval, moving along the desired direction. -/
lemma make_tent [NormedSpace ℝ E] (d : E) (hd : d ≠ 0) {a b : ℝ} (hab : a < b) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, g t ∈ Icc (0:ℝ) 1) ∧
      0 < g ((a+b)/2) ∧ (∀ t, 0 < g t → t ∈ Ioo a b) ∧
      ∀ s t : ℝ, dist (g s • d) (g t • d) ≤ |s-t| := by
  let m := (a+b)/2
  let h := min ‖d‖ ((b-a)/2)
  let u (t : ℝ) := max (h - |t-m|) 0
  have hd' := norm_pos_iff.mpr hd
  have hh : 0 < h := lt_min hd' (by linarith)
  refine ⟨fun t => u t / ‖d‖,by unfold u; fun_prop,?_,?_,?_,?_⟩
  · intro t
    refine ⟨div_nonneg (le_max_right _ _) hd'.le,(div_le_one hd').mpr ?_⟩
    exact max_le ((sub_le_self _ (abs_nonneg _)).trans (min_le_left _ _)) hd'.le
  · apply div_pos _ hd'
    change 0 < max (h - |m-m|) 0
    simpa using hh
  · intro t ht
    have h' : 0 < u t := (div_pos_iff_of_pos_right hd').mp ht
    have h₁ : 0 < h - |t-m| := (lt_max_iff.mp h').resolve_right (lt_irrefl _)
    have h₂ : h ≤ (b-a)/2 := min_le_right _ _
    have hm : m = (a+b)/2 := rfl
    exact ⟨by linarith [neg_le_abs (t-m)],by linarith [le_abs_self (t-m)]⟩
  · intro s t
    rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,←sub_div,abs_div,
      abs_of_pos hd',div_mul_cancel₀ _ hd'.ne']
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left]
    have h' := abs_abs_sub_abs_le (t-m) (s-m)
    rw [sub_sub_sub_cancel_right,abs_sub_comm t s] at h'
    exact h'

lemma shift_strict [NormedSpace ℝ E] (a b d : E) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (h : dist a (b + d) < dist a b) :
    dist a (b + r • d) < dist a b := by
  rw [dist_eq_norm] at h ⊢
  rw [dist_eq_norm] at h ⊢
  have he : a - (b + r • d) = (1-r) • (a-b) + r • (a-(b+d)) := by module
  rw [he]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hr'),
    Real.norm_of_nonneg hr.le]
  nlinarith

lemma flat_slack [NormedSpace ℝ E] (hy : Relaxed c Y) (hc : 0 ≤ c)
    (hmin : ∀ Z, Relaxed c Z → energy X Y ≤ energy X Z)
    {s t : Param} (hst : s ≤ t) (d : E) (hd : d ≠ 0)
    (h : ∀ p ∈ Ioo s t, dist (X p) (Y p + d) < dist (X p) (Y p)) :
    slack c Y s = slack c Y t := by
  let D := slack c Y
  have hm : Monotone D := slack_mono hy hc
  have hD : Continuous D := slack_continuous hy hc
  by_contra he
  have hlt : D s < D t := lt_of_le_of_ne (hm hst) he
  obtain ⟨g,hg,hg1,hgm,hg0,hgL⟩ := make_tent d hd hlt
  have hsup (p : Param) (hp : 0 < g (D p)) : p ∈ Ioo s t := by
    obtain ⟨ha,hb⟩ := hg0 _ hp
    exact ⟨lt_of_not_ge (fun h' => ha.not_ge (hm h')),
      lt_of_not_ge (fun h' => hb.not_ge (hm h'))⟩
  have hout (p : Param) (hp : p ∉ Ioo s t) : g (D p) = 0 :=
    le_antisymm (le_of_not_gt (fun h' => hp (hsup _ h'))) (hg1 _).1
  let Z : Curve E := BoundedContinuousFunction.mkOfCompact
    ⟨fun p => Y p + g (D p) • d,Y.continuous.add ((hg.comp hD).smul continuous_const)⟩
  have hZ (p) : Z p = Y p + g (D p) • d := rfl
  have hz : Relaxed c Z := by
    constructor
    · rw [hZ,hZ,hout start (fun h' => (first s).not_gt h'.1),
        hout finish (fun h' => (last t).not_gt h'.2),hy.1]
    · intro a b hab
      rw [hZ,hZ]
      apply le_trans (dist_add_add_le _ _ _ _)
      have hl := hgL (D a) (D b)
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hm hab))] at hl
      exact (add_le_add le_rfl hl).trans (slack_estimate hy a b hab)
  have hs (p) (hp : 0 < g (D p)) : dist (X p) (Z p) < dist (X p) (Y p) := by
    rw [hZ]
    exact shift_strict _ _ _ hp (hg1 _).2 (h _ (hsup p hp))
  apply (not_lt.mpr (hmin Z hz))
  apply energy_lt
  · intro p
    rcases (hg1 (D p)).1.eq_or_lt with h'|h'
    · simp [hZ,← h']
    exact (hs p h').le
  · have : Fact ((0:ℝ) ≤ period) := ⟨period_pos.le⟩
    obtain ⟨p,_,hp⟩ := intermediate_value_Icc hst hD.continuousOn
      (show (D s + D t)/2 ∈ Icc (D s) (D t) from ⟨by linarith,by linarith⟩)
    exact ⟨p,hs p (by rw [hp]; exact hgm)⟩

lemma local_slack [NormedSpace ℝ E] (hy : Relaxed c Y) (hc : 0 ≤ c)
    (hmin : ∀ Z, Relaxed c Z → energy X Y ≤ energy X Z)
    (p : Param) (hp : X p ≠ Y p) :
    ∀ᶠ t in 𝓝 p, slack c Y t = slack c Y p := by
  let d := X p - Y p
  have hd : d ≠ 0 := sub_ne_zero.mpr hp
  have hu : IsOpen {u | dist (X u) (Y u + d) < dist (X u) (Y u)} :=
    isOpen_lt (X.continuous.dist (Y.continuous.add continuous_const))
      (X.continuous.dist Y.continuous)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (x := p)
    (by simp [d,dist_pos.mpr hp]))
  filter_upwards [ball_mem_nhds p hε] with t ht
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt] at ht
  rcases le_total t p with h|h
  · apply flat_slack hy hc hmin h d hd
    rintro u ⟨htu,hup⟩
    apply he
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt]
    change t.val < u.val at htu
    change u.val < p.val at hup
    constructor <;> linarith
  · symm
    apply flat_slack hy hc hmin h d hd
    rintro u ⟨hpu,hut⟩
    apply he
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt]
    change p.val < u.val at hpu
    change u.val < t.val at hut
    constructor <;> linarith

lemma contact_endpoints (D : Param → ℝ) (hd : Continuous D) (hm : Monotone D)
    (hl : ∀ p, X p ≠ Y p → ∀ᶠ u in 𝓝 p, D u = D p)
    {s t : Param} (hst : s ≤ t) (hlt : D s < D t) :
    ∃ a b, s ≤ a ∧ a ≤ b ∧ b ≤ t ∧ D a = D s ∧ D b = D t ∧
      X a = Y a ∧ X b = Y b := by
  have hcomp (p : Param) : IsCompact (Icc s t ∩ {q | D q = D p}) :=
    (isClosed_Icc.inter (isClosed_eq hd continuous_const)).isCompact
  obtain ⟨a,⟨⟨hsa,hat⟩,ha⟩,ham⟩ := (hcomp s).exists_isGreatest
    ⟨s,left_mem_Icc.mpr hst,rfl⟩
  obtain ⟨b,⟨⟨hsb,hbt⟩,hb⟩,hbm⟩ := (hcomp t).exists_isLeast
    ⟨t,right_mem_Icc.mpr hst,rfl⟩
  change D a = D s at ha
  change D b = D t at hb
  have hab : a < b := lt_of_not_ge fun h => by linarith [hm h]
  refine ⟨a,b,hsa,hab.le,hbt,ha,hb,?_,?_⟩
  · by_contra hx
    have hh : {u | D u = D a} ∈ 𝓝[>] a :=
      mem_nhdsWithin_of_mem_nhds (hl _ hx)
    obtain ⟨v,⟨hav,hvb⟩,hv⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hab).mp hh
    obtain ⟨u,hau,huv⟩ := exists_between hav
    have hu : D u = D a := hv ⟨hau,huv⟩
    exact hau.not_ge (ham (show u ∈ Icc s t ∩ {q | D q = D s} from
      ⟨⟨hsa.trans hau.le,huv.le.trans (hvb.trans hbt)⟩,hu.trans ha⟩))
  · by_contra hx
    have hh : {u | D u = D b} ∈ 𝓝[<] b :=
      mem_nhdsWithin_of_mem_nhds (hl _ hx)
    obtain ⟨v,⟨hav,hvb⟩,hv⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hab).mp hh
    obtain ⟨u,hvu,hub⟩ := exists_between hvb
    have hu : D u = D b := hv ⟨hvu,hub⟩
    exact hub.not_ge (hbm (show u ∈ Icc s t ∩ {q | D q = D t} from
      ⟨⟨(hsa.trans hav).trans hvu.le,hub.le.trans hbt⟩,hu.trans hb⟩))

/-- Slack of a minimizing curve would also constitute slack of the input. -/
lemma transfer [NormedSpace ℝ E] (hx : Relaxed 1 X) (hy : Relaxed c Y) (hc : 0 ≤ c)
    (hc' : c ≤ 1) (hmin : ∀ Z, Relaxed c Z → energy X Y ≤ energy X Z)
    (s t : Param) (hst : s ≤ t) :
    dist (X s) (X t) ≤ (t.val - slack c Y t) - (s.val - slack c Y s) := by
  rcases (slack_mono hy hc hst).eq_or_lt with he|he
  · linarith [hx.2 s t hst]
  obtain ⟨a,b,hsa,hab,hbt,ha,hb,hxa,hxb⟩ :=
    contact_endpoints _ (slack_continuous hy hc) (slack_mono hy hc)
      (local_slack hy hc hmin) hst he
  have hm := (slack_estimate hy a b hab).trans
    (mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr hab))
  rw [←hxa,←hxb,ha,hb] at hm
  linarith [dist_triangle (X s) (X a) (X t),dist_triangle (X a) (X b) (X t),
    hx.2 _ _ hsa,hx.2 _ _ hbt]

lemma exact_relaxation [NormedSpace ℝ E] (hx : Band 1 X) (hy : Relaxed c Y) (hc : 0 ≤ c)
    (hc' : c ≤ 1) (hmin : ∀ Z, Relaxed c Z → energy X Y ≤ energy X Z) : Band c Y := by
  refine ⟨hy.1,fun s t h => ?_⟩
  have hst : 0 ≤ t.val - s.val := sub_nonneg.mpr h
  have hb := variation_bound X (L := fun u => u.val - slack c Y u)
    (transfer (hx.relaxed zero_le_one) hy hc hc' hmin) s t h
  have hd := transfer (hx.relaxed zero_le_one) hy hc hc' hmin s t h
  rw [hx.2 _ _ h,one_mul] at hb
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal hst,ENNReal.toReal_ofReal (dist_nonneg.trans hd)] at hu
  have he : slack c Y t - slack c Y s = 0 :=
    le_antisymm (by linarith) (sub_nonneg.mpr (slack_mono hy hc h))
  rw [slack_diff hy _ _ h] at he
  rw [sub_eq_zero.mp he,ENNReal.ofReal_toReal (hy.finite s t h)]

section
variable [InnerProductSpace ℝ E]

lemma energy_point (x y z : E) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    dist x ((1-r) • y + r • z)^2 =
      ((1-r) * dist x y ^ 2 + r * dist x z ^ 2) - (r*(1-r)) * dist y z ^ 2 := by
  simp only [dist_eq_norm]
  have he : x - ((1-r) • y + r • z) = (1-r) • (x-y) + r • (x-z) := by module
  have he' : ‖y-z‖ ^ 2 = ‖(x-y) - (x-z)‖ ^ 2 := by
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
  rw [he,he',norm_add_sq_real,norm_sub_sq_real (x-y) (x-z),
    real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr hr'),Real.norm_of_nonneg hr]
  ring

lemma energy_mix (X Y Z : Curve E) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    energy X ((1-r) • Y + r • Z) =
      ((1-r) * energy X Y + r * energy X Z) - (r*(1-r)) * energy Y Z := by
  have h (A B : Curve E) (a : ℝ) :
      IntervalIntegrable (fun t => a * dist (A (clip t)) (B (clip t))^2) volume 0 period :=
    (continuous_const.mul (((A.continuous.comp clip_cont).dist
      (B.continuous.comp clip_cont)).pow 2)).intervalIntegrable _ _
  unfold energy
  simp only [BoundedContinuousFunction.add_apply,BoundedContinuousFunction.smul_apply,
    energy_point _ _ _ hr hr']
  rw [intervalIntegral.integral_sub ((h X Y _).add (h X Z _)) (h Y Z _),
    intervalIntegral.integral_add (h X Y _) (h X Z _)]
  simp only [intervalIntegral.integral_const_mul]

lemma error_bound (hy : Relaxed c Y) (hz : Relaxed c Z)
    (hmin : ∀ W, Relaxed c W → energy X Y ≤ energy X W) :
    energy X Y + energy Y Z ≤ energy X Z := by
  let f (r : ℝ) := energy X Y + (1-r)*energy Y Z
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (energy X Y + energy Y Z)) := by
    have hh : Continuous f := by unfold f; fun_prop
    have h0 : f 0 = energy X Y + energy Y Z := by simp [f]
    rw [← h0]
    exact hh.continuousWithinAt
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hr'
  change 0 < r at hr
  change r < 1 at hr'
  have hm : Relaxed c ((1-r) • Y + r • Z) := by
    constructor
    · simp [hy.1,hz.1]
    · intro s t hst
      simp only [BoundedContinuousFunction.add_apply,BoundedContinuousFunction.smul_apply]
      apply le_trans (dist_add_add_le _ _ _ _)
      rw [dist_smul₀,dist_smul₀,Real.norm_of_nonneg (sub_nonneg.mpr hr'.le),
        Real.norm_of_nonneg hr.le]
      linarith [mul_le_mul_of_nonneg_left (hy.2 _ _ hst) (sub_nonneg.mpr hr'.le),
        mul_le_mul_of_nonneg_left (hz.2 _ _ hst) hr.le]
  have hh := hmin _ hm
  rw [energy_mix _ _ _ hr.le hr'.le] at hh
  apply le_of_mul_le_mul_left _ hr
  unfold f
  linarith

end

lemma segment [NormedSpace ℝ E] {a b : Param} {x y : E} (hab : a < b)
    (hxy : dist x y ≤ c * (b.val - a.val)) :
    ∃ W : Param → E, W a = x ∧ W b = y ∧ ∀ p q : Param, p ≤ q →
      dist (W p) (W q) ≤ c * (q.val - p.val) := by
  have h : 0 < b.val - a.val := sub_pos.mpr hab
  refine ⟨fun p => x + ((p.val-a.val)/(b.val-a.val)) • (y-x),by simp,
    by simp [div_self h.ne'],?_⟩
  intro p q hpq
  have hp : p.val ≤ q.val := hpq
  rw [dist_add_left,dist_comm,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,
    ←sub_div,sub_sub_sub_cancel_right,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hp) h.le),
    ← dist_eq_norm,dist_comm y x]
  apply le_trans (mul_le_mul_of_nonneg_left hxy (div_nonneg (sub_nonneg.mpr hp) h.le))
  exact le_of_eq (by field_simp)

lemma interpolate [NormedSpace ℝ E] (n : ℕ) (s : ℕ → Param) (u : ℕ → E)
    (hc : 0 ≤ c) (hs : ∀ i < n, s i < s (i+1))
    (hu : ∀ i < n, dist (u i) (u (i+1)) ≤ c * ((s (i+1)).val - (s i).val)) :
    ∃ W : Param → E, (∀ i ≤ n, W (s i) = u i) ∧
      ∀ p q : Param, p ≤ q → dist (W p) (W q) ≤ c * (q.val - p.val) := by
  induction n with
  | zero =>
    refine ⟨fun _ => u 0,fun i hi => by rw [Nat.eq_zero_of_le_zero hi],fun p q h => ?_⟩
    rw [dist_self]
    exact mul_nonneg hc (sub_nonneg.mpr h)
  | succ n ih =>
    obtain ⟨W,hw,hW⟩ := ih (fun i hi => hs i (by omega)) (fun i hi => hu i (by omega))
    obtain ⟨R,hR₁,hR₂,hR⟩ := segment (hs n (Nat.lt_succ_self _)) (hu n (Nat.lt_succ_self _))
    have hm' (i j : ℕ) (hi : i ≤ j) (hj : j ≤ n) : s i ≤ s j := by
      induction j,hi using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (ih (by omega)).trans (hs j (by omega)).le
    have hm (i : ℕ) (hi : i ≤ n) : s i ≤ s n := hm' i n hi le_rfl
    refine ⟨fun t => if t ≤ s n then W t else R t,?_,?_⟩
    · intro i hi
      dsimp only
      rcases Nat.eq_or_lt_of_le hi with h|h
      · subst i
        rw [if_neg (hs n (Nat.lt_succ_self _)).not_ge,hR₂]
      · rw [if_pos (hm i (by omega)),hw i (by omega)]
    · intro p q h
      dsimp only
      by_cases hp : p ≤ s n
      · rw [if_pos hp]
        by_cases hq : q ≤ s n
        · rw [if_pos hq]; exact hW _ _ h
        rw [if_neg hq]
        have h₁ := hW _ _ hp
        have h₂ := hR _ _ (le_of_not_ge hq)
        rw [hw n le_rfl] at h₁
        rw [hR₁] at h₂
        linarith [dist_triangle (W p) (u n) (R q)]
      rw [if_neg hp,if_neg (fun hq => hp (h.trans hq))]
      exact hR _ _ h

lemma nodes_iff [NormedSpace ℝ E] {n : ℕ} {s : ℕ → Param}
    (hc : 0 ≤ c) (h0 : s 0 = start) (hn : s n = finish)
    (hs : ∀ i < n, s i < s (i+1)) (u : ℕ → E) :
    Nodes c n s u ↔ ∃ Z, Fitted c n s u Z := by
  constructor
  · rintro ⟨hu,hd⟩
    obtain ⟨W,hw,hW⟩ := interpolate n s u hc hs hd
    have hh : LipschitzWith ⟨c,hc⟩ W := by
      apply LipschitzWith.of_dist_le_mul
      intro p q
      wlog hp : p ≤ q generalizing p q
      · rw [dist_comm,dist_comm p q]; exact this q p (le_of_not_ge hp)
      rw [dist_comm p q,Subtype.dist_eq,Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show p.val ≤ q.val from hp))]
      exact hW p q hp
    refine ⟨BoundedContinuousFunction.mkOfCompact ⟨W,hh.continuous⟩,⟨?_,hW⟩,hw⟩
    change W start = W finish
    rw [← h0,←hn,hw 0 (Nat.zero_le _),hw n le_rfl,hu]
  · rintro ⟨Z,⟨he,hd⟩,hz⟩
    refine ⟨?_,fun i hi => ?_⟩
    · rw [←hz 0 (Nat.zero_le _),←hz n le_rfl,h0,hn,he]
    rw [←hz i hi.le,←hz (i+1) hi]
    exact hd _ _ (hs i hi).le

lemma quadrature {n : ℕ} (a : ℕ → ℝ) (hs : ∀ i < n, a i < a (i+1))
    (f : ℝ → ℝ) (hf : Continuous f) (B : ℝ)
    (hb : ∀ i < n, ∀ t ∈ Icc (a i) (a (i+1)), |f t - f (a i)| ≤ B) :
    |(∫ t in a 0..a n, f t) - ∑ i ∈ Finset.range n, (a (i+1)-a i) * f (a i)| ≤
      (a n - a 0) * B := by
  have ht : ∑ i ∈ Finset.range n, ∫ t in a i..a (i+1), f t = ∫ t in a 0..a n, f t :=
    intervalIntegral.sum_integral_adjacent_intervals fun _ _ => hf.intervalIntegrable _ _
  rw [←ht,←Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ i ∈ Finset.range n, (a (i+1)-a i)*B := by
      apply Finset.sum_le_sum
      intro i hi
      have ih := Finset.mem_range.mp hi
      have hg : Continuous (fun t => f t - f (a i)) := hf.sub continuous_const
      have hle := (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun t => f t - f (a i)) (hs i ih).le).trans
        (intervalIntegral.integral_mono_on (hs i ih).le (hg.abs.intervalIntegrable _ _)
          ((continuous_const (y := B)).intervalIntegrable _ _) (hb i ih))
      rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,
        intervalIntegral.integral_const] at hle
      exact hle
    _ = _ := by rw [←Finset.sum_mul,Finset.sum_range_sub]

lemma cost_error {n : ℕ} {s : ℕ → Param} {δ : ℝ}
    (h0 : s 0 = start) (hn : s n = finish) (hs : ∀ i < n, s i < s (i+1))
    (hδ : ∀ i < n, (s (i+1)).val - (s i).val ≤ δ)
    (hx : Relaxed 1 X) (hc : 0 ≤ c) (hc' : c ≤ 1) (hy : Relaxed c Y) (hh : Anchor X Y) :
    |energy X Y - cost X n s (Y ∘ s)| ≤ 4 * period * δ * (3*‖X‖ + period) := by
  let f (t : ℝ) := dist (X (clip t)) (Y (clip t)) ^ 2
  have hf : Continuous f := ((X.continuous.comp clip_cont).dist (Y.continuous.comp clip_cont)).pow 2
  have he (p : Param) : f p.val = dist (X p) (Y p)^2 := by
    have h : clip p.val = p := Set.projIcc_of_mem _ p.property
    unfold f
    rw [h]
  have hb : ∀ i < n, ∀ t ∈ Icc (s i).val (s (i+1)).val,
      |f t - f (s i).val| ≤ 4 * δ * (3*‖X‖ + period) := by
    intro i hi t ht
    let p : Param := ⟨t,(s i).property.1.trans ht.1,ht.2.trans (s (i+1)).property.2⟩
    have h₁ := hx.2 (s i) p ht.1
    have h₂ := (hy.2 (s i) p ht.1).trans
      (mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr ht.1))
    have hd : p.val - (s i).val ≤ δ := (sub_le_sub ht.2 le_rfl).trans (hδ i hi)
    have hsub : |dist (X p) (Y p) - dist (X (s i)) (Y (s i))| ≤ 2 * δ := by
      have h₃ := dist_triangle4 (X p) (X (s i)) (Y (s i)) (Y p)
      have h₄ := dist_triangle4 (X (s i)) (X p) (Y p) (Y (s i))
      rw [dist_comm (X p) (X (s i))] at h₃
      rw [dist_comm (Y p) (Y (s i))] at h₄
      rw [abs_sub_le_iff]
      constructor <;> linarith
    change |f p.val - _| ≤ _
    rw [he,he,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    have hup := add_le_add (residual_bound hc hc' hy hh p) (residual_bound hc hc' hy hh (s i))
    linarith [mul_le_mul hsub hup (add_nonneg dist_nonneg dist_nonneg)
      ((abs_nonneg _).trans hsub)]
  have hq := quadrature (n := n) (fun i => (s i).val) (fun i hi => hs i hi)
    f hf _ hb
  simp only [he,h0,hn,start,finish,sub_zero] at hq
  unfold energy cost
  simpa only [Function.comp_apply,show 4 * period * δ * (3*‖X‖ + period) =
    period * (4 * δ * (3*‖X‖ + period)) by ring] using hq

lemma cost_anchor {n : ℕ} {s : ℕ → Param} (hn : 0 < n) (hs : ∀ i < n, s i < s (i+1))
    (h : cost X n s (Z ∘ s) ≤ cost X n s ((0 : Curve E) ∘ s)) : Anchor X Z := by
  unfold Anchor
  by_contra! he
  apply h.not_gt
  apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
  intro i hi
  apply mul_lt_mul_of_pos_left _ (sub_pos.mpr (show (s i).val < (s (i+1)).val from
    hs i (Finset.mem_range.mp hi)))
  exact pow_lt_pow_left₀ (he _) dist_nonneg (by decide)

lemma cost_same {n : ℕ} {s : ℕ → Param} {u : ℕ → E}
    (h : Fitted c n s u Z) : cost X n s (Z ∘ s) = cost X n s u := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.comp_apply,h.2 i (Finset.mem_range.mp hi).le]

lemma mesh [ProperSpace E] [InnerProductSpace ℝ E] (hx : Relaxed 1 X)
    (hy : Relaxed c Y) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hmin : ∀ Z, Relaxed c Z → energy X Y ≤ energy X Z) : MeshSolution X Y c := by
  intro n s hn h₀ h₁ hs
  have hn' := nodes_iff (E := E) hc h₀ h₁ hs
  have hfit (Z : Curve E) (hz : Relaxed c Z) : Nodes c n s (Z ∘ s) :=
    (hn' _).mpr ⟨Z,hz,fun _ _ => rfl⟩
  refine ⟨hn',?_,?_⟩
  · have hf : Continuous (fun Z : Curve E => cost X n s (Z ∘ s)) := by
      unfold cost
      exact continuous_finsetSum _ (fun i _ =>
        continuous_const.mul ((continuous_const.dist (continuous_eval_const (s i))).pow 2))
    obtain ⟨W,hw,hW⟩ := minimize X hc _ hf (fun _ => cost_anchor hn hs)
    refine ⟨W ∘ s,hfit W hw,fun u hu => ?_⟩
    obtain ⟨Z,hz⟩ := (hn' u).mp hu
    exact (hW Z hz.1).trans_eq (cost_same hz)
  · intro δ hδ u hu Z hz
    have hb (W : Curve E) (hw : Relaxed c W) :
        cost X n s (Z ∘ s) ≤ cost X n s (W ∘ s) :=
      (cost_same hz).trans_le (hu.2 _ (hfit W hw))
    have hY := energy_anchor (hmin _ (zero_relaxed hc))
    have hZ := cost_anchor hn hs (hb _ (zero_relaxed hc))
    have heY := abs_sub_le_iff.mp (cost_error h₀ h₁ hs hδ hx hc hc' hy hY)
    have heZ := abs_sub_le_iff.mp (cost_error h₀ h₁ hs hδ hx hc hc' hz.1 hZ)
    linarith [error_bound hy hz.1 hmin,hb Y hy]

end OMA.S_mo_204471


open OMA.S_mo_204471

theorem OMA.solution : type_of% @OMA.S_mo_204471.main := by
  intro E _ _ _ X c hx hc hc'
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨Y,hy,hmin⟩ := optimizer X hc
  refine ⟨Y,hy,exact_relaxation hx hy hc hc' hmin,
    fun _ hz => error_bound hy hz hmin,?_,mesh (hx.relaxed zero_le_one) hy hc hc' hmin⟩
  intro Z hz
  have hZ : Relaxed c Z := hz.elim id fun h => h.relaxed hc
  refine ⟨hmin _ hZ,⟨fun he => ?_,fun h => by rw [h]⟩⟩
  by_contra hn
  obtain ⟨p,hp⟩ : ∃ p, Y p ≠ Z p := by
    by_contra! h
    exact hn (BoundedContinuousFunction.ext (fun p => (h p).symm))
  have hp' : energy Y Y < energy Y Z :=
    energy_lt (fun t => by simp) ⟨p,by simpa using dist_pos.mpr hp⟩
  rw [energy_self] at hp'
  linarith [error_bound hy hZ hmin]
