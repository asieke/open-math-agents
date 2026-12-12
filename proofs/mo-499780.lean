import OMAStatements.S_mo_499780

open Set Filter Real
open scoped RealInnerProductSpace Topology BigOperators

namespace OMA.S_mo_499780

section

variable {X : Type} [MetricSpace X] {n : ℕ}

def Round (u : X → V n) :=
  (∀ x y, ⟪u x,u y⟫ = K x y) ∧ (∀ v : V n, ‖v‖ = 1 → ∃ x, u x = v)

lemma unit_of_pair {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : X → H} (hu : ∀ x y, ⟪u x,u y⟫ = K x y) (x : X) : ‖u x‖ = 1 := by
  have h := hu x x
  rw [real_inner_self_eq_norm_sq,K,dist_self,Real.cos_zero] at h
  nlinarith [norm_nonneg (u x)]

lemma dist_of_pair (hb : ∀ x y : X, dist x y ≤ π) {u : X → V n}
    (hu : ∀ x y, ⟪u x,u y⟫ = K x y) (x y : X) :
    dist x y = arccos ⟪u x,u y⟫ := by
  rw [hu,K,Real.arccos_cos dist_nonneg (hb _ _)]

lemma three_ray_obstruction {x y z : X} (h : K x y + K y z + K z x < -(3/2 : ℝ))
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ¬ ∃ f : X → H, ∀ p q, ⟪f p,f q⟫ = K p q := by
  rintro ⟨f,hf⟩
  have hs := sq_nonneg ‖f x + f y + f z‖
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,real_inner_comm (f z) (f x),
    hf,hf,hf,unit_of_pair hf,unit_of_pair hf,unit_of_pair hf] at hs
  linarith

lemma radial_distance {u : X → V n} (h : ∀ x y, ⟪u x,u y⟫ = K x y)
    (x y : X) (a b : ℝ) : ‖a • u x - b • u y‖^2 = D x y a b := by
  rw [norm_sub_sq_real,norm_smul,norm_smul,unit_of_pair h,unit_of_pair h,
    real_inner_smul_left,inner_smul_right,h,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_one,mul_one,sq_abs,sq_abs,D]
  ring

end

section

variable {X : Type} [MetricSpace X] {n : ℕ}

lemma radial_iff [Nonempty X] : Euclidean X n ↔ ∃ u : X → V n, Round u := by
  constructor
  · rintro ⟨F,h0,hF,hv⟩
    have hnorm : ∀ x a, 0 ≤ a → ‖F x a‖^2 = a^2 := by
      intro x a ha
      simpa [h0,D] using hF x x a 0 ha le_rfl
    refine ⟨fun x => F x 1,fun x y => ?_,fun v hv' => ?_⟩
    · have h := hF x y 1 1 zero_le_one zero_le_one
      rw [norm_sub_sq_real,hnorm _ _ zero_le_one,hnorm _ _ zero_le_one,D] at h
      linarith
    · obtain ⟨x,a,ha,rfl⟩ := hv v
      have he := hnorm x a ha
      rw [hv'] at he
      have ha' : a = 1 := by nlinarith
      exact ⟨x,by rw [ha']⟩
  · rintro ⟨u,hu,hv⟩
    refine ⟨fun x a => a • u x,fun x => zero_smul _ _,fun x y a b _ _ =>
      radial_distance hu x y a b,fun v => ?_⟩
    by_cases hz : v = 0
    · obtain ⟨x⟩ := ‹Nonempty X›
      exact ⟨x,0,le_rfl,by simp [hz]⟩
    have hne := norm_ne_zero_iff.mpr hz
    obtain ⟨x,hx⟩ := hv (‖v‖⁻¹ • v) (by rw [norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),inv_mul_cancel₀ hne])
    exact ⟨x,‖v‖,norm_nonneg _,by simp [hx,smul_inv_smul₀ hne]⟩

lemma exact_approx {u : X → V n} (h : Round u) : Approx X n := by
  intro ε hε
  refine ⟨u,fun x => ?_,fun x y => ?_,fun v hv => ?_⟩
  · simpa [unit_of_pair h.1] using hε.le
  · have ht := radial_distance h.1 x y 1 1
    simp only [one_smul] at ht
    simpa [ht] using hε.le
  · obtain ⟨x,hx⟩ := h.2 v hv
    exact ⟨x,by simpa [hx] using hε.le⟩

end

section

variable {X : Type} [MetricSpace X] {n : ℕ}

abbrev UnitDir (n : ℕ) := ↥(Metric.sphere (0 : V n) 1)

lemma dir_norm (v : UnitDir n) : ‖(v : V n)‖ = 1 := by
  simp

lemma round_compact (hb : ∀ x y : X, dist x y ≤ π) {u : X → V n} (hu : Round u) :
    CompactSpace X := by
  choose g hg using fun v : UnitDir n => hu.2 v (dir_norm v)
  have hc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun v => tendsto_iff_dist_tendsto_zero.mpr ?_
    have hh : Continuous (fun w : UnitDir n => arccos ⟪(w : V n),(v : V n)⟫) := by
      fun_prop
    have ht := hh.tendsto v
    simpa only [dist_of_pair hb hu.1,hg,real_inner_self_eq_norm_sq,dir_norm,
      one_pow,Real.arccos_one] using ht
  have hr : Set.range g = univ := by
    apply eq_univ_of_forall
    intro x
    let v : UnitDir n := ⟨u x,by simp [unit_of_pair hu.1]⟩
    refine ⟨v,dist_eq_zero.mp ?_⟩
    rw [dist_of_pair hb hu.1,hg]
    change arccos ⟪u x,u x⟫ = 0
    rw [real_inner_self_eq_norm_sq,unit_of_pair hu.1,one_pow,Real.arccos_one]
  have : CompactSpace (UnitDir n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact ⟨hr ▸ isCompact_range hc⟩

end

section

variable {X : Type} [MetricSpace X] {n : ℕ}

abbrev B2 (n : ℕ) := ↥(Metric.closedBall (0 : V n) 2)
abbrev Witness (X : Type) (n : ℕ) := (X → B2 n) × (UnitDir n → X)

/-- The mixed pairings avoid evaluating a discontinuous approximation
at a point which itself varies with the approximation. -/
def Constraints (X : Type) [MetricSpace X] (n : ℕ) (ε : ℝ) : Set (Witness X n) :=
  {w | (∀ x y, |⟪(w.1 x : V n),(w.1 y : V n)⟫ - K x y| ≤ ε) ∧
       (∀ x, ∀ v : UnitDir n, |⟪(w.1 x : V n),(v : V n)⟫ - K x (w.2 v)| ≤ ε)}

lemma constraints_closed (ε : ℝ) : IsClosed (Constraints X n ε) := by
  simp only [Constraints,K,ofPred_and,ofPred_forall]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro y
    exact isClosed_le (by fun_prop) continuous_const
  · apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro v
    exact isClosed_le (by fun_prop) continuous_const

lemma constraints_mono {a b : ℝ} (h : a ≤ b) : Constraints X n a ⊆ Constraints X n b :=
  fun _ hw => ⟨fun x y => (hw.1 x y).trans h,fun x v => (hw.2 x v).trans h⟩

end

section

variable {X : Type} [MetricSpace X] {n : ℕ}

lemma constraints_nonempty (ha : Approx X n) (ε : ℝ) (hε : 0 < ε) :
    (Constraints X n ε).Nonempty := by
  let δ := min 1 (ε/4)
  have hp : 0 < δ := by unfold δ; positivity
  have hl : δ ≤ 1 := min_le_left _ _
  have hr : δ ≤ ε/4 := min_le_right _ _
  obtain ⟨f,hf,hd,ho⟩ := ha δ hp
  have hnorm : ∀ x, ‖f x‖ ≤ 2 := fun x => by nlinarith [(abs_le.mp (hf x)).2]
  have hpair : ∀ x y, |⟪f x,f y⟫ - K x y| ≤ 2*δ := by
    intro x y
    have hx := abs_le.mp (hf x)
    have hy := abs_le.mp (hf y)
    have h := hd x y
    rw [norm_sub_sq_real,D,abs_le] at h
    rw [abs_le]
    constructor <;> linarith
  choose g hg using fun v : UnitDir n => ho v (dir_norm v)
  let w : Witness X n := (fun x => ⟨f x,by simpa [Metric.mem_closedBall] using hnorm x⟩,g)
  refine ⟨w,fun x y => (hpair x y).trans (by linarith),fun x v => ?_⟩
  have h := (abs_real_inner_le_norm (f x) (f (g v) - (v : V n))).trans
    (mul_le_mul (hnorm x) (hg v) (norm_nonneg _) (by norm_num))
  rw [inner_sub_right,abs_le] at h
  change |⟪f x,(v : V n)⟫ - K x (g v)| ≤ ε
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hpair x (g v))]

end

section

variable {X : Type} [MetricSpace X] {n : ℕ}

lemma approx_round [CompactSpace X] (ha : Approx X n) : ∃ u : X → V n, Round u := by
  have : CompactSpace (B2 n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let C := fun ε : {ε : ℝ // 0 < ε} => Constraints X n ε
  have : Nonempty ({ε : ℝ // 0 < ε}) := ⟨⟨1,by simp⟩⟩
  have hd : Directed (· ⊇ ·) C := by
    intro a b
    refine ⟨⟨min (a:ℝ) b,lt_min a.property b.property⟩,?_,?_⟩
    · exact constraints_mono (min_le_left _ _)
    · exact constraints_mono (min_le_right _ _)
  obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hd (fun ε => constraints_nonempty ha ε ε.property)
      (fun ε => (constraints_closed _).isCompact) (fun ε => constraints_closed _)
  have hw' := mem_iInter.mp hw
  let u := fun x => (w.1 x : V n)
  have hp : ∀ x y, ⟪u x,u y⟫ = K x y := fun x y =>
    eq_of_abs_sub_le_all fun ε hε => (hw' ⟨ε,hε⟩).1 x y
  refine ⟨u,hp,fun v hv => ?_⟩
  let q : UnitDir n := ⟨v,by simpa using hv⟩
  let x := w.2 q
  have hx : ⟪u x,v⟫ = K x x :=
    eq_of_abs_sub_le_all fun ε hε => (hw' ⟨ε,hε⟩).2 x q
  refine ⟨x,sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  have hz := norm_sub_sq_real (u x) v
  rw [hx,K,dist_self,Real.cos_zero,hv,unit_of_pair hp] at hz
  nlinarith

end

section

variable {X : Type} [MetricSpace X] {n : ℕ}

lemma quarter_norm {u : X → V n} (hu : ∀ x y, ⟪u x,u y⟫ = K x y)
    {x y : X} (hxy : dist x y = π/2) (t : ℝ) :
    ‖cos t • u x + sin t • u y‖ = 1 := by
  have h := norm_add_sq_real (cos t • u x) (sin t • u y)
  rw [norm_smul,norm_smul,unit_of_pair hu,unit_of_pair hu,mul_one,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,real_inner_smul_left,inner_smul_right,
    hu,K,hxy,Real.cos_pi_div_two] at h
  nlinarith [Real.sin_sq_add_cos_sq t,norm_nonneg (cos t • u x + sin t • u y)]

lemma interpolate {u : X → V n} (hu : ∀ x y, ⟪u x,u y⟫ = K x y)
    {x y z : X} {t : ℝ} (hxy : dist x y = π/2)
    (hx : dist x z = t) (hy : dist y z = π/2-t) :
    u z = cos t • u x + sin t • u y := by
  apply Eq.symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h := norm_sub_sq_real (cos t • u x + sin t • u y) (u z)
  rw [quarter_norm hu hxy,unit_of_pair hu,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,hu,hu,K,K,hx,hy,Real.cos_pi_div_two_sub] at h
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma quarter_parameters {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ t ∈ Icc (0:ℝ) (π/2), r * cos t = a ∧ r * sin t = b := by
  let r := √(a^2+b^2)
  have hr : 0 < r := by unfold r; positivity
  have he : r^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have hu : a/r ≤ 1 := (div_le_iff₀ hr).mpr (by nlinarith)
  have hp : 0 ≤ a/r := by positivity
  let t := arccos (a/r)
  have hc : r*cos t = a := by unfold t; rw [Real.cos_arccos (by linarith) hu,mul_div_cancel₀ _ hr.ne']
  have ht : t ∈ Icc (0:ℝ) (π/2) := ⟨Real.arccos_nonneg _,Real.arccos_le_pi_div_two.mpr hp⟩
  refine ⟨r,hr.le,t,ht,hc,?_⟩
  have hn : 0 ≤ sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])
  have hs : (r*cos t)^2 + (r*sin t)^2 = r^2 := by
    rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]
  rw [hc] at hs
  nlinarith [mul_nonneg hr.le hn]

end

section

variable {X : Type} [MetricSpace X] {n : ℕ}

noncomputable def axis (i : Fin n) : V n := EuclideanSpace.single i 1

lemma norm_axis (i : Fin n) : ‖axis i‖ = 1 := by simp [axis]

lemma dot_axis (i : Fin n) (v : V n) : ⟪v,axis i⟫ = v i := by
  simp [axis,EuclideanSpace.inner_single_right]

lemma dot_expand (v w : V n) : ⟪v,w⟫ = ∑ i, v i * w i := by
  simp only [PiLp.inner_apply,Real.inner_apply]

lemma round_intrinsic (hb : ∀ x y : X, dist x y ≤ π) {u : X → V n}
    (hu : Round u) : Intrinsic X n := by
  choose p hp using fun i : Fin n => hu.2 (axis i) (norm_axis i)
  refine ⟨⟨p,fun i j hij => ?_,fun i => ?_,fun x y => ?_⟩,fun x y hxy t ht => ?_⟩
  · rw [dist_of_pair hb hu.1,hp,hp,dot_axis]
    simp [axis,hij.symm]
  · obtain ⟨q,hq⟩ := hu.2 (-u (p i)) (by rw [norm_neg,unit_of_pair hu.1])
    refine ⟨q,?_⟩
    rw [dist_of_pair hb hu.1,hq,inner_neg_right,real_inner_self_eq_norm_sq,
      unit_of_pair hu.1,one_pow,Real.arccos_neg_one]
  · simp only [← hu.1,hp,dot_axis]
    exact dot_expand _ _
  · obtain ⟨z,hz⟩ := hu.2 _ (quarter_norm hu.1 hxy t)
    have h1 : ⟪u x,u y⟫ = 0 := by rw [hu.1,K,hxy,Real.cos_pi_div_two]
    have h2 : ⟪u y,u x⟫ = 0 := by rw [real_inner_comm,h1]
    have h3 : 0 < π := Real.pi_pos
    refine ⟨z,?_,?_⟩
    · rw [dist_of_pair hb hu.1,hz,inner_add_right,inner_smul_right,inner_smul_right,
        h1,real_inner_self_eq_norm_sq,unit_of_pair hu.1,one_pow,mul_one,mul_zero,
        add_zero,Real.arccos_cos ht.1 (by linarith [ht.2])]
    · rw [dist_of_pair hb hu.1,hz,inner_add_right,inner_smul_right,inner_smul_right,
        h2,real_inner_self_eq_norm_sq,unit_of_pair hu.1,one_pow,mul_one,mul_zero,
        zero_add,← Real.cos_pi_div_two_sub,Real.arccos_cos (by linarith [ht.2]) (by linarith [ht.1])]

end

section

variable {X : Type} [MetricSpace X] {n : ℕ}

def InCone (u : X → V n) (v : V n) := ∃ x, ∃ a : ℝ, 0 ≤ a ∧ a • u x = v

lemma cone_add (hb : ∀ x y : X, dist x y ≤ π) {u : X → V n}
    (hu : ∀ x y, ⟪u x,u y⟫ = K x y) (hi : Intrinsic X n)
    {v w : V n} (hv : InCone u v) (hw : InCone u w) (h : ⟪v,w⟫ = 0) :
    InCone u (v+w) := by
  obtain ⟨x,a,ha,rfl⟩ := hv
  obtain ⟨y,b,hb',rfl⟩ := hw
  rcases ha.eq_or_lt with h0|ha'
  · rw [← h0,zero_smul,zero_add]
    exact ⟨y,b,hb',rfl⟩
  rcases hb'.eq_or_lt with h0|hb''
  · rw [← h0,zero_smul,add_zero]
    exact ⟨x,a,ha,rfl⟩
  rw [real_inner_smul_left,inner_smul_right] at h
  have ho : ⟪u x,u y⟫ = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha'.ne')).resolve_left hb''.ne'
  have hd : dist x y = π/2 := by rw [dist_of_pair hb hu,ho,Real.arccos_zero]
  obtain ⟨r,hr,t,ht,he,hf⟩ := quarter_parameters ha' hb''
  obtain ⟨z,hx,hy⟩ := hi.2 x y hd t ht
  refine ⟨z,r,hr,?_⟩
  rw [interpolate hu hd hx hy,smul_add,smul_smul,smul_smul,he,hf]

lemma cone_axes {u : X → V n} (hu : ∀ x y, ⟪u x,u y⟫ = K x y)
    {p : Fin n → X} (hp : ∀ i, u (p i) = axis i)
    (hq : ∀ i, ∃ q, dist (p i) q = π) (i : Fin n) (r : ℝ) :
    InCone u (r • axis i) := by
  rcases le_total 0 r with h|h
  · exact ⟨p i,r,h,by rw [hp]⟩
  obtain ⟨q,hq'⟩ := hq i
  have he : u q = -u (p i) := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    apply norm_eq_zero.mp
    have h' := norm_add_sq_real (u (p i)) (u q)
    rw [hu,K,hq',Real.cos_pi,unit_of_pair hu,unit_of_pair hu] at h'
    nlinarith
  exact ⟨q,-r,neg_nonneg.mpr h,by rw [he,hp,neg_smul,smul_neg,neg_neg]⟩

end

section

variable {X : Type} [MetricSpace X] {n : ℕ}

lemma cone_full [Nonempty X] (hb : ∀ x y : X, dist x y ≤ π) {u : X → V n}
    (hu : ∀ x y, ⟪u x,u y⟫ = K x y) (hi : Intrinsic X n)
    (ha : ∀ i : Fin n, ∀ r : ℝ, InCone u (r • axis i)) :
    ∀ s : Finset (Fin n), ∀ v : V n, (∀ j ∉ s, v j = 0) → InCone u v := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v hv
    have he : v = 0 := PiLp.ext fun i => hv i (by simp)
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨x,0,le_rfl,by rw [he,zero_smul]⟩
  | @insert i s hi' ih =>
    intro v hv
    let w := v - v i • axis i
    have hw : ∀ j ∉ s, w j = 0 := by
      intro j hj
      by_cases h : j = i
      · subst j
        simp [w,axis]
      · have hz := hv j (by simp [h,hj])
        simp [w,axis,h,hz]
    have ho : ⟪w,v i • axis i⟫ = 0 := by rw [inner_smul_right,dot_axis,hw i hi',mul_zero]
    have h := cone_add hb hu hi (ih w hw) (ha i (v i)) ho
    simpa [w] using h

lemma intrinsic_round [Nonempty X] (hb : ∀ x y : X, dist x y ≤ π) (hi : Intrinsic X n) :
    ∃ u : X → V n, Round u := by
  obtain ⟨p,hp,hq,hk⟩ := hi.1
  let u := fun x : X => (WithLp.toLp 2 (fun i => K x (p i)) : V n)
  have hu : ∀ x y, ⟪u x,u y⟫ = K x y := fun x y => by rw [dot_expand,hk x y]
  have he : ∀ i, u (p i) = axis i := by
    intro i
    apply PiLp.ext
    intro j
    by_cases h : j = i
    · subst j
      simp [u,axis,K]
    · simp [u,axis,K,h,hp i j (Ne.symm h)]
  refine ⟨u,hu,fun v hv => ?_⟩
  obtain ⟨x,a,ha,hx⟩ := cone_full hb hu hi (cone_axes hu he hq) Finset.univ v (by simp)
  have hn := congrArg norm hx
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,unit_of_pair hu,mul_one,hv] at hn
  exact ⟨x,by simpa [hn] using hx⟩

end

end OMA.S_mo_499780

open OMA.S_mo_499780

theorem OMA.solution : type_of% @OMA.S_mo_499780.main := by
  intro X _ _ n hb
  refine ⟨fun x y a b => ?_,?_,?_,fun x y z => three_ray_obstruction⟩
  · unfold D K
    ring
  · rw [radial_iff]
    exact ⟨fun ⟨_,h⟩ => round_intrinsic hb h,intrinsic_round hb⟩
  · rw [radial_iff]
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨round_compact hb hu,exact_approx hu⟩
    · rintro ⟨hc,ha⟩
      exact approx_round ha
