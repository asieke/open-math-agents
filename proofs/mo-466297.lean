import OMAStatements.S_mo_466297

open Set Filter Metric
open scoped RealInnerProductSpace Topology

namespace OMA.S_mo_466297

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : E → E → ℝ} {f : E → E} {e δ r : ℝ} {x y z : E}

omit [InnerProductSpace ℝ E] in
lemma id_upper (he : 0 ≤ e) (hu : e < 1) (hd : Relative D r e) :
    Accuracy D r id (e/(1-e)) := by
  intro x y hx hy
  simp only [id_eq,abs_sub_comm (‖x-y‖^2)]
  have h := hd x y hx hy
  refine h.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 1-e)]
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp h).1 he]

lemma chart_covers [FiniteDimensional ℝ E] (hr : 0 < r) (hd : BallData D r e)
    (hf : Chart f r) (ha : Accuracy D r f δ) (hu : δ ≤ 1/2) :
    closedBall (0:E) (r/2) ⊆ f '' ball 0 r := by
  let S := f '' closedBall 0 r
  have hs : IsClosed S := ((isCompact_closedBall _ _).image_of_continuousOn hf.2.1).isClosed
  have hsub : f '' ball 0 r ⊆ S := image_mono ball_subset_closedBall
  apply IsPreconnected.subset_left_of_subset_union hf.2.2 hs.isOpen_compl
    (Set.disjoint_left.mpr fun _ hw hw' => hw' (hsub hw))
  · intro w hw
    by_cases h : w ∈ S
    · left
      obtain ⟨x,hx,rfl⟩ := h
      rw [mem_closedBall,dist_zero_right] at hx hw
      have h1 := ha x 0 hx (by simpa using hr.le)
      rw [hf.1,sub_zero,(hd.2 x hx).1,abs_le] at h1
      refine ⟨x,?_,rfl⟩
      rw [mem_ball,dist_zero_right]
      nlinarith [h1.1,mul_le_mul_of_nonneg_right hu (sq_nonneg ‖x‖),norm_nonneg (f x)]
    · exact Or.inr h
  · refine ⟨0,?_,0,mem_ball_self hr,hf.1⟩
    exact mem_closedBall_self (by positivity)
  · exact (convex_closedBall _ _).isPreconnected

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : E → E → ℝ} {f : E → E} {e δ r : ℝ} {x y z : E}

omit [InnerProductSpace ℝ E] in
lemma compare_chord (he : 0 ≤ e) (hu : e ≤ 1/4) (hd : Relative D r e)
    (ha : Accuracy D r f δ) (_hδ : 0 ≤ δ) (hδ' : δ ≤ 2*e)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    |‖f x-f y‖^2 - ‖x-y‖^2| ≤ (5*e)*‖x-y‖^2 := by
  have h := hd x y hx hy
  have h1 : D x y ^2 ≤ 2*‖x-y‖^2 := by
    linarith [sq_nonneg ‖x-y‖,(abs_le.mp h).2,mul_le_mul_of_nonneg_right hu (sq_nonneg ‖x-y‖)]
  have h2 := (ha x y hx hy).trans (mul_le_mul hδ' h1 (sq_nonneg _) (by positivity))
  exact (abs_sub_le _ (D x y ^2) _).trans ((add_le_add h2 h).trans (by linarith))

lemma compare_inner (he : 0 ≤ e) (hu : e ≤ 1/4) (hd : Relative D r e)
    (hf : Chart f r) (ha : Accuracy D r f δ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 2*e)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    |⟪f x,f y⟫ - ⟪x,y⟫| ≤ 15*e*r^2 := by
  have h0 : ‖(0:E)‖ ≤ r := by rw [norm_zero]; exact (norm_nonneg x).trans hx
  have h := compare_chord he hu hd ha hδ hδ' hx hy
  have h1 := compare_chord he hu hd ha hδ hδ' hx h0
  have h2 := compare_chord he hu hd ha hδ hδ' hy h0
  have h3 : ‖x-y‖ ≤ r+r := (norm_sub_le _ _).trans (add_le_add hx hy)
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2)
    (show 0 ≤ 5*e by positivity)
  have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (show 0 ≤ 5*e by positivity)
  have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2)
    (show 0 ≤ 5*e by positivity)
  rw [hf.1,sub_zero,sub_zero,abs_le] at h1 h2
  rw [abs_le,norm_sub_sq_real,norm_sub_sq_real] at h
  rw [norm_sub_sq_real] at h4
  rw [abs_le]
  constructor <;> linarith only [h,h1,h2,h4,h5,h6]

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : E → E → ℝ} {f : E → E} {e δ r : ℝ} {x y z : E}

lemma barycenter [FiniteDimensional ℝ E] (hr : 0 < r) (he : 0 ≤ e) (hu : e ≤ 1/4)
    (hd : BallData D r e) (hf : Chart f r) (ha : Accuracy D r f δ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 2*e) (hx : ‖x‖ ≤ r) :
    ‖f x+f (-x)‖ ≤ 60*e*r := by
  let m := f x + f (-x)
  change ‖m‖ ≤ _
  by_cases hz : m = 0
  · rw [hz,norm_zero]
    positivity
  have hp := norm_pos_iff.mpr hz
  let v := (r/2/‖m‖) • m
  have hv : ‖v‖ = r/2 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  have hv' : v ∈ closedBall 0 (r/2) := by rw [mem_closedBall,dist_zero_right,hv]
  obtain ⟨z,hz',hF⟩ := chart_covers hr hd hf ha (by linarith) hv'
  rw [mem_ball,dist_zero_right] at hz'
  have h1 := compare_inner he hu hd.1 hf ha hδ hδ' hx hz'.le
  have h2 := compare_inner he hu hd.1 hf ha hδ hδ'
    (show ‖-x‖ ≤ r by rw [norm_neg]; exact hx) hz'.le
  rw [inner_neg_left] at h2
  have h3 : ⟪m,f z⟫ ≤ 30*e*r^2 := by
    unfold m
    rw [inner_add_left]
    linarith [(abs_le.mp h1).2,(abs_le.mp h2).2]
  rw [hF,show v = (r/2/‖m‖) • m from rfl,inner_smul_right,real_inner_self_eq_norm_sq,
    sq ‖m‖,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at h3
  apply le_of_mul_le_mul_left _ hr
  linarith

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : E → E → ℝ} {f : E → E} {e δ r : ℝ} {x y z : E}

lemma quadrangle (a b c d : E) :
    ‖a-c‖^2 + ‖a-d‖^2 + ‖b-c‖^2 + ‖b-d‖^2 - ‖a-b‖^2 - ‖c-d‖^2 =
    ‖(a+b)-(c+d)‖^2 := by
  simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_left,inner_add_right]
  ring

omit [InnerProductSpace ℝ E] in
lemma sides_bound {F : E → E → ℝ} (hx : ‖x‖ = r) (hy : ‖y‖ = r)
    (h : ∀ a b, ‖a‖ = r → ‖b‖ = r → |F a b ^2 - D a b ^2| ≤ δ * D a b ^2) :
    |sides F x y - sides D x y| ≤ δ * sides D x y := by
  have h1 := abs_le.mp (h x y hx hy)
  have h2 := abs_le.mp (h x (-y) hx (by rwa [norm_neg]))
  have h3 := abs_le.mp (h (-x) y (by rwa [norm_neg]) hy)
  have h4 := abs_le.mp (h (-x) (-y) (by rwa [norm_neg]) (by rwa [norm_neg]))
  unfold sides
  rw [abs_le]
  constructor <;> linarith only [h1,h2,h3,h4]

lemma sides_euclidean (hx : ‖x‖ = r) (hy : ‖y‖ = r) :
    sides (fun a b => ‖a-b‖) x y = 8*r^2 := by
  have h := quadrangle x (-x) y (-y)
  simp only [sub_neg_eq_add,add_neg_cancel,sub_zero,norm_zero,
    ← two_smul ℝ,norm_smul,Real.norm_eq_abs,hx,hy] at h
  norm_num at h
  unfold sides
  simp only [sub_neg_eq_add]
  linarith

lemma raw_bound (hd : Relative D r e) (hx : ‖x‖ = r) (hy : ‖y‖ = r) :
    |sides D x y - 8*r^2| ≤ 8*e*r^2 := by
  have h := sides_bound (F:=D) (D:=fun a b => ‖a-b‖) (δ:=e) hx hy
    (fun a b ha hb => hd a b ha.le hb.le)
  rw [sides_euclidean hx hy] at h
  linarith

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : E → E → ℝ} {f : E → E} {e δ r : ℝ} {x y z : E}

lemma distortion [FiniteDimensional ℝ E] (hr : 0 < r) (he : 0 ≤ e) (hu : e ≤ 1/4)
    (hd : BallData D r e) (hx : ‖x‖ = r) (hy : ‖y‖ = r)
    (hf : Chart f r) (hδ : 0 ≤ δ) (ha : Accuracy D r f δ) :
    |sides D x y - 8*r^2| ≤ 16*r^2*(δ+901*e^2) := by
  have h0 := raw_bound hd.1 hx hy
  by_cases hδ' : δ ≤ 2*e
  · let F := fun a b => ‖f a-f b‖
    have h1 := sides_bound (F:=F) (D:=D) (δ:=δ) hx hy (fun a b hh hk => ha a b hh.le hk.le)
    have h2 := ha x (-x) hx.le (by rw [norm_neg,hx])
    have h3 := ha y (-y) hy.le (by rw [norm_neg,hy])
    rw [(hd.2 x hx.le).2,hx,abs_le] at h2
    rw [(hd.2 y hy.le).2,hy,abs_le] at h3
    have h4 := quadrangle (f x) (f (-x)) (f y) (f (-y))
    change sides F x y - ‖f x-f (-x)‖^2 - ‖f y-f (-y)‖^2 = _ at h4
    have h5 : ‖(f x + f (-x)) - (f y + f (-y))‖ ≤ 120*e*r := by
      refine (norm_sub_le _ _).trans ?_
      linarith only [barycenter hr he hu hd hf ha hδ hδ' hx.le,
        barycenter hr he hu hd hf ha hδ hδ' hy.le]
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    have h7 := sq_nonneg ‖(f x + f (-x)) - (f y + f (-y))‖
    have h8 : δ * sides D x y ≤ δ*(8*r^2)+16*e^2*r^2 := by
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h0).2 hδ,
        mul_le_mul_of_nonneg_right hδ' (show 0 ≤ 8*e*r^2 by positivity)]
    rw [abs_le] at h1 ⊢
    constructor <;> linarith only [h1,h2,h3,h4,h6,h7,h8,show 0 ≤ e^2*r^2 by positivity]
  · have hs : 8*e ≤ 16*(δ+901*e^2) := by nlinarith
    exact h0.trans ((mul_le_mul_of_nonneg_right hs (sq_nonneg r)).trans_eq (by ring))

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : E → E → ℝ} {f : E → E} {e δ r : ℝ} {x y z : E}

lemma asymptotic [FiniteDimensional ℝ E] {G k c C : ℝ} (hG : 0 ≤ G)
    (hd : ∀ᶠ r in 𝓝[>] (0:ℝ), BallData D r (G*r^2)) (hs : Signal D k)
    (hc : c < k/12) (hC : G < C) : ∀ᶠ r in 𝓝[>] (0:ℝ),
        Accuracy D r id (C*r^2) ∧
        ∀ (f : E → E) (δ : ℝ), Chart f r → 0 ≤ δ → Accuracy D r f δ → c*r^2 < δ := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show 16*c < 4*k/3 by linarith)
  have h1 : ∀ᶠ r in 𝓝 (0:ℝ), G*r^2 < 1/4 :=
    (show Continuous (fun r : ℝ => G*r^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  have h2 : ∀ᶠ r in 𝓝 (0:ℝ), G < C*(1-G*r^2) :=
    (show Continuous (fun r : ℝ => C*(1-G*r^2)) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hC))
  have h3 : ∀ᶠ r in 𝓝 (0:ℝ), 16*(c+901*G^2*r^2) < a :=
    (show Continuous (fun r : ℝ => 16*(c+901*G^2*r^2)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using ha))
  filter_upwards [hd,hs a ha',self_mem_nhdsWithin,h1.filter_mono nhdsWithin_le_nhds,
    h2.filter_mono nhdsWithin_le_nhds,h3.filter_mono nhdsWithin_le_nhds]
      with r hD hS hr hu hv hw
  change 0 < r at hr
  have he : 0 ≤ G*r^2 := by positivity
  constructor
  · have h4 : G*r^2/(1-G*r^2) ≤ C*r^2 := by
      rw [div_le_iff₀ (by linarith : 0 < 1-G*r^2)]
      linarith [mul_le_mul_of_nonneg_right hv.le (sq_nonneg r)]
    intro x y hx hy
    exact (id_upper he (by linarith) hD.1 x y hx hy).trans
      (mul_le_mul_of_nonneg_right h4 (sq_nonneg _))
  · obtain ⟨x,y,hx,hy,_,hxy⟩ := hS
    intro f δ hf hδ ha
    have h4 := hxy.trans (distortion hr he hu.le hD hx hy hf hδ ha)
    by_contra! h5
    linarith only [h4,mul_lt_mul_of_pos_right hw (show 0 < r^4 by positivity),
      mul_le_mul_of_nonneg_right h5 (sq_nonneg r)]

end

end OMA.S_mo_466297

open OMA.S_mo_466297

theorem OMA.solution : type_of% @OMA.S_mo_466297.main := by
  intro E _ _ _ D
  refine ⟨fun r e _ he hu hd => id_upper he hu hd,?_,?_⟩
  · intro r e hr he hu hd x y hx hy _ f δ hf hδ ha
    exact distortion hr he hu hd hx hy hf hδ ha
  · intro G k hG hd hs c C hc hC
    exact asymptotic hG hd hs hc hC
