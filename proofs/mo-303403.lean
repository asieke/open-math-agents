import OMAStatements.S_mo_303403

open Set Filter Real Metric
open scoped Topology

namespace OMA.S_mo_303403

section

lemma bisect {F W : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, F t - F s ≤ (t-s)*(W s - W t)) :
    F T ≤ F 0 := by
  have hn : ∀ n : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T,
      (F t - F s)*2^n ≤ (t-s)*(W s-W t) := by
    intro n
    induction n with
    | zero =>
      intro s hs t ht
      simpa using h s hs t ht
    | succ n ih =>
      intro s hs t ht
      let m := (s+t)/2
      have hm : m ∈ Icc s t := ⟨by unfold m; linarith [ht.1],by unfold m; linarith [ht.1]⟩
      have h1 := ih s hs m ⟨hm.1,hm.2.trans ht.2⟩
      have h2 := ih m ⟨hs.1.trans hm.1,hm.2.trans ht.2⟩ t ⟨hm.2,ht.2⟩
      rw [pow_succ]
      unfold m at *
      linarith
  by_contra! h'
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt ((T-0)*(W 0-W T)/(F T-F 0))
    (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ (sub_pos.mpr h'),mul_comm _ (F T-F 0)] at hn'
  exact (hn n 0 ⟨le_rfl,hT.le⟩ T ⟨hT.le,le_rfl⟩).not_gt hn'

end

section

lemma step_energy {a b p q e k h L P : ℝ} (hab : b ≤ a) (hpq : q ≤ p)
    (hq : 0 ≤ q) (hh : 0 ≤ h) (hP : p ≤ P)
    (hL : e - max (k*a) (k*b) ≤ L) (hpos : 0 ≤ L)
    (hc : a - b ≤ p*h) (hf : (e - max (k*a) (k*b))*h ≤ p - q) :
    (q^2 - 2*e*b + k*b^2) - (p^2 - 2*e*a + k*a^2) ≤
      h*((L*p + |k| * P*a) - (L*q + |k| * P*b)) := by
  let m := max (k*a) (k*b)
  have h1 : 2*m - k*(a+b) ≤ |k| * (a-b) := by
    rcases le_total (k*a) (k*b) with h|h
    · rw [show m = k*b from max_eq_right h]
      linarith [mul_le_mul_of_nonneg_right (neg_le_abs k) (sub_nonneg.mpr hab)]
    · rw [show m = k*a from max_eq_left h]
      linarith [mul_le_mul_of_nonneg_right (le_abs_self k) (sub_nonneg.mpr hab)]
  have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab)
  have h3 := mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right hP hh))
    (mul_nonneg (abs_nonneg k) (sub_nonneg.mpr hab))
  have h4 : 2*(e-m)*(a-b) ≤ p^2-q^2 + L*(p-q)*h := by
    rcases le_total (e-m) 0 with hm|hm
    · have hs := mul_nonpos_of_nonpos_of_nonneg hm (sub_nonneg.mpr hab)
      linarith [mul_nonneg (mul_nonneg hpos (sub_nonneg.mpr hpq)) hh,
        mul_nonneg (sub_nonneg.mpr hpq) (add_nonneg (hq.trans hpq) hq)]
    · change (e-m)*h ≤ p-q at hf
      change e-m ≤ L at hL
      linarith [mul_le_mul_of_nonneg_left hc hm,
        mul_le_mul_of_nonneg_left hf (add_nonneg (hq.trans hpq) hq),
        mul_le_mul_of_nonneg_right hL (mul_nonneg (sub_nonneg.mpr hpq) hh)]
  linarith only [h2,h3,h4]

end

section

variable {X : Type} [MetricSpace X] {G : Surface X} {C r : ℝ}

variable {P : ℝ}

lemma Fronts.bounds (f : Fronts G C r P) {s : ℝ} (hs : s ∈ Icc 0 f.T) :
    0 ≤ G.area (f.S s) ∧ G.area (f.S s) ≤ A r ∧ f.p s ≤ P := by
  have h0 : (0:ℝ) ∈ Icc 0 f.T := ⟨le_rfl,f.height.1.le⟩
  have ht : f.T ∈ Icc (0:ℝ) f.T := ⟨f.height.1.le,le_rfl⟩
  exact ⟨f.extinct ▸ f.nested hs ht hs.2,
    (f.nested h0 hs hs.1).trans_eq f.initial,(f.decreasing h0 hs hs.1).trans_eq f.first⟩

lemma fiala_integrated (f : Fronts G C r P) {k δ : ℝ}
    (hc : ∀ u ∈ Icc 0 f.T, G.total (f.S u) ≤ k * G.area (f.S u) + δ) :
    2*(2*π-δ)*A r - k*(A r)^2 ≤ P^2 := by
  let e := 2*π-δ
  let a := fun s => G.area (f.S s)
  let L := |e| + |k| * A r
  have hp : 0 ≤ L := by unfold L A; positivity
  let F := fun s => (f.p s)^2 - 2*e*a s + k*(a s)^2
  let W := fun s => L*f.p s + |k| * P*a s
  have hstep : ∀ s ∈ Icc 0 f.T, ∀ t ∈ Icc s f.T,
      F t - F s ≤ (t-s)*(W s - W t) := by
    intro s hs t ht
    have ht' : t ∈ Icc 0 f.T := ⟨hs.1.trans ht.1,ht.2⟩
    have hb := f.bounds hs
    refine step_energy (f.nested hs ht' ht.1) (f.decreasing hs ht' ht.1)
      (f.positive t ht') (sub_nonneg.mpr ht.1) hb.2.2 ?_ hp (f.coarea s hs t ht) ?_
    · have h1 := mul_le_mul_of_nonneg_right (neg_le_abs k) hb.1
      have h2 := mul_le_mul_of_nonneg_left hb.2.1 (abs_nonneg k)
      unfold L
      linarith [le_abs_self e,le_max_left (k * G.area (f.S s)) (k * G.area (f.S t))]
    · let m := max (k*a s) (k*a t)
      have h : ∀ u ∈ Icc s t, G.total (f.S u) ≤ m + δ := by
        intro u hu
        have hu' : u ∈ Icc 0 f.T := ⟨hs.1.trans hu.1,hu.2.trans ht.2⟩
        refine (hc u hu').trans (add_le_add_left ?_ _)
        rcases le_total 0 k with hk|hk
        · exact (mul_le_mul_of_nonneg_left (f.nested hs hu' hu.1) hk).trans (le_max_left _ _)
        · exact (mul_le_mul_of_nonpos_left (f.nested hu' ht' hu.2) hk).trans (le_max_right _ _)
      have hf := f.fiala s hs t ht (m+δ) h
      change (e-m)*(t-s) ≤ _
      unfold e
      linarith
  have h := bisect f.height.1 hstep
  unfold F a e at h
  rw [f.extinct,f.first,f.initial] at h
  linarith [sq_nonneg (f.p f.T)]

end

section

variable {X : Type} [MetricSpace X] {G : Surface X} {C r : ℝ}

variable {P : ℝ}

noncomputable def gapConst (C : ℝ) := (4*π+2)*C

lemma gap_estimate (f : Fronts G C r P) (h : AtScale G C r)
    (hC : 0 < C) (hr : 0 < r) (hu : r ≤ 1) {s : ℝ} (hs : s ∈ Icc 0 f.T) :
    G.area (closedBall f.center (f.R-s)) - G.area (f.S s) ≤ gapConst C*r^3 := by
  have hρ : f.R-s ∈ Icc 0 (2*r) := ⟨sub_nonneg.mpr (hs.2.trans f.height.2),
    (sub_le_self _ hs.1).trans f.small⟩
  have hb := (h.ball f.center (f.near.trans f.small) _ hρ).1
  have ha := f.inner s hs
  have hsq : (f.R-s)^2 - (r-s)^2 ≤ 4*C*r^3 := by
    have h1 : f.R-s - (r-s) ≤ C*r^2 := by linarith [f.radius]
    have h2 := mul_le_mul_of_nonneg_right h1 hρ.1
    have h3 := mul_le_mul_of_nonneg_left hρ.2 (show 0 ≤ C*r^2 by positivity)
    linarith [sq_nonneg ((f.R-s) - (r-s))]
  have h4 := mul_le_mul_of_nonneg_left hu (show 0 ≤ C*r^3 by positivity)
  unfold gapConst
  linarith only [hb,ha,h4,mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]

noncomputable def errorConst (C g : ℝ) := C + C*gapConst C + (g*C+C)*π

lemma total_estimate (f : Fronts G C r P) (h : AtScale G C r)
    (hC : 0 < C) (hg : 0 ≤ G.g) (hr : 0 < r) (hu : r ≤ 1)
    (s : ℝ) (hs : s ∈ Icc 0 f.T) :
    G.total (f.S s) ≤ (G.K G.Q + G.g*r)*G.area (f.S s) + errorConst C G.g*r^4 := by
  have hρ : f.R-s ∈ Icc 0 (2*r) := ⟨sub_nonneg.mpr (hs.2.trans f.height.2),
    (sub_le_self _ hs.1).trans f.small⟩
  have hd := f.near.trans f.small
  have h1 := (h.ball f.center hd _ hρ).2
  have h2 := (h.missing f.center hd _ hρ _ (f.regular s hs) (f.inBall s hs)).2
  have h3 := mul_le_mul_of_nonneg_left (gap_estimate f h hC hr hu hs)
    (show 0 ≤ C*r by positivity)
  have hk : G.K f.center ≤ G.K G.Q + G.g*r + (G.g*C+C)*r^2 := by
    linarith [h.upper _ hd,mul_le_mul_of_nonneg_left (f.near.trans f.radius) hg]
  have h4 := mul_le_mul_of_nonneg_right hk (f.bounds hs).1
  have h5 := mul_le_mul_of_nonneg_left (f.bounds hs).2.1
    (show 0 ≤ (G.g*C+C)*r^2 by positivity)
  unfold A at h5
  unfold errorConst
  linarith only [h1,h2,h3,h4,h5]

end

section

variable {X : Type} [MetricSpace X] {G : Surface X} {C r : ℝ}

noncomputable def bound (C g : ℝ) := C + (g*C+C)*π^2 + 2*π*errorConst C g

lemma bound_pos {g : ℝ} (hC : 0 < C) (hg : 0 ≤ g) : 0 < bound C g := by
  unfold bound errorConst gapConst
  positivity

lemma trial_upper (h : AtScale G C r) (hC : 0 < C) (hg : 0 ≤ G.g)
    (hr : 0 < r) (hr1 : r ≤ 1) (hu : C*r^2 ≤ 1) :
    ∃ D ∈ Candidates G r, (G.length D)^2 ≤ model G r + bound C G.g*r^6 := by
  have ht : r-C*r^3 ∈ Icc (0:ℝ) r := by
    refine ⟨?_,sub_le_self _ (by positivity)⟩
    linarith [mul_le_mul_of_nonneg_right hu hr.le]
  obtain ⟨x,hx,hk⟩ := h.direction _ ht
  obtain ⟨ρ,_,hD,hlen⟩ := h.trial x hx
  refine ⟨_,hD,?_⟩
  have he : 0 ≤ 2*π*errorConst C G.g*r^6 := by unfold errorConst gapConst; positivity
  have hi := mul_le_mul_of_nonneg_right hk (sq_nonneg (A r))
  have hj := mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ G.g*C*r^2)
  unfold model bound
  unfold A at *
  linarith only [hi,he,hlen,mul_le_mul_of_nonneg_right hj (show 0 ≤ π^2*r^4 by positivity)]

lemma all_lower (h : AtScale G C r) (hC : 0 < C) (hg : 0 ≤ G.g)
    (hr : 0 < r) (hu : r ≤ 1) (D : Set X) (hD : D ∈ Candidates G r) :
    model G r - bound C G.g*r^6 ≤ (G.length D)^2 := by
  by_cases hp : (G.length D)^2 ≤ 4*π*A r - G.K G.Q*(A r)^2 + r^4
  · obtain ⟨f⟩ := h.parallels D hD hp
    have h1 := fiala_integrated f (total_estimate f h hC hg hr hu)
    have h2 : 0 ≤ (C + (G.g*C+C)*π^2)*r^6 := by positivity
    unfold model bound
    unfold A at *
    linarith only [h1,h2]
  · have h1 : 0 ≤ bound C G.g*r^6 := mul_nonneg (bound_pos hC hg).le (by positivity)
    have h2 : 0 ≤ G.g*r*(A r)^2 := by positivity
    unfold model
    linarith [show 0 ≤ r^4 by positivity]

end

section

variable {X : Type} [MetricSpace X] {G : Surface X} {C r : ℝ}

lemma profile_estimate (h : LocalLaws G) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), |profile G r - model G r| ≤ B*r^6 := by
  obtain ⟨hg,C,hC,hs⟩ := h
  refine ⟨bound C G.g,bound_pos hC hg,?_⟩
  have hc : Continuous (fun t : ℝ => C*t^2) := by fun_prop
  have ht : ∀ᶠ r in 𝓝 (0:ℝ), C*r^2 < 1 := hc.continuousAt.eventually
    (gt_mem_nhds (by simp))
  filter_upwards [hs, self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with r hS hr hu hr1
  change 0 < r at hr
  change r < 1 at hr1
  obtain ⟨D,hD,hb⟩ := trial_upper hS hC hg hr hr1.le hu.le
  have hl := all_lower hS hC hg hr hr1.le
  have h1 : profile G r ≤ (G.length D)^2 := by
    refine csInf_le ⟨0,?_⟩ (mem_image_of_mem _ hD)
    rintro _ ⟨E,_,rfl⟩
    exact sq_nonneg _
  have h2 : model G r - bound C G.g*r^6 ≤ profile G r := by
    refine le_csInf ⟨_,mem_image_of_mem _ hD⟩ ?_
    rintro _ ⟨E,hE,rfl⟩
    exact hl E hE
  rw [abs_le]
  constructor <;> linarith

lemma strict_order {Y : Type} [MetricSpace Y] {H : Surface Y}
    (hG : LocalLaws G) (hH : LocalLaws H) (hk : G.K G.Q < H.K H.Q) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), profile H r < profile G r := by
  obtain ⟨B,_,hb⟩ := profile_estimate hG
  obtain ⟨C,_,hc⟩ := profile_estimate hH
  let d := fun t : ℝ => (H.K H.Q + H.g*t - (G.K G.Q + G.g*t))*π^2 - (B+C)*t^2
  have hd : Continuous d := by unfold d; fun_prop
  have h0 : 0 < d 0 := by
    simpa [d] using mul_pos (sub_pos.mpr hk) (sq_pos_of_pos Real.pi_pos)
  have hp : ∀ᶠ r in 𝓝 (0:ℝ), 0 < d r := hd.continuousAt.eventually (lt_mem_nhds h0)
  filter_upwards [hb,hc,hp.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r h1 h2 h3 hr
  change 0 < r at hr
  have h4 := mul_pos h3 (show 0 < r^4 by positivity)
  unfold d at h4
  unfold model A at h1 h2
  linarith only [(abs_le.mp h1).1,(abs_le.mp h2).2,h4]

end

end OMA.S_mo_303403

open OMA.S_mo_303403

theorem OMA.solution : type_of% @OMA.S_mo_303403.main := by
  constructor
  · intro X _ G h
    exact profile_estimate h
  · intro X Y _ _ G H hG hH hk
    exact strict_order hG hH hk
