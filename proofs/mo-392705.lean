import OMAStatements.S_mo_392705

/-!
Local Taylor bounds give the finite systems. Conversely diagonal
compactness gives one list of jets meeting all the tests. Closing the
graph retains the tests, and the two compact bounds on each patch
ensure that both projections cover the required open domains.
-/

open Set Metric Filter Topology Asymptotics
open scoped NNReal

namespace OMA.S_mo_392705

variable {D E : Set ℂ} {a b : ℝ} {o : Bool} {d e : ℕ → ℂ} {f g : ℂ → ℂ}

noncomputable def realJet (f : ℂ → ℂ) (x : ℂ) : Jet := (x, f x, fderiv ℝ f x)

theorem jet_bound {u : ℂ} {r : ℝ} {L : ℝ≥0}
    (h : ∀ x ∈ ball u r, DifferentiableAt ℝ f x ∧ Strains a b o (fderiv ℝ f x))
    (hl : LipschitzOnWith L (fderiv ℝ f) (ball u r)) (hr : L * (2 * r) ≤ a / 2)
    {x y : ℂ} (hx : x ∈ ball u r) (hy : y ∈ ball u r) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ L * dist y x ^ 2 ∧
    a / 2 * dist y x ≤ dist (f y) (f x) := by
  have hb := (convex_ball u r).segment_subset hx hy
  have hc := (convex_closedBall x (dist y x)).segment_subset
    (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl)
  have hbound : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ L * dist y x := by
    intro z hz
    rw [← dist_eq_norm]
    exact (hl.dist_le_mul _ (hb hz) _ hx).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp (hc hz)) L.coe_nonneg)
  have ht := (convex_segment x y (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (h z (hb hz)).1) hbound (left_mem_segment ..) (right_mem_segment ..)
  rw [← dist_eq_norm y, mul_assoc, ← sq] at ht
  refine ⟨ht, ?_⟩
  have hdist : dist y x ≤ 2 * r := by
    linarith [dist_triangle y u x, dist_comm x u, mem_ball.mp hx, mem_ball.mp hy]
  have hsmall := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hdist L.coe_nonneg).trans hr) (dist_nonneg (x := y) (y := x))
  have hh := (h x hx).2.2.2 (y-x)
  rw [← dist_eq_norm y x] at hh
  have htri := norm_sub_le (f y - f x) (f y - f x - fderiv ℝ f x (y - x))
  rw [sub_sub_cancel] at htri
  rw [dist_eq_norm (f y)]
  linarith

theorem local_patch (hD : IsOpen D) (hE : IsOpen E) (ha : 0 < a)
    (hf : MapsTo f D E) (hinv : InvOn g f D E) (hgc : ContinuousOn g E)
    (hd : ∀ x ∈ D, DifferentiableAt ℝ f x ∧ Strains a b o (fderiv ℝ f x))
    (hl : LocallyLipschitzOn D (fderiv ℝ f)) {u : ℂ} (hu : u ∈ D) :
    ∃ p, Valid D E p ∧ u ∈ ball p.u p.r ∧ f u ∈ ball p.v p.s ∧
      ∀ x ∈ D, ∀ y ∈ D, PairTest a p (realJet f x) (realJet f y) := by
  obtain ⟨L, U, hU, hL⟩ := hl hu
  rw [nhdsWithin_eq_nhds.mpr (hD.mem_nhds hu)] at hU
  obtain ⟨R, hR, hR'⟩ := nhds_basis_closedBall.mem_iff.mp (hE.mem_nhds (hf hu))
  have hh := (hd u hu).1.continuousAt.preimage_mem_nhds (ball_mem_nhds (f u) hR)
  obtain ⟨t, ht, ht'⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hU (hD.mem_nhds hu)) hh)
  let r := min t (a / (4 * ((L : ℝ) + 1)))
  have hr : 0 < r := by unfold r; positivity
  have hsub := (ball_subset_ball (min_le_left t (a / (4 * ((L : ℝ) + 1))))).trans ht'
  have hsmall : L * (2 * r) ≤ a / 2 := by
    have hx : r * (4 * ((L : ℝ) + 1)) ≤ a :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  have hg := (hgc _ (hf hu)).continuousAt (hE.mem_nhds (hf hu))
  have hg' := hg.preimage_mem_nhds (ball_mem_nhds (g (f u)) (half_pos hr))
  rw [hinv.1 hu] at hg'
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.mp (inter_mem (hE.mem_nhds (hf hu)) hg')
  refine ⟨⟨u, f u, r, s, R, L⟩, ⟨hr, hs, hR, L.coe_nonneg,
    fun _ h => (hsub h).1.2, fun _ h => (hs' h).1, hR'⟩,
    mem_ball_self hr, mem_ball_self hs, fun x hx y _ => ?_⟩
  have hl' : LipschitzOnWith L (fderiv ℝ f) (ball u r) := hL.mono fun _ h => (hsub h).1.1
  refine ⟨fun h => ball_subset_closedBall (hsub h).2, fun h => ?_,
    fun h k => ⟨hl'.dist_le_mul _ h _ k, jet_bound
      (fun z hz => hd z (hsub hz).1.2) hl' hsmall h k⟩⟩
  have h' : g (f x) ∈ ball u (r/2) := (hs' h).2
  rw [hinv.1 hx] at h'
  exact ball_subset_closedBall h'

theorem forward (hD : IsOpen D) (hE : IsOpen E) (ha : 0 < a) (hd : Samples D d)
    (he : Samples E e) (h : Attainable D E a b o) : Feasible D E a b o d e := by
  classical
  obtain ⟨f, g, hf, hg, hi, _, hgc, hdf, hl⟩ := h
  choose p hp h1 h2 htest using
    (fun x : D => local_patch hD hE ha hf hi hgc hdf hl x.property)
  let U := fun x : D => ball (p x).u (p x).r ×ˢ ball (p x).v (p x).s
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun _ => isOpen_ball.prod isOpen_ball)
  have cov (x : D) : ∃ t ∈ T, (x.val, f x) ∈ U t := by
    suffices (x.val, f x) ∈ ⋃ i ∈ T, U i from by simpa only [mem_iUnion, exists_prop] using this
    rw [hTU]
    exact mem_iUnion.mpr ⟨x, h1 x, h2 x⟩
  have hTne : T.Nonempty := by
    obtain ⟨t, ht, _⟩ := cov ⟨d 0, hd.1 (mem_range_self _)⟩
    exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hT.exists_eq_range hTne
  have hcov (x : D) : ∃ k, (x.val, f x) ∈ U (t k) := by
    obtain ⟨u, hu, hux⟩ := cov x
    rw [ht] at hu
    obtain ⟨k, rfl⟩ := hu
    exact ⟨k, hux⟩
  have hc : Cover D E (p ∘ t) := by
    refine ⟨fun k => hp (t k), fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨k, hk⟩ := hcov ⟨x,hx⟩
      exact ⟨k, hk.1⟩
    · obtain ⟨k, hk⟩ := hcov ⟨g y, hg hy⟩
      have h : f (g y) ∈ ball (p (t k)).v (p (t k)).s := hk.2
      rw [hi.2 hy] at h
      exact ⟨k,h⟩
  let X := fun i : Tag => if i.2 then d i.1 else g (e i.1)
  have hX (i) : X i ∈ D := by
    unfold X
    split
    · exact hd.1 (mem_range_self _)
    · exact hg (he.1 (mem_range_self _))
  let J := fun i => realJet f (X i)
  have hJ (i) : Anchor d e i (J i) := by
    rcases i with ⟨k, _|_⟩
    · exact hi.2 (he.1 (mem_range_self k))
    · rfl
  exact ⟨p ∘ t, fun i => ‖J i‖, hc, fun _ => norm_nonneg _, fun _ =>
    ⟨J, fun i _ => ⟨le_rfl, hJ i, (hdf _ (hX i)).2⟩,
      fun i j k _ _ _ => htest (t k) _ (hX i) _ (hX j)⟩⟩

theorem closed_imp {X : Type} [TopologicalSpace X] {P Q : X → Prop}
    (h : IsOpen {x | P x}) (k : IsClosed {x | Q x}) : IsClosed {x | P x → Q x} := by
  rw [show {x | P x → Q x} = {x | P x}ᶜ ∪ {x | Q x} from
    Set.ext fun x => imp_iff_not_or]
  exact h.isClosed_compl.union k

theorem closed_pair (a : ℝ) (p : Patch) :
    IsClosed {q : Jet × Jet | PairTest a p q.1 q.2} := by
  simp only [PairTest, Set.ofPred_and]
  refine (closed_imp (isOpen_ball.preimage ?_) (isClosed_closedBall.preimage ?_)).inter
    ((closed_imp (isOpen_ball.preimage ?_) (isClosed_closedBall.preimage ?_)).inter
      (closed_imp (isOpen_ball.preimage ?_) (closed_imp (isOpen_ball.preimage ?_) ?_)))
  all_goals try fun_prop
  simp only [Set.ofPred_and]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

theorem closed_strains (a b : ℝ) (o : Bool) : IsClosed {j : Jet | Strains a b o j.2.2} := by
  simp only [Strains, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_eq (ContinuousLinearMap.continuous_det.comp (by fun_prop)) continuous_const).inter
      (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)))

theorem closed_anchor (d e : ℕ → ℂ) (i : Tag) : IsClosed {j | Anchor d e i j} := by
  rcases i with ⟨k, _|_⟩ <;> simp only [Anchor, Bool.false_eq_true, ↓reduceIte]
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const

theorem extract_jets (h : Feasible D E a b o d e) :
    ∃ p : ℕ → Patch, Cover D E p ∧ ∃ J : Tag → Jet,
      (∀ i, Anchor d e i (J i)) ∧
      (∀ j ∈ closure (range J), Strains a b o j.2.2) ∧
      (∀ j ∈ closure (range J), ∀ k ∈ closure (range J), ∀ t, PairTest a (p t) j k) := by
  classical
  obtain ⟨p, B, hp, hB, hh⟩ := h
  choose F hF hpair using hh
  let U := fun (N : ℕ) (i : Tag) => if i.1 < N then F N i else (0 : Jet)
  have hu (N : ℕ) (i : Tag) : U N i ∈ closedBall (0 : Jet) (B i) := by
    simp only [mem_closedBall, dist_zero_right, U]
    split
    · exact (hF N i ‹_›).1
    · simpa using hB i
  obtain ⟨J, _, φ, hφ, hJ⟩ := (isCompact_pi_infinite fun i => isCompact_closedBall
    (0 : Jet) (B i)).tendsto_subseq (x := U) hu
  have ht (i : Tag) : Tendsto (fun n => F (φ n) i) atTop (𝓝 (J i)) := by
    apply (tendsto_pi_nhds.mp hJ i).congr'
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i.1)] with n hn
    exact if_pos hn
  refine ⟨p, hp, J, fun i => ?_, ?_, ?_⟩
  · exact (closed_anchor d e i).mem_of_tendsto (ht i)
      ((hφ.tendsto_atTop.eventually (eventually_gt_atTop i.1)).mono
        fun n hn => (hF _ _ hn).2.1)
  · refine closure_minimal ?_ (closed_strains a b o)
    rintro _ ⟨i, rfl⟩
    exact (closed_strains a b o).mem_of_tendsto (ht i)
      ((hφ.tendsto_atTop.eventually (eventually_gt_atTop i.1)).mono
        fun n hn => (hF _ _ hn).2.2)
  · intro j hj k hk t
    have hmem : (j,k) ∈ closure (range J ×ˢ range J) := by
      rw [closure_prod_eq]
      exact ⟨hj,hk⟩
    refine closure_minimal ?_ (closed_pair a (p t)) hmem
    rintro ⟨v,w⟩ ⟨hv, hw⟩
    obtain ⟨i,rfl⟩ := (show v ∈ range J from hv)
    obtain ⟨l,rfl⟩ := (show w ∈ range J from hw)
    refine (closed_pair _ _).mem_of_tendsto ((ht i).prodMk_nhds (ht l)) ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i.1),
      hφ.tendsto_atTop.eventually (eventually_gt_atTop l.1),
      hφ.tendsto_atTop.eventually (eventually_gt_atTop t)] with n h1 h2 h3
    exact hpair _ i l t h1 h2 h3

theorem close_projection {J : Tag → Jet} {U : Set ℂ} {K : Set Jet}
    (hU : IsOpen U) (hK : IsCompact K) (π : Jet → ℂ) (hπ : Continuous π)
    (h : ∀ z ∈ range d ∩ U, ∃ i, J i ∈ K ∧ π (J i) = z)
    {x : ℂ} (hx : x ∈ U) (hxd : x ∈ closure (range d)) :
    ∃ j ∈ closure (range J), j ∈ K ∧ π j = x := by
  have hc : IsClosed (π '' (closure (range J) ∩ K)) :=
    ((hK.inter_left isClosed_closure).image hπ).isClosed
  have hm : x ∈ closure (U ∩ range d) := hU.inter_closure ⟨hx,hxd⟩
  have hh : U ∩ range d ⊆ π '' (closure (range J) ∩ K) := by
    rintro z ⟨hz,hzd⟩
    obtain ⟨i, hi, hpi⟩ := h z ⟨hzd,hz⟩
    exact ⟨_, ⟨subset_closure (mem_range_self i),hi⟩,hpi⟩
  obtain ⟨j, ⟨hj,hk⟩,he⟩ := closure_minimal hh hc hm
  exact ⟨j,hj,hk,he⟩

theorem graph (hd : Samples D d) (he : Samples E e) (h : Feasible D E a b o d e) :
    ∃ (p : ℕ → Patch) (f g : ℂ → ℂ) (A : ℂ → Mat) (H : ℂ → Mat),
      Cover D E p ∧ MapsTo f D E ∧ MapsTo g E D ∧
      (∀ x ∈ D, Strains a b o (A x)) ∧
      (∀ x ∈ D, ∀ y ∈ D, ∀ t, PairTest a (p t) (x, f x, A x) (y, f y, A y)) ∧
      (∀ x ∈ D, ∀ y ∈ E, ∀ t, PairTest a (p t) (x, f x, A x) (g y, y, H y)) := by
  obtain ⟨p, hp, J, hJ, hs, ht⟩ := extract_jets h
  let K := closedBall (0 : Mat) b
  have hK (j) (hj : j ∈ closure (range J)) : j.2.2 ∈ K := by
    rw [show K = _ from rfl, mem_closedBall, dist_zero_right, (hs _ hj).1]
  have src (x) (hx : x ∈ D) :
      ∃ (y : ℂ) (A : Mat), y ∈ E ∧ (x,y,A) ∈ closure (range J) := by
    obtain ⟨t, hxt⟩ := hp.2.1 _ hx
    let q := p t
    have hcp := (isCompact_closedBall q.u q.r).prod
      ((isCompact_closedBall q.v q.R).prod (isCompact_closedBall (0 : Mat) b))
    have hloc : ∀ z ∈ range d ∩ ball q.u q.r, ∃ i,
        J i ∈ closedBall q.u q.r ×ˢ (closedBall q.v q.R ×ˢ K) ∧ (J i).1 = z := by
      rintro _ ⟨⟨k,rfl⟩,hk⟩
      let i := (k,true)
      have hj := subset_closure (mem_range_self (f := J) i)
      have heq : (J i).1 = d k := hJ i
      have hi : (J i).1 ∈ ball q.u q.r := heq.symm ▸ hk
      exact ⟨i, ⟨ball_subset_closedBall hi, (ht _ hj _ hj t).1 hi, hK _ hj⟩, heq⟩
    obtain ⟨⟨x',y,A⟩,hj,hjk,eq⟩ :=
      close_projection isOpen_ball hcp Prod.fst continuous_fst hloc hxt (hd.2 hx)
    change x' = x at eq
    subst x'
    exact ⟨y,A,(hp.1 t).2.2.2.2.2.2 hjk.2.1,hj⟩
  have tgt (y) (hy : y ∈ E) :
      ∃ (x : ℂ) (A : Mat), x ∈ D ∧ (x,y,A) ∈ closure (range J) := by
    obtain ⟨t, hyt⟩ := hp.2.2 _ hy
    let q := p t
    have hcp := (isCompact_closedBall q.u (q.r/2)).prod
      ((isCompact_closedBall q.v q.s).prod (isCompact_closedBall (0 : Mat) b))
    have hloc : ∀ z ∈ range e ∩ ball q.v q.s, ∃ i,
        J i ∈ closedBall q.u (q.r/2) ×ˢ (closedBall q.v q.s ×ˢ K) ∧ (J i).2.1 = z := by
      rintro _ ⟨⟨k,rfl⟩,hk⟩
      let i := (k,false)
      have hj := subset_closure (mem_range_self (f := J) i)
      have heq : (J i).2.1 = e k := hJ i
      have hi : (J i).2.1 ∈ ball q.v q.s := heq.symm ▸ hk
      exact ⟨i, ⟨(ht _ hj _ hj t).2.1 hi, ball_subset_closedBall hi, hK _ hj⟩, heq⟩
    obtain ⟨⟨x,y',A⟩,hj,hjk,eq⟩ :=
      close_projection isOpen_ball hcp (fun j => j.2.1) continuous_snd.fst hloc hyt (he.2 hy)
    change y' = y at eq
    subst y'
    have hx := closedBall_subset_ball (half_lt_self (hp.1 t).1) hjk.1
    exact ⟨x,A,(hp.1 t).2.2.2.2.1 hx,hj⟩
  choose! f A hf hsrc using src
  choose! g H hg htgt using tgt
  exact ⟨p, f, g, A, H, hp, fun _ hx => hf _ hx, fun _ hy => hg _ hy,
    fun x hx => hs _ (hsrc x hx), fun x hx y hy => ht _ (hsrc x hx) _ (hsrc y hy),
    fun x hx y hy => ht _ (hsrc x hx) _ (htgt y hy)⟩

theorem recover_derivative {p : Patch} (h : Valid D E p) {A : ℂ → Mat}
    (htest : ∀ x ∈ D, ∀ y ∈ D, PairTest a p (x, f x, A x) (y, f y, A y))
    {x : ℂ} (hx : x ∈ ball p.u p.r) : HasFDerivAt f (A x) x := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have hu := h.2.2.2.2.1
  have hlim : Tendsto (fun y => p.L * dist y x) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self, mul_zero] using (show Continuous (fun y => p.L * dist y x) by fun_prop).tendsto x
  filter_upwards [isOpen_ball.mem_nhds hx, hlim.eventually (gt_mem_nhds hε)] with y hy he
  have hle : ‖f y - f x - A x (y - x)‖ ≤ p.L * dist y x ^ 2 :=
    ((htest x (hu hx) y (hu hy)).2.2 hx hy).2.1
  rw [← dist_eq_norm y x]
  refine hle.trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt he) dist_nonneg

theorem backward (ha : 0 < a) (hd : Samples D d) (he : Samples E e)
    (h : Feasible D E a b o d e) : Attainable D E a b o := by
  obtain ⟨p, f, g, A, H, hp, hf, hg, hs, ht, hm⟩ := graph hd he h
  have hright : RightInvOn g f E := by
    intro y hy
    obtain ⟨t, hk⟩ := hp.2.1 _ (hg hy)
    have hle : ‖y - f (g y) - A (g y) (g y - g y)‖ ≤
        (p t).L * dist (g y) (g y) ^ 2 :=
      ((hm _ (hg hy) _ hy t).2.2 hk hk).2.1
    simpa [sub_eq_zero, eq_comm] using hle
  have hg_ball (t : ℕ) (y : ℂ) (hy : y ∈ E) (hyt : y ∈ ball (p t).v (p t).s) :
      g y ∈ ball (p t).u (p t).r := by
    have h' := (hm (g y) (hg hy) y hy t).2.1
    have hhalf : g y ∈ closedBall (p t).u ((p t).r / 2) := by
      exact h' (show f (g y) ∈ ball (p t).v (p t).s by rwa [hright hy])
    exact closedBall_subset_ball (half_lt_self (hp.1 t).1) hhalf
  have hlower (t : ℕ) (x y : ℂ) (hx : x ∈ D) (hy : y ∈ E)
      (hxt : x ∈ ball (p t).u (p t).r) (hyt : g y ∈ ball (p t).u (p t).r) :
      a / 2 * dist (g y) x ≤ dist y (f x) := ((hm x hx y hy t).2.2 hxt hyt).2.2
  have hleft : LeftInvOn g f D := by
    intro x hx
    obtain ⟨t,hxt⟩ := hp.2.2 _ (hf hx)
    have h1 := (hm x hx _ (hf hx) t).2.1 hxt
    have h2 : x ∈ ball (p t).u (p t).r :=
      closedBall_subset_ball (half_lt_self (hp.1 t).1) h1
    have heq := hlower t x (f x) hx (hf hx) h2 (hg_ball _ _ (hf hx) hxt)
    rw [dist_self] at heq
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right heq (half_pos ha))
  have hdif (x) (hx : x ∈ D) : HasFDerivAt f (A x) x := by
    obtain ⟨t,hxt⟩ := hp.2.1 _ hx
    exact recover_derivative (hp.1 t) (fun _ h _ h' => ht _ h _ h' t) hxt
  refine ⟨f, g, hf, hg, ⟨hleft, hright⟩,
    fun x hx => (hdif x hx).continuousAt.continuousWithinAt, ?_,
    fun x hx => ⟨(hdif x hx).differentiableAt, by rw [(hdif x hx).fderiv]; exact hs _ hx⟩,
    ?_⟩
  · intro y hy
    obtain ⟨t,hyt⟩ := hp.2.2 y hy
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.mp isOpen_ball y hyt
    refine ⟨min δ (a/2 * ε), lt_min hδ (by positivity), fun z hz hdist => ?_⟩
    have h1 := hlower t (g y) z (hg hy) hz (hg_ball _ _ hy hyt)
      (hg_ball _ _ hz (hδ' (mem_ball.mpr (lt_min_iff.mp hdist).1)))
    rw [hright hy] at h1
    exact lt_of_mul_lt_mul_left (h1.trans_lt (lt_min_iff.mp hdist).2) (half_pos ha).le
  · intro x hx
    obtain ⟨t,hxt⟩ := hp.2.1 x hx
    refine ⟨(p t).L.toNNReal, ball (p t).u (p t).r,
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxt),
      LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
    have hu := (hp.1 t).2.2.2.2.1
    rw [(hdif _ (hu hy)).fderiv, (hdif _ (hu hz)).fderiv,
      Real.coe_toNNReal _ (hp.1 t).2.2.2.1]
    exact ((ht _ (hu hy) _ (hu hz) t).2.2 hy hz).1

end OMA.S_mo_392705

open OMA.S_mo_392705

theorem OMA.solution : type_of% @OMA.S_mo_392705.main := by
  intro D E hD hE a b ha _ o d e hd he
  exact ⟨forward hD hE ha hd he, backward ha hd he⟩
