import OMAStatements.S_mo_319683

namespace OMA.S_mo_319683

open Set Filter Topology TopologicalSpace Cardinal
open scoped Cardinal ComplexConjugate Pointwise

variable {H : Type} [NormedAddCommGroup H]

structure CharData (H : Type) [NormedAddCommGroup H] where
  rot : H → ℂ
  add : ∀ x y, rot (x+y) = rot x * rot y
  neg : ∀ x, rot (-x) = conj (rot x)
  unit : ∀ x, ‖rot x‖ = 1
  zero : rot 0 = 1
  trivial : ∀ x, rot x = 1 → x = 0

/-- Hamel embedding using one extra coordinate to avoid full turns. -/
lemma make_char (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] [SecondCountableTopology H] :
    Nonempty (CharData H) := by
  let : Module ℚ H := Module.compHom H (algebraMap ℚ ℝ)
  have hr : Module.rank ℚ (H × ℝ) ≤ Module.rank ℚ ℝ := by
    rw [Real.rank_rat_real]
    refine (rank_le_card _ _).trans ?_
    obtain ⟨u,hu⟩ := exists_dense_seq (H × ℝ)
    let d (x : H × ℝ) (n : ℕ) := dist x (u n)
    have hd : Function.Injective d := by
      intro x y he
      have hh : dist x = dist y := hu.equalizer
        (continuous_const.dist continuous_id) (continuous_const.dist continuous_id) he
      have he' := congrFun hh y
      rw [dist_self] at he'
      exact dist_eq_zero.mp he'
    exact (mk_le_of_injective hd).trans_eq
      (by simp [mk_real,continuum_power_aleph0])
  obtain ⟨f,hf⟩ := rank_le_iff_exists_linearMap.mp hr
  have h0 : f (0,1) ≠ 0 := by
    intro h
    have he := hf (h.trans f.map_zero.symm)
    simp at he
  let a (x : H) := f (x,0) / f (0,1)
  have ha (x y : H) : a (x+y) = a x + a y := by
    unfold a
    rw [←add_div,←map_add]
    simp
  have hn (x : H) : a (-x) = - a x := by
    unfold a
    rw [←neg_div,←map_neg]
    simp
  let χ (x : H) := Complex.exp (↑(a x) * (2 * Real.pi * Complex.I))
  refine ⟨χ,?_,?_,?_,?_,?_⟩
  · intro x y
    simp only [χ,ha,Complex.ofReal_add,add_mul,Complex.exp_add]
  · intro x
    unfold χ
    rw [hn,←Complex.exp_conj]
    have htwo : conj (2:ℂ) = 2 := by simpa only [one_add_one_eq_two, map_one] using map_add (conj : ℂ →+* ℂ) (1:ℂ) 1
    simp [htwo]
  · intro x
    unfold χ
    rw [Complex.norm_exp]
    simp
  · simp [χ,a,show f (0,0) = 0 from f.map_zero]
  · intro x he
    obtain ⟨n,hn'⟩ := Complex.exp_eq_one_iff.mp he
    have hπ : 2 * (Real.pi:ℂ) * Complex.I ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero
    have h : a x = n := by exact_mod_cast mul_right_cancel₀ hπ hn'
    have hh : f (x,0) = f (n • (0,1)) := by
      rw [map_zsmul,zsmul_eq_mul]
      exact (div_eq_iff h0).mp h
    simpa using congrArg Prod.fst (hf hh)

section

/-- The twists are screw motions. Reflection simultaneously negates the
Hilbert coordinate and conjugates the complex one. -/
structure Move (χ : CharData H) where
  x : H
  z : ℂ
  flip : Bool

variable {χ : CharData H}

lemma move_ext {a b : Move χ} (hx : a.x = b.x) (hz : a.z = b.z)
    (hs : a.flip = b.flip) : a = b := by
  cases a
  cases b
  congr

noncomputable instance : One (Move χ) := ⟨⟨0,0,false⟩⟩

noncomputable instance : Mul (Move χ) :=
  ⟨fun a b => ⟨a.x + (if a.flip then -b.x else b.x),
    a.z + χ.rot a.x * (if a.flip then conj b.z else b.z),a.flip ^^ b.flip⟩⟩

noncomputable instance : Inv (Move χ) :=
  ⟨fun a => if a.flip then ⟨a.x,-χ.rot a.x * conj a.z,true⟩
    else ⟨-a.x,-χ.rot (-a.x) * a.z,false⟩⟩

lemma prod_def (a b : Move χ) : a*b =
    ⟨a.x + (if a.flip then -b.x else b.x),
      a.z + χ.rot a.x * (if a.flip then conj b.z else b.z),a.flip ^^ b.flip⟩ := rfl

lemma inv_def (a : Move χ) : a⁻¹ = if a.flip then ⟨a.x,-χ.rot a.x * conj a.z,true⟩
    else ⟨-a.x,-χ.rot (-a.x) * a.z,false⟩ := rfl

lemma unit_def : (1:Move χ) = ⟨0,0,false⟩ := rfl

noncomputable instance : Group (Move χ) := by
  apply Group.ofLeftAxioms
  · rintro ⟨x,z,s⟩ ⟨y,w,t⟩ ⟨u,v,r⟩
    cases s <;> cases t <;>
      simp [prod_def,χ.add,χ.neg,add_assoc,mul_add,mul_assoc] <;> abel
  · rintro ⟨x,z,s⟩
    simp [unit_def,prod_def,χ.zero]
  · rintro ⟨x,z,s⟩
    cases s <;> simp [unit_def,prod_def,inv_def]

noncomputable def act (a : Move χ) (p : Space H) : Space H :=
  WithLp.toLp 2 (a.x + (if a.flip then -p.fst else p.fst),
    a.z + χ.rot a.x * (if a.flip then conj p.snd else p.snd))

lemma act_unit (p : Space H) : act (1:Move χ) p = p := by
  simp [act,unit_def,χ.zero]
  rfl

lemma act_prod (a b : Move χ) (p : Space H) : act (a*b) p = act a (act b p) := by
  rcases a with ⟨x,z,s⟩
  rcases b with ⟨y,w,t⟩
  cases s <;> cases t <;>
    simp [prod_def,act,χ.add,χ.neg,add_assoc,mul_add,mul_assoc] <;> abel

lemma act_iso (a : Move χ) : Isometry (act a) := by
  apply Isometry.of_dist_eq
  intro p q
  rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2 p q]
  rcases a with ⟨x,z,s⟩
  cases s <;> simp [act,dist_eq_norm,←mul_sub,χ.unit,←map_sub]
  rw [show -p.fst + q.fst = -(p.fst - q.fst) by abel,norm_neg]

lemma act_trans (χ : CharData H) (p q : Space H) : ∃ a : Move χ, act a p = q := by
  refine ⟨⟨q.fst-p.fst,q.snd-χ.rot (q.fst-p.fst)*p.snd,false⟩,?_⟩
  simp [act]
  rfl

end

section

lemma circle_identity (χ : CharData H) (x : H) :
    (χ.rot x).re ^ 2 + (χ.rot x).im ^ 2 = 1 := by
  rw [sq,sq,←Complex.normSq_apply,Complex.normSq_eq_norm_sq,χ.unit,one_pow]

lemma real_ne_zero [NormedSpace ℝ H] (χ : CharData H) (x : H) : (χ.rot x).re ≠ 0 := by
  intro h
  have h₁ : χ.rot (x+x) = -1 := by
    rw [χ.add]
    apply Complex.ext
    · simp [Complex.mul_re,h]
      nlinarith [circle_identity χ x]
    · simp [Complex.mul_im,h]
  have h₂ := χ.trivial ((x+x)+(x+x)) (by rw [χ.add,h₁]; ring)
  have h₃ : x+x = 0 := by
    apply (smul_eq_zero.mp (show (2:ℝ) • (x+x) = 0 by rw [two_smul,h₂])).resolve_left
    norm_num
  rw [h₃,χ.zero] at h₁
  norm_num at h₁

lemma no_turn (χ : CharData H) (x : H) (hp : ∀ n : ℕ, 0 < (χ.rot (n • x)).re) :
    x = 0 := by
  have hm (u : H) : (χ.rot u).re ≤ 1 := (Complex.re_le_norm _).trans_eq (χ.unit u)
  have hpow (n : ℕ) (y : H) (hy : ∀ m : ℕ, 0 < (χ.rot (m • y)).re) :
      (2:ℝ)^n * (1-(χ.rot y).re) ≤ 1 := by
    induction n generalizing y with
    | zero => simpa using (show (0:ℝ) ≤ (χ.rot y).re by simpa using (hy 1).le)
    | succ n ih =>
      have h' : ∀ m : ℕ, 0 < (χ.rot (m • (y+y))).re := by
        intro m
        rw [smul_add,←add_smul]
        exact hy _
      have hpos : 0 < (χ.rot y).re := by simpa using hy 1
      have hh : 2 * (1-(χ.rot y).re) ≤ 1 - (χ.rot (y+y)).re := by
        rw [χ.add,Complex.mul_re]
        nlinarith [circle_identity χ y, mul_nonneg hpos.le (sub_nonneg.mpr (hm y))]
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (ih _ h')
  have h₁ : (χ.rot x).re = 1 := by
    apply le_antisymm (hm x)
    by_contra! h
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/(1-(χ.rot x).re))
      (show (1:ℝ) < 2 by norm_num)
    exact (hpow n x hp).not_gt ((div_lt_iff₀ (sub_pos.mpr h)).mp hn)
  apply χ.trivial
  apply Complex.ext
  · exact h₁
  · have h₂ := circle_identity χ x
    rw [h₁] at h₂
    rw [Complex.one_im]
    nlinarith [sq_nonneg (χ.rot x).im]

lemma rot_nsmul (χ : CharData H) (x : H) (n : ℕ) : χ.rot (n • x) = (χ.rot x)^n := by
  induction n with
  | zero => simp [χ.zero]
  | succ n ih => rw [succ_nsmul,χ.add,ih,pow_succ]

end

section

/-- A path of observed translations recovers a compact set of lifts
of all sufficiently small coordinate values. -/
lemma compact_axis {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {U : Set G} (hu : U ∈ 𝓝 1) (hp : IsPathConnected U)
    (f : G → ℝ) (hf : Continuous f) (hf0 : f 1 = 0)
    (L : ℝ → G) (h0 : L 0 = 1) (hneg : ∀ r, L (-r) = (L r)⁻¹)
    (F : G → G) (hF : Continuous F) (he : ∀ g ∈ U, F g = L (2*f g)) :
    ∃ K : Set G, IsCompact K ∧ ∀ᶠ g in 𝓝 (1:G), L (f g) ∈ K := by
  by_cases hz : ∀ g ∈ U, f g = 0
  · refine ⟨{1},isCompact_singleton,?_⟩
    filter_upwards [hu] with g hg
    rw [hz g hg,h0]
    exact mem_singleton _
  push Not at hz
  obtain ⟨g,hg,hne⟩ := hz
  have hj := hp.joinedIn 1 (mem_of_mem_nhds hu) g hg
  let γ := hj.somePath
  let K := range (F ∘ γ)
  have hk : IsCompact K := isCompact_range (hF.comp γ.continuous)
  have hmem (t : ℝ) (ht : t ∈ uIcc 0 (2*f g)) : L t ∈ K := by
    have hc : Continuous (fun u => 2*f (γ u)) :=
      continuous_const.mul (hf.comp γ.continuous)
    have ht' : t ∈ uIcc (2*f (γ 0)) (2*f (γ 1)) := by simpa [hf0] using ht
    obtain ⟨u,_,he'⟩ := intermediate_value_uIcc (f := fun u => 2*f (γ u))
      (a := 0) (b := 1) hc.continuousOn ht'
    exact ⟨u,(he _ (hj.somePath_mem u)).trans (congrArg L he')⟩
  refine ⟨K ∪ K⁻¹,hk.union hk.inv,?_⟩
  have hlt : |f 1| < |2*f g| := by rw [hf0,abs_zero]; exact abs_pos.mpr (by positivity)
  filter_upwards [(isOpen_lt hf.abs continuous_const).mem_nhds hlt] with u hu'
  change |f u| < |2*f g| at hu'
  have hsign : f u ∈ uIcc 0 (2*f g) ∨ -f u ∈ uIcc 0 (2*f g) := by
    rw [mem_uIcc,mem_uIcc]
    rcases lt_or_gt_of_ne hne with h|h
    · rw [abs_of_neg (by linarith : 2*f g < 0),abs_lt] at hu'
      rcases le_total (f u) 0 with h'|h'
      · exact Or.inl (Or.inr ⟨by linarith,h'⟩)
      exact Or.inr (Or.inr ⟨by linarith,by linarith⟩)
    · rw [abs_of_pos (by positivity : 0 < 2*f g),abs_lt] at hu'
      rcases le_total 0 (f u) with h'|h'
      · exact Or.inl (Or.inl ⟨h',hu'.2.le⟩)
      exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
  rcases hsign with h|h
  · exact Or.inl (hmem _ h)
  right
  change (L (f u))⁻¹ ∈ K
  rw [←hneg]
  exact hmem _ h

end

section

variable {χ : CharData H}

noncomputable def observe (z : ℂ) (a : Move χ) : ℂ :=
  (act a (WithLp.toLp 2 (0,z))).snd

lemma obs_eq (z : ℂ) (a : Move χ) :
    observe z a = a.z + χ.rot a.x * (if a.flip then conj z else z) := rfl

lemma obs_I (a : Move χ) : observe Complex.I a - observe 0 a =
    χ.rot a.x * (if a.flip then -Complex.I else Complex.I) := by
  simp [obs_eq]

lemma faithful (χ : CharData H) : Function.Injective (act (χ := χ)) := by
  intro a b he
  have hobs (z) : observe z a = observe z b := by unfold observe; rw [he]
  have hx : a.x = b.x := by
    have hh := congrArg WithLp.fst (congrFun he (WithLp.toLp 2 (0,0)))
    simpa [act] using hh
  have hz : a.z = b.z := by simpa [obs_eq] using hobs 0
  apply move_ext hx hz
  have hh := obs_I a
  rw [hobs,hobs,obs_I,hx] at hh
  have hn : χ.rot b.x ≠ 0 := norm_ne_zero_iff.mp (by rw [χ.unit]; norm_num)
  have hi := congrArg Complex.im (mul_left_cancel₀ hn hh)
  cases h : a.flip <;> cases h' : b.flip <;> simp [h,h'] at hi ⊢ <;> norm_num at hi

lemma only_translations [NormedSpace ℝ H] [TopologicalSpace (Move χ)]
    (hc : ∀ z, Continuous (observe (χ := χ) z))
    {U : Set (Move χ)} (hu : U ∈ 𝓝 1) (hp : IsPathConnected U) :
    ∀ g ∈ U, g.x = 0 ∧ g.flip = false := by
  have h1 := mem_of_mem_nhds hu
  have hpre := hp.isConnected.isPreconnected
  have hrot : Continuous (fun g : Move χ => χ.rot g.x) := by
    have he : (fun g : Move χ => χ.rot g.x) = observe 1 - observe 0 := by
      funext g
      simp [obs_eq]
    rw [he]
    exact (hc 1).sub (hc 0)
  have hx (g : Move χ) (hg : g ∈ U) : g.x = 0 := by
    apply no_turn χ
    intro n
    have hn : Continuous (fun a : Move χ => (χ.rot (n • a.x)).re) := by
      simp only [rot_nsmul]
      exact Complex.continuous_re.comp (hrot.pow n)
    by_contra! h
    have ho : 0 ≤ (χ.rot (n • (1:Move χ).x)).re := by simp [unit_def,χ.zero]
    obtain ⟨a,_,ha⟩ := hpre.intermediate_value hg h1 hn.continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨h,ho⟩)
    exact real_ne_zero χ _ ha
  let d (g : Move χ) := (observe Complex.I g - observe 0 g).im
  have hd : Continuous d := Complex.continuous_im.comp ((hc _).sub (hc _))
  have he (g : Move χ) (hg : g ∈ U) : d g = if g.flip then -1 else 1 := by
    unfold d
    rw [obs_I,hx _ hg,χ.zero,one_mul]
    split <;> simp
  intro g hg
  refine ⟨hx g hg,?_⟩
  by_contra h
  have hlt : (0:ℝ) ∈ Icc (d g) (d 1) := by
    rw [he g hg,he 1 h1]
    have h' : g.flip = true := Bool.eq_true_of_not_eq_false h
    simp [h',unit_def]
  obtain ⟨a,ha,he'⟩ := hpre.intermediate_value hg h1 hd.continuousOn hlt
  rw [he a ha] at he'
  split at he' <;> norm_num at he'

end

section

variable {χ : CharData H}

noncomputable def tr (z : ℂ) : Move χ := ⟨0,z,false⟩

noncomputable def reflect : Move χ := ⟨0,0,true⟩

lemma tr_mul (z w : ℂ) : (tr z : Move χ) * tr w = tr (z+w) := by
  simp [prod_def,tr,χ.zero]

lemma tr_neg (z : ℂ) : (tr (-z) : Move χ) = (tr z)⁻¹ := by
  simp [inv_def,tr,χ.zero]

lemma reflect_tr (z : ℂ) :
    (reflect : Move χ) * tr z * reflect = tr (conj z) := by
  simp [prod_def,tr,reflect,χ.zero]

lemma compact_nhds [NormedSpace ℝ H] [TopologicalSpace (Move χ)] [IsTopologicalGroup (Move χ)]
    (hc : ∀ p, Continuous (fun g : Move χ => act g p))
    (hu : ∃ U ∈ 𝓝 (1 : Move χ), IsPathConnected U) :
    ∃ K ∈ 𝓝 (1 : Move χ), IsCompact K := by
  obtain ⟨U,hu,hp⟩ := hu
  have hob (z) : Continuous (observe (χ := χ) z) :=
    (WithLp.continuous_snd 2 H ℂ).comp (hc _)
  have htr (a : Move χ) (ha : a ∈ U) : a = tr a.z := by
    obtain ⟨hx,hf⟩ := only_translations hob hu hp a ha
    exact move_ext hx rfl hf
  have hz : Continuous (fun g : Move χ => g.z) := by
    have hh : observe (χ := χ) 0 = fun g => g.z := by funext g; simp [obs_eq]
    rw [←hh]
    exact hob _
  have h₁ (g : Move χ) (hg : g ∈ U) :
      g * (reflect * g * reflect) = tr ((↑(2*g.z.re : ℝ)) : ℂ) := by
    rw [htr g hg,reflect_tr,tr_mul]
    apply congrArg tr
    change g.z + conj g.z = ↑(2*g.z.re : ℝ)
    apply Complex.ext <;> simp
    ring
  have h₂ (g : Move χ) (hg : g ∈ U) :
      g * (reflect * g * reflect)⁻¹ = tr ((↑(2*g.z.im : ℝ)) * Complex.I) := by
    rw [htr g hg,reflect_tr,←tr_neg,tr_mul]
    apply congrArg tr
    change g.z + -conj g.z = ↑(2*g.z.im : ℝ) * Complex.I
    apply Complex.ext <;> simp
    ring
  obtain ⟨K,hk,hk'⟩ := compact_axis hu hp (fun g => g.z.re)
    (Complex.continuous_re.comp hz) rfl (fun t => tr (↑t : ℂ))
    (by simp [tr,unit_def]) (fun r => by simp [tr_neg])
    (fun g => g * (reflect * g * reflect)) (by fun_prop) h₁
  obtain ⟨L,hl,hl'⟩ := compact_axis hu hp (fun g => g.z.im)
    (Complex.continuous_im.comp hz) rfl (fun t => tr (↑t * Complex.I))
    (by simp [tr,unit_def]) (fun r => by simp [tr_neg])
    (fun g => g * (reflect * g * reflect)⁻¹) (by fun_prop) h₂
  refine ⟨K * L,?_,hk.mul hl⟩
  filter_upwards [hu,hk',hl'] with a ha hka hla
  exact ⟨_,hka,_,hla,by dsimp only; rw [tr_mul,Complex.re_add_im]; exact (htr a ha).symm⟩

lemma chart_small {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (h : (∃ U ∈ 𝓝 (1:G), IsPathConnected U) → ∃ K ∈ 𝓝 (1:G), IsCompact K)
    (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    [T2Space V] (e : OpenPartialHomeomorph G V) (he : (1:G) ∈ e.source) :
    FiniteDimensional ℝ V := by
  have ht := e.map_source he
  obtain ⟨W,⟨hW,hw⟩,hs⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (e 1)).mem_iff.mp
    (e.open_target.mem_nhds ht)
  have hu : e.symm '' W ∈ 𝓝 (1:G) := by
    have hh := e.symm.image_mem_nhds ht hW
    rwa [e.left_inv he] at hh
  have hp := (hw.isPathConnected ⟨_,mem_of_mem_nhds hW⟩).image'
    (e.symm.continuousOn.mono (show W ⊆ e.symm.source from hs))
  obtain ⟨K,hK,hc⟩ := h ⟨_,hu,hp⟩
  obtain ⟨T,hT,ht,ht'⟩ := exists_mem_nhds_isClosed_subset (e.open_source.mem_nhds he)
  have hi := (hc.inter_right ht).image_of_continuousOn (e.continuousOn.mono
    (show K ∩ T ⊆ e.source from fun _ hx => ht' hx.2))
  have := hi.locallyCompactSpace_of_mem_nhds_of_addGroup
    (e.image_mem_nhds he (inter_mem hK hT))
  exact FiniteDimensional.of_locallyCompactSpace ℝ

end

end OMA.S_mo_319683

open OMA.S_mo_319683

theorem OMA.solution : type_of% @OMA.S_mo_319683.main := by
  intro H _ _ _ _ _
  obtain ⟨χ⟩ := make_char H
  exact ⟨Move χ,inferInstance,act,act_unit,act_prod,faithful χ,act_iso,act_trans χ,
    fun _ _ hc => ⟨compact_nhds hc,chart_small (compact_nhds hc)⟩⟩
