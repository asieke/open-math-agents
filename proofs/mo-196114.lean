import OMAStatements.S_mo_196114

theorem oma196114_dslope (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (h0 : u 0 = 0) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q 0 ∧ ∀ z, u z = z * q z := by
  obtain ⟨p, hp⟩ := hu
  refine ⟨dslope u 0, ⟨_, hp.has_fpower_series_dslope_fslope⟩, fun z => ?_⟩
  have := sub_smul_dslope u 0 z
  simpa [h0] using this.symm

theorem oma196114_lim (G : ℂ → ℂ) (hG : ContinuousAt G 0)
    (h : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, G z = 0) : G 0 = 0 := by
  have h1 : Filter.Tendsto G (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds (G 0)) :=
    hG.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto G (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds 0) :=
    tendsto_const_nhds.congr' (h.mono fun z hz => hz.symm)
  exact tendsto_nhds_unique h1 h2

theorem oma196114_key (x y z : ℂ → ℂ) (hx : AnalyticAt ℂ x 0) (hy : AnalyticAt ℂ y 0)
    (hz : AnalyticAt ℂ z 0) (hx0 : x 0 = 0) (hy0 : y 0 = 0) (hz0 : z 0 = 0)
    (h : ∀ᶠ t in nhds (0 : ℂ), x t ^ 2 + y t ^ 4 + z t ^ 4 + t ^ 3 = 0) : False := by
  obtain ⟨a, ha, hxa⟩ := oma196114_dslope x hx hx0
  obtain ⟨b, hb, hyb⟩ := oma196114_dslope y hy hy0
  obtain ⟨c, hc, hzc⟩ := oma196114_dslope z hz hz0
  have h' : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, a t ^ 2 + t ^ 2 * (b t ^ 4 + c t ^ 4) + t = 0 := by
    have h1 : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, x t ^ 2 + y t ^ 4 + z t ^ 4 + t ^ 3 = 0 :=
      nhdsWithin_le_nhds h
    filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
    have ht0 : t ≠ 0 := ht0
    rw [hxa t, hyb t, hzc t] at ht
    have : t ^ 2 * (a t ^ 2 + t ^ 2 * (b t ^ 4 + c t ^ 4) + t) = 0 := by linear_combination ht
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 ht0)
  have hG : ContinuousAt (fun t => a t ^ 2 + t ^ 2 * (b t ^ 4 + c t ^ 4) + t) 0 := by
    have := ha.continuousAt; have := hb.continuousAt; have := hc.continuousAt
    fun_prop
  have ha0 := oma196114_lim _ hG h'
  simp at ha0
  obtain ⟨r, hr, har⟩ := oma196114_dslope a ha ha0
  have h'' : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, t * r t ^ 2 + t * (b t ^ 4 + c t ^ 4) + 1 = 0 := by
    filter_upwards [h', self_mem_nhdsWithin] with t ht ht0
    have ht0 : t ≠ 0 := ht0
    rw [har t] at ht
    have : t * (t * r t ^ 2 + t * (b t ^ 4 + c t ^ 4) + 1) = 0 := by linear_combination ht
    have := (mul_eq_zero.mp this).resolve_left ht0
    simpa using this
  have hG2 : ContinuousAt (fun t => t * r t ^ 2 + t * (b t ^ 4 + c t ^ 4) + 1) 0 := by
    have := hr.continuousAt; have := hb.continuousAt; have := hc.continuousAt
    fun_prop
  have := oma196114_lim _ hG2 h''
  simp at this

theorem oma196114_fderiv (p : OMA.S_mo_196114.C4) :
    HasFDerivAt OMA.S_mo_196114.g
      ((2 * p 0) • (ContinuousLinearMap.proj 0 : OMA.S_mo_196114.C4 →L[ℂ] ℂ)
        + (4 * p 1 ^ 3) • (ContinuousLinearMap.proj 1 : OMA.S_mo_196114.C4 →L[ℂ] ℂ)
        + (4 * p 2 ^ 3) • (ContinuousLinearMap.proj 2 : OMA.S_mo_196114.C4 →L[ℂ] ℂ)
        + (3 * p 3 ^ 2) • (ContinuousLinearMap.proj 3 : OMA.S_mo_196114.C4 →L[ℂ] ℂ)) p := by
  have e : ∀ i : Fin 4, HasFDerivAt (fun q : OMA.S_mo_196114.C4 => q i)
      (ContinuousLinearMap.proj i : OMA.S_mo_196114.C4 →L[ℂ] ℂ) p :=
    fun i => (ContinuousLinearMap.proj i : OMA.S_mo_196114.C4 →L[ℂ] ℂ).hasFDerivAt
  have h0 := (e 0).pow 2
  have h1 := (e 1).pow 4
  have h2 := (e 2).pow 4
  have h3 := (e 3).pow 3
  have := ((h0.add h1).add h2).add h3
  have hg : OMA.S_mo_196114.g = (((fun x : OMA.S_mo_196114.C4 => x 0 ^ 2) + fun x => x 1 ^ 4) +
      fun x => x 2 ^ 4) + fun x => x 3 ^ 3 := by
    funext q; simp [OMA.S_mo_196114.g]
  rw [hg]
  refine this.congr_fderiv ?_
  ext q; simp

theorem OMA.solution : type_of% @OMA.S_mo_196114.main := by
  have hd := fun p => (oma196114_fderiv p).fderiv
  have hz : fderiv ℂ OMA.S_mo_196114.g 0 = 0 := by
    rw [hd]; ext q; simp
  refine ⟨by simp [OMA.S_mo_196114.g], hz, ?_, ?_, ?_⟩
  · intro p hg hp
    rw [hd] at hp
    have e0 := congrArg (fun L => L (Pi.single 0 1)) hp
    have e1 := congrArg (fun L => L (Pi.single 1 1)) hp
    have e2 := congrArg (fun L => L (Pi.single 2 1)) hp
    have e3 := congrArg (fun L => L (Pi.single 3 1)) hp
    simp at e0 e1 e2 e3
    ext i
    fin_cases i <;> simp [e0, e1, e2, e3]
  · intro t
    refine ⟨Pi.single 3 t, ?_, by simp [OMA.S_mo_196114.h]⟩
    show fderiv ℂ OMA.S_mo_196114.g 0 _ = 0
    rw [hz]; rfl
  · rintro ⟨f, hf, hf0, hev⟩
    have hc : ∀ i : Fin 4, AnalyticAt ℂ (fun t => f t i) 0 := fun i => analyticAt_pi_iff.1 hf i
    refine oma196114_key (fun t => f t 0) (fun t => f t 1) (fun t => f t 2) (hc 0) (hc 1) (hc 2)
      (by simp [hf0]) (by simp [hf0]) (by simp [hf0]) ?_
    filter_upwards [hev] with t ht
    have h3 : f t 3 = t := ht.2
    have := ht.1
    simp only [OMA.S_mo_196114.g] at this
    rw [h3] at this
    exact this
