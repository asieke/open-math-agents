import OMAStatements.S_mo_474586

open Filter Topology BoundedContinuousFunction

namespace OMA.P474586

abbrev L := ℕ →ᵇ ℝ

def c0 : Submodule ℝ L where
  carrier := {f | Tendsto (⇑f) cofinite (𝓝 0)}
  add_mem' := fun {a b} ha hb => by
    show Tendsto (⇑(a + b)) cofinite (𝓝 0)
    rw [BoundedContinuousFunction.coe_add]
    have := (show Tendsto (⇑a) cofinite (𝓝 0) from ha).add hb
    rw [add_zero] at this
    exact this
  zero_mem' := by
    show Tendsto (⇑(0 : L)) cofinite (𝓝 0)
    rw [BoundedContinuousFunction.coe_zero]
    exact tendsto_const_nhds
  smul_mem' := fun c f hf => by
    simpa using (show Tendsto (⇑f) cofinite (𝓝 0) from hf).const_smul c

lemma mem_c0 (f : L) : f ∈ c0 ↔ Tendsto (⇑f) cofinite (𝓝 0) := Iff.rfl

lemma c0_closed : IsClosed (c0 : Set L) := by
  have : (c0 : Set L) = Set.range (ZeroAtInftyContinuousMap.toBCF : ZeroAtInftyContinuousMap ℕ ℝ → ℕ →ᵇ ℝ) := by
    ext f; constructor
    · intro hf
      refine ⟨⟨f.toContinuousMap, ?_⟩, ?_⟩
      · rw [cocompact_eq_cofinite]; exact hf
      · ext; rfl
    · rintro ⟨g, rfl⟩
      have := g.zero_at_infty'
      rw [cocompact_eq_cofinite] at this
      exact this
  rw [this]; exact ZeroAtInftyContinuousMap.isClosed_range_toBCF

instance c0_complete : CompleteSpace c0 := c0_closed.completeSpace_coe

noncomputable def ind (A : Set ℕ) : L := BoundedContinuousFunction.indicator A (isClopen_discrete A)

lemma ind_apply (A : Set ℕ) (x : ℕ) : ind A x = A.indicator 1 x := rfl

lemma ind_mem_c0_of_finite {A : Set ℕ} (hA : A.Finite) : ind A ∈ c0 := by
  rw [mem_c0]
  apply tendsto_const_nhds.congr'
  filter_upwards [hA.compl_mem_cofinite] with x hx
  simp [ind_apply, Set.indicator_of_notMem hx]

lemma finite_of_ind_mem_c0 {A : Set ℕ} (h : ind A ∈ c0) : A.Finite := by
  rw [mem_c0] at h
  have := h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  rw [Filter.eventually_cofinite] at this
  apply this.subset
  intro x hx
  simp [ind_apply, Set.indicator_of_mem hx]

noncomputable def pre (s : Set ℕ) (n : ℕ) : ℕ :=
  Encodable.encode (List.ofFn fun i : Fin n => @decide ((i : ℕ) ∈ s) (Classical.propDecidable _))

def AA (s : Set ℕ) : Set ℕ := Set.range (pre s)

lemma pre_eq {s t : Set ℕ} {n m : ℕ} (h : pre s n = pre t m) :
    n = m ∧ ∀ i < n, (i ∈ s ↔ i ∈ t) := by
  unfold pre at h
  have h2 := Encodable.encode_injective h
  have hl := congrArg List.length h2
  simp only [List.length_ofFn] at hl
  subst hl
  have h3 := List.ofFn_injective h2
  refine ⟨rfl, fun i hi => ?_⟩
  have := congrFun h3 ⟨i, hi⟩
  simpa using this

lemma AA_infinite (s : Set ℕ) : (AA s).Infinite := by
  apply Set.infinite_range_of_injective
  intro n m h
  exact (pre_eq h).1

lemma AA_inter_finite {s t : Set ℕ} (hst : s ≠ t) : (AA s ∩ AA t).Finite := by
  obtain ⟨d, hd⟩ : ∃ d, ¬ (d ∈ s ↔ d ∈ t) := by
    by_contra h; push Not at h; exact hst (Set.ext h)
  apply ((Set.finite_Iic d).image (pre s)).subset
  rintro x ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
  obtain ⟨rfl, h⟩ := pre_eq hm.symm
  refine ⟨n, ?_, rfl⟩
  simp only [Set.mem_Iic]
  by_contra hn; push Not at hn
  exact hd (h d hn)

lemma key (φ : L →L[ℝ] ℝ) (hφ : ∀ f ∈ c0, φ f = 0) (ε : ℝ) (hε : 0 < ε) :
    {s : Set ℕ | ε < φ (ind (AA s))}.Finite := by
  by_contra hinf
  obtain ⟨N, hN⟩ := exists_nat_gt (‖φ‖ / ε)
  have hN1 : 0 < N := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hN)
  obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  let E : Set ℕ := ⋃ s ∈ F, ⋃ t ∈ F, if s = t then ∅ else AA s ∩ AA t
  have hE : E.Finite := by
    refine Set.Finite.biUnion F.finite_toSet (fun s _ => Set.Finite.biUnion F.finite_toSet
      fun t _ => ?_)
    split_ifs with h
    · simp
    · exact AA_inter_finite h
  let y := ∑ s ∈ F, ind (AA s \ E)
  let z := ∑ s ∈ F, ind (AA s ∩ E)
  have hxyz : ∑ s ∈ F, ind (AA s) = y + z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext x
    simp only [ind_apply, BoundedContinuousFunction.coe_add, Pi.add_apply]
    by_cases h1 : x ∈ AA s <;> by_cases h2 : x ∈ E <;> simp [Set.indicator, h1, h2]
  have hz : z ∈ c0 := Submodule.sum_mem _ fun s _ =>
    ind_mem_c0_of_finite (hE.subset Set.inter_subset_right)
  have hy : ‖y‖ ≤ 1 := by
    refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun l => ?_
    have hval : y l = ∑ s ∈ F, (AA s \ E).indicator 1 l := by
      rw [← BoundedContinuousFunction.evalCLM_apply ℝ, map_sum]
      rfl
    rw [hval, Real.norm_eq_abs, abs_le]
    constructor
    · have : (0:ℝ) ≤ ∑ s ∈ F, (AA s \ E).indicator 1 l :=
        Finset.sum_nonneg fun s _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
      linarith
    · by_cases hex : ∃ s0 ∈ F, l ∈ AA s0 \ E
      · obtain ⟨s0, hs0F, hs0⟩ := hex
        rw [Finset.sum_eq_single s0]
        · simp [Set.indicator_of_mem hs0]
        · intro t htF hts
          apply Set.indicator_of_notMem
          rintro ⟨hlt, hlE⟩
          apply hs0.2
          simp only [E, Set.mem_iUnion]
          refine ⟨s0, hs0F, t, htF, ?_⟩
          rw [if_neg (Ne.symm hts)]
          exact ⟨hs0.1, hlt⟩
        · intro h; exact absurd hs0F h
      · push Not at hex
        rw [Finset.sum_eq_zero]
        · norm_num
        · intro s hs
          exact Set.indicator_of_notMem (hex s hs) _
  have hlow : (N : ℝ) * ε < ∑ s ∈ F, φ (ind (AA s)) := by
    have := Finset.sum_lt_sum_of_nonempty (s := F) (f := fun _ => ε)
      (g := fun s => φ (ind (AA s))) (Finset.card_pos.mp (by omega)) (fun s hs => hFS hs)
    simpa [hFcard] using this
  have hup : ∑ s ∈ F, φ (ind (AA s)) ≤ ‖φ‖ := by
    rw [← map_sum, hxyz, map_add, hφ z hz, add_zero]
    calc φ y ≤ ‖φ y‖ := Real.le_norm_self _
      _ ≤ ‖φ‖ * ‖y‖ := φ.le_opNorm y
      _ ≤ ‖φ‖ * 1 := by gcongr
      _ = ‖φ‖ := mul_one _
  have : ‖φ‖ < N * ε := by rwa [div_lt_iff₀ hε] at hN
  linarith

lemma core (P : L →L[ℝ] L) (h1 : ∀ f, P f ∈ c0) (h2 : ∀ f ∈ c0, P f = f) : False := by
  let T := ContinuousLinearMap.id ℝ L - P
  have hT0 : ∀ f ∈ c0, T f = 0 := by intro f hf; simp [T, h2 f hf]
  have hTk : ∀ f, T f = 0 → f ∈ c0 := by
    intro f hf
    have : f = P f := by simpa [T, sub_eq_zero] using hf
    rw [this]; exact h1 f
  let φ : ℕ → L →L[ℝ] ℝ := fun k => BoundedContinuousFunction.evalCLM ℝ k ∘L T
  have hφ : ∀ k, ∀ f ∈ c0, φ k f = 0 := by
    intro k f hf; simp [φ, hT0 f hf]
  have hφ' : ∀ k, ∀ f ∈ c0, (-φ k) f = 0 := by
    intro k f hf; simp [hφ k f hf]
  let bad : Set (Set ℕ) := ⋃ k : ℕ, ⋃ j : ℕ,
    ({s | 1/((j:ℝ)+1) < φ k (ind (AA s))} ∪ {s | 1/((j:ℝ)+1) < (-φ k) (ind (AA s))})
  have hbad : bad.Countable := Set.countable_iUnion fun k => Set.countable_iUnion fun j =>
    ((key _ (hφ k) _ (by positivity)).union (key _ (hφ' k) _ (by positivity))).countable
  obtain ⟨s, hs⟩ : ∃ s, s ∉ bad := by
    by_contra h; push Not at h
    have : Countable (Set ℕ) := Set.countable_univ_iff.mp (hbad.mono fun s _ => h s)
    obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective g hg
  have hT : T (ind (AA s)) = 0 := by
    ext k
    by_contra hne
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (abs_pos.mpr hne)
    apply hs
    simp only [bad, Set.mem_iUnion]
    refine ⟨k, j, ?_⟩
    rcases lt_abs.mp hj with h | h
    · left; simpa [φ] using h
    · right; simpa [φ] using h
  exact AA_infinite s (finite_of_ind_mem_c0 (hTk _ hT))

def XX : Type := c0 × L

noncomputable instance : NormedAddCommGroup XX := inferInstanceAs (NormedAddCommGroup (c0 × L))
noncomputable instance : NormedSpace ℝ XX := inferInstanceAs (NormedSpace ℝ (c0 × L))
instance : CompleteSpace XX := inferInstanceAs (CompleteSpace (c0 × L))

noncomputable def fstX : XX →L[ℝ] c0 := ContinuousLinearMap.fst ℝ c0 L
noncomputable def sndX : XX →L[ℝ] L := ContinuousLinearMap.snd ℝ c0 L
noncomputable def inrX : L →L[ℝ] XX := ContinuousLinearMap.inr ℝ c0 L
noncomputable def prodX {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (f : M →L[ℝ] c0)
    (g : M →L[ℝ] L) : M →L[ℝ] XX := f.prod g

lemma fstX_inrX (f : L) : fstX (inrX f) = 0 := rfl
lemma sndX_inrX (f : L) : sndX (inrX f) = f := rfl

noncomputable def YY : Submodule ℝ XX := Submodule.comap (sndX : XX →ₗ[ℝ] L) c0

lemma mem_YY (x : XX) : x ∈ YY ↔ sndX x ∈ c0 := Iff.rfl

lemma YY_closed : IsClosed (YY : Set XX) := c0_closed.preimage sndX.continuous

noncomputable def swapL : YY →L[ℝ] YY :=
  (prodX ((sndX ∘L YY.subtypeL).codRestrict c0 (fun y => (mem_YY _).1 y.2))
    (c0.subtypeL ∘L fstX ∘L YY.subtypeL)).codRestrict YY
    (fun y => (mem_YY _).2 (fstX (y : XX)).2)

lemma swapL_swapL (y : YY) : swapL (swapL y) = y := rfl

noncomputable def swapE : YY ≃L[ℝ] YY :=
  ContinuousLinearEquiv.equivOfInverse swapL swapL swapL_swapL swapL_swapL

lemma not_fd : ¬ FiniteDimensional ℝ (XX ⧸ YY) := by
  intro hfd
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient YY_closed
  let P : L →L[ℝ] L := sndX ∘L YY.subtypeL ∘L p ∘L inrX
  apply core P
  · intro f
    exact (mem_YY _).1 (p (inrX f)).2
  · intro f hf
    have := hp ⟨inrX f, (mem_YY _).2 hf⟩
    simp only [P, ContinuousLinearMap.comp_apply]
    rw [show inrX f = ((⟨inrX f, (mem_YY _).2 hf⟩ : YY) : XX) from rfl, this]
    rfl

end OMA.P474586

open OMA.P474586 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474586.main) := by
  intro H
  obtain ⟨β, hβ⟩ := H XX YY YY YY_closed YY_closed not_fd not_fd swapE (OrderIso.refl _)
    (fun M h => h)
  let P : L →L[ℝ] L := c0.subtypeL ∘L fstX ∘L (β : XX →L[ℝ] XX) ∘L inrX
  apply core P
  · intro f; exact (fstX (β (inrX f))).2
  · intro f hf
    have := hβ ⟨inrX f, (mem_YY _).2 hf⟩
    simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [show inrX f = ((⟨inrX f, (mem_YY _).2 hf⟩ : YY) : XX) from rfl, this]
    rfl
