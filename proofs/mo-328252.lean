import OMAStatements.S_mo_328252

namespace OMA.S_mo_328252

open Set Filter Topology

variable {E F T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup T] [NormedSpace ℝ T]

lemma weak_linear {w : D T → ℝ} (hw : w ∈ WeakCompletion T) :
    ∃ L : D T →ₗ[ℝ] ℝ, ⇑L = w := by
  have hadd (f g : D T) : w (f + g) = w f + w g := by
    have h : IsClosed {a : D T → ℝ | a (f + g) = a f + a g} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ h hw
    rintro y ⟨t,rfl⟩
    rfl
  have hsmul (c : ℝ) (f : D T) : w (c • f) = c • w f := by
    have h : IsClosed {a : D T → ℝ | a (c • f) = c • a f} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ h hw
    rintro y ⟨t,rfl⟩
    rfl
  exact ⟨{ toFun := w, map_add' := hadd, map_smul' := hsmul },rfl⟩

lemma expand {ι : Type} [Fintype ι] (φ : (ι → ℝ) →ₗ[ℝ] ℝ) (z : ι → ℝ) :
    ∑ i, φ (Pi.basisFun ℝ ι i) * z i = φ z := by
  simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,mul_comm] using
    congrArg φ ((Pi.basisFun ℝ ι).sum_repr z)

lemma interpolate (A : Submodule ℝ T) (hA : Dense (A : Set T))
    (L : D T →ₗ[ℝ] ℝ) (s : Finset (D T)) :
    ∃ t ∈ A, ∀ f ∈ s, f t = L f := by
  let Q : T →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun f : s => f.val.toLinearMap
  let b : s → ℝ := fun f => L f.val
  suffices b ∈ A.map Q by
    obtain ⟨t,ht,hb⟩ := Submodule.mem_map.mp this
    exact ⟨t,ht,fun f hf => congrFun hb ⟨f,hf⟩⟩
  by_contra hn
  obtain ⟨φ,hφ,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let G : D T := ∑ f : s, φ (Pi.basisFun ℝ s f) • f.val
  have hG (t : T) : G t = φ (Q t) := by
    simp only [G,sum_apply,smul_apply,smul_eq_mul]
    exact expand φ (Q t)
  have h0 : G = 0 := by
    have hsub : (A : Set T) ⊆ {t | G t = 0} := by
      intro t ht
      change G t = 0
      rw [hG]
      have hb : φ (Q t) ∈ (A.map Q).map φ :=
        Submodule.mem_map.mpr ⟨Q t,Submodule.mem_map.mpr ⟨t,ht,rfl⟩,rfl⟩
      rw [hz] at hb
      exact hb
    ext t
    exact closure_minimal hsub (isClosed_eq G.continuous continuous_const) (hA t)
  apply hφ
  have he : L G = φ b := by
    simp only [G,map_sum,map_smul,smul_eq_mul]
    exact expand φ b
  rw [← he,h0,map_zero]

lemma weak_iff (A : Submodule ℝ T) (hA : Dense (A : Set T)) (w : D T → ℝ) :
    (w ∈ WeakCompletion T ↔ ∃ L : D T →ₗ[ℝ] ℝ, ⇑L = w) ∧
    (w ∈ WeakCompletion T ↔ ∀ s : Finset (D T),
      ∃ t ∈ A, ∀ f ∈ s, f t = w f) := by
  have h₁ : (∃ L : D T →ₗ[ℝ] ℝ, ⇑L = w) →
      ∀ s : Finset (D T), ∃ t ∈ A, ∀ f ∈ s, f t = w f := by
    rintro ⟨L,rfl⟩
    exact interpolate _ hA L
  have h₂ : (∀ s : Finset (D T), ∃ t ∈ A, ∀ f ∈ s, f t = w f) →
      w ∈ WeakCompletion T := by
    intro hw
    choose t _ ht using hw
    have hlim : Tendsto (fun s => fun f : D T => f (t s)) atTop (𝓝 w) := by
      apply tendsto_pi_nhds.mpr
      intro f
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({f} : Finset (D T))] with s hs
      exact (ht s f (hs (Finset.mem_singleton_self _))).symm
    exact mem_closure_of_tendsto hlim (Eventually.of_forall fun s => ⟨t s,rfl⟩)
  exact ⟨⟨weak_linear,h₂ ∘ h₁⟩,⟨h₁ ∘ weak_linear,h₂⟩⟩

variable {X Y : Type}

def Spikes (d : X → D E) : Prop :=
  ∀ (s : Finset X) (x : X), x ∉ s → ∃ u, d x u = 1 ∧ ∀ y ∈ s, d y u = 0

lemma usual {d : X → D E} (hd : Samples d) : Spikes d := by
  intro s x hx
  obtain ⟨u,hu,h,_⟩ := hd.2 s x hx
  exact ⟨u,hu,h⟩

def augmented (d : X → D E) (M : D E) : Option X → D E
  | none => M
  | some x => d x

lemma hidden {d : X → D E} (hd : Samples d)
    (x : ℕ ↪ X) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (M : D E) (hm : ∀ u, HasSum (fun n => a n * d (x n) u) (M u))
    (s : Finset X) : ∃ u, M u = 1 ∧ ∀ y ∈ s, d y u = 0 := by
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := (Set.infinite_range_of_injective x.injective).exists_notMem_finset s
  obtain ⟨u,hu,hz,hp⟩ := hd.2 s (x k) hk
  have hpos : 0 < M u := by
    rw [←(hm u).tsum_eq]
    exact (hm u).summable.tsum_pos (fun n => mul_nonneg (ha n).le (hp _)) k
      (mul_pos (ha k) (by simp [hu]))
  exact ⟨(M u)⁻¹ • u,by simp [hpos.ne'],fun y hy => by simp [hz y hy]⟩

lemma augmented_spikes {d : X → D E} (hd : Samples d)
    (x : ℕ ↪ X) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (M : D E) (hm : ∀ u, HasSum (fun n => a n * d (x n) u) (M u)) :
    Spikes (augmented d M) := by
  classical
  intro s i hi
  cases i with
  | none =>
    obtain ⟨u,hu,hz⟩ := hidden hd x a ha M hm (Finset.eraseNone s)
    refine ⟨u,hu,?_⟩
    rintro (_|y) hy
    · exact (hi hy).elim
    · exact hz y (Finset.mem_eraseNone.mpr hy)
  | some i =>
    obtain ⟨u,hu,hz⟩ := usual hd (Finset.eraseNone s) i (by simpa using hi)
    obtain ⟨v,hv,hw⟩ := hidden hd x a ha M hm (insert i (Finset.eraseNone s))
    refine ⟨u - M u • v,?_,?_⟩
    · simp [augmented,hu,hw i (by simp)]
    · rintro (_|y) hy
      · simp [augmented,hv]
      · have hh := Finset.mem_eraseNone.mpr hy
        simp [augmented,hz y hh,hw y (Finset.mem_insert_of_mem hh)]

lemma paired_independent {d : X → D E} {e : Y → D F}
    (hd : Spikes d) (he : Spikes e)
    (m : E → F → T) (P : D E →L[ℝ] D F →L[ℝ] D T)
    (hp : ∀ f g u v, P f g (m u v) = f u * g v) :
    LinearIndependent ℝ (fun i : X × Y => P (d i.1) (e i.2)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hc i hi
  obtain ⟨u,hu,hz⟩ := hd ((s.image Prod.fst).erase i.1) i.1 (by simp)
  obtain ⟨v,hv,hw⟩ := he ((s.image Prod.snd).erase i.2) i.2 (by simp)
  have h := DFunLike.congr_fun hc (m u v)
  simp only [sum_apply,smul_apply,hp,smul_eq_mul,zero_apply] at h
  rw [Finset.sum_eq_single_of_mem i hi] at h
  · simpa [hu,hv] using h
  · intro j hj hji
    by_cases h₁ : j.1 = i.1
    · have h₂ : j.2 ≠ i.2 := fun h => hji (Prod.ext h₁ h)
      rw [hw j.2 (Finset.mem_erase.mpr ⟨h₂,Finset.mem_image_of_mem _ hj⟩),mul_zero,mul_zero]
    · rw [hz j.1 (Finset.mem_erase.mpr ⟨h₁,Finset.mem_image_of_mem _ hj⟩),zero_mul,mul_zero]

/-- Algebraic splitting on tests turns into a product-continuous
section on arrays: each output coordinate uses a fixed finite sum. -/
lemma lift_arrays {I : Type} (v : I → D T) (hv : LinearIndependent ℝ v)
    (A : Submodule ℝ T) (hA : Dense (A : Set T)) :
    ∃ S : (I → ℝ) →ₗ[ℝ] (D T → ℝ), Continuous S ∧
      ∀ b, S b ∈ WeakCompletion T ∧ ∀ i, S b (v i) = b i := by
  let Q := Finsupp.linearCombination ℝ v
  obtain ⟨R,hR⟩ := Q.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hv)
  have hs (i : I) : R (v i) = Finsupp.single i 1 := by
    have h := LinearMap.congr_fun hR (Finsupp.single i 1)
    simpa [Q] using h
  let B (b : I → ℝ) := (Finsupp.linearCombination ℝ b).comp R
  let S : (I → ℝ) →ₗ[ℝ] (D T → ℝ) := {
    toFun := fun b => ⇑(B b)
    map_add' := by
      intro b c
      ext f
      simp [B,Finsupp.linearCombination_apply,Finsupp.sum,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro t b
      ext f
      simp [B,Finsupp.linearCombination_apply,Finsupp.sum,Finset.mul_sum,mul_left_comm] }
  refine ⟨S,?_,fun b => ⟨((weak_iff A hA _).1.mpr ⟨B b,rfl⟩),fun i => ?_⟩⟩
  · apply continuous_pi
    intro f
    change Continuous (fun b : I → ℝ => Finsupp.linearCombination ℝ b (R f))
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
    fun_prop
  · change Finsupp.linearCombination ℝ b (R (v i)) = b i
    rw [hs,Finsupp.linearCombination_single,one_smul]

end OMA.S_mo_328252

open OMA.S_mo_328252

theorem OMA.solution : type_of% @OMA.S_mo_328252.main := by
  intro E F T _ _ _ _ _ _ m P hA hP
  refine ⟨weak_iff _ hA,?_⟩
  intro X Y d e hd he x a ha has
  obtain ⟨M,hM⟩ : Summable (fun n => a n • d (x n)) :=
    has.of_norm_bounded fun n => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (ha n)]
      exact mul_le_of_le_one_right (ha n).le (hd.1 _)
  have hm (u : E) : HasSum (fun n => a n * d (x n) u) (M u) :=
    hM.mapL (ContinuousLinearMap.apply ℝ ℝ u)
  refine ⟨M,hm,?_,?_⟩
  · intro t y
    have h := ((hM.mapL P).mapL (ContinuousLinearMap.apply ℝ (D T) (e y))).mapL
      (ContinuousLinearMap.apply ℝ ℝ t)
    simpa only [map_smul,ContinuousLinearMap.apply_apply,smul_apply,smul_eq_mul] using h
  · obtain ⟨S,hc,h⟩ := lift_arrays _
      (paired_independent (augmented_spikes hd x a ha M hm) (usual he) m P hP) _ hA
    exact ⟨S,hc,fun b => ⟨(h b).1,fun r y => (h b).2 (some r,y),fun y => (h b).2 (none,y)⟩⟩
