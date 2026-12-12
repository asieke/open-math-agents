import OMAStatements.S_mo_301748

namespace OMA.S_mo_301748

open Set Metric Filter Topology
open scoped Pointwise

universe u v w

variable {A : Type u} {V : Type} {T : Type v}
    [AddCommGroup A] [Module ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup T] [Module ℝ T] (P : ProductData A V T)

lemma exists_pure [Nontrivial T] : ∃ a x, P.tensor a x ≠ 0 := by
  by_contra! h
  obtain ⟨z,hz⟩ := exists_ne (0:T)
  exact hz (P.determines h z)

lemma injective_slice (a : A) (x : V) (hx : P.tensor a x ≠ 0) :
    Function.Injective (P.tensor a) := by
  intro v w he
  by_contra hn
  obtain ⟨l,hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) (sub_ne_zero.mpr hn)
  have he' : P.tensor a (v-w) = 0 := by rw [map_sub,he,sub_self]
  apply hx
  simpa only [P.act_tensor,hl,one_smul,map_zero] using congrArg (P.act l x) he'

/-- A bounded slice of the product factors through a Banach disk. -/
lemma factor_slice (a : A) :
    ∃ (D : Type v) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D) (_ : CompleteSpace D)
      (i : D →ₗ[ℝ] T) (g : V →L[ℝ] D), Function.Injective i ∧ P.bounded (i '' closedBall 0 1) ∧
      ∀ x, i (g x) = P.tensor a x := by
  obtain ⟨D,dn,ds,dc,i,hi,hb,hs⟩ := P.disks _ (P.small a)
  have lift (x : V) : ∃ y : D, i y = P.tensor a x ∧ ‖y‖ ≤ ‖x‖ := by
    by_cases hx : x = 0
    · exact ⟨0,by simp [hx]⟩
    have hp := norm_pos_iff.mpr hx
    have hn : ‖x‖⁻¹ • x ∈ closedBall (0:V) 1 := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
    obtain ⟨y,hy,he⟩ := hs (mem_image_of_mem _ hn)
    refine ⟨‖x‖ • y,?_,?_⟩
    · rw [map_smul,he,← map_smul,smul_inv_smul₀ hp.ne']
    · rw [mem_closedBall,dist_zero_right] at hy
      rw [norm_smul,Real.norm_of_nonneg hp.le]
      exact mul_le_of_le_one_right hp.le hy
  choose g hg hg' using lift
  let G : V →ₗ[ℝ] D :=
    { toFun := g
      map_add' := fun x y => hi (by simp only [map_add,hg])
      map_smul' := fun r x => hi (by simp only [RingHom.id_apply,map_smul,hg]) }
  exact ⟨D,dn,ds,dc,i,G.mkContinuous 1 (fun x => by rw [one_mul]; exact hg' x),hi,hb,hg⟩

lemma c00_not_finite : ¬ FiniteDimensional ℝ c00 := by
  intro h
  let v : ℕ → c00 := fun n => ⟨axis n,Submodule.subset_span (mem_range_self n)⟩
  let f : SeqSpace →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hl : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp (f.comp c00.subtype)
    exact Pi.linearIndependent_single_one ℕ ℝ
  have : Finite ℕ := hl.finite
  exact not_finite ℕ

/-- A Banach subspace in c00, even without any continuity assumed of
the injection, must have finite dimension. -/
lemma small_disk {D : Type v} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    (L : D →ₗ[ℝ] c00) (hL : Function.Injective L) : FiniteDimensional ℝ D := by
  let W (n : ℕ) := Submodule.span ℝ (axis '' Iic n)
  have hW : Monotone W := fun _ _ h => Submodule.span_mono (image_mono (Iic_subset_Iic.mpr h))
  have hcover : c00 ≤ ⨆ i, W i := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact le_iSup W i (Submodule.subset_span (mem_image_of_mem axis (mem_Iic.mpr le_rfl)))
  let J := c00.subtype.comp L
  let F (n : ℕ) := (W n).comap J
  have hf (n : ℕ) : FiniteDimensional ℝ (F n) := by
    have : FiniteDimensional ℝ (W n) :=
      FiniteDimensional.span_of_finite ℝ ((finite_Iic n).image axis)
    let g : F n →ₗ[ℝ] W n :=
      (J.comp (F n).subtype).codRestrict (W n) (fun x => x.property)
    exact FiniteDimensional.of_injective g fun x y he =>
      Subtype.ext (hL (Subtype.ext (congrArg (fun z : W n => z.val) he)))
  have hc : (⋃ n, (F n : Set D)) = univ := by
    apply eq_univ_of_forall
    intro d
    exact mem_iUnion.mpr ((Submodule.mem_iSup_of_directed W hW.directed_le).mp
      (hcover (L d).property))
  obtain ⟨n,hn⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => (F n).closed_of_finiteDimensional) hc
  have he := (F n).eq_top_of_nonempty_interior' hn
  exact FiniteDimensional.of_surjective (F n).subtype
    (fun d => ⟨⟨d,by rw [he]; trivial⟩,rfl⟩)

lemma no_embedding [Nontrivial T] (P : ProductData A c00 T) (J : T →ₗ[ℝ] c00)
    (hJ : Function.Injective J) : False := by
  obtain ⟨a,x,hx⟩ := exists_pure P
  obtain ⟨D,_,_,_,i,g,hi,_,hg⟩ := factor_slice P a
  have : FiniteDimensional ℝ D := small_disk (J.comp i) (hJ.comp hi)
  apply c00_not_finite
  apply FiniteDimensional.of_injective g.toLinearMap
  intro v w he
  apply injective_slice P a x hx
  rw [← hg,← hg]
  exact congrArg i he

lemma disk_eventually {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (i : D →ₗ[ℝ] T) {f : ℕ → D} {y : D} (hf : Tendsto f atTop (𝓝 y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, i y - i (f n) ∈ ε • (i '' closedBall 0 1) := by
  filter_upwards [Metric.tendsto_nhds.mp hf ε hε] with n hn
  refine ⟨i (ε⁻¹ • (y - f n)),mem_image_of_mem i ?_,?_⟩
  · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε),
      inv_mul_le_iff₀ hε,mul_one,←dist_eq_norm,dist_comm]
    exact hn.le
  · dsimp only; rw [←map_smul,smul_inv_smul₀ hε.ne',map_sub]

lemma disk_unique {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (i : D →ₗ[ℝ] T) (j : V →ₗ[ℝ] T)
    (hi : P.bounded (i '' closedBall 0 1)) (hj : P.bounded (j '' closedBall 0 1))
    {f : ℕ → D} {x : D} {g : ℕ → V} {y : V}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) (he : ∀ n, i (f n) = j (g n)) :
    i x = j y := by
  apply sub_eq_zero.mp
  apply P.separated _ (P.difference _ _ hi hj)
  intro ε hε
  obtain ⟨n,⟨p,hp,hep⟩,q,hq,heq⟩ :=
    ((disk_eventually i hf hε).and (disk_eventually j hg hε)).exists
  exact ⟨p-q,⟨p,hp,q,hq,rfl⟩,by dsimp only at hep heq ⊢; rw [smul_sub,hep,heq,he n]; abel⟩

lemma weak_to_strong {f : ℕ → V} (hf : CauchySeq f) (y : V)
    (h : ∀ l : V →L[ℝ] ℝ, Tendsto (l ∘ f) atTop (𝓝 (l y))) :
    Tendsto f atTop (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨l,hl,he⟩ := exists_dual_vector'' ℝ (f n - y)
  have hb : l (f n) - l y ≤ ε / 2 := by
    apply le_of_tendsto (tendsto_const_nhds.sub (h l))
    filter_upwards [eventually_ge_atTop N] with m hm
    change l (f n) - l (f m) ≤ _
    rw [← map_sub]
    refine (le_abs_self _).trans ((l.le_opNorm _).trans ?_)
    refine (mul_le_of_le_one_left (norm_nonneg _) hl).trans ?_
    rw [← dist_eq_norm]
    exact (hN n hn m hm).le
  rw [←map_sub,he] at hb
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hb (half_lt_self hε)

lemma complete_of_natural [Nontrivial T] (U : Type w) (J : T →ₗ[ℝ] (U → V))
    (hJ : Function.Injective J) (hn : ∀ (l : V →L[ℝ] ℝ) (y : V) (z : T) (t : U),
      J (P.act l y z) t = l (J z t) • y) : CompleteSpace V := by
  obtain ⟨a,x,hx⟩ := exists_pure P
  obtain ⟨t,ht⟩ : ∃ t, J (P.tensor a x) t ≠ 0 := by
    by_contra! he
    exact hx (hJ (by rw [map_zero]; exact funext he))
  obtain ⟨L,hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) ht
  let b := L x • a
  have hb (y : V) : J (P.tensor b y) t = y := by
    have he := hn L y (P.tensor a x) t
    rw [hL,one_smul,P.act_tensor,map_smul] at he
    unfold b
    rw [map_smul,LinearMap.smul_apply]
    exact he
  obtain ⟨D,_,_,_,i,g,_,hi,hg⟩ := factor_slice P b
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete (g.lipschitz.cauchySeq_comp hf)
  refine ⟨J (i p) t,weak_to_strong hf _ ?_⟩
  intro l
  obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete (l.lipschitz.cauchySeq_comp hf)
  let y := J (P.tensor a x) t
  have he : P.act l y (i p) = P.tensor b (r • y) := by
    apply disk_unique P ((P.act l y).comp i) (P.tensor b) _ (P.small b) hp
      (hr.smul tendsto_const_nhds)
    · intro n
      simp only [Function.comp_apply,LinearMap.comp_apply,hg,P.act_tensor]
    · rw [LinearMap.coe_comp, image_comp]
      exact P.act_bounded _ _ _ hi
  have hh := hn l y (i p) t
  rw [he,hb] at hh
  rw [← smul_left_injective ℝ ht hh]
  exact hr

end OMA.S_mo_301748

open OMA.S_mo_301748

theorem OMA.solution : type_of% @OMA.S_mo_301748.main := by
  refine ⟨fun _ => c00_not_finite (small_disk (LinearMap.id (M := c00)) Function.injective_id),
    ?_,?_⟩
  · intro A T _ _ _ _ P
    refine ⟨fun _ J hJ => no_embedding P J hJ,?_⟩
    rintro ⟨e⟩
    have : Nontrivial c00 := by
      by_contra h
      have := not_nontrivial_iff_subsingleton.mp h
      exact c00_not_finite inferInstance
    have : Nontrivial T := e.symm.injective.nontrivial
    exact no_embedding P e.toLinearMap e.injective
  · intro A V T _ _ _ _ _ _ _ P U J
    exact complete_of_natural P U J
