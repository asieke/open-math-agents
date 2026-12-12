import OMAStatements.S_mo_308982

namespace OMA.S_mo_308982

open Set Filter Topology

variable {V T : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [Ring T] [Algebra ℝ T] [TopologicalSpace T]

noncomputable def word (j : V →L[ℝ] T) (l : List V) := (l.map j).prod

lemma word_append (j : V →L[ℝ] T) (l m : List V) :
    word j (l ++ m) = word j l * word j m := by simp [word]

noncomputable def left [SeparatelyContinuousMul T] (x : T) : T →L[ℝ] T :=
  ⟨LinearMap.mulLeft ℝ x, continuous_const_mul x⟩

noncomputable def right [SeparatelyContinuousMul T] (x : T) : T →L[ℝ] T :=
  ⟨LinearMap.mulRight ℝ x, continuous_mul_const x⟩

lemma word_ext {B : Type} [AddCommGroup B] [Module ℝ B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] {j : V →L[ℝ] T} (hp : LinearUP j B) (g h : T →L[ℝ] B)
    (he : ∀ l : List V, g (word j l) = h (word j l)) : g = h := by
  apply sub_eq_zero.mp
  apply (hp (fun _ => 0)).unique
  · intro n v
    exact sub_eq_zero.mpr (he (List.ofFn v))
  · intro n v
    rfl

lemma word_ext₂ {B : Type} [AddCommGroup B] [Module ℝ B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] {j : V →L[ℝ] T} (hp : LinearUP j B)
    (f g : T → T → B) (f₁ g₁ f₂ g₂ : T → T →L[ℝ] B)
    (hf₁ : ∀ x y, f₁ y x = f x y) (hg₁ : ∀ x y, g₁ y x = g x y)
    (hf₂ : ∀ x y, f₂ x y = f x y) (hg₂ : ∀ x y, g₂ x y = g x y)
    (he : ∀ l m, f (word j l) (word j m) = g (word j l) (word j m)) :
    ∀ x y, f x y = g x y := by
  intro x y
  rw [← hf₁,← hg₁]
  apply DFunLike.congr_fun (word_ext hp _ _ ?_)
  intro l
  rw [hf₁,hg₁,← hf₂,← hg₂]
  apply DFunLike.congr_fun (word_ext hp _ _ ?_)
  intro m
  rw [hf₂,hg₂,he]

lemma free [SeparatelyContinuousMul T] {A : Type} [Ring A] [Algebra ℝ A]
    [TopologicalSpace A] [ContinuousMul A] [IsTopologicalAddGroup A]
    {j : V →L[ℝ] T} (hp : LinearUP j A) (φ : V →L[ℝ] A) :
    ∃! F : T →ₐ[ℝ] A, Continuous F ∧ ∀ v, F (j v) = φ v := by
  let G (n : ℕ) := (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A).compContinuousLinearMap
    (fun _ => φ)
  obtain ⟨f,hf,_⟩ := hp G
  have hw (l : List V) : f (word j l) = word φ l := by
    have hh := hf l.length l.get
    rw [List.ofFn_get] at hh
    refine hh.trans ?_
    change (List.ofFn (φ ∘ l.get)).prod = (l.map φ).prod
    rw [← List.map_ofFn,List.ofFn_get]
  have h1 : f 1 = 1 := hw []
  have hmul : ∀ x y, f (x*y) = f x * f y := by
    refine word_ext₂ hp (fun x y => f (x*y)) (fun x y => f x * f y)
      (fun y => f.comp (right y)) (fun y => (right (f y)).comp f)
      (fun x => f.comp (left x)) (fun x => (left (f x)).comp f)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro l m
    rw [←word_append,hw,hw,hw,word_append]
  refine ⟨AlgHom.ofLinearMap f.toLinearMap h1 hmul,⟨f.continuous,?_⟩,?_⟩
  · intro v
    simpa [word] using hw [v]
  · rintro F ⟨hF,hv⟩
    have he : (⟨F.toLinearMap,hF⟩ : T →L[ℝ] A) = f := by
      apply word_ext hp
      intro l
      rw [hw]
      change F ((l.map j).prod) = (l.map φ).prod
      rw [map_list_prod,List.map_map]
      simp [Function.comp_def,hv]
    exact AlgHom.ext fun x => DFunLike.congr_fun he x

lemma raw_ideal (j : V →L[ℝ] T) (q : V → V → ℝ)
    (a z : T) (hz : z ∈ raw j q) : z*a ∈ raw j q ∧ a*z ∈ raw j q := by
  refine Submodule.span_induction (p := fun z _ =>
    z*a ∈ raw j q ∧ a*z ∈ raw j q) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨u,v,x,y,rfl⟩
    exact ⟨Submodule.subset_span ⟨u,v*a,x,y,by rw [mul_assoc]⟩,
      Submodule.subset_span ⟨a*u,v,x,y,by simp only [mul_assoc]⟩⟩
  · simp
  · intro x y _ _ hx hy
    rw [add_mul,mul_add]
    exact ⟨(raw j q).add_mem hx.1 hy.1,(raw j q).add_mem hx.2 hy.2⟩
  · intro r x _ hx
    rw [smul_mul_assoc,mul_smul_comm]
    exact ⟨(raw j q).smul_mem r hx.1,(raw j q).smul_mem r hx.2⟩

lemma closed_ideal [SeparatelyContinuousMul T] (j : V →L[ℝ] T) (q : V → V → ℝ)
    (z : T) (hz : z ∈ closure (raw j q : Set T)) (a : T) :
    z*a ∈ closure (raw j q : Set T) ∧ a*z ∈ closure (raw j q : Set T) := by
  have h : MapsTo (fun x => x*a) (raw j q : Set T) (raw j q : Set T) :=
    fun x hx => (raw_ideal j q a x hx).1
  have h' : MapsTo (fun x => a*x) (raw j q : Set T) (raw j q : Set T) :=
    fun x hx => (raw_ideal j q a x hx).2
  exact ⟨h.closure (continuous_mul_const a) hz,h'.closure (continuous_const_mul a) hz⟩

variable {C : Type} [Ring C] [Algebra ℝ C] [TopologicalSpace C]

lemma hausdorff_quotient [IsTopologicalAddGroup C] (π : T →ₐ[ℝ] C) (hπ : IsQuotientMap π)
    {s : Set T} (hk : ∀ z, π z = 0 ↔ z ∈ closure s) : T2Space C := by
  have he : π ⁻¹' ({0} : Set C) = closure s := Set.ext hk
  have h0 : IsClosed ({0} : Set C) :=
    ((isQuotientMap_iff_isClosed.mp hπ).2 _).mpr (he.symm ▸ isClosed_closure)
  rw [t2_iff_isClosed_diagonal]
  have hd : diagonal C = (fun p : C × C => p.1 - p.2) ⁻¹' ({0} : Set C) := by
    ext p
    exact sub_eq_zero.symm
  rw [hd]
  exact h0.preimage (continuous_fst.sub continuous_snd)

lemma factor [SeparatelyContinuousMul T] {A : Type} [Ring A] [Algebra ℝ A]
    [TopologicalSpace A] [ContinuousMul A] [IsTopologicalAddGroup A] [T2Space A]
    {j : V →L[ℝ] T} (hp : LinearUP j A) (q : V → V → ℝ)
    (π : T →ₐ[ℝ] C) (hπ : IsQuotientMap π)
    (hk : ∀ z, π z = 0 ↔ z ∈ closure (raw j q : Set T))
    (φ : V →L[ℝ] A) (hφ : ∀ x y, φ x * φ y + φ y * φ x = (2*q x y) • (1:A)) :
    ∃! F : C →ₐ[ℝ] A, Continuous F ∧ ∀ x, F (π (j x)) = φ x := by
  obtain ⟨f,⟨hf,hv⟩,hu⟩ := free hp φ
  have hraw : raw j q ≤ f.toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,x,y,rfl⟩
    change f _ = 0
    simp [hv,hφ]
  have hker : RingHom.ker π.toRingHom ≤ RingHom.ker f.toRingHom := by
    intro z hz
    exact closure_minimal (t := f ⁻¹' ({0} : Set A)) hraw
      (isClosed_singleton.preimage hf) ((hk z).mp hz)
  let g : C →+* A := RingHom.liftOfSurjective π.toRingHom hπ.surjective ⟨f.toRingHom,hker⟩
  have hg (z : T) : g (π z) = f z :=
    RingHom.liftOfSurjective_comp_apply π.toRingHom hπ.surjective ⟨f.toRingHom,hker⟩ z
  let F : C →ₐ[ℝ] A := AlgHom.mk g (by
    intro r
    change g (algebraMap ℝ C r) = _
    rw [←π.commutes,hg,f.commutes])
  have he : (F : C → A) ∘ π = f := funext hg
  refine ⟨F,⟨hπ.continuous_iff.mpr (by rw [he]; exact hf),
    fun x => (hg _).trans (hv x)⟩,?_⟩
  rintro H ⟨hH,hx⟩
  have hh := hu (H.comp π) ⟨hH.comp hπ.continuous,hx⟩
  apply AlgHom.ext
  intro y
  obtain ⟨z,rfl⟩ := hπ.surjective y
  exact (DFunLike.congr_fun hh z).trans (hg z).symm

lemma scalar_coords {j : (ℕ → ℝ) →L[ℝ] T} (hp : LinearUP j ℝ) (i k : ℕ) :
    ∃ f : T →L[ℝ] ℝ, (∀ x y, f (j x * j y) = x i * y k) ∧
      ∀ l : List (ℕ → ℝ), l.length ≠ 2 → f (word j l) = 0 := by
  let L (n : ℕ) (s : Fin n) : (ℕ → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (if s.val = 0 then i else k)
  let G (n : ℕ) := if n = 2 then
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap (L n)
    else 0
  obtain ⟨f,hf,_⟩ := hp G
  refine ⟨f,?_,?_⟩
  · intro x y
    simpa [G,L,List.ofFn_succ] using hf 2 ![x,y]
  · intro l hl
    simpa [word,G,hl] using hf l.length l.get

lemma coordinates [SeparatelyContinuousMul T] {j : (ℕ → ℝ) →L[ℝ] T} (hp : LinearUP j ℝ) :
    ∃ (e : T →L[ℝ] ℝ) (f : ℕ → ℕ → T →L[ℝ] ℝ),
      (∀ i k x y, f i k (j x * j y) = x i * y k) ∧
      ∀ i k a b x y, f i k (a * (j x * j y) * b) = ((e a * (x i * y k)) * e b) := by
  obtain ⟨E,⟨hE,he⟩,_⟩ := free hp (0 : (ℕ → ℝ) →L[ℝ] ℝ)
  let e : T →L[ℝ] ℝ := ⟨E.toLinearMap,hE⟩
  have he0 (x : ℕ → ℝ) (l : List (ℕ → ℝ)) : e (word j (x :: l)) = 0 := by
    change E _ = 0
    simp [word,he]
  have he1 : e (word j []) = 1 := E.map_one
  choose f hf h0 using scalar_coords hp
  refine ⟨e,f,hf,fun i k a b x y => ?_⟩
  let r := j x * j y
  let s := x i * y k
  suffices ∀ a b, f i k (a * r * b) = e a * s * e b from this a b
  refine word_ext₂ hp (fun a b => f i k (a * r * b)) (fun a b => e a * s * e b)
    (fun b => ((f i k).comp (right b)).comp (right r))
    (fun b => ((right (e b)).comp (right s)).comp e)
    (fun a => (f i k).comp (left (a*r))) (fun a => (left (e a*s)).comp e)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro l m
  have hr : r = word j [x,y] := by simp [r,word]
  rw [hr,←word_append,←word_append]
  cases l with
  | nil =>
    cases m with
    | nil =>
      rw [he1]
      simpa [word,s] using hf i k x y
    | cons z m =>
      rw [h0 i k _ (by simp), he0,mul_zero]
  | cons z l =>
    rw [h0 i k _ (by simp; omega), he0,zero_mul,zero_mul]

noncomputable def basisVec (n : ℕ) : ℕ → ℝ := Pi.single n 1

lemma null_scaled (r : ℕ → ℝ) :
    Tendsto (fun n => r n • basisVec n) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  simp [basisVec,hn.ne]

lemma diagonal_sum {R : Type} [Ring R] [Algebra ℝ R] [UniformSpace R]
    [IsUniformAddGroup R] [ContinuousSMul ℝ R] [LocallyConvexSpace ℝ R] [CompleteSpace R]
    (j : (ℕ → ℝ) →L[ℝ] R) (hc : Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => j p.1 * j p.2)) :
    Summable (fun n => j (basisVec n) * j (basisVec n)) := by
  let w (n : ℕ) := (1/2:ℝ)*(1/2:ℝ)^n
  have hw (n) : 0 < w n := by unfold w; positivity
  have hsum : HasSum w 1 := by
    have h := (hasSum_geometric_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).mul_left (1/2:ℝ)
    norm_num at h
    simpa [w] using h
  let z (n : ℕ) := j ((w n)⁻¹ • basisVec n) * j (basisVec n)
  have hz : Tendsto z atTop (𝓝 0) := by
    have ht : Tendsto basisVec atTop (𝓝 0) := by simpa using null_scaled fun _ => 1
    have hh := (hc.tendsto (0,0)).comp
      ((null_scaled fun n => (w n)⁻¹).prodMk_nhds ht)
    simpa only [Function.comp_def,map_zero,mul_zero] using hh
  apply summable_iff_vanishing.mpr
  intro U hU
  obtain ⟨S,hS,hcv,hSU⟩ :=
    (locallyConvexSpace_iff_exists_convex_subset_zero ℝ R).mp inferInstance U hU
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually hS)
  refine ⟨Finset.range N,fun t ht => hSU ?_⟩
  have ht0 := mem_of_mem_nhds hS
  rcases t.eq_empty_or_nonempty with h|h
  · simpa [h] using ht0
  let d := ∑ i ∈ t, w i
  have hd : 0 < d := Finset.sum_pos (fun i _ => hw i) h
  have hd1 : d ≤ 1 :=
    (hsum.summable.sum_le_tsum t (fun i _ => (hw i).le)).trans_eq hsum.tsum_eq
  have hzS (i : ℕ) (hi : i ∈ t) : z i ∈ S :=
    hN i (le_of_not_gt fun hlt => Finset.disjoint_left.mp ht hi (Finset.mem_range.mpr hlt))
  have hc' := hcv.sum_mem (w := fun i => d⁻¹*w i) (t := t)
    (fun i _ => mul_nonneg (inv_nonneg.mpr hd.le) (hw i).le)
    (by rw [←Finset.mul_sum]; exact inv_mul_cancel₀ hd.ne') hzS
  have hh := hcv.smul_mem_of_zero_mem ht0 hc' (show d ∈ Icc (0:ℝ) 1 from ⟨hd.le,hd1⟩)
  rw [Finset.smul_sum] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro n _
  unfold z
  rw [map_smul,smul_mul_assoc,smul_smul,←mul_assoc,mul_inv_cancel₀ hd.ne',one_mul,
    smul_inv_smul₀ (hw n).ne']

lemma finite_rows {j : (ℕ → ℝ) →L[ℝ] T}
    (e : T →L[ℝ] ℝ) (f : ℕ → ℕ → T →L[ℝ] ℝ)
    (hf : ∀ i k a b x y, f i k (a * (j x * j y) * b) = (e a * (x i * y k)) * e b)
    {z : T} (hz : z ∈ raw j (fun _ _ => 0)) :
    ∃ S : Submodule ℝ (ℕ → ℝ), FiniteDimensional ℝ S ∧ ∀ i, (fun k => f i k z) ∈ S := by
  refine Submodule.span_induction (p := fun v _ =>
    ∃ S : Submodule ℝ (ℕ → ℝ), FiniteDimensional ℝ S ∧ ∀ i, (fun k => f i k v) ∈ S)
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a,b,x,y,rfl⟩
    let S := Submodule.span ℝ ({x,y} : Set (ℕ → ℝ))
    refine ⟨S,FiniteDimensional.span_of_finite ℝ (by simp),fun i => ?_⟩
    have hx : x ∈ S := Submodule.subset_span (by simp)
    have hy : y ∈ S := Submodule.subset_span (by simp)
    convert S.add_mem (S.smul_mem (e a*x i*e b) hy) (S.smul_mem (e a*y i*e b) hx) using 1
    ext k
    simp only [mul_zero,zero_smul,sub_zero,mul_add,add_mul,map_add,hf,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    ring
  · exact ⟨⊥,inferInstance,fun i => by simp; rfl⟩
  · rintro x y _ _ ⟨S,hs,hx⟩ ⟨U,hu,hy⟩
    refine ⟨S ⊔ U,inferInstance,fun i => ?_⟩
    exact Submodule.mem_sup.mpr ⟨_,hx i,_,hy i,by ext; simp⟩
  · rintro r x _ ⟨S,hs,hx⟩
    refine ⟨S,hs,fun i => ?_⟩
    convert S.smul_mem r (hx i) using 1
    ext
    simp

lemma diagonal_not_finite {f : ℕ → ℕ → T →L[ℝ] ℝ} {z : T}
    (h : ∀ i k, f i k z = (Pi.single i (1:ℝ) : ℕ → ℝ) k)
    (hfin : ∃ S : Submodule ℝ (ℕ → ℝ), FiniteDimensional ℝ S ∧ ∀ i, (fun k => f i k z) ∈ S) :
    False := by
  obtain ⟨S,_,hS⟩ := hfin
  let v : ℕ → S := fun i => ⟨fun k => f i k z,hS i⟩
  have he : S.subtype ∘ v = fun i => Pi.single i (1:ℝ) := by
    funext i k
    exact h i k
  have hl : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp S.subtype
    rw [he]
    exact Pi.linearIndependent_single_one ℕ ℝ
  have : Finite ℕ := hl.finite
  exact not_finite ℕ

lemma not_closed {R : Type} [Ring R] [Algebra ℝ R] [UniformSpace R] [IsUniformAddGroup R]
    [ContinuousSMul ℝ R] [LocallyConvexSpace ℝ R] [CompleteSpace R]
    [SeparatelyContinuousMul R] (j : (ℕ → ℝ) →L[ℝ] R) (hp : Powers j)
    (hc : Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => j p.1 * j p.2)) :
    ¬ IsClosed (raw j (fun _ _ => 0) : Set R) := by
  intro hi
  obtain ⟨e,f,hf,hfe⟩ := coordinates (hp ℝ)
  obtain ⟨z,hz⟩ := diagonal_sum j hc
  have hm (x : ℕ → ℝ) : j x * j x ∈ raw j (fun _ _ => 0) := by
    have h : 1 * (j x * j x + j x * j x - (2 * (0:ℝ)) • (1:R)) * 1 ∈ raw j (fun _ _ => 0) :=
      Submodule.subset_span ⟨1,1,x,x,rfl⟩
    rw [one_mul,mul_one,mul_zero,zero_smul,sub_zero,←two_smul ℝ] at h
    have h' := (raw j (fun _ _ => 0)).smul_mem ((2:ℝ)⁻¹) h
    rwa [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h'
  have hz' : z ∈ raw j (fun _ _ => 0) :=
    hi.mem_of_tendsto hz (Eventually.of_forall fun t =>
      (raw j (fun _ _ => 0)).sum_mem fun n _ => hm _)
  apply diagonal_not_finite _ (finite_rows e f hfe hz')
  intro i k
  have ht := hz.map (f i k) (f i k).continuous
  apply ht.unique
  convert hasSum_ite_eq i (basisVec i k) using 1
  funext n
  rw [Function.comp_apply,hf]
  by_cases he : n = i
  · subst n
    simp [basisVec]
  · simp [basisVec,he,Ne.symm he]
  rfl

lemma literal : ∃ φ : ℝ → M, Continuous φ ∧ (∀ x y, φ x * φ y + φ y * φ x = 0) ∧
    ∀ (C : Type) [Ring C] [Algebra ℝ C] (i : ℝ →ₗ[ℝ] C),
      ¬ ∃ F : C →ₐ[ℝ] M, ∀ x, F (i x) = φ x := by
  let a : M := Matrix.single 0 1 (1:ℝ)
  have h : a * a = 0 := Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  refine ⟨fun _ => a,continuous_const,fun _ _ => by simp [h],?_⟩
  rintro C _ _ i ⟨F,hF⟩
  have he := hF 0
  rw [map_zero,map_zero] at he
  have := congrArg (fun b : M => b 0 1) he
  simp [a] at this

end OMA.S_mo_308982

open OMA.S_mo_308982

theorem OMA.solution : type_of% @OMA.S_mo_308982.main := by
  refine ⟨?_,?_,literal⟩
  · intro V T _ _ _ _ _ _ _ _ j q hp
    refine ⟨closed_ideal j q,?_⟩
    intro C _ _ _ _ π hπ hk
    refine ⟨hausdorff_quotient π hπ hk,?_⟩
    intro A _ _ _ _ _ _ _ _ _ φ hφ
    exact factor (hp A) q π hπ hk φ hφ
  · intro T _ _ _ _ _ _ _ _ j hp hc
    exact not_closed j hp hc
