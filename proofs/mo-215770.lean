import OMAStatements.S_mo_215770

/-!
# A recognition criterion using primitive eigenvectors and character tables

Source https://mathoverflow.net/questions/215770 by Dmitrii Korshunov.

We use the classical regular character, Maschke's theorem and character
orthogonality. For context on the virtual character ring, see M. F. Atiyah,
*Characters and cohomology of finite groups*. The intrinsic order test
below comes from the average on a common eigenspace. For any primitive
integral eigenvector with integral eigenvalues, all irreducible
coefficients are multiples of its average. This forces the average
to be a unit. The positive eigenvalue at the vector itself is then
the index of its support in the sense of the quotient of cardinalities.
-/

namespace CharacterTest
open OMA.S_mo_215770 Representation Module
noncomputable section

variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}

theorem trace_part (P Q : Subrepresentation ρ)
    (h : IsCompl P.toSubmodule Q.toSubmodule) (g : G) :
    LinearMap.trace ℂ V ((ρ g).comp (P.toSubmodule.projection Q.toSubmodule h)) =
      P.toRepresentation.character g := by
  let u := (ρ g).comp P.toSubmodule.subtype
  let v := P.toSubmodule.projectionOnto Q.toSubmodule h
  have he : v.comp u = P.toRepresentation g := by
    apply LinearMap.ext
    intro t
    exact Submodule.projectionOnto_apply_left h (P.toRepresentation g t)
  change LinearMap.trace ℂ V (u.comp v) = _
  rw [LinearMap.trace_comp_comm',he]
  rfl

theorem trace_split (P Q : Subrepresentation ρ) (h : IsCompl P Q) :
    ρ.character = P.toRepresentation.character + Q.toRepresentation.character := by
  have hc : IsCompl P.toSubmodule Q.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.inf_eq_bot),
     codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.sup_eq_top)⟩
  funext g
  rw [Pi.add_apply,← trace_part P Q hc,← trace_part Q P hc.symm,← map_add,
    ← LinearMap.comp_add,Submodule.projection_add_projection_eq_id,LinearMap.comp_id]
  rfl

theorem lower_dim (P : Subrepresentation ρ) (hp : P ≠ ⊤) :
    finrank ℂ P.toSubmodule < finrank ℂ V := by
  have hn : P.toSubmodule ≠ ⊤ := fun h => hp (Subrepresentation.toSubmodule_injective h)
  simpa using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)

variable [Fintype G]

theorem decomposition (ρ : Representation ℂ G V) :
    ρ.character ∈ Submodule.span ℤ (Irr G) := by
  classical
  generalize hd : finrank ℂ V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hz : Subsingleton V
    · have he : ρ.character = 0 := by
        funext g
        unfold Representation.character
        rw [Subsingleton.elim (ρ g) 0,map_zero]
        rfl
      rw [he]
      exact Submodule.zero_mem _
    have := not_subsingleton_iff_nontrivial.mp hz
    have : Nontrivial (Subrepresentation ρ) := by
      refine ⟨⊥,⊤,?_⟩
      intro he
      exact (bot_ne_top : (⊥ : Submodule ℂ V) ≠ ⊤)
        (congrArg Subrepresentation.toSubmodule he)
    by_cases hi : ρ.IsIrreducible
    · exact Submodule.subset_span ⟨V,inferInstance,inferInstance,inferInstance,ρ,hi,rfl⟩
    have hp : ∃ P : Subrepresentation ρ, P ≠ ⊥ ∧ P ≠ ⊤ := by
      by_contra! ht
      exact hi ⟨fun P => or_iff_not_imp_left.mpr (ht P)⟩
    obtain ⟨P,h₁,h₂⟩ := hp
    let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
    obtain ⟨S,hs⟩ := exists_isCompl (e P)
    obtain ⟨Q,rfl⟩ := e.surjective S
    have hc := e.isCompl_iff.mpr hs
    have hq : Q ≠ ⊤ := by
      rintro rfl
      exact h₁ (by simpa using hc.inf_eq_bot)
    rw [trace_split P Q hc]
    exact Submodule.add_mem _ (ih _ ((lower_dim P h₂).trans_eq hd) P.toRepresentation rfl)
      (ih _ ((lower_dim Q hq).trans_eq hd) Q.toRepresentation rfl)

theorem span_eq : Submodule.span ℤ (ordinary G) = Submodule.span ℤ (Irr G) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨V,_,_,_,ρ,rfl⟩
    exact decomposition ρ
  · apply Submodule.span_mono
    rintro _ ⟨V,_,_,_,ρ,_,rfl⟩
    exact ⟨V,inferInstance,inferInstance,inferInstance,ρ,rfl⟩

end

/-! ## Integral coordinates from orthogonality -/

noncomputable section

variable {G : Type} [Group G] [Fintype G]

def average : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun v := (Nat.card G : ℂ)⁻¹ * ∑ g, v g
  map_add' := by intro v w; simp [Finset.sum_add_distrib,mul_add]
  map_smul' := by intro a v; simp [← Finset.mul_sum]; ring

def coefficient (χ : Irr G) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun v := average (fun g => v g * χ.val g⁻¹)
  map_add' := by
    intro v w
    simp only [Pi.add_apply,add_mul]
    exact map_add average (fun g => v g * χ.val g⁻¹) (fun g => w g * χ.val g⁻¹)
  map_smul' := by
    intro a v
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact map_smul average a (fun g => v g * χ.val g⁻¹)

open scoped Classical in
theorem orthogonal (χ ψ : Irr G) :
    coefficient χ ψ.val = if ψ = χ then 1 else 0 := by
  have := invertibleOfNonzero (NeZero.ne (Nat.card G : ℂ))
  obtain ⟨χ,⟨V,_,_,_,ρ,hρ,rfl⟩⟩ := χ
  obtain ⟨ψ,⟨W,_,_,_,σ,hσ,rfl⟩⟩ := ψ
  by_cases h : σ.character = ρ.character
  · simp only [h,if_true]
    change (Nat.card G : ℂ)⁻¹ * ∑ g, ρ.character g * ρ.character g⁻¹ = 1
    rw [char_orthonormal,if_pos ⟨Representation.Equiv.refl ρ⟩]
  · rw [if_neg (fun he => h (congrArg Subtype.val he))]
    change (Nat.card G : ℂ)⁻¹ * ∑ g, σ.character g * ρ.character g⁻¹ = 0
    rw [char_orthonormal,if_neg]
    rintro ⟨e⟩
    exact h (Representation.char_iso e).symm

theorem independent : LinearIndependent ℂ (fun χ : Irr G => χ.val) := by
  classical
  rw [linearIndependent_iff']
  intro s f hf χ hχ
  have hi := congrArg (coefficient χ) hf
  simpa [map_sum,orthogonal,hχ] using hi

theorem finite_irr : Finite (Irr G) := (independent (G := G)).finite

variable [Fintype (Irr G)]

def synth : (Irr G → ℤ) →ₗ[ℤ] (G → ℂ) where
  toFun c := ∑ χ, c χ • χ.val
  map_add' := by intro a b; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro z a; simp [Finset.smul_sum,mul_assoc]

omit [Fintype G] in
theorem synth_apply (c : Irr G → ℤ) (g : G) :
    synth c g = ∑ χ : Irr G, (c χ : ℂ) * χ.val g := by
  simp [synth,Finset.sum_apply]

theorem read_synth (c : Irr G → ℤ) (χ : Irr G) :
    coefficient χ (synth c) = c χ := by
  classical
  change coefficient χ (∑ ψ : Irr G, c ψ • ψ.val) = _
  simp only [map_sum,map_zsmul,orthogonal]
  simp

theorem synth_injective : Function.Injective (synth (G := G)) := by
  intro v w he
  funext χ
  have hi := congrArg (coefficient χ) he
  rw [read_synth,read_synth] at hi
  exact_mod_cast hi

theorem synth_range : LinearMap.range (synth (G := G)) = Submodule.span ℤ (ordinary G) := by
  classical
  rw [span_eq]
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩
    exact Submodule.sum_mem _ fun χ _ => Submodule.smul_mem _ _ (Submodule.subset_span χ.prop)
  · apply Submodule.span_le.mpr
    intro v hv
    let χ : Irr G := ⟨v,hv⟩
    refine ⟨Pi.single χ 1,?_⟩
    funext g
    simp [synth_apply,Pi.single_apply,χ]

end

/-! ## The average, the degree and the regular representation -/

noncomputable section

variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
theorem dual_mem (χ : Irr G) :
    (fun g => χ.val g⁻¹) ∈ Submodule.span ℤ (ordinary G) := by
  obtain ⟨χ,⟨V,_,_,_,ρ,_,rfl⟩⟩ := χ
  exact Submodule.subset_span ⟨Module.Dual ℂ V,inferInstance,inferInstance,inferInstance,
    ρ.dual,funext (char_dual ρ)⟩

theorem average_int {v : G → ℂ} (hv : v ∈ Submodule.span ℤ (ordinary G)) :
    ∃ z : ℤ, average v = z := by
  have := invertibleOfNonzero (NeZero.ne (Nat.card G : ℂ))
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨V,_,_,_,ρ,rfl⟩ := hv
    exact ⟨finrank ℂ (invariants ρ),by
      rw [Int.cast_natCast]
      exact card_inv_mul_sum_char_eq_finrank ρ⟩
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    exact ⟨a+b,by rw [map_add,ha,hb,Int.cast_add]⟩
  | smul n _ _ ha =>
    obtain ⟨a,ha⟩ := ha
    exact ⟨n*a,by rw [map_zsmul,ha,Int.cast_mul,zsmul_eq_mul]⟩

omit [Fintype G] in
theorem degree_int {v : G → ℂ} (hv : v ∈ Submodule.span ℤ (ordinary G)) :
    ∃ z : ℤ, v 1 = z := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨V,_,_,_,ρ,rfl⟩ := hv
    exact ⟨finrank ℂ V,by simp⟩
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    exact ⟨a+b,by rw [Pi.add_apply,ha,hb,Int.cast_add]⟩
  | smul n _ _ ha =>
    obtain ⟨a,ha⟩ := ha
    exact ⟨n*a,by rw [Pi.smul_apply,ha,Int.cast_mul,zsmul_eq_mul]⟩

def regular (G : Type) [Group G] := (leftRegular ℂ G).character

open scoped Classical in
theorem reg_formula (g : G) : regular G g = if g = 1 then (Nat.card G : ℂ) else 0 := by
  let b := MonoidAlgebra.basis G ℂ
  have hb (i : G) : leftRegular ℂ G g (b i) = b (g*i) := by
    simp [b,leftRegular,ofMulAction]
  rw [regular,character,LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace]
  by_cases h : g = 1
  · subst g
    simp [Nat.card_eq_fintype_card]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    have hi : g*i ≠ i := fun he => h (mul_right_cancel (he.trans (one_mul _).symm))
    simp [LinearMap.toMatrix_apply,hb,Ne.symm hi]

theorem reg_avg : average (regular G) = 1 := by
  classical
  change (Nat.card G : ℂ)⁻¹ * ∑ g : G, regular G g = 1
  simp [reg_formula]

variable {R : Type*} [CommRing R] {e : R →+* (G → ℂ)}
  (hr : Set.range e = (Submodule.span ℤ (ordinary G) : Set (G → ℂ)))

include hr in
theorem avg_hom : ∃ a : R →+ ℤ, ∀ x, average (e x) = a x := by
  have h (x : R) : ∃ z : ℤ, average (e x) = z :=
    average_int (show e x ∈ (Submodule.span ℤ (ordinary G) : Set (G → ℂ)) by rw [← hr]; exact ⟨x,rfl⟩)
  choose a ha using h
  refine ⟨⟨⟨a,?_⟩,?_⟩,ha⟩
  · apply Int.cast_injective (α := ℂ)
    simp [← ha]
  · intro x y
    apply Int.cast_injective (α := ℂ)
    simp [← ha]

include hr in
omit [Fintype G] in
theorem aug_hom : ∃ f : R →+* ℤ, ∀ x, e x 1 = f x := by
  have h (x : R) : ∃ z : ℤ, e x 1 = z :=
    degree_int (show e x ∈ (Submodule.span ℤ (ordinary G) : Set (G → ℂ)) by rw [← hr]; exact ⟨x,rfl⟩)
  choose f hf using h
  let F : R →+* ℤ :=
    { toFun := f
      map_zero' := by apply Int.cast_injective (α := ℂ); simp [← hf]
      map_one' := by apply Int.cast_injective (α := ℂ); simp [← hf]
      map_add' := by intro x y; apply Int.cast_injective (α := ℂ); simp [← hf]
      map_mul' := by intro x y; apply Int.cast_injective (α := ℂ); simp [← hf] }
  exact ⟨F,hf⟩

end

/-! ## Divisibility of the coefficients of an eigenvector -/

noncomputable section

variable {G : Type} [Group G] [Fintype G]

variable {R : Type*} [CommRing R] {e : R →+* (G → ℂ)}
  (he : Function.Injective e)
  (hr : Set.range e = (Submodule.span ℤ (ordinary G) : Set (G → ℂ)))

include he hr in
theorem order_mem : Nat.card G ∈ weights R := by
  classical
  obtain ⟨a,ha⟩ := avg_hom hr
  obtain ⟨f,hf⟩ := aug_hom hr
  have hm : regular G ∈ Set.range e := by
    rw [hr]
    exact Submodule.subset_span ⟨_,inferInstance,inferInstance,inferInstance,leftRegular ℂ G,rfl⟩
  obtain ⟨z,hz⟩ := hm
  refine ⟨Nat.card_pos,f,z,a,?_,?_,?_⟩
  · intro x
    apply he
    rw [map_mul,map_zsmul,hz]
    funext g
    by_cases hg : g = 1
    · subst g
      rw [Pi.mul_apply,Pi.smul_apply,zsmul_eq_mul,hf]
    · simp [reg_formula,hg]
  · apply Int.cast_injective (α := ℂ)
    rw [← ha,hz,reg_avg,Int.cast_one]
  · apply Int.cast_injective (α := ℂ)
    rw [← hf,hz,reg_formula,if_pos rfl,Int.cast_natCast]

variable (f : R →+* ℤ) {z : R} (hz : ∀ x, x*z = f x • z)

include hr hz in
theorem eig_coeff (χ : Irr G) :
    ∃ n : ℤ, coefficient χ (e z) = n • average (e z) := by
  have hm : (fun g => χ.val g⁻¹) ∈ Set.range e := by rw [hr]; exact dual_mem χ
  obtain ⟨y,hy⟩ := hm
  refine ⟨f y,?_⟩
  have hk : (fun g => e z g * χ.val g⁻¹) = f y • e z := by
    rw [← map_zsmul,← hz,map_mul,hy,mul_comm]
    rfl
  change average (fun g => e z g * χ.val g⁻¹) = _
  rw [hk,map_zsmul]

include he hr hz in
theorem average_divides (k : ℤ) (hk : average (e z) = k) :
    ∃ t : R, z = k • t := by
  have := finite_irr (G := G)
  let := Fintype.ofFinite (Irr G)
  have hm : e z ∈ LinearMap.range (synth (G := G)) := by
    rw [synth_range]
    exact (show e z ∈ (Submodule.span ℤ (ordinary G) : Set _) by rw [← hr]; exact ⟨z,rfl⟩)
  obtain ⟨v,hv⟩ := hm
  choose w hw using eig_coeff hr f hz
  have heq : v = k • w := by
    funext χ
    apply Int.cast_injective (α := ℂ)
    rw [← read_synth v χ,hv,hw,hk,Pi.smul_apply,zsmul_eq_mul,zsmul_eq_mul,Int.cast_mul,mul_comm,Int.cast_id]
  have ht : synth w ∈ Set.range e := by
    rw [hr,← synth_range]
    exact ⟨w,rfl⟩
  obtain ⟨t,ht⟩ := ht
  exact ⟨t,he (by rw [map_zsmul,ht,← hv,heq,map_zsmul])⟩

end

/-! ## Recovering the group order -/

noncomputable section

variable {G : Type} [Group G] [Fintype G]

theorem support_formula {v : G → ℂ} {n : ℕ} {k : ℤ}
    (hs : ∀ g, v g * v g = (n:ℂ) * v g) (ha : average v = k) :
    ∃ d : ℕ, (d:ℤ)*n = (Nat.card G:ℤ)*k := by
  classical
  let s := Finset.univ.filter fun g => v g ≠ 0
  have hi : ∑ g : G, v g = (s.card : ℂ) * n := by
    calc ∑ g : G, v g = ∑ g ∈ s, v g := by
           symm
           exact Finset.sum_subset (Finset.filter_subset _ _) fun g hg h => by
             by_contra hv
             exact h (Finset.mem_filter.mpr ⟨hg,hv⟩)
         _ = ∑ _g ∈ s, (n:ℂ) := by
           apply Finset.sum_congr rfl
           intro g hg
           exact mul_right_cancel₀ (Finset.mem_filter.mp hg).2 (hs g)
         _ = _ := by simp
  change (Nat.card G : ℂ)⁻¹ * ∑ g : G, v g = k at ha
  rw [hi,inv_mul_eq_div,div_eq_iff (NeZero.ne (Nat.card G : ℂ)),mul_comm (k:ℂ)] at ha
  exact ⟨s.card,by exact_mod_cast ha⟩

variable {R : Type*} [CommRing R]

theorem divides (h : Models R G) : ∀ n ∈ weights R, n ∣ Nat.card G := by
  obtain ⟨e,he,hr⟩ := h
  rintro n ⟨hn,f,z,a,hz,ha,hf⟩
  obtain ⟨k,hk⟩ := average_int
    (show e z ∈ (Submodule.span ℤ (ordinary G) : Set _) by rw [← hr]; exact ⟨z,rfl⟩)
  obtain ⟨t,ht⟩ := average_divides he hr f hz k hk
  have hd : k ∣ 1 := ⟨a t,by rw [← ha,ht,map_zsmul,zsmul_eq_mul,Int.cast_id]⟩
  have hs (g : G) : e z g * e z g = (n:ℂ)*e z g := by
    have hm := congrArg (fun x => e x g) (hz z)
    simpa [map_mul,hf,map_zsmul] using hm
  obtain ⟨d,hdn⟩ := support_formula hs hk
  have hg := Nat.card_pos (α := G)
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with h1|h1
  · rw [h1,mul_one] at hdn
    have hm : d*n = Nat.card G := by exact_mod_cast hdn
    exact ⟨d,hm.symm.trans (mul_comm _ _)⟩
  · rw [h1,mul_neg_one] at hdn
    have h0 : (0:ℤ) ≤ (d:ℤ)*n := by positivity
    omega


theorem greatest (h : Models R G) : IsGreatest (weights R) (Nat.card G) := by
  refine ⟨?_,fun n hn => Nat.le_of_dvd Nat.card_pos (divides h n hn)⟩
  obtain ⟨e,he,hr⟩ := h
  exact order_mem he hr

end

/-! ## Finiteness and uniqueness for each integral ring map -/

noncomputable section

variable {G : Type} [Group G] [Fintype G]

variable {R : Type*} [CommRing R] {r : ℕ}

theorem finite_complex (b : Basis (Fin r) ℤ R) : Finite (R →+* ℂ) := by
  have hlin : LinearIndependent ℂ (fun σ : R →+* ℂ => fun i => σ (b i)) := by
    rw [linearIndependent_iff']
    intro s c h
    have hi : Function.Injective (fun σ : R →+* ℂ => σ.toMonoidHom) := by
      intro σ τ he
      exact RingHom.ext (fun x => DFunLike.congr_fun he x)
    have hl := (linearIndependent_monoidHom R ℂ).comp _ hi
    apply (linearIndependent_iff'.mp hl) s c
    let F : R →ₗ[ℤ] ℂ := ∑ σ ∈ s, c σ • σ.toAddMonoidHom.toIntLinearMap
    have hf (x : R) : F x = ∑ σ ∈ s, c σ * σ x := by simp [F,LinearMap.sum_apply]
    have hz : F = 0 := by
      apply b.ext
      intro i
      rw [hf]
      simpa [Finset.sum_apply] using congrFun h i
    funext x
    have ht := hf x
    rw [hz,LinearMap.zero_apply] at ht
    simpa [Finset.sum_apply,Function.comp_def] using ht.symm
  exact hlin.finite

theorem finite_integral (b : Basis (Fin r) ℤ R) : Finite (R →+* ℤ) := by
  have := finite_complex b
  refine Finite.of_injective (fun f : R →+* ℤ => (Int.castRingHom ℂ).comp f) ?_
  intro f g he
  ext x
  exact Int.cast_injective (α := ℂ) (DFunLike.congr_fun he x)

def values (f : R →+* ℤ) := {n : ℕ | 0 < n ∧
  ∃ (z : R) (a : R →+ ℤ), (∀ x, x*z = f x • z) ∧ a z = 1 ∧ f z = n}

theorem value_dvd {f : R →+* ℤ} {n m : ℕ} (hn : n ∈ values f) (hm : m ∈ values f) :
    n ∣ m := by
  obtain ⟨_,z,a,hz,ha,hf⟩ := hn
  obtain ⟨_,w,_,hw,_,hg⟩ := hm
  have hi := congrArg a ((hz w).symm.trans ((mul_comm w z).trans (hw z)))
  rw [map_zsmul,map_zsmul,ha,zsmul_eq_mul,zsmul_eq_mul,hg,hf,mul_one] at hi
  exact Int.natCast_dvd_natCast.mp ⟨a w,hi⟩

theorem finite_weights (b : Basis (Fin r) ℤ R) : (weights R).Finite := by
  have := finite_integral b
  have he : weights R = ⋃ f : R →+* ℤ, values f := by
    ext n
    simp only [weights,values,Set.mem_ofPred_eq,Set.mem_iUnion,exists_and_left]
  rw [he]
  apply Set.finite_iUnion
  intro f
  apply Set.Subsingleton.finite
  exact fun _ hn _ hm => Nat.dvd_antisymm (value_dvd hn hm) (value_dvd hm hn)

end

/-! ## The integral matrix test -/

noncomputable section

variable {G : Type} [Group G] [Fintype G]

variable {R : Type*} [CommRing R] {r : ℕ} [Fintype (Irr G)]
  (b : Basis (Fin r) ℤ R) (e : R →+* (G → ℂ)) (c : Matrix (Irr G) (Fin r) ℤ)

omit [Fintype G] in
theorem matrix_extension (hc : ∀ i, e (b i) = synth (c.col i)) (x : R) :
    e x = synth (c.mulVec (b.equivFun x)) := by
  let F := e.toAddMonoidHom.toIntLinearMap
  let H := synth.comp (c.mulVecLin.comp b.equivFun.toLinearMap)
  have he : F = H := by
    apply b.ext
    intro i
    have hb : b.equivFun (b i) = Pi.single i 1 := by
      funext j
      simp [Pi.single_apply,eq_comm]
    change e (b i) = synth (c.mulVec (b.equivFun (b i)))
    rw [hb,Matrix.mulVec_single_one,hc]
  exact DFunLike.congr_fun he x

theorem matrix_iff (hc : ∀ i, e (b i) = synth (c.col i)) :
    Function.Injective e ∧ Set.range e = (Submodule.span ℤ (ordinary G) : Set _) ↔
      Function.Bijective c.mulVec := by
  let t := c.mulVec ∘ b.equivFun
  have he (x : R) : e x = synth (t x) := matrix_extension b e c hc x
  rw [← Function.Bijective.of_comp_iff c.mulVec b.equivFun.bijective]
  rw [← synth_range]
  constructor
  · rintro ⟨hi,hr⟩
    constructor
    · intro x y hxy
      apply hi
      rw [he x,he y]
      exact congrArg synth hxy
    · intro v
      have hv : synth v ∈ Set.range e := by rw [hr]; exact ⟨v,rfl⟩
      obtain ⟨x,hx⟩ := hv
      exact ⟨x,synth_injective ((he x).symm.trans hx)⟩
  · rintro ⟨hi,hs⟩
    constructor
    · intro x y hxy
      exact hi (synth_injective ((he x).symm.trans (hxy.trans (he y))))
    · ext v
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨t x,(he x).symm⟩
      · rintro ⟨z,rfl⟩
        obtain ⟨x,rfl⟩ := hs z
        exact ⟨x,he x⟩

theorem table_necessity (hm : Models R G) : ∃ label : G → (R →+* ℂ), TableTest b label := by
  obtain ⟨e,hi,hr⟩ := hm
  have hv (i : Fin r) : ∃ v, synth v = e (b i) := by
    change e (b i) ∈ LinearMap.range (synth (G := G))
    rw [synth_range]
    exact (show e (b i) ∈ (Submodule.span ℤ (ordinary G) : Set _) by rw [← hr]; exact ⟨_,rfl⟩)
  choose v hv using hv
  let c : Matrix (Irr G) (Fin r) ℤ := Matrix.of fun χ i => v i χ
  have hc (i : Fin r) : e (b i) = synth (c.col i) := (hv i).symm
  refine ⟨fun g => (Pi.evalRingHom (fun _ : G => ℂ) g).comp e,c,
    (matrix_iff b e c hc).mp ⟨hi,hr⟩,?_⟩
  intro i g
  exact (congrFun (hc i) g).trans (synth_apply _ g)

theorem table_sufficiency (label : G → (R →+* ℂ)) (h : TableTest b label) : Models R G := by
  obtain ⟨c,hb,hc⟩ := h
  let e : R →+* (G → ℂ) := RingHom.pi label
  have hi (i : Fin r) : e (b i) = synth (c.col i) := by
    funext g
    exact (hc i g).trans (synth_apply _ g).symm
  exact ⟨e,(matrix_iff b e c hi).mpr hb⟩

end
end CharacterTest

open CharacterTest OMA.S_mo_215770 in
theorem OMA.solution : type_of% @OMA.S_mo_215770.main := by
  intro R rR r b
  refine ⟨finite_complex b,finite_integral b,finite_weights b,?_⟩
  intro G _ _
  have hi := finite_irr (G := G)
  refine ⟨hi,?_⟩
  constructor
  · intro hm
    let := Fintype.ofFinite (Irr G)
    exact ⟨greatest hm,divides hm,‹Fintype (Irr G)›,table_necessity b hm⟩
  · rintro ⟨_,_,_,label,h⟩
    exact table_sufficiency b label h
