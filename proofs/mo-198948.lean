import OMAStatements.S_mo_198948

/-!
# MO 198948: proof

* (1 ⇐) degree-zero cycles `Z₀` of an acyclic fibration map onto those of the target; lift there.
* (1 ⇒) for a surjection `f : R → S` use the cone dg-algebra `{(r, m) ∈ R ⊕ R[1] | f m = 0}`
  (inside `TrivSqZeroExt R R`, `d (r, m) = (m, 0)`), an acyclic fibration onto `S` in degree 0.
* `k[x]`, `k⟨α⟩`, `k[x, y]` (commutative tests): lift the generators.
* `k[x, y]` fails for `{c + p E₀₁ + q E₁₂ + r E₀₂} ⊆ M₃(k) ↠ k ⊕ (k × k)` (square-zero extension):
  lifts of `x, y` would have to commute, but their products differ in the `E₀₂` entry by `1`.
-/

open scoped TensorProduct
open OMA.S_mo_198948

namespace OMA.P_mo_198948

universe u

variable {k : Type u} [CommRing k]

lemma d_one {A : Type u} [Ring A] [Algebra k A] (dA : DGAlg k A) : dA.d 1 = 0 := by
  have h := dA.leibniz (n := 0) dA.one_mem 1
  simp at h
  exact h

/-- Degree-zero cycles. -/
def Z0 {A : Type u} [Ring A] [Algebra k A] (dA : DGAlg k A) : Subalgebra k A where
  carrier := {r | r ∈ dA.deg 0 ∧ dA.d r = 0}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simpa using dA.mul_mem ha hb, ?_⟩
    rw [dA.leibniz ha]; simp [ha', hb']
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, by simp [ha', hb']⟩
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨Submodule.smul_mem _ c dA.one_mem, by simp [d_one]⟩

lemma degZero_mem {A : Type u} [Ring A] [Algebra k A] {n : ℤ} {a : A}
    (h : a ∈ (degZero k A).deg n) : n = 0 ∨ a = 0 := by
  by_cases hn : n = 0
  · exact Or.inl hn
  · right; simpa [degZero, hn] using h

lemma partA (A : Type u) [Ring A] [Algebra k A] (h : HasLLPAgainstSurj k A) :
    IsCofibrant (degZero k A) := by
  intro R S _ _ _ _ dR dS f hf g hg
  have fmap : ∀ r ∈ Z0 dR, f r ∈ Z0 dS := fun r ⟨h1, h2⟩ =>
    ⟨hf.1.1 0 r h1, by rw [← hf.1.2, h2, map_zero]⟩
  let fZ : Z0 dR →ₐ[k] Z0 dS := (f.comp (Z0 dR).val).codRestrict _ (fun r => by exact fmap r r.2)
  have hsurj : Function.Surjective fZ := by
    rintro ⟨s, hs0, hds⟩
    obtain ⟨r, hr0, hdr, t, ht, hrt⟩ := hf.2.2.1 0 s hs0 hds
    obtain ⟨r', hr', hfr'⟩ := hf.2.1 (0 + 1) t ht
    refine ⟨⟨r - dR.d r', sub_mem hr0 (dR.d_mem hr'), by simp [hdr, dR.d_d]⟩, ?_⟩
    apply Subtype.ext
    change f (r - dR.d r') = s
    rw [map_sub, hf.1.2, hfr', hrt]; abel
  have gmap : ∀ a, g a ∈ Z0 dS := fun a =>
    ⟨hg.1 0 a (by simp [degZero]), by rw [← hg.2]; simp [degZero]⟩
  let gZ : A →ₐ[k] Z0 dS := g.codRestrict _ gmap
  obtain ⟨hZ, hhZ⟩ := h fZ hsurj gZ
  refine ⟨(Z0 dR).val.comp hZ, ⟨fun n a ha => ?_, fun a => ?_⟩, ?_⟩
  · rcases degZero_mem ha with rfl | rfl
    · exact (hZ a).2.1
    · simp
  · simp only [AlgHom.comp_apply, Subalgebra.coe_val]
    rw [(hZ a).2.2]; simp [degZero]
  · ext a
    have := congrArg (fun φ => ((φ a : Z0 dS) : S)) hhZ
    exact this

lemma llp_poly : HasLLPAgainstSurj k (Polynomial k) := by
  intro R S _ _ _ _ f hf g
  obtain ⟨r, hr⟩ := hf (g Polynomial.X)
  refine ⟨Polynomial.aeval r, Polynomial.algHom_ext ?_⟩
  simp [hr]

lemma llp_free (α : Type u) : HasLLPAgainstSurj k (FreeAlgebra k α) := by
  intro R S _ _ _ _ f hf g
  refine ⟨FreeAlgebra.lift k (fun a => (hf (g (FreeAlgebra.ι k a))).choose),
    FreeAlgebra.hom_ext ?_⟩
  funext a
  simp [(hf (g (FreeAlgebra.ι k a))).choose_spec]

lemma commllp : HasCommLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
  intro R S _ _ _ _ f hf g
  refine ⟨MvPolynomial.aeval (fun i => (hf (g (MvPolynomial.X i))).choose),
    MvPolynomial.algHom_ext fun i => ?_⟩
  simp [(hf (g (MvPolynomial.X i))).choose_spec]

noncomputable def tensorIso : Polynomial k ⊗[k] Polynomial k ≃ₐ[k] MvPolynomial (Fin 2) k :=
  (Algebra.TensorProduct.congr (MvPolynomial.uniqueAlgEquiv (R := k) (Fin 1)).symm
    (MvPolynomial.uniqueAlgEquiv (R := k) (Fin 1)).symm).trans
    ((MvPolynomial.tensorEquivSum (R := k) (S := k) (σ := Fin 1) (ι := Fin 1)).trans
      (MvPolynomial.renameEquiv k finSumFinEquiv))


def RT (k : Type u) [CommRing k] : Subalgebra k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {M | M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 0 0 = M 1 1 ∧ M 1 1 = M 2 2}
  mul_mem' := by
    rintro A B ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
    have a6 : A 1 1 = A 0 0 := a4.symm
    have a7 : A 2 2 = A 0 0 := (a4.trans a5).symm
    have b6 : B 1 1 = B 0 0 := b4.symm
    have b7 : B 2 2 = B 0 0 := (b4.trans b5).symm
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_three]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [a1, a2, a3, b1, b2, b3, a6, a7, b6, b7] <;> ring
  add_mem' := by
    rintro A B ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
    simp only [Set.mem_setOf_eq, Matrix.add_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]
  algebraMap_mem' := by
    intro c
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

abbrev SS (k : Type u) [CommRing k] := TrivSqZeroExt k (k × k)


noncomputable def fT : RT k →ₐ[k] SS k where
  toFun M := TrivSqZeroExt.inl ((M : Matrix (Fin 3) (Fin 3) k) 0 0) +
    TrivSqZeroExt.inr ((M : Matrix (Fin 3) (Fin 3) k) 0 1, (M : Matrix (Fin 3) (Fin 3) k) 1 2)
  map_one' := by ext <;> simp [Matrix.one_apply]
  map_zero' := by ext <;> simp
  map_add' := by intro A B; ext <;> simp <;> ring
  map_mul' := by
    rintro ⟨A, a1, a2, a3, a4, a5⟩ ⟨B, b1, b2, b3, b4, b5⟩
    have a6 : A 1 1 = A 0 0 := a4.symm
    have a7 : A 2 2 = A 0 0 := (a4.trans a5).symm
    have b6 : B 1 1 = B 0 0 := b4.symm
    have b7 : B 2 2 = B 0 0 := (b4.trans b5).symm
    ext <;> simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3, b1, b2, b3, a6, a7, b6, b7] <;>
      ring
  commutes' := by intro c; ext <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

lemma fT_surj : Function.Surjective (fT (k := k)) := by
  intro x
  refine ⟨⟨Matrix.of ![![x.fst, x.snd.1, 0], ![0, x.fst, x.snd.2], ![0, 0, x.fst]],
    by simp [RT]⟩, ?_⟩
  ext <;> simp [fT]

lemma not_llp [Nontrivial k] : ¬ HasLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
  intro h
  let g : MvPolynomial (Fin 2) k →ₐ[k] SS k :=
    MvPolynomial.aeval ![TrivSqZeroExt.inr (1, 0), TrivSqZeroExt.inr (0, 1)]
  obtain ⟨hh, hhh⟩ := h fT fT_surj g
  have e0 := congrArg (fun φ => φ (MvPolynomial.X 0)) hhh
  have e1 := congrArg (fun φ => φ (MvPolynomial.X 1)) hhh
  simp only [AlgHom.comp_apply, g, MvPolynomial.aeval_X] at e0 e1
  set P := hh (MvPolynomial.X 0)
  set Q := hh (MvPolynomial.X 1)
  have hc : P * Q = Q * P := by
    simp only [P, Q, ← map_mul, mul_comm]
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := P
  obtain ⟨Q, q1, q2, q3, q4, q5⟩ := Q
  have hP00 := congrArg TrivSqZeroExt.fst e0
  have hP01 := congrArg (fun x => x.snd.1) e0
  have hP12 := congrArg (fun x => x.snd.2) e0
  have hQ00 := congrArg TrivSqZeroExt.fst e1
  have hQ01 := congrArg (fun x => x.snd.1) e1
  have hQ12 := congrArg (fun x => x.snd.2) e1
  simp [fT] at hP00 hP01 hP12 hQ00 hQ01 hQ12
  have := congrArg (fun M : RT k => (M : Matrix (Fin 3) (Fin 3) k) 0 2) hc
  simp [Matrix.mul_apply, Fin.sum_univ_three] at this
  rw [← q5, ← q4, ← p5, ← p4] at this
  simp [hP00, hP01, hP12, hQ00, hQ01, hQ12, p1, p2, p3, q1, q2, q3] at this


section
variable {R S : Type u} [Ring R] [Algebra k R] [Ring S] [Algebra k S]


/-- The cone algebra: pairs `(r, m)` with `f m = 0`. -/
def Cone (f : R →ₐ[k] S) : Subalgebra k (TrivSqZeroExt R R) where
  carrier := {x | f x.snd = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, TrivSqZeroExt.snd_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, smul_eq_mul, map_add, map_mul] at *
    simp [ha, hb]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, TrivSqZeroExt.snd_add, map_add] at *
    simp [ha, hb]
  algebraMap_mem' := by
    intro c
    simp [TrivSqZeroExt.algebraMap_eq_inl']

variable {f : R →ₐ[k] S}

lemma cone_ext {x y : Cone f} (h1 : x.1.fst = y.1.fst) (h2 : x.1.snd = y.1.snd) : x = y :=
  Subtype.ext (TrivSqZeroExt.ext h1 h2)

def sndL (f : R →ₐ[k] S) : Cone f →ₗ[k] R where
  toFun x := x.1.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fstL (f : R →ₐ[k] S) : Cone f →ₗ[k] R where
  toFun x := x.1.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coneDeg (f : R →ₐ[k] S) (n : ℤ) : Submodule k (Cone f) :=
  if n = 0 then LinearMap.ker (sndL f) else if n = 1 then LinearMap.ker (fstL f) else ⊥

lemma mem_coneDeg {n : ℤ} {x : Cone f} :
    x ∈ coneDeg f n ↔ (n = 0 ∧ x.1.snd = 0) ∨ (n = 1 ∧ x.1.fst = 0) ∨ x = 0 := by
  unfold coneDeg
  by_cases h0 : n = 0
  · subst h0
    simp only [if_true, LinearMap.mem_ker, sndL, LinearMap.coe_mk, AddHom.coe_mk, true_and]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h, _⟩ | rfl)
      · exact h
      · exact absurd h (by norm_num)
      · rfl
  · by_cases h1 : n = 1
    · subst h1
      simp only [if_false, if_true, one_ne_zero, LinearMap.mem_ker, fstL, LinearMap.coe_mk,
        AddHom.coe_mk, true_and, false_and, false_or]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | rfl)
        · exact h
        · rfl
    · simp [h0, h1]

def coneD (f : R →ₐ[k] S) : Cone f →ₗ[k] Cone f where
  toFun x := ⟨TrivSqZeroExt.inl x.1.snd, by show f (TrivSqZeroExt.inl _).snd = 0; simp⟩
  map_add' x y := cone_ext (by simp) (by simp)
  map_smul' c x := cone_ext (by simp) (by simp)

@[simp] lemma coneD_fst (x : Cone f) : (coneD f x).1.fst = x.1.snd := rfl
@[simp] lemma coneD_snd (x : Cone f) : (coneD f x).1.snd = 0 := rfl

@[simp] lemma cone_mul_fst (x y : Cone f) : (x * y).1.fst = x.1.fst * y.1.fst := rfl
@[simp] lemma cone_mul_snd (x y : Cone f) :
    (x * y).1.snd = x.1.fst * y.1.snd + x.1.snd * y.1.fst := by
  show (x.1 * y.1).snd = _
  simp [TrivSqZeroExt.snd_mul, MulOpposite.smul_eq_mul_unop]
@[simp] lemma cone_zero_fst : (0 : Cone f).1.fst = 0 := rfl
@[simp] lemma cone_zero_snd : (0 : Cone f).1.snd = 0 := rfl
@[simp] lemma cone_one_fst : (1 : Cone f).1.fst = 1 := rfl
@[simp] lemma cone_one_snd : (1 : Cone f).1.snd = 0 := rfl
@[simp] lemma cone_add_fst (x y : Cone f) : (x + y).1.fst = x.1.fst + y.1.fst := rfl
@[simp] lemma cone_add_snd (x y : Cone f) : (x + y).1.snd = x.1.snd + y.1.snd := rfl
@[simp] lemma cone_neg_fst (x : Cone f) : (-x).1.fst = -x.1.fst := rfl
@[simp] lemma cone_neg_snd (x : Cone f) : (-x).1.snd = -x.1.snd := rfl

lemma zero_of_fst_snd {x : Cone f} (h1 : x.1.fst = 0) (h2 : x.1.snd = 0) : x = 0 :=
  cone_ext h1 h2

def coneDG (f : R →ₐ[k] S) : DGAlg k (Cone f) where
  deg := coneDeg f
  isInternal := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · rw [iSupIndep_def]
      intro i
      rw [Submodule.disjoint_def]
      intro x hx hy
      by_cases h0 : i = 0
      · subst h0
        have hle : (⨆ (j : ℤ) (_ : j ≠ 0), coneDeg f j) ≤ LinearMap.ker (fstL f) := by
          refine iSup₂_le fun j hj y hy => ?_
          rw [mem_coneDeg] at hy
          rcases hy with ⟨h, _⟩ | ⟨_, h⟩ | rfl
          · exact absurd h hj
          · exact LinearMap.mem_ker.mpr h
          · exact zero_mem _
        have h2 := LinearMap.mem_ker.mp (hle hy)
        rw [mem_coneDeg] at hx
        rcases hx with ⟨_, h⟩ | ⟨h, _⟩ | h
        · exact zero_of_fst_snd h2 h
        · exact absurd h (by norm_num)
        · exact h
      · by_cases h1 : i = 1
        · subst h1
          have hle : (⨆ (j : ℤ) (_ : j ≠ 1), coneDeg f j) ≤ LinearMap.ker (sndL f) := by
            refine iSup₂_le fun j hj y hy => ?_
            rw [mem_coneDeg] at hy
            rcases hy with ⟨_, h⟩ | ⟨h, _⟩ | rfl
            · exact LinearMap.mem_ker.mpr h
            · exact absurd h hj
            · exact zero_mem _
          have h2 := LinearMap.mem_ker.mp (hle hy)
          rw [mem_coneDeg] at hx
          rcases hx with ⟨h, _⟩ | ⟨_, h⟩ | h
          · exact absurd h (by norm_num)
          · exact zero_of_fst_snd h h2
          · exact h
        · rw [mem_coneDeg] at hx
          rcases hx with ⟨h, _⟩ | ⟨h, _⟩ | h
          · exact absurd h h0
          · exact absurd h h1
          · exact h
    · rw [eq_top_iff]
      intro x _
      have hx0 : (⟨TrivSqZeroExt.inl x.1.fst, by show f (TrivSqZeroExt.inl _).snd = 0; simp⟩ :
          Cone f) ∈ coneDeg f 0 := by rw [mem_coneDeg]; simp
      have hx1 : (⟨TrivSqZeroExt.inr x.1.snd, x.2⟩ : Cone f) ∈ coneDeg f 1 := by
        rw [mem_coneDeg]; simp
      have : x = ⟨TrivSqZeroExt.inl x.1.fst, by show f (TrivSqZeroExt.inl _).snd = 0; simp⟩ +
          ⟨TrivSqZeroExt.inr x.1.snd, x.2⟩ := cone_ext (by simp) (by simp)
      rw [this]
      exact add_mem (Submodule.mem_iSup_of_mem 0 hx0) (Submodule.mem_iSup_of_mem 1 hx1)
  one_mem := by rw [mem_coneDeg]; simp
  mul_mem := by
    intro m n a b ha hb
    rw [mem_coneDeg] at ha hb ⊢
    rcases ha with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | rfl <;> rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | rfl <;>
      simp_all
    all_goals exact zero_of_fst_snd (by simp [*]) (by simp [*])
  d := coneD f
  d_mem := by
    intro n a ha
    rw [mem_coneDeg] at ha ⊢
    rcases ha with ⟨h, ha⟩ | ⟨h, ha⟩ | rfl
    · right; right; exact zero_of_fst_snd (by simp [ha]) (by simp)
    · left; exact ⟨by omega, by simp⟩
    · right; right; exact zero_of_fst_snd (by simp) (by simp)
  d_d := fun a => zero_of_fst_snd (by simp) (by simp)
  leibniz := by
    intro n a ha b
    rw [mem_coneDeg] at ha
    rcases ha with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | rfl
    · apply cone_ext <;> simp [ha]
    · apply cone_ext <;> simp [ha, Units.smul_def]
    · apply cone_ext <;> simp


def coneF (f : R →ₐ[k] S) : Cone f →ₐ[k] S :=
  f.comp ((TrivSqZeroExt.fstHom k R R).comp (Cone f).val)

@[simp] lemma coneF_apply (x : Cone f) : coneF f x = f x.1.fst := rfl

lemma degZero_mem' {A : Type u} [Ring A] [Algebra k A] {n : ℤ} {a : A}
    (h : a ∈ (degZero k A).deg n) : n = 0 ∨ a = 0 := by
  by_cases hn : n = 0
  · exact Or.inl hn
  · right; simpa [degZero, hn] using h

lemma coneF_acyclic (hf : Function.Surjective f) :
    IsAcyclicFibration (coneDG f) (degZero k S) (coneF f) := by
  refine ⟨⟨fun n x hx => ?_, fun x => ?_⟩, fun n s hs => ?_, fun n s hs _ => ?_,
    fun n r hr hdr hex => ?_⟩
  · change x ∈ coneDeg f n at hx
    rw [mem_coneDeg] at hx
    rcases hx with ⟨rfl, _⟩ | ⟨rfl, h⟩ | rfl
    · simp [degZero]
    · simp [h]
    · simp
  · change f x.1.snd = (degZero k S).d (coneF f x)
    simp only [degZero, LinearMap.zero_apply]
    exact x.2
  · rcases degZero_mem' hs with rfl | rfl
    · obtain ⟨r, hr⟩ := hf s
      refine ⟨⟨TrivSqZeroExt.inl r, by show f (TrivSqZeroExt.inl _).snd = 0; simp⟩, ?_, by simp [hr]⟩
      change _ ∈ coneDeg f 0; rw [mem_coneDeg]; simp
    · exact ⟨0, zero_mem _, by simp⟩
  · rcases degZero_mem' hs with rfl | rfl
    · obtain ⟨r, hr⟩ := hf s
      refine ⟨⟨TrivSqZeroExt.inl r, by show f (TrivSqZeroExt.inl _).snd = 0; simp⟩, ?_, ?_,
        0, zero_mem _, by simp [hr, degZero]⟩
      · change _ ∈ coneDeg f 0; rw [mem_coneDeg]; simp
      · exact zero_of_fst_snd (by simp [coneDG]) (by simp [coneDG])
    · exact ⟨0, zero_mem _, by simp [coneDG], 0, zero_mem _, by simp [degZero]⟩
  · obtain ⟨t, _, ht⟩ := hex
    have hfr : f r.1.fst = 0 := by simpa [degZero] using ht
    change r ∈ coneDeg f n at hr
    rw [mem_coneDeg] at hr
    rcases hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
    · refine ⟨⟨TrivSqZeroExt.inr r.1.fst, by show f (TrivSqZeroExt.inr _).snd = 0; simpa using hfr⟩,
        ?_, cone_ext (by simp [coneDG]) (by simp [coneDG, h])⟩
      change _ ∈ coneDeg f (0 + 1); rw [mem_coneDeg]; simp
    · have h2 : r.1.snd = 0 := by
        have := congrArg (fun y : Cone f => y.1.fst) hdr
        simpa [coneDG] using this
      exact ⟨0, zero_mem _, by rw [map_zero]; exact zero_of_fst_snd h h2⟩
    · exact ⟨0, zero_mem _, by simp⟩

end

lemma partB (A : Type u) [Ring A] [Algebra k A] (h : IsCofibrant (degZero k A)) :
    HasLLPAgainstSurj k A := by
  intro R S _ _ _ _ f hf g
  have hg : IsDGHom (degZero k A) (degZero k S) g := by
    refine ⟨fun n a ha => ?_, fun a => by simp [degZero]⟩
    rcases degZero_mem' ha with rfl | rfl
    · simp [degZero]
    · simp
  obtain ⟨h', _, hh'⟩ := h (coneDG f) (degZero k S) (coneF f) (coneF_acyclic hf) g hg
  exact ⟨(TrivSqZeroExt.fstHom k R R).comp ((Cone f).val.comp h'), hh'⟩


lemma llp_transfer {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B] (e : A ≃ₐ[k] B)
    (h : HasLLPAgainstSurj k A) : HasLLPAgainstSurj k B := by
  intro R S _ _ _ _ f hf g
  obtain ⟨hA, hhA⟩ := h f hf (g.comp e.toAlgHom)
  refine ⟨hA.comp e.symm.toAlgHom, ?_⟩
  ext b
  have := congrArg (fun φ => φ (e.symm b)) hhA
  simpa using this

end OMA.P_mo_198948

open OMA.S_mo_198948 OMA.P_mo_198948 in
theorem OMA.solution : type_of% @OMA.S_mo_198948.main := by
  intro k _ _
  have h1 : ∀ (A : Type _) [Ring A] [Algebra k A],
      IsCofibrant (degZero k A) ↔ HasLLPAgainstSurj k A := fun A _ _ => ⟨partB A, partA A⟩
  refine ⟨h1, (h1 _).2 llp_poly, fun α => (h1 _).2 (llp_free α), ⟨tensorIso⟩, not_llp,
    fun hc => not_llp ((h1 _).1 hc), fun hc => not_llp (llp_transfer tensorIso ((h1 _).1 hc)),
    commllp⟩
