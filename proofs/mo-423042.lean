import OMAStatements.S_mo_423042

/-! ## Ordered monomials span in every realization -/

namespace Tower423
open OMA.S_mo_423042
open scoped Classical
noncomputable section

variable {A : Type} [Ring A] [Algebra ℂ A] {u : Gen → A}

abbrev Key := ℕ × ℕ × Bool

def word (u : Gen → A) (p : Key) :=
  u .x ^ p.1 * u .y ^ p.2.1 * if p.2.2 then u .s else 1

def basisSpan (u : Gen → A) := Submodule.span ℂ (Set.range (word u))

lemma include_word (u : Gen → A) (p : Key) : word u p ∈ basisSpan u :=
  Submodule.subset_span ⟨_,rfl⟩

omit [Algebra ℂ A] in
lemma sx (h : Relations u) : u .s * u .x = u .y * u .s - 1 := by
  have e := congrArg (fun z => u .s * z * u .s) h.2.2
  simp only [← mul_assoc,h.2.1,one_mul,mul_add,mul_one,add_mul] at e
  have d : u .s * u .x * u .s * u .s = u .s * u .x := by
    rw [mul_assoc,h.2.1,mul_one]
  rw [d] at e
  exact eq_sub_of_add_eq e.symm

lemma right_generator (h : Relations u) (p : Key) (g : Gen) :
    word u p * u g ∈ basisSpan u := by
  rcases p with ⟨i,j,b⟩
  let v := u .x^i * u .y^j
  have e : v * u .x = u .x^(i+1) * u .y^j := by
    unfold v
    have q : Commute (u .x) (u .y) := h.1
    rw [mul_assoc,← (q.pow_right j).eq,← mul_assoc,pow_succ]
  have d : v * u .y = u .x^i * u .y^(j+1) := by
    unfold v
    rw [mul_assoc,pow_succ]
  cases b
  · simp only [word,Bool.false_eq_true,↓reduceIte,mul_one]
    cases g with
    | x =>
      rw [show u .x^i * u .y^j * u .x = _ from e]
      simpa [word] using include_word u (i+1,j,false)
    | y =>
      rw [show u .x^i * u .y^j * u .y = _ from d]
      simpa [word] using include_word u (i,j+1,false)
    | s => exact include_word u (i,j,true)
  change v * u .s * u g ∈ _
  cases g with
  | x =>
    rw [mul_assoc,sx h,mul_sub,mul_one,← mul_assoc,d]
    exact (basisSpan u).sub_mem (include_word _ (i,j+1,true))
      (by simpa [word,v] using include_word u (i,j,false))
  | y =>
    rw [mul_assoc,h.2.2,mul_add,mul_one,← mul_assoc,e]
    exact (basisSpan u).add_mem (include_word _ (i+1,j,true))
      (by simpa [word,v] using include_word u (i,j,false))
  | s =>
    rw [mul_assoc,h.2.1,mul_one]
    simpa [word,v] using include_word u (i,j,false)

lemma stable (h : Relations u) (g : Gen) (z : A) (hz : z ∈ basisSpan u) :
    z * u g ∈ basisSpan u := by
  unfold basisSpan at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨p,rfl⟩
    exact right_generator h p g
  | zero => rw [zero_mul]; exact (basisSpan u).zero_mem
  | add a b _ _ ha hb =>
    rw [add_mul]
    exact (basisSpan u).add_mem ha hb
  | smul c a _ ha =>
    rw [smul_mul_assoc]
    exact (basisSpan u).smul_mem c ha

lemma all_words (h : Relations u) (P : FreeAlgebra ℂ Gen) :
    FreeAlgebra.lift ℂ u P ∈ basisSpan u := by
  have aux (Q : FreeAlgebra ℂ Gen) :
      ∀ z ∈ basisSpan u, z * FreeAlgebra.lift ℂ u Q ∈ basisSpan u := by
    induction Q using FreeAlgebra.induction with
    | grade0 c =>
      intro z hz
      rw [AlgHom.commutes,← Algebra.commutes,← Algebra.smul_def]
      exact (basisSpan u).smul_mem c hz
    | grade1 g =>
      intro z hz
      rw [FreeAlgebra.lift_ι_apply]
      exact stable h g z hz
    | mul a b ha hb =>
      intro z hz
      rw [map_mul,← mul_assoc]
      exact hb _ (ha _ hz)
    | add a b ha hb =>
      intro z hz
      rw [map_add,mul_add]
      exact (basisSpan u).add_mem (ha _ hz) (hb _ hz)
  have k : (1:A) ∈ basisSpan u := by simpa [word] using include_word u (0,0,false)
  simpa using aux P 1 k

lemma valid : Relations sections := by
  refine ⟨?_,?_,?_⟩ <;> funext z <;> apply Prod.ext
  all_goals first | rfl | simp [sections,mul_comm]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · apply Prod.ext
    · simp
    · ext i j
      fin_cases i <;> fin_cases j <;> simp

end
end Tower423

/-! ## The bottom row detects both polynomial coefficients -/

namespace Tower423
open OMA.S_mo_423042 Finset Matrix
open scoped Classical
noncomputable section

lemma bottom (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M 1 0 = 0) (i : ℕ) :
    (M^i) 1 0 = 0 ∧ (M^i) 1 1 = (M 1 1)^i := by
  induction i with
  | zero => simp
  | succ i ih => simp [pow_succ,Matrix.mul_apply,Fin.sum_univ_two,ih.1,ih.2,h]

def readRow (a b : ℂ) (d : Bool) : Family →ₗ[ℂ] ℂ where
  toFun f := (f (a,b)).2.2 1 (if d then 0 else 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma row (a b : ℂ) (d : Bool) (p : Key) :
    readRow a b d (word sections p) =
      if p.2.2 = d then b ^ p.1 * a ^ p.2.1 else 0 := by
  rcases p with ⟨i,j,k⟩
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![a,-1;0,b]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := !![b,1;0,a]
  let S : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]
  have hx := bottom X rfl i
  have hy := bottom Y rfl j
  have u : (X^i * Y^j) 1 0 = 0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_two,hx.1,hy.1]
    ring
  have v : (X^i * Y^j) 1 1 = b ^ i * a ^ j := by
    rw [Matrix.mul_apply,Fin.sum_univ_two,hx.1,hx.2,hy.2]
    simp [X,Y]
  cases k <;> cases d <;>
    simp [readRow,word,sections,← show X = !![a,-1;0,b] from rfl,
      ← show Y = !![b,1;0,a] from rfl,u,v,Matrix.mul_apply,Fin.sum_univ_two,hx.1,hx.2,hy.1,hy.2,X,Y]

lemma select {ι : Type} (s : Finset ι) (v : ι → ℂ) (n : ι → ℕ)
    (h : ∀ t : ℂ, ∑ i ∈ s, v i * t ^ n i = 0) (m : ℕ) :
    ∑ i ∈ s, (if n i = m then v i else 0) = 0 := by
  let p : Polynomial ℂ := ∑ i ∈ s, Polynomial.monomial (n i) (v i)
  have z : p = 0 := by
    apply Polynomial.funext
    intro t
    simpa [p,Polynomial.eval_finsetSum] using h t
  have c := congrArg (fun p : Polynomial ℂ => p.coeff m) z
  simpa [p,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,eq_comm] using c

lemma detect (c : Key →₀ ℂ)
    (h : c.sum (fun i a => a • word sections i) = 0) : c = 0 := by
  ext p
  by_cases hp : p ∈ c.support
  · let d := p.2.2
    have u (a b) :
        ∑ i ∈ c.support, (if i.2.2 = d then c i * a ^ i.2.1 else 0) * b ^ i.1 = 0 := by
      have t := congrArg (readRow a b d) h
      simp only [Finsupp.sum,map_sum,map_smul,map_zero,row,smul_eq_mul] at t
      refine Eq.trans (sum_congr rfl ?_) t
      intro i _
      split <;> ring
    have v (a) :
        ∑ i ∈ c.support, (if i.1 = p.1 ∧ i.2.2 = d then c i else 0) * a ^ i.2.1 = 0 := by
      have t := select c.support (fun i => if i.2.2 = d then c i * a ^ i.2.1 else 0) Prod.fst
        (u a) p.1
      refine Eq.trans (sum_congr rfl ?_) t
      intro i _
      split_ifs <;> simp_all
    have q := select c.support (fun i => if i.1 = p.1 ∧ i.2.2 = d then c i else 0)
      (fun i => i.2.1) v p.2.1
    rw [sum_eq_single_of_mem p hp] at q
    · simpa [d] using q
    · intro i _ ne
      split_ifs with b a
      · exact False.elim (ne (Prod.ext a.1 (Prod.ext b a.2)))
      all_goals rfl
  · simpa using Finsupp.notMem_support_iff.mp hp

end
end Tower423

/-! ## Unique descent to the generated algebra of sections -/

namespace Tower423
open OMA.S_mo_423042 Finset
open scoped Classical
noncomputable section

variable {A : Type} [Ring A] [Algebra ℂ A] {u : Gen → A}

lemma compatible (h : Relations u) (P : FreeAlgebra ℂ Gen) (z : evaluate P = 0) :
    FreeAlgebra.lift ℂ u P = 0 := by
  let b := fun i => (sections i,u i)
  have r : Relations b :=
    ⟨Prod.ext valid.1 h.1,Prod.ext valid.2.1 h.2.1,Prod.ext valid.2.2 h.2.2⟩
  have e : FreeAlgebra.lift ℂ b = evaluate.prod (FreeAlgebra.lift ℂ u) := by
    apply FreeAlgebra.hom_ext
    funext i
    simp [b,evaluate]
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (all_words r P)
  rw [e] at hc
  have first := congrArg (LinearMap.fst ℂ Family A) hc
  have second := congrArg (LinearMap.snd ℂ Family A) hc
  simp only [Finsupp.sum,map_sum,map_smul,LinearMap.fst_apply,LinearMap.snd_apply,
    AlgHom.prod_apply,z] at first second
  have split (p : Key) : word b p = (word sections p,word u p) := by
    rcases p with ⟨i,j,d⟩
    cases d <;> simp [word,b]
  simp only [split] at first second
  have c0 := detect c first
  simpa [c0] using second.symm

lemma factor_through {R B : Type} [Ring R] [Ring B] [Algebra ℂ R] [Algebra ℂ B]
    (f : R →ₐ[ℂ] B) (hf : Function.Surjective f)
    (g : R →ₐ[ℂ] A) (ker : ∀ x, f x = 0 → g x = 0) :
    ∃! h : B →ₐ[ℂ] A, h.comp f = g := by
  choose s hs using hf
  have eq (x y) (e : f x = f y) : g x = g y :=
    sub_eq_zero.mp (by rw [← map_sub]; exact ker _ (by rw [map_sub,e,sub_self]))
  let h : B →ₐ[ℂ] A :=
    { toFun y := g (s y)
      map_one' := (eq _ 1 (by rw [hs,map_one])).trans (map_one g)
      map_zero' := (eq _ 0 (by rw [hs,map_zero])).trans (map_zero g)
      map_add' x y := (eq _ (s x + s y) (by rw [hs,map_add,hs,hs])).trans (map_add g _ _)
      map_mul' x y := (eq _ (s x * s y) (by rw [hs,map_mul,hs,hs])).trans (map_mul g _ _)
      commutes' c :=
        (eq _ (algebraMap ℂ R c) (by rw [hs,AlgHom.commutes])).trans (g.commutes c) }
  have test : h.comp f = g := AlgHom.ext fun x => eq (s (f x)) x (hs _)
  refine ⟨h,test,?_⟩
  intro k hk
  refine AlgHom.ext fun y => ?_
  rw [← hs y]
  exact DFunLike.congr_fun (hk.trans test.symm) (s y)

lemma universal (h : Relations u) :
    ∃! φ : Hecke →ₐ[ℂ] A, φ.comp evaluate.rangeRestrict = FreeAlgebra.lift ℂ u := by
  apply factor_through _ evaluate.rangeRestrict_surjective
  intro P hp
  exact compatible h P (congrArg Subtype.val hp)

end
end Tower423

/-! ## The algebra of polynomial sections with finitely many changes -/

namespace Tower423
open OMA.S_mo_423042 Finset
open scoped Classical
noncomputable section

variable {C : ℕ → Type} [∀ i, Ring (C i)] [∀ i, Algebra ℂ (C i)]
  (jm : ∀ i, Plane →ₐ[ℂ] C i)

def bundle : Subalgebra ℂ (Plane × (∀ i, C i)) where
  carrier := {x | ∃ N, ∀ i ≥ N, x.2 i = jm i x.1}
  zero_mem' := ⟨0,fun i _ => (map_zero (jm i)).symm⟩
  one_mem' := ⟨0,fun i _ => (map_one (jm i)).symm⟩
  add_mem' := by
    rintro x y ⟨m,h⟩ ⟨n,k⟩
    refine ⟨max m n,fun i hi => ?_⟩
    change x.2 i + y.2 i = jm i (x.1+y.1)
    rw [h i (by omega),k i (by omega),map_add]
  mul_mem' := by
    rintro x y ⟨m,h⟩ ⟨n,k⟩
    refine ⟨max m n,fun i hi => ?_⟩
    change x.2 i * y.2 i = jm i (x.1*y.1)
    rw [h i (by omega),k i (by omega),map_mul]
  algebraMap_mem' c := ⟨0,fun i _ => ((jm i).commutes c).symm⟩

def inc : Plane →ₐ[ℂ] bundle jm :=
  ((AlgHom.id ℂ Plane).prod (AlgHom.pi jm)).codRestrict
    (bundle jm) (fun _ => ⟨0,fun _ _ => rfl⟩)

def tail : bundle jm →ₐ[ℂ] Plane :=
  (AlgHom.fst ℂ Plane (∀ i, C i)).comp (bundle jm).val

def level (i : ℕ) : bundle jm →ₐ[ℂ] C i :=
  (Pi.evalAlgHom ℂ C i).comp
    ((AlgHom.snd ℂ Plane (∀ i, C i)).comp (bundle jm).val)

def assemble : (Plane × DirectSum ℕ C) →ₗ[ℂ] bundle jm where
  toFun x := ⟨(x.1,fun i => jm i x.1 + x.2 i),by
    refine ⟨x.2.support.sup id + 1,fun i hi => ?_⟩
    have h : i ∉ x.2.support := by
      intro h
      have k : i ≤ x.2.support.sup id := Finset.le_sup (f := id) h
      omega
    change jm i x.1 + x.2 i = jm i x.1
    rw [DFinsupp.notMem_support_iff.mp h,add_zero]⟩
  map_add' x y := by
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i => ?_)
    change jm i (x.1 + y.1) + (x.2 i + y.2 i) = jm i x.1 + x.2 i + (jm i y.1 + y.2 i)
    rw [map_add]
    abel
  map_smul' a x := by
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i => ?_)
    change jm i (a • x.1) + a • x.2 i = a • (jm i x.1 + x.2 i)
    rw [map_smul,smul_add]

lemma assemble_bijective : Function.Bijective (assemble jm) := by
  constructor
  · intro x y eq
    have f : x.1 = y.1 := congrArg (tail jm) eq
    refine Prod.ext f (DirectSum.ext ?_)
    intro i
    have t := congrArg (level jm i) eq
    change jm i x.1 + x.2 i = jm i y.1 + y.2 i at t
    rw [f] at t
    exact add_left_cancel t
  · rintro ⟨⟨p,x⟩,N,h⟩
    let d : DirectSum ℕ C := DFinsupp.mk (range N) (fun i => x i - jm i p)
    refine ⟨(p,d),Subtype.ext (Prod.ext rfl (funext fun i => ?_))⟩
    change jm i p + d i = x i
    by_cases e : i ∈ range N
    · unfold d
      rw [DFinsupp.mk_of_mem e]
      simp
    · unfold d
      rw [DFinsupp.mk_of_notMem e,add_zero]
      exact (h i (by simpa using e)).symm

lemma interpolate (P : Plane) (u : ∀ i, C i) (s : Finset ℕ) :
    ∃ h, tail jm h = P ∧ ∀ i ∈ s, level jm i h = u i := by
  let d : DirectSum ℕ C := DFinsupp.mk s (fun i => u i - jm i P)
  refine ⟨assemble jm (P,d),rfl,fun i hi => ?_⟩
  change jm i P + d i = u i
  unfold d
  rw [DFinsupp.mk_of_mem hi]
  simp

end
end Tower423

namespace Tower423
open OMA.S_mo_423042 Cardinal
open scoped TensorProduct Classical
noncomputable section

variable {C : ℕ → Type} [∀ i, Ring (C i)] [∀ i, Algebra ℂ (C i)]
  [∀ i, FiniteDimensional ℂ (C i)] [Nontrivial (C 0)]

lemma plane_size : Module.rank ℂ Plane = ℵ₀ := by
  rw [MvPolynomial.rank_eq,Cardinal.mk_eq_aleph0]

lemma size_eq :
    Module.rank ℂ (Plane × DirectSum ℕ C) = Module.rank ℂ (Plane ⊗[ℂ] C 0) := by
  have hD : Module.rank ℂ (DirectSum ℕ C) ≤ ℵ₀ := by
    rw [rank_directSum]
    refine le_trans (Cardinal.sum_le_mk_mul_iSup _) ?_
    rw [Cardinal.mk_nat]
    exact (mul_le_mul' le_rfl (ciSup_le fun i => (Module.rank_lt_aleph0 ℂ (C i)).le)).trans_eq
      Cardinal.aleph0_mul_aleph0
  rw [rank_prod,rank_tensorProduct]
  simp only [Cardinal.lift_id, plane_size, Cardinal.add_eq_left le_rfl hD,
    Cardinal.mul_eq_left le_rfl (Module.rank_lt_aleph0 ℂ (C 0)).le (rank_pos.ne')]

lemma eventual (jm : ∀ i, Plane →ₐ[ℂ] C i) : EventuallyPolynomial jm := by
  let e := LinearEquiv.ofBijective (assemble jm) (assemble_bijective jm)
  exact ⟨↥(bundle jm),inferInstance,inferInstance,inc jm,tail jm,level jm,
    AlgHom.ext fun _ => rfl,fun _ => AlgHom.ext fun _ => rfl,fun h => h.property,
    interpolate jm,fun _ _ h => Subtype.ext h,
    ⟨e.symm.trans (LinearEquiv.ofRankEq _ _ (size_eq (C := C)))⟩⟩

end
end Tower423

/-! ## A path block bounds the size of a PBW basis from below -/

namespace Tower423
open OMA.S_mo_423042 Matrix Module
open scoped Classical
noncomputable section

lemma obstruction {A : Type} [Ring A] [Algebra ℂ A] {N d : ℕ} (x y : A) (v : Fin d → A)
    (φ : A →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (span : OrderedSpan x y v)
    (diag : ∃ a b, φ x = diagonal a ∧ φ y = diagonal b)
    (generate : Algebra.adjoin ℂ (Set.range φ ∪ Set.range (algebraMap ℂ
      (Matrix (Fin N) (Fin N) ℂ))) = ⊤) :
    N ≤ d := by
  by_cases hN : N = 0
  · omega
  let i : Fin N := ⟨0,Nat.pos_of_ne_zero hN⟩
  obtain ⟨a,b,hx,hy⟩ := diag
  have big : φ.range = ⊤ := by
    apply top_unique
    rw [← generate]
    apply Algebra.adjoin_le
    rintro _ (⟨z,rfl⟩|⟨z,rfl⟩)
    · exact ⟨z,rfl⟩
    · exact φ.range.algebraMap_mem z
  let f : Fin d → Fin N → ℂ := fun j => φ (v j) i
  let T := Submodule.span ℂ (Set.range f)
  have full : T = ⊤ := by
    apply top_unique
    intro w _
    let m : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun _ => w
    obtain ⟨z,hz⟩ : m ∈ φ.range := by rw [big]; trivial
    change φ z = m at hz
    suffices φ z i ∈ T by rw [hz] at this; exact this
    clear hz
    unfold OrderedSpan at span
    have hz' : z ∈ Submodule.span ℂ (Set.range (fun p : ℕ × ℕ × Fin d =>
        x^p.1 * y^p.2.1 * v p.2.2)) := by rw [span]; trivial
    induction hz' using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨⟨k,l,j⟩,rfl⟩ := h
      simp only [map_mul,map_pow,hx,hy,diagonal_pow,diagonal_mul_diagonal]
      have inT : f j ∈ T := Submodule.subset_span (Set.mem_range_self j)
      convert T.smul_mem ((a^k) i * (b^l) i) inT using 1
      ext t
      rw [diagonal_mul]
      rfl
    | zero => rw [map_zero]; exact T.zero_mem
    | add x y _ _ h k => rw [map_add]; exact T.add_mem h k
    | smul c x _ h => rw [map_smul]; exact T.smul_mem c h
  have bound : finrank ℂ T ≤ d := by
    refine (finrank_span_le_card (R := ℂ) (Set.range f)).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  rw [full] at bound
  simpa using bound

end
end Tower423

open OMA.S_mo_423042 Tower423

theorem OMA.solution : type_of% @OMA.S_mo_423042.main := by
  refine ⟨valid,?_,?_,?_⟩
  · intro A _ _ u h
    exact universal h
  · intro C _ _ _ _ jm
    exact eventual jm
  · intro A _ _ N d x y v φ
    exact obstruction x y v φ
