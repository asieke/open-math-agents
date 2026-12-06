import OMAStatements.S_mo_391091

open MvPolynomial

namespace Mo391091

universe u v

theorem dim_le_of_integral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] : ringKrullDim S ≤ ringKrullDim R := by
  unfold ringKrullDim
  apply Order.krullDim_le_of_strictMono
    (fun P : PrimeSpectrum S => PrimeSpectrum.comap (algebraMap R S) P)
  intro P Q hPQ
  have h1 : P.asIdeal < Q.asIdeal := hPQ
  have h2 := Ideal.IsIntegral.comap_lt_comap (R := R) h1
  exact h2

theorem dim_ge_of_integral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R ≤ ringKrullDim S := by
  unfold ringKrullDim
  rw [Order.krullDim]
  apply iSup_le
  intro l
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (S := S) (RelSeries.head l).asIdeal (⊥ : Ideal S) (by
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
      exact bot_le)
  have : Q.IsPrime := hQ2
  have : Q.LiesOver (RelSeries.head l).asIdeal := ⟨hQ3.symm⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp (S := S) l Q
  rw [← hL]
  exact Order.LTSeries.length_le_krullDim L

theorem dim_trdeg (K : Type v) (B : Type u) [Field K] [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra.FiniteType K B] :
    ∃ s : ℕ, ringKrullDim B = s ∧ Algebra.trdeg K B = s := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K B
  refine ⟨s, ?_, ?_⟩
  · algebraize [g.toRingHom]
    have h1 : ringKrullDim B = ringKrullDim (MvPolynomial (Fin s) K) :=
      le_antisymm dim_le_of_integral (dim_ge_of_integral hinj)
    rw [h1, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  · algebraize [g.toRingHom]
    have : IsScalarTower K (MvPolynomial (Fin s) K) B :=
      IsScalarTower.of_algebraMap_eq (fun x => (g.commutes x).symm)
    have : FaithfulSMul (MvPolynomial (Fin s) K) B :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
    have : Algebra.IsAlgebraic (MvPolynomial (Fin s) K) B := Algebra.IsIntegral.isAlgebraic
    have hb := (IsTranscendenceBasis.mvPolynomial (Fin s) K).algebraMap_comp (A := B)
    have := hb.lift_cardinalMk_eq_trdeg
    simp at this
    exact this.symm

theorem dim_le_iff (K : Type v) (B : Type u) [Field K] [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra.FiniteType K B] {ι : Type*} (f : ι → B)
    (hf : Algebra.adjoin K (Set.range f) = ⊤) (l : ℕ) :
    ringKrullDim B ≤ ((l : ℕ∞) : WithBot ℕ∞) ↔
      ∀ r : Fin (l + 1) → ι, ¬ AlgebraicIndependent K (f ∘ r) := by
  obtain ⟨s, hs1, hs2⟩ := dim_trdeg K B
  rw [hs1]
  have hcast : ((s : ℕ) : WithBot ℕ∞) ≤ ((l : ℕ∞) : WithBot ℕ∞) ↔ s ≤ l := by
    rw [show ((s : ℕ) : WithBot ℕ∞) = ((s : ℕ∞) : WithBot ℕ∞) from rfl, WithBot.coe_le_coe]
    exact Nat.cast_le
  rw [hcast]
  constructor
  · intro hsl r hr
    have h := hr.lift_cardinalMk_le_trdeg
    rw [hs2] at h
    simp at h
    omega
  · intro h
    by_contra hsl
    push Not at hsl
    have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range f)) B := by
      constructor
      intro b
      have hb : b ∈ Algebra.adjoin K (Set.range f) := by rw [hf]; trivial
      exact isAlgebraic_algebraMap (⟨b, hb⟩ : Algebra.adjoin K (Set.range f))
    obtain ⟨t, ht1, ht2⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range f)
    have hc := ht2.cardinalMk_eq_trdeg
    rw [hs2] at hc
    have hle : Cardinal.lift.{u} (Cardinal.mk (Fin (l + 1))) ≤ Cardinal.lift.{0} (Cardinal.mk t) := by
      rw [hc]
      simp
      exact_mod_cast hsl
    obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp hle
    have hch : ∀ i : Fin (l + 1), ∃ j : ι, f j = (e i : B) := fun i => ht1 (e i).2
    choose r hr using hch
    apply h r
    have : f ∘ r = (fun x : t => (x : B)) ∘ e := by
      funext i
      exact hr i
    rw [this]
    exact ht2.1.comp e e.injective


theorem pderiv_aeval_chain {K : Type*} [Field K] {T : Type*} {k : ℕ}
    (g : Fin k → MvPolynomial T K) (m : T) (F : MvPolynomial (Fin k) K) :
    pderiv m (aeval g F) = ∑ i, aeval g (pderiv i F) * pderiv m (g i) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, h,
      Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    · apply Finset.sum_congr rfl
      intro i _
      ring

theorem totalDegree_pderiv_le {K : Type*} [Field K] {σ : Type*} (i : σ)
    (p : MvPolynomial σ K) (d : ℕ) (h : p.totalDegree ≤ d + 1) :
    (pderiv i p).totalDegree ≤ d := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
  have h1 : coeff (m + Finsupp.single i 1) p ≠ 0 := left_ne_zero_of_mul hm
  have h2 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h1)
  rw [Finsupp.sum_add_index' (by simp) (by simp)] at h2
  simp at h2
  omega

theorem eq_C_of_pderiv_eq_zero {K : Type*} [Field K] [CharZero K] {σ : Type*}
    (p : MvPolynomial σ K) (h : ∀ i, pderiv i p = 0) : p = C (coeff 0 p) := by
  classical
  ext m
  rw [coeff_C]
  by_cases hm : m = 0
  · simp [hm]
  · rw [if_neg (Ne.symm hm)]
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hm (Finsupp.ext hcon)
    have h1 := coeff_pderiv p (m - Finsupp.single i 1) (i := i)
    rw [h i] at h1
    have h2 : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
        omega
      · simp [Ne.symm hj]
    rw [h2] at h1
    simp only [coeff_zero] at h1
    have h3 := Nat.cast_add_one_ne_zero (R := K) ((m - Finsupp.single i 1 : σ →₀ ℕ) i)
    rcases mul_eq_zero.mp h1.symm with h4 | h4
    · exact h4
    · exact absurd h4 h3

theorem algIndep_of_det_ne_zero {K : Type*} [Field K] [CharZero K] {T : Type*} [Fintype T]
    [DecidableEq T] {k : ℕ}
    (g : Fin k → MvPolynomial T K) (W : Matrix T (Fin k) (MvPolynomial T K))
    (hdet : ((Matrix.of fun (i : Fin k) (m : T) => pderiv m (g i)) * W).det ≠ 0) :
    AlgebraicIndependent K g := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  have hconst : ∀ F : MvPolynomial (Fin k) K, F = C (coeff 0 F) → aeval g F = 0 → F = 0 := by
    intro F hc h0
    rw [hc, aeval_C] at h0
    have h1 : coeff 0 F = 0 := by simpa using h0
    rw [hc, h1, C_0]
  have key : ∀ d : ℕ, ∀ F : MvPolynomial (Fin k) K, F.totalDegree ≤ d → aeval g F = 0 →
      F = 0 := by
    intro d
    induction d with
    | zero =>
      intro F hF h0
      exact hconst F (totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hF)) h0
    | succ d ih =>
      intro F hF h0
      have hu : ∀ i, aeval g (pderiv i F) = 0 := by
        have hv : Matrix.vecMul (fun i => aeval g (pderiv i F))
            ((Matrix.of fun (i : Fin k) (m : T) => pderiv m (g i)) * W) = 0 := by
          rw [← Matrix.vecMul_vecMul]
          have : Matrix.vecMul (fun i => aeval g (pderiv i F))
              (Matrix.of fun (i : Fin k) (m : T) => pderiv m (g i)) = 0 := by
            funext m
            simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
            rw [← pderiv_aeval_chain, h0, map_zero]
          rw [this, Matrix.zero_vecMul]
        have := Matrix.eq_zero_of_vecMul_eq_zero hdet hv
        intro i
        exact congrFun this i
      have hder : ∀ i, pderiv i F = 0 := fun i =>
        ih _ (totalDegree_pderiv_le i F d hF) (hu i)
      exact hconst F (eq_C_of_pderiv_eq_zero F hder) h0
  intro F hF
  exact key _ F le_rfl hF

noncomputable def grad {K : Type*} [Field K] {T : Type*} (p : MvPolynomial T K) :
    T → MvPolynomial T K := fun m => pderiv m p

theorem grad_add {K : Type*} [Field K] {T : Type*} (p q : MvPolynomial T K) :
    grad (p + q) = grad p + grad q := by
  funext m
  simp [grad]

theorem grad_mul {K : Type*} [Field K] {T : Type*} (p q : MvPolynomial T K) :
    grad (p * q) = p • grad q + q • grad p := by
  funext m
  simp [grad, Derivation.leibniz]

theorem grad_algebraMap {K : Type*} [Field K] {T : Type*} (a : K) :
    grad (algebraMap K (MvPolynomial T K) a) = 0 := by
  funext m
  simp [grad]

theorem grad_X {K : Type*} [Field K] {T : Type*} [DecidableEq T] (j : T) :
    grad (X j : MvPolynomial T K) = Pi.single j 1 := by
  funext m
  simp only [grad, pderiv_X, Pi.single_apply]
  by_cases h : j = m
  · subst h; simp
  · simp [h, Ne.symm h]

theorem grad_mem_of_mem_adjoin {K : Type*} [Field K] {T : Type*} {ι : Type*}
    (x : ι → MvPolynomial T K) (c : MvPolynomial T K)
    (hc : c ∈ Algebra.adjoin K (Set.range x)) :
    grad c ∈ Submodule.span (MvPolynomial T K) (Set.range fun i => grad (x i)) := by
  induction hc using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.subset_span ⟨i, rfl⟩
  | algebraMap r =>
    rw [grad_algebraMap]
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    rw [grad_add]
    exact Submodule.add_mem _ hy hz
  | mul y z _ _ hy hz =>
    rw [grad_mul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hz) (Submodule.smul_mem _ _ hy)

theorem grad_aeval_mul_X {K : Type*} [Field K] {T : Type*}
    (S : Subalgebra K (MvPolynomial T K)) (x : MvPolynomial T K) (p : Polynomial S) :
    grad (Polynomial.aeval x (p * Polynomial.X)) -
        (Polynomial.aeval x (Polynomial.derivative (p * Polynomial.X))) • grad x =
      x • (grad (Polynomial.aeval x p) -
        (Polynomial.aeval x (Polynomial.derivative p)) • grad x) := by
  rw [map_mul, Polynomial.aeval_X, grad_mul, Polynomial.derivative_mul, Polynomial.derivative_X,
    mul_one, map_add, map_mul, Polynomial.aeval_X, add_smul, smul_sub, smul_smul, mul_comm x]
  abel

theorem grad_aeval_sub_mem {K : Type*} [Field K] {T : Type*}
    (S : Subalgebra K (MvPolynomial T K))
    (Mod : Submodule (MvPolynomial T K) (T → MvPolynomial T K))
    (hS : ∀ c ∈ S, grad c ∈ Mod) (x : MvPolynomial T K) (p : Polynomial S) :
    grad (Polynomial.aeval x p) - (Polynomial.aeval x (Polynomial.derivative p)) • grad x
      ∈ Mod := by
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [Polynomial.aeval_C, Polynomial.derivative_C, map_zero, zero_smul, sub_zero]
    exact hS _ c.2
  | add p q hp hq =>
    have : grad (Polynomial.aeval x (p + q)) -
        (Polynomial.aeval x (Polynomial.derivative (p + q))) • grad x =
        (grad (Polynomial.aeval x p) - (Polynomial.aeval x (Polynomial.derivative p)) • grad x)
        + (grad (Polynomial.aeval x q) -
          (Polynomial.aeval x (Polynomial.derivative q)) • grad x) := by
      simp only [map_add, grad_add, add_smul]
      abel
    rw [this]
    exact Submodule.add_mem _ hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, grad_aeval_mul_X]
    exact Submodule.smul_mem _ _ h

theorem exists_aeval_derivative_ne_zero {K : Type*} [Field K] [CharZero K] {T : Type*}
    (S : Subalgebra K (MvPolynomial T K)) (x : MvPolynomial T K) :
    ∀ n : ℕ, ∀ p : Polynomial S, p.natDegree = n → p ≠ 0 → Polynomial.aeval x p = 0 →
      ∃ q : Polynomial S, Polynomial.aeval x q = 0 ∧
        Polynomial.aeval x (Polynomial.derivative q) ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn hp h0
    by_cases hd : Polynomial.aeval x (Polynomial.derivative p) = 0
    · have hn0 : p.natDegree ≠ 0 := by
        intro h
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C] at h0
        have h1 : p.coeff 0 = 0 := by
          apply Subtype.ext
          simpa using h0
        apply hp
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, h1, Polynomial.C_0]
      have hder : Polynomial.derivative p ≠ 0 := by
        intro h
        exact hn0 (Polynomial.derivative_eq_zero.mp h)
      exact ih _ (hn ▸ Polynomial.natDegree_derivative_lt hn0) _ rfl hder hd
    · exact ⟨p, h0, hd⟩

theorem exists_smul_single_mem {K : Type*} [Field K] [CharZero K] {T : Type*} [DecidableEq T]
    {ι : Type*} (x : ι → MvPolynomial T K)
    [Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) (MvPolynomial T K)] (j : T) :
    ∃ d : MvPolynomial T K, d ≠ 0 ∧
      d • (Pi.single j 1 : T → MvPolynomial T K) ∈
        Submodule.span (MvPolynomial T K) (Set.range fun i => grad (x i)) := by
  obtain ⟨p, hp, h0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin K (Set.range x))
    (X j : MvPolynomial T K)
  obtain ⟨q, hq0, hq1⟩ := exists_aeval_derivative_ne_zero _ (X j) _ p rfl hp h0
  refine ⟨_, hq1, ?_⟩
  have h := grad_aeval_sub_mem (Algebra.adjoin K (Set.range x))
    (Submodule.span (MvPolynomial T K) (Set.range fun i => grad (x i)))
    (fun c hc => grad_mem_of_mem_adjoin x c hc) (X j) q
  rw [hq0, grad_X] at h
  have h2 : grad (0 : MvPolynomial T K) = 0 := by
    funext m
    simp [grad]
  rw [h2, zero_sub] at h
  exact (Submodule.neg_mem_iff _).mp h

theorem exists_det_ne_zero_of_algIndep {K : Type*} [Field K] [CharZero K] {T : Type*}
    [Fintype T] [DecidableEq T] {k : ℕ}
    (g : Fin k → MvPolynomial T K) (hg : AlgebraicIndependent K g) :
    ∃ W : Matrix T (Fin k) (MvPolynomial T K),
      ((Matrix.of fun (i : Fin k) (m : T) => pderiv m (g i)) * W).det ≠ 0 := by
  classical
  have hs : AlgebraicIndepOn K id (Set.range g) := hg.to_subtype_range
  have htop : Algebra.adjoin K (Set.range g ∪ Set.range (X : T → MvPolynomial T K)) = ⊤ := by
    apply top_unique
    rw [← MvPolynomial.adjoin_range_X]
    exact Algebra.adjoin_mono Set.subset_union_right
  have : Algebra.IsAlgebraic
      (Algebra.adjoin K (Set.range g ∪ Set.range (X : T → MvPolynomial T K)))
      (MvPolynomial T K) := by
    constructor
    intro b
    have hb : b ∈ Algebra.adjoin K (Set.range g ∪ Set.range (X : T → MvPolynomial T K)) := by
      rw [htop]; trivial
    exact isAlgebraic_algebraMap
      (⟨b, hb⟩ : Algebra.adjoin K (Set.range g ∪ Set.range (X : T → MvPolynomial T K)))
  obtain ⟨u, hsu, hut, hu⟩ := exists_isTranscendenceBasis_between (R := K) (Set.range g)
    (Set.range g ∪ Set.range (X : T → MvPolynomial T K)) Set.subset_union_left hs
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp
    (hu.lift_cardinalMk_eq (IsTranscendenceBasis.mvPolynomial T K))
  let _ : Fintype u := Fintype.ofEquiv T e.symm
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun i : u => (i : MvPolynomial T K)))
      (MvPolynomial T K) := hu.isAlgebraic
  have hX := fun j : T => exists_smul_single_mem (fun i : u => (i : MvPolynomial T K)) j
  choose d hd hmem using hX
  have hU := fun j : T => (Submodule.mem_span_range_iff_exists_fun _).mp (hmem j)
  choose U hU using hU
  let JU : Matrix T T (MvPolynomial T K) := Matrix.of fun i m => pderiv m ((e.symm i : u) : MvPolynomial T K)
  let Um : Matrix T T (MvPolynomial T K) := Matrix.of fun j i => U j (e.symm i)
  have hmul : Um * JU = Matrix.diagonal d := by
    ext j m
    have h1 := congrFun (hU j) m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, grad] at h1
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Um, JU, Matrix.of_apply]
    rw [← Equiv.sum_comp e.symm] at h1
    rw [h1]
    simp [Pi.single_apply, eq_comm]
  have hdetJ : JU.det ≠ 0 := by
    intro h
    have h2 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_diagonal] at h2
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hd j) h2.symm
  let ι : Fin k → T := fun i => e ⟨g i, hsu ⟨i, rfl⟩⟩
  have hι : Function.Injective ι := by
    intro i i' h
    have := e.injective h
    exact hg.injective (congrArg Subtype.val this)
  refine ⟨(JU.adjugate).submatrix id ι, ?_⟩
  have hJ : (Matrix.of fun (i : Fin k) (m : T) => pderiv m (g i)) = JU.submatrix ι id := by
    ext i m
    simp [JU, ι]
  have hone : (JU.det • (1 : Matrix T T (MvPolynomial T K))).submatrix ι ι =
      JU.det • (1 : Matrix (Fin k) (Fin k) (MvPolynomial T K)) := by
    ext i j
    simp [Matrix.one_apply, hι.eq_iff]
  rw [hJ, ← Matrix.submatrix_mul _ _ ι id ι Function.bijective_id, Matrix.mul_adjugate,
    hone, Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ hdetJ

noncomputable def jdet {T : Type*} [Fintype T] {k : ℕ} {R : Type*} [CommRing R]
    (J : Matrix (Fin k) T R) (W : Matrix T (Fin k) R) : R := Matrix.det (J * W)

theorem algIndep_iff_jac {K : Type*} [Field K] [CharZero K] {T : Type*}
    [Fintype T] [DecidableEq T] {k : ℕ} (g : Fin k → MvPolynomial T K) :
    AlgebraicIndependent K g ↔ ∃ (t : T → K) (W : Matrix T (Fin k) K),
      jdet (Matrix.of fun (i : Fin k) (m : T) => eval t (pderiv m (g i))) W ≠ 0 := by
  unfold jdet
  constructor
  · intro hg
    obtain ⟨W, hW⟩ := exists_det_ne_zero_of_algIndep g hg
    have : ∃ t : T → K, eval t ((Matrix.of fun (i : Fin k) (m : T) => pderiv m (g i)) * W).det
        ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hW
      apply MvPolynomial.funext
      intro t
      rw [hcon t, map_zero]
    obtain ⟨t, ht⟩ := this
    refine ⟨t, W.map (eval t), ?_⟩
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul] at ht
    exact ht
  · rintro ⟨t, W, h⟩
    apply algIndep_of_det_ne_zero g (W.map C)
    intro h0
    apply h
    have h1 := congrArg (eval t) h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, map_zero] at h1
    rw [← h1]
    congr 2
    ext i j
    simp


open OMA.S_mo_391091

abbrev TV (x y z : ℕ) := (Fin x × Fin x) ⊕ ((Fin y × Fin y) ⊕ (Fin z × Fin z))

noncomputable def mono {x y z : ℕ} (a b c : ℕ) (i j : TensorIndex x y z) :
    MvPolynomial (TV x y z) ℂ :=
  if a ≤ i.1.val ∨ b ≤ i.2.1.val ∨ c ≤ i.2.2.val then 0
  else X (Sum.inl (i.1, j.1)) * X (Sum.inr (Sum.inl (i.2.1, j.2.1))) *
    X (Sum.inr (Sum.inr (i.2.2, j.2.2)))

noncomputable def fpoly {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z) (i : TensorIndex x y z) :
    MvPolynomial (TV x y z) ℂ :=
  ∑ j, C (v j) * mono a b c i j

noncomputable def gpoly {x y z : ℕ} (v : Tensor x y z) (i : TensorIndex x y z) :
    MvPolynomial (TV x y z) ℂ :=
  ∑ j, C (v j) * (X (Sum.inl (i.1, j.1)) * X (Sum.inr (Sum.inl (i.2.1, j.2.1))) *
    X (Sum.inr (Sum.inr (i.2.2, j.2.2))))

theorem aeval_aeval' {σ τ : Type*} (w : τ → ℂ) (h : σ → MvPolynomial τ ℂ)
    (p : MvPolynomial σ ℂ) :
    aeval w (aeval h p) = aeval (fun i => aeval w (h i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, hp]

theorem eval_eq_aeval' {σ : Type*} (s : σ → ℂ) (p : MvPolynomial σ ℂ) :
    eval s p = aeval s p := rfl

theorem aeval_gpoly {x y z : ℕ} (v : Tensor x y z) (t : TV x y z → ℂ) (i : TensorIndex x y z) :
    aeval t (gpoly v i) = ∑ j : TensorIndex x y z,
      t (Sum.inl (i.1, j.1)) * t (Sum.inr (Sum.inl (i.2.1, j.2.1))) *
        t (Sum.inr (Sum.inr (i.2.2, j.2.2))) * v j := by
  simp only [gpoly, map_sum, map_mul, aeval_C, aeval_X]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem aeval_fpoly {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z) (t : TV x y z → ℂ)
    (i : TensorIndex x y z) :
    aeval t (fpoly a b c v i) = if a ≤ i.1.val ∨ b ≤ i.2.1.val ∨ c ≤ i.2.2.val then 0 else
      ∑ j : TensorIndex x y z,
      t (Sum.inl (i.1, j.1)) * t (Sum.inr (Sum.inl (i.2.1, j.2.1))) *
        t (Sum.inr (Sum.inr (i.2.2, j.2.2))) * v j := by
  by_cases h : a ≤ i.1.val ∨ b ≤ i.2.1.val ∨ c ≤ i.2.2.val
  · simp [fpoly, mono, h]
  · simp only [fpoly, mono, h, if_false, map_sum, map_mul, aeval_C, aeval_X]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    ring

theorem orbit_dense {x y z : ℕ} (v : Tensor x y z) (q : MvPolynomial (TensorIndex x y z) ℂ)
    (hq : q ∈ vanishingIdeal ℂ (orbit v)) (t : TV x y z → ℂ) :
    aeval (fun i => aeval t (gpoly v i)) q = 0 := by
  rw [← aeval_aeval']
  have hP : aeval (gpoly v) q = 0 := by
    let MA : Matrix (Fin x) (Fin x) (MvPolynomial (TV x y z) ℂ) :=
      Matrix.of fun i j => X (Sum.inl (i, j))
    let MB : Matrix (Fin y) (Fin y) (MvPolynomial (TV x y z) ℂ) :=
      Matrix.of fun i j => X (Sum.inr (Sum.inl (i, j)))
    let MC : Matrix (Fin z) (Fin z) (MvPolynomial (TV x y z) ℂ) :=
      Matrix.of fun i j => X (Sum.inr (Sum.inr (i, j)))
    have hD : MA.det * MB.det * MC.det ≠ 0 := by
      intro h
      have h1 := congrArg (aeval (R := ℂ) (Sum.elim (fun ij : Fin x × Fin x =>
        if ij.1 = ij.2 then (1 : ℂ) else 0) (Sum.elim (fun ij : Fin y × Fin y =>
        if ij.1 = ij.2 then (1 : ℂ) else 0) (fun ij : Fin z × Fin z =>
        if ij.1 = ij.2 then (1 : ℂ) else 0)))) h
      rw [map_mul, map_mul, AlgHom.map_det, AlgHom.map_det, AlgHom.map_det, map_zero] at h1
      have e1 : ∀ s : TV x y z → ℂ, (aeval (R := ℂ) s).mapMatrix MA =
          Matrix.of fun i j => s (Sum.inl (i, j)) := by
        intro s; ext i j; simp [MA]
      have e2 : ∀ s : TV x y z → ℂ, (aeval (R := ℂ) s).mapMatrix MB =
          Matrix.of fun i j => s (Sum.inr (Sum.inl (i, j))) := by
        intro s; ext i j; simp [MB]
      have e3 : ∀ s : TV x y z → ℂ, (aeval (R := ℂ) s).mapMatrix MC =
          Matrix.of fun i j => s (Sum.inr (Sum.inr (i, j))) := by
        intro s; ext i j; simp [MC]
      rw [e1, e2, e3] at h1
      have o1 : (Matrix.of fun (i j : Fin x) => (Sum.elim (fun ij : Fin x × Fin x =>
        if ij.1 = ij.2 then (1 : ℂ) else 0) (Sum.elim (fun ij : Fin y × Fin y =>
        if ij.1 = ij.2 then (1 : ℂ) else 0) (fun ij : Fin z × Fin z =>
        if ij.1 = ij.2 then (1 : ℂ) else 0)) : TV x y z → ℂ) (Sum.inl (i, j))) = 1 := by
        ext i j; simp [Matrix.one_apply]
      have o2 : (Matrix.of fun (i j : Fin y) => (Sum.elim (fun ij : Fin x × Fin x =>
        if ij.1 = ij.2 then (1 : ℂ) else 0) (Sum.elim (fun ij : Fin y × Fin y =>
        if ij.1 = ij.2 then (1 : ℂ) else 0) (fun ij : Fin z × Fin z =>
        if ij.1 = ij.2 then (1 : ℂ) else 0)) : TV x y z → ℂ) (Sum.inr (Sum.inl (i, j)))) = 1 := by
        ext i j; simp [Matrix.one_apply]
      have o3 : (Matrix.of fun (i j : Fin z) => (Sum.elim (fun ij : Fin x × Fin x =>
        if ij.1 = ij.2 then (1 : ℂ) else 0) (Sum.elim (fun ij : Fin y × Fin y =>
        if ij.1 = ij.2 then (1 : ℂ) else 0) (fun ij : Fin z × Fin z =>
        if ij.1 = ij.2 then (1 : ℂ) else 0)) : TV x y z → ℂ) (Sum.inr (Sum.inr (i, j)))) = 1 := by
        ext i j; simp [Matrix.one_apply]
      rw [o1, o2, o3] at h1
      simp at h1
    have hPD : aeval (gpoly v) q * (MA.det * MB.det * MC.det) = 0 := by
      apply MvPolynomial.funext
      intro s
      rw [eval_eq_aeval', eval_eq_aeval', map_mul, map_zero]
      by_cases hs : aeval (R := ℂ) s (MA.det * MB.det * MC.det) = 0
      · rw [hs, mul_zero]
      · have e1 : (aeval (R := ℂ) s).mapMatrix MA =
            Matrix.of fun i j => s (Sum.inl (i, j)) := by
          ext i j; simp [MA]
        have e2 : (aeval (R := ℂ) s).mapMatrix MB =
            Matrix.of fun i j => s (Sum.inr (Sum.inl (i, j))) := by
          ext i j; simp [MB]
        have e3 : (aeval (R := ℂ) s).mapMatrix MC =
            Matrix.of fun i j => s (Sum.inr (Sum.inr (i, j))) := by
          ext i j; simp [MC]
        rw [map_mul, map_mul, AlgHom.map_det, AlgHom.map_det, AlgHom.map_det, e1, e2, e3] at hs
        have hA : IsUnit (Matrix.of fun (i j : Fin x) => s (Sum.inl (i, j))) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr
            (IsUnit.mk0 _ (by intro h; apply hs; rw [h]; simp))
        have hB : IsUnit (Matrix.of fun (i j : Fin y) => s (Sum.inr (Sum.inl (i, j)))) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr
            (IsUnit.mk0 _ (by intro h; apply hs; rw [h]; simp))
        have hC : IsUnit (Matrix.of fun (i j : Fin z) => s (Sum.inr (Sum.inr (i, j)))) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr
            (IsUnit.mk0 _ (by intro h; apply hs; rw [h]; simp))
        have h0 : aeval (R := ℂ) s (aeval (gpoly v) q) = 0 := by
          rw [aeval_aeval']
          apply hq
          refine ⟨hA.unit, hB.unit, hC.unit, ?_⟩
          intro i
          show aeval s (gpoly v i) = _
          rw [aeval_gpoly, hA.unit_spec, hB.unit_spec, hC.unit_spec]
          rfl
        rw [h0, zero_mul]
    exact (mul_eq_zero.mp hPD).resolve_right hD
  rw [hP, map_zero]

theorem ideal_eq {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z) :
    vanishingIdeal ℂ (zeroLocus ℂ (vanishingIdeal ℂ (orbit v)) ∩ tensorSubspace a b c) =
      RingHom.ker (aeval (R := ℂ) (fpoly a b c v)) := by
  ext p
  rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
  constructor
  · intro hp
    apply MvPolynomial.funext
    intro t
    rw [eval_eq_aeval', eval_eq_aeval', map_zero, aeval_aeval']
    apply hp
    refine ⟨?_, ?_⟩
    · rw [mem_zeroLocus_iff]
      intro q hq
      have key := orbit_dense v q hq (Sum.elim (fun ij : Fin x × Fin x =>
        if a ≤ ij.1.val then 0 else t (Sum.inl ij)) (Sum.elim (fun ij : Fin y × Fin y =>
        if b ≤ ij.1.val then 0 else t (Sum.inr (Sum.inl ij))) (fun ij : Fin z × Fin z =>
        if c ≤ ij.1.val then 0 else t (Sum.inr (Sum.inr ij)))))
      have hfun : (fun i => aeval t (fpoly a b c v i)) = fun i =>
          aeval (Sum.elim (fun ij : Fin x × Fin x =>
            if a ≤ ij.1.val then 0 else t (Sum.inl ij)) (Sum.elim (fun ij : Fin y × Fin y =>
            if b ≤ ij.1.val then 0 else t (Sum.inr (Sum.inl ij))) (fun ij : Fin z × Fin z =>
            if c ≤ ij.1.val then 0 else t (Sum.inr (Sum.inr ij))))) (gpoly v i) := by
        funext i
        rw [aeval_fpoly, aeval_gpoly]
        by_cases h : a ≤ i.1.val ∨ b ≤ i.2.1.val ∨ c ≤ i.2.2.val
        · rw [if_pos h]
          symm
          apply Finset.sum_eq_zero
          intro j _
          rcases h with h | h | h <;> simp [h]
        · rw [if_neg h]
          push Not at h
          apply Finset.sum_congr rfl
          intro j _
          simp [Nat.not_le.mpr h.1, Nat.not_le.mpr h.2.1, Nat.not_le.mpr h.2.2]
      rw [hfun]
      exact key
    · intro i hi
      show aeval t (fpoly a b c v i) = 0
      rw [aeval_fpoly, if_pos hi]
  · intro hp w hw
    obtain ⟨hw1, hw2⟩ := hw
    let p' : MvPolynomial (TensorIndex x y z) ℂ :=
      aeval (fun i : TensorIndex x y z =>
        if a ≤ i.1.val ∨ b ≤ i.2.1.val ∨ c ≤ i.2.2.val then (0 : MvPolynomial (TensorIndex x y z) ℂ)
        else X i) p
    have hp' : p' ∈ vanishingIdeal ℂ (orbit v) := by
      rw [mem_vanishingIdeal_iff]
      intro w' hw'
      obtain ⟨A, B, C', hABC⟩ := hw'
      have h1 := congrArg (aeval (R := ℂ) (Sum.elim (fun ij : Fin x × Fin x => A.val ij.1 ij.2)
        (Sum.elim (fun ij : Fin y × Fin y => B.val ij.1 ij.2)
          (fun ij : Fin z × Fin z => C'.val ij.1 ij.2)))) hp
      rw [map_zero, aeval_aeval'] at h1
      simp only [p']
      rw [aeval_aeval', ← h1]
      congr 2
      funext i
      rw [aeval_fpoly]
      by_cases h : a ≤ i.1.val ∨ b ≤ i.2.1.val ∨ c ≤ i.2.2.val
      · simp [h]
      · simp only [h, if_false, aeval_X]
        rw [hABC i]
        rfl
    have h2 := hw1 p' hp'
    simp only [p'] at h2
    rw [aeval_aeval'] at h2
    rw [← h2]
    congr 2
    funext i
    by_cases h : a ≤ i.1.val ∨ b ≤ i.2.1.val ∨ c ≤ i.2.2.val
    · simp [h, hw2 i h]
    · simp [h]

theorem dim_iff {x y z : ℕ} (a b c l : ℕ) (v : Tensor x y z) :
    ringKrullDim (MvPolynomial (TensorIndex x y z) ℂ ⧸ MvPolynomial.vanishingIdeal ℂ
        (MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (orbit v)) ∩
          tensorSubspace a b c)) ≤ ((l : ℕ∞) : WithBot ℕ∞) ↔
      ∀ (r : Fin (l + 1) → TensorIndex x y z) (t : TV x y z → ℂ)
        (W : Matrix (TV x y z) (Fin (l + 1)) ℂ),
        jdet (Matrix.of fun (i : Fin (l + 1)) (m : TV x y z) =>
          eval t (pderiv m (fpoly a b c v (r i)))) W = 0 := by
  rw [ideal_eq]
  have : (RingHom.ker (aeval (R := ℂ) (fpoly a b c v))).IsPrime := RingHom.ker_isPrime _
  have hgen : Algebra.adjoin ℂ (Set.range fun i : TensorIndex x y z =>
      (Ideal.Quotient.mk (RingHom.ker (aeval (R := ℂ) (fpoly a b c v))) (X i))) = ⊤ := by
    have h1 : (Set.range fun i : TensorIndex x y z =>
      (Ideal.Quotient.mk (RingHom.ker (aeval (R := ℂ) (fpoly a b c v))) (X i))) =
      (Ideal.Quotient.mkₐ ℂ (RingHom.ker (aeval (R := ℂ) (fpoly a b c v)))) ''
        (Set.range (X : TensorIndex x y z → MvPolynomial (TensorIndex x y z) ℂ)) := by
      rw [← Set.range_comp]
      rfl
    rw [h1, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top]
    exact (AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective ℂ _)
  rw [dim_le_iff ℂ _ _ hgen l]
  have hind : ∀ r : Fin (l + 1) → TensorIndex x y z,
      AlgebraicIndependent ℂ ((fun i : TensorIndex x y z =>
      (Ideal.Quotient.mk (RingHom.ker (aeval (R := ℂ) (fpoly a b c v))) (X i))) ∘ r) ↔
      AlgebraicIndependent ℂ (fun i => fpoly a b c v (r i)) := by
    intro r
    rw [← AlgHom.algebraicIndependent_iff (Ideal.kerLiftAlg (aeval (R := ℂ) (fpoly a b c v)))
      (Ideal.kerLiftAlg_injective _)]
    have : (Ideal.kerLiftAlg (aeval (R := ℂ) (fpoly a b c v))) ∘
        ((fun i : TensorIndex x y z =>
          (Ideal.Quotient.mk (RingHom.ker (aeval (R := ℂ) (fpoly a b c v))) (X i))) ∘ r) =
        fun i => fpoly a b c v (r i) := by
      funext i
      rw [Function.comp_apply, Function.comp_apply]
      exact (Ideal.kerLiftAlg_mk _ _).trans (aeval_X _ _)
    rw [this]
  constructor
  · intro h r t W
    by_contra hne
    exact h r ((hind r).mpr ((algIndep_iff_jac _).mpr ⟨t, W, hne⟩))
  · intro h r hr
    obtain ⟨t, W, hne⟩ := (algIndep_iff_jac _).mp ((hind r).mp hr)
    exact hne (h r t W)

noncomputable def qpoly {x y z : ℕ} (a b c l : ℕ) (r : Fin (l + 1) → TensorIndex x y z)
    (t : TV x y z → ℂ) (W : Matrix (TV x y z) (Fin (l + 1)) ℂ) :
    MvPolynomial (TensorIndex x y z) ℂ :=
  jdet (Matrix.of fun (i : Fin (l + 1)) (m : TV x y z) =>
      ∑ j : TensorIndex x y z, C (eval t (pderiv m (mono a b c (r i) j))) * X j) (W.map C)

theorem aeval_qpoly {x y z : ℕ} (a b c l : ℕ) (r : Fin (l + 1) → TensorIndex x y z)
    (t : TV x y z → ℂ) (W : Matrix (TV x y z) (Fin (l + 1)) ℂ) (v : Tensor x y z) :
    aeval v (qpoly a b c l r t W) =
      jdet (Matrix.of fun (i : Fin (l + 1)) (m : TV x y z) =>
          eval t (pderiv m (fpoly a b c v (r i)))) W := by
  rw [qpoly, jdet, jdet, AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_mul]
  congr 2
  · ext i m
    simp [fpoly, mul_comm]
  · ext i m
    simp

end Mo391091

theorem OMA.solution : type_of% @OMA.S_mo_391091.main := by
  intro x y z a b c l _ _ _
  refine ⟨Ideal.span (Set.range fun rtW : (Fin (l + 1) → OMA.S_mo_391091.TensorIndex x y z) ×
    (Mo391091.TV x y z → ℂ) × Matrix (Mo391091.TV x y z) (Fin (l + 1)) ℂ =>
      Mo391091.qpoly a b c l rtW.1 rtW.2.1 rtW.2.2), ?_⟩
  rw [MvPolynomial.zeroLocus_span]
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [Mo391091.dim_iff]
  constructor
  · intro h r t W
    rw [← Mo391091.aeval_qpoly]
    exact h _ ⟨(r, t, W), rfl⟩
  · rintro h p ⟨⟨r, t, W⟩, rfl⟩
    rw [Mo391091.aeval_qpoly]
    exact h r t W
