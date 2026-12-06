import OMAStatements.S_mo_116279

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix NNReal ENNReal

namespace MoPf
open OMA.S_mo_116279

noncomputable def Gm {k d : ℕ} (x : Fin k → Fin d → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of x * (Matrix.of x)ᵀ

lemma pe_eq {k d : ℕ} (i : Fin d) (j : Fin k) (x : Fin k → Fin d → ℝ) :
    pseudoEntry i j x = ∑ l, x l i * (Gm x)⁻¹ l j := by
  simp [pseudoEntry, Gm, Matrix.mul_apply]

lemma Gm_symm {k d : ℕ} (x : Fin k → Fin d → ℝ) : (Gm x)ᵀ = Gm x := by
  simp [Gm, Matrix.transpose_mul]

lemma Gm_apply {k d : ℕ} (x : Fin k → Fin d → ℝ) (a b : Fin k) :
    Gm x a b = ∑ c, x a c * x b c := by
  simp [Gm, Matrix.mul_apply]

lemma Ginv_symm {k d : ℕ} (x : Fin k → Fin d → ℝ) (a b : Fin k) :
    (Gm x)⁻¹ a b = (Gm x)⁻¹ b a := by
  have : ((Gm x)⁻¹)ᵀ = (Gm x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, Gm_symm]
  have h := congrFun (congrFun this b) a
  rw [Matrix.transpose_apply] at h
  exact h

lemma inv_mul_inv {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : A⁻¹ * A * A⁻¹ = A⁻¹ := by
  by_cases h : IsUnit A.det
  · rw [Matrix.nonsing_inv_mul _ h, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ h]; simp

lemma sum_sq_pe {k d : ℕ} (j : Fin k) (x : Fin k → Fin d → ℝ) :
    ∑ i, pseudoEntry i j x ^ 2 = (Gm x)⁻¹ j j := by
  have h := congrFun (congrFun (inv_mul_inv (Gm x)) j) j
  rw [← h]
  simp only [Matrix.mul_apply]
  simp_rw [pe_eq, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Gm_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Ginv_symm x j b]
  ring

-- row permutation
lemma Gm_row {k d : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin k → Fin d → ℝ) :
    Gm (fun l => x (σ l)) = (Gm x).submatrix σ σ := by
  ext a b; simp [Gm, Matrix.mul_apply]

lemma Ginv_row {k d : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin k → Fin d → ℝ) (a b : Fin k) :
    (Gm (fun l => x (σ l)))⁻¹ a b = (Gm x)⁻¹ (σ a) (σ b) := by
  rw [Gm_row, Matrix.inv_submatrix_equiv]; rfl

lemma pe_row {k d : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin d) (j : Fin k)
    (x : Fin k → Fin d → ℝ) : pseudoEntry i j (fun l => x (σ l)) = pseudoEntry i (σ j) x := by
  rw [pe_eq, pe_eq]
  simp_rw [Ginv_row]
  exact Equiv.sum_comp σ (fun l => x l i * (Gm x)⁻¹ l (σ j))

-- column permutation
lemma Gm_col {k d : ℕ} (τ : Equiv.Perm (Fin d)) (x : Fin k → Fin d → ℝ) :
    Gm (fun l c => x l (τ c)) = Gm x := by
  ext a b; simp only [Gm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  exact Equiv.sum_comp τ (fun c => x a c * x b c)

lemma pe_col {k d : ℕ} (τ : Equiv.Perm (Fin d)) (i : Fin d) (j : Fin k)
    (x : Fin k → Fin d → ℝ) : pseudoEntry i j (fun l c => x l (τ c)) = pseudoEntry (τ i) j x := by
  rw [pe_eq, pe_eq, Gm_col]

-- column sign flip
noncomputable def flp {k d : ℕ} (c : Fin d) (x : Fin k → Fin d → ℝ) : Fin k → Fin d → ℝ :=
  fun l c' => if c' = c then -x l c' else x l c'

lemma Gm_flp {k d : ℕ} (c : Fin d) (x : Fin k → Fin d → ℝ) : Gm (flp c x) = Gm x := by
  ext a b; simp only [Gm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, flp]
  refine Finset.sum_congr rfl fun c' _ => ?_
  split_ifs <;> ring

lemma pe_flp {k d : ℕ} (i : Fin d) (j : Fin k) (x : Fin k → Fin d → ℝ) :
    pseudoEntry i j (flp i x) = - pseudoEntry i j x := by
  rw [pe_eq, pe_eq, Gm_flp, ← Finset.sum_neg_distrib]
  simp [flp]

noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1
noncomputable abbrev gv (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d => γ

lemma abs_pi : ∀ d : ℕ, gv d ≪ (volume : Measure (Fin d → ℝ))
  | 0 => by
    rw [gv, volume_pi, Measure.pi_of_empty, Measure.pi_of_empty]
  | d + 1 => by
    have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => γ) 0
    have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => (volume : Measure ℝ)) 0
    rw [gv, ← (h1.symm _).map_eq, volume_pi, ← (h2.symm _).map_eq]
    refine Measure.AbsolutelyContinuous.map ?_ (MeasurableEquiv.measurable _)
    exact (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod (abs_pi d)

lemma submodule_null {d : ℕ} (s : Submodule ℝ (Fin d → ℝ)) (hs : s ≠ ⊤) :
    gv d (s : Set (Fin d → ℝ)) = 0 :=
  abs_pi d (Measure.addHaar_submodule volume s hs)

lemma mulVec_T {n d : ℕ} (y : Fin n → Fin d → ℝ) (g : Fin n → ℝ) :
    (Matrix.of y)ᵀ *ᵥ g = ∑ b, g b • y b := by
  ext c; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma Gm_mulVec {n d : ℕ} (y : Fin n → Fin d → ℝ) (g : Fin n → ℝ) :
    Gm y *ᵥ g = Matrix.of y *ᵥ ((Matrix.of y)ᵀ *ᵥ g) := by
  rw [Gm, Matrix.mulVec_mulVec]

lemma det_ne_zero_iff {n d : ℕ} (y : Fin n → Fin d → ℝ) :
    (Gm y).det ≠ 0 ↔ LinearIndependent ℝ y := by
  constructor
  · intro h
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    apply h
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨g, fun h0 => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hne; exact hi (congrFun h0 i)
    · rw [Gm_mulVec, mulVec_T, hg, Matrix.mulVec_zero]
  · intro h hdet
    rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
    obtain ⟨v, hv0, hv⟩ := hdet
    apply hv0
    have hq : v ⬝ᵥ (Gm y *ᵥ v) = 0 := by rw [hv]; simp
    rw [Gm_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_self_eq_zero, mulVec_T] at hq
    rw [Fintype.linearIndependent_iff] at h
    funext i
    exact h v hq i

lemma meas_det {n d : ℕ} : Measurable fun y : Fin n → Fin d → ℝ => (Gm y).det := by
  apply Continuous.measurable
  unfold Gm
  fun_prop

lemma pfs_symm {n : ℕ} {α : Type*} [MeasurableSpace α] (r : α) (y : Fin n → α) :
    (MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm (r, y) = Fin.cons r y := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']

lemma ae_det : ∀ n d : ℕ, n ≤ d →
    ∀ᵐ y ∂(Measure.pi fun _ : Fin n => gv d), (Gm y).det ≠ 0
  | 0, d, _ => by
    refine Filter.Eventually.of_forall fun y => ?_
    simp [Gm]
  | n + 1, d, hn => by
    have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gv d) 0
    rw [← (h1.symm _).map_eq, (MeasurableEquiv.measurableEmbedding _).ae_map_iff]
    have hms : MeasurableSet {z : (Fin d → ℝ) × (Fin n → Fin d → ℝ) |
        (Gm ((MeasurableEquiv.piFinSuccAbove (fun _ => Fin d → ℝ) 0).symm z)).det ≠ 0} :=
      (measurableSet_singleton (0:ℝ)).compl.preimage
        (meas_det.comp (MeasurableEquiv.measurable _))
    rw [Measure.ae_prod_iff_ae_ae hms, Measure.ae_ae_comm hms]
    filter_upwards [ae_det n d (by omega)] with y hy
    have hli := (det_ne_zero_iff y).mp hy
    have hsp : Submodule.span ℝ (Set.range y) ≠ ⊤ := by
      intro htop
      have := finrank_range_le_card (R := ℝ) y
      rw [Set.finrank, htop, finrank_top] at this
      simp at this; omega
    have hnull := submodule_null _ hsp
    rw [ae_iff]
    refine measure_mono_null (fun r hr => ?_) hnull
    simp only [Set.mem_ofPred_eq, not_not] at hr
    by_contra hmem
    refine (show _ ≠ (0:ℝ) from ?_) hr
    rw [det_ne_zero_iff]
    rw [pfs_symm]
    exact (linearIndependent_finCons).mpr ⟨hli, hmem⟩

lemma rot {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    (gv d).map (fun x => WithLp.ofLp (∑ a, x a • b a)) = gv d := by
  have h1 := map_pi_eq_stdGaussian (ι := Fin d)
  have h2 := stdGaussian_eq_map_pi_orthonormalBasis b
  have h3 : gv d = (stdGaussian (EuclideanSpace ℝ (Fin d))).map WithLp.ofLp := by
    rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, Measure.map_id']
  have hm : Measurable (fun x : Fin d → ℝ => ∑ a, x a • b a) := by fun_prop
  conv_rhs => rw [h3, h2, Measure.map_map (by fun_prop) hm]
  rfl

lemma marg {d m : ℕ} (p : Fin d → Prop) [DecidablePred p] (hS : Fintype.card {a // p a} = m)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g (∑ a ∈ Finset.univ.filter p, x a ^ 2) ∂gv d = ∫⁻ z, g (∑ b, z b ^ 2) ∂gv m := by
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin d => γ) p
  have hc := (measurePreserving_fst).comp hp
  have e : Fin m ≃ {a // p a} := (Fintype.equivFinOfCardEq hS).symm
  have hq := measurePreserving_piCongrLeft (fun _ : {a // p a} => γ) e
  have step1 : ∫⁻ x, g (∑ a ∈ Finset.univ.filter p, x a ^ 2) ∂gv d =
      ∫⁻ u, g (∑ a : {a // p a}, u a ^ 2) ∂(Measure.pi fun _ : {a // p a} => γ) := by
    rw [← hc.lintegral_comp (f := fun u : {a // p a} → ℝ => g (∑ a, u a ^ 2))
      (hg.comp (by fun_prop))]
    congr 1; funext x
    congr 1
    rw [Finset.sum_subtype (p := p) _ (fun a => by simp)]
    rfl
  rw [step1, ← hq.lintegral_comp (f := fun u : {a // p a} → ℝ => g (∑ a, u a ^ 2))
      (hg.comp (by fun_prop))]
  congr 1; funext z
  congr 1
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

lemma quad_law {d m : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hsym : Qᵀ = Q) (hid : Q * Q = Q)
    (htr : Q.trace = m) (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ r, h (r ⬝ᵥ (Q *ᵥ r)) ∂gv d = ∫⁻ z, h (∑ b, z b ^ 2) ∂gv m := by
  classical
  have hH : Q.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hsym]
  set b := hH.eigenvectorBasis
  set lam := hH.eigenvalues
  set v : Fin d → Fin d → ℝ := fun a => WithLp.ofLp (b a)
  have hv : ∀ a, Q *ᵥ v a = lam a • v a := fun a => hH.mulVec_eigenvectorBasis a
  have hvv : ∀ a a', v a ⬝ᵥ v a' = if a = a' then 1 else 0 := by
    intro a a'
    rw [← b.inner_eq_ite a a', EuclideanSpace.inner_eq_star_dotProduct]
    simp [v, dotProduct_comm]
  have hlam : ∀ a, lam a = 0 ∨ lam a = 1 := by
    intro a
    have hne : v a ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (b.orthonormal.ne_zero a)
    have h1 : Q *ᵥ (Q *ᵥ v a) = Q *ᵥ v a := by rw [Matrix.mulVec_mulVec, hid]
    rw [hv, Matrix.mulVec_smul, hv, smul_smul] at h1
    have h2 : lam a * lam a = lam a := smul_left_injective ℝ hne h1
    have : lam a * (lam a - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; exact h
    · right; linarith
  set S := Finset.univ.filter (fun a => lam a = 1)
  have hcard' : S.card = m := by
    have := hH.trace_eq_sum_eigenvalues
    rw [htr] at this
    have h2 : ∑ i, lam i = (S.card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases hlam a with h | h <;> simp [h]
    have h3 : (m : ℝ) = S.card := by rw [this, ← h2]; rfl
    exact_mod_cast h3.symm
  have hq : ∀ x : Fin d → ℝ, (WithLp.ofLp (∑ a, x a • b a)) ⬝ᵥ (Q *ᵥ WithLp.ofLp (∑ a, x a • b a))
      = ∑ a ∈ S, x a ^ 2 := by
    intro x
    have hr : WithLp.ofLp (∑ a, x a • b a) = ∑ a, x a • v a := by
      simp [v, WithLp.ofLp_sum]
    rw [hr, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, hv, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, hvv]
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases hlam a with h | h <;> simp [h, sq]
  have hcard : Fintype.card {a // lam a = 1} = m := by
    rw [Fintype.card_subtype]; exact hcard'
  have hmp : MeasurePreserving (fun x : Fin d → ℝ => WithLp.ofLp (∑ a, x a • b a)) (gv d) (gv d) :=
    ⟨by fun_prop, rot b⟩
  rw [← hmp.lintegral_comp (f := fun r => h (r ⬝ᵥ (Q *ᵥ r)))
    (hh.comp (Continuous.measurable (by fun_prop)))]
  simp_rw [hq]
  exact marg (fun a => lam a = 1) hcard h hh


lemma ae_r {n d : ℕ} (hn : n < d) (y : Fin n → Fin d → ℝ) (hy : (Gm y).det ≠ 0) :
    ∀ᵐ r ∂gv d, (Gm (Fin.cons r y : Fin (n+1) → Fin d → ℝ)).det ≠ 0 := by
  have hli := (det_ne_zero_iff y).mp hy
  have hsp : Submodule.span ℝ (Set.range y) ≠ ⊤ := by
    intro htop
    have := finrank_range_le_card (R := ℝ) y
    rw [Set.finrank, htop, finrank_top] at this
    simp at this; omega
  have hnull := submodule_null _ hsp
  rw [ae_iff]
  refine measure_mono_null (fun r hr => ?_) hnull
  simp only [Set.mem_ofPred_eq, not_not] at hr
  by_contra hmem
  refine (show _ ≠ (0:ℝ) from ?_) hr
  rw [det_ne_zero_iff]
  exact (linearIndependent_finCons).mpr ⟨hli, hmem⟩

noncomputable def Qm {n d : ℕ} (y : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (Matrix.of y)ᵀ * (Gm y)⁻¹ * Matrix.of y

lemma Qm_mulVec {n d : ℕ} (y : Fin n → Fin d → ℝ) (v : Fin d → ℝ) :
    Qm y *ᵥ v = v - (Matrix.of y)ᵀ *ᵥ ((Gm y)⁻¹ *ᵥ (Matrix.of y *ᵥ v)) := by
  simp [Qm, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma Ginv_T {n d : ℕ} (y : Fin n → Fin d → ℝ) : ((Gm y)⁻¹)ᵀ = (Gm y)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Gm_symm]

lemma Qm_symm {n d : ℕ} (y : Fin n → Fin d → ℝ) : (Qm y)ᵀ = Qm y := by
  simp [Qm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc, Ginv_T]

lemma Qm_idem {n d : ℕ} (y : Fin n → Fin d → ℝ) (hy : (Gm y).det ≠ 0) :
    Qm y * Qm y = Qm y := by
  have hu : (Gm y)⁻¹ * (Matrix.of y * (Matrix.of y)ᵀ) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy)
  set M := (Matrix.of y)ᵀ * (Gm y)⁻¹ * Matrix.of y with hM
  have hMM : M * M = M := by
    simp only [hM, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.of y) (Matrix.of y)ᵀ, ← Matrix.mul_assoc (Gm y)⁻¹, hu,
      Matrix.one_mul]
  simp only [Qm]
  rw [← hM, sub_mul, mul_sub, mul_sub, hMM, one_mul, mul_one, one_mul]
  abel

lemma Qm_trace {n d : ℕ} (hn : n ≤ d) (y : Fin n → Fin d → ℝ) (hy : (Gm y).det ≠ 0) :
    (Qm y).trace = ((d - n : ℕ) : ℝ) := by
  have hu : (Gm y)⁻¹ * (Matrix.of y * (Matrix.of y)ᵀ) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy)
  simp only [Qm, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hu, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_sub hn]

lemma schur {n d : ℕ} (r : Fin d → ℝ) (y : Fin n → Fin d → ℝ) (hY : (Gm y).det ≠ 0)
    (hG : (Gm (Fin.cons r y : Fin (n+1) → Fin d → ℝ)).det ≠ 0) :
    (Gm (Fin.cons r y : Fin (n+1) → Fin d → ℝ))⁻¹ 0 0 * (r ⬝ᵥ (Qm y *ᵥ r)) = 1 := by
  set x : Fin (n+1) → Fin d → ℝ := Fin.cons r y with hx
  set c : Fin (n+1) → ℝ := fun l => (Gm x)⁻¹ l 0 with hc
  set p := (Matrix.of x)ᵀ *ᵥ c with hpdef
  have hGc : Gm x *ᵥ c = Pi.single 0 1 := by
    have h1 := Matrix.mul_nonsing_inv (Gm x) (isUnit_iff_ne_zero.mpr hG)
    ext a
    have h := congrFun (congrFun h1 a) 0
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [Matrix.mulVec, dotProduct, hc, h, Pi.single_apply]
  have hRp : Matrix.of x *ᵥ p = Pi.single 0 1 := by rw [hpdef, ← Gm_mulVec, hGc]
  have hYp : Matrix.of y *ᵥ p = 0 := by
    ext a
    have := congrFun hRp a.succ
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hx, Fin.cons_succ,
      Pi.single_apply, Fin.succ_ne_zero, if_false] at this
    simpa [Matrix.mulVec, dotProduct] using this
  have hrp : r ⬝ᵥ p = 1 := by
    have := congrFun hRp 0
    simpa [Matrix.mulVec, dotProduct, hx] using this
  have hp : p = c 0 • r + (Matrix.of y)ᵀ *ᵥ (fun a => c a.succ) := by
    rw [hpdef, mulVec_T, mulVec_T, Fin.sum_univ_succ]
    simp [hx]
  have hQp : Qm y *ᵥ p = p := by rw [Qm_mulVec, hYp]; simp
  have hQY : ∀ w, Qm y *ᵥ ((Matrix.of y)ᵀ *ᵥ w) = 0 := by
    intro w
    rw [Qm_mulVec, ← Gm_mulVec, Matrix.mulVec_mulVec w (Gm y)⁻¹ (Gm y),
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hY), Matrix.one_mulVec, sub_self]
  have hp2 : p = c 0 • (Qm y *ᵥ r) := by
    conv_lhs => rw [← hQp]
    rw [hp, Matrix.mulVec_add, Matrix.mulVec_smul, hQY, add_zero]
  rw [hp2, dotProduct_smul, smul_eq_mul] at hrp
  exact hrp

lemma meas_Ginv {k d : ℕ} (a b : Fin k) : Measurable fun x : Fin k → Fin d → ℝ => (Gm x)⁻¹ a b := by
  have : (fun x : Fin k → Fin d → ℝ => (Gm x)⁻¹ a b) =
      fun x => (Gm x).det⁻¹ * (Gm x).adjugate a b := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [this]
  refine meas_det.inv.mul (Continuous.measurable ?_)
  unfold Gm
  fun_prop

lemma lawT0 {n d : ℕ} (hn : n < d) (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ x, h ((Gm x)⁻¹ 0 0) ∂(Measure.pi fun _ : Fin (n+1) => gv d) =
      ∫⁻ z, h (1 / ∑ b, z b ^ 2) ∂gv (d - n) := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gv d) 0
  have hm : Measurable fun x : Fin (n+1) → Fin d → ℝ => h ((Gm x)⁻¹ 0 0) :=
    hh.comp (meas_Ginv 0 0)
  rw [← (h1.symm _).map_eq, lintegral_map_equiv, lintegral_prod_symm
    (f := fun z => h ((Gm ((MeasurableEquiv.piFinSuccAbove (fun _ => Fin d → ℝ) 0).symm z))⁻¹ 0 0))
    (hm.comp (MeasurableEquiv.measurable _)).aemeasurable]
  have hconst : ∀ᵐ y ∂(Measure.pi fun _ : Fin n => gv d),
      ∫⁻ r, h ((Gm ((MeasurableEquiv.piFinSuccAbove (fun _ => Fin d → ℝ) 0).symm (r, y)))⁻¹ 0 0)
        ∂gv d = ∫⁻ z, h (1 / ∑ b, z b ^ 2) ∂gv (d - n) := by
    filter_upwards [ae_det n d hn.le] with y hy
    have e1 : ∫⁻ r, h ((Gm ((MeasurableEquiv.piFinSuccAbove (fun _ => Fin d → ℝ) 0).symm (r, y)))⁻¹ 0 0)
        ∂gv d = ∫⁻ r, h (1 / (r ⬝ᵥ (Qm y *ᵥ r))) ∂gv d := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_r hn y hy] with r hr
      rw [pfs_symm, eq_one_div_of_mul_eq_one_left (schur r y hy hr)]
    rw [e1]
    exact quad_law (Qm y) (Qm_symm y) (Qm_idem y hy) (Qm_trace hn.le y hy)
      (fun t => h (1 / t)) (hh.comp (measurable_const.div measurable_id))
  rw [lintegral_congr_ae hconst, lintegral_const, measure_univ, mul_one]

open Set
lemma gauss1 (t : ℝ) (ht : 0 ≤ t) :
    ∫ x, Real.exp (-(t * x ^ 2)) ∂γ = (1 + 2 * t) ^ (-(1:ℝ) / 2) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal_def, smul_eq_mul, NNReal.coe_one, sub_zero, mul_one]
  have : ∀ x : ℝ, (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp (-(t * x ^ 2)) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 + t) * x ^ 2) := by
    intro x; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [this]
  rw [integral_const_mul, integral_gaussian]
  have h1 : Real.pi / (1 / 2 + t) = (2 * Real.pi) / (1 + 2 * t) := by
    field_simp
  have hpi : 0 < 2 * Real.pi := by positivity
  have h2 : 0 < 1 + 2 * t := by linarith
  rw [h1, Real.sqrt_div hpi.le, Real.sqrt_eq_rpow (1 + 2 * t), neg_div,
    Real.rpow_neg h2.le]
  have h3 : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  field_simp

lemma gaussm (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∫ z, Real.exp (-(t * ∑ b, z b ^ 2)) ∂gv m = (1 + 2 * t) ^ (-(m:ℝ) / 2) := by
  have : ∀ z : Fin m → ℝ, Real.exp (-(t * ∑ b, z b ^ 2)) = ∏ b, Real.exp (-(t * z b ^ 2)) := by
    intro z; rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp_rw [this]
  rw [integral_fintype_prod_eq_prod (fun _ x => Real.exp (-(t * x ^ 2)))]
  simp_rw [gauss1 t ht]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
    ← Real.rpow_mul (by linarith)]
  ring_nf

lemma lgaussm (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-(t * ∑ b, z b ^ 2))) ∂gv m =
      ENNReal.ofReal ((1 + 2 * t) ^ (-(m:ℝ) / 2)) := by
  rw [← gaussm m t ht, ofReal_integral_eq_lintegral_ofReal]
  · refine Integrable.of_bound (C := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg ht (Finset.sum_nonneg fun b _ => sq_nonneg _)
  · exact Filter.Eventually.of_forall fun z => (Real.exp_pos _).le

lemma lap (s a : ℝ) (hs : 0 < s) (ha : 0 < a) :
    ENNReal.ofReal (a ^ (-s)) = ENNReal.ofReal (1 / Real.Gamma s) *
      ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (s - 1) * Real.exp (-(a * t))) := by
  have hI := Real.integral_rpow_mul_exp_neg_mul_Ioi hs ha
  have hG := Real.Gamma_pos_of_pos hs
  have hpos : 0 < (1 / a) ^ s * Real.Gamma s :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) hG
  have hint : IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-(a * t))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [hI]; exact hpos.ne')
  rw [← ofReal_integral_eq_lintegral_ofReal hint, hI, ← ENNReal.ofReal_mul (by positivity)]
  · congr 1
    rw [Real.div_rpow zero_le_one ha.le, Real.one_rpow, Real.rpow_neg ha.le]
    field_simp
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun t ht => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _)
        (Real.exp_pos _).le)

lemma ae_pos (m : ℕ) (hm : 1 ≤ m) : ∀ᵐ z ∂gv m, 0 < ∑ b, z b ^ 2 := by
  have h0 : γ {0} = 0 := gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.pi_eval_preimage_null (fun _ : Fin m => γ)
    (i := ⟨0, hm⟩) h0)
  intro z hz
  simp only [Set.mem_ofPred_eq, not_lt] at hz
  have hz2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (z b))).mp
    (le_antisymm hz (Finset.sum_nonneg fun b _ => sq_nonneg _)) ⟨0, hm⟩ (Finset.mem_univ _)
  simpa using hz2

lemma Phi (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (hs : 0 < s) :
    ∫⁻ z, ENNReal.ofReal ((∑ b, z b ^ 2) ^ (-s)) ∂gv m = ENNReal.ofReal (1 / Real.Gamma s) *
      ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (s - 1) * (1 + 2 * t) ^ (-(m:ℝ) / 2)) := by
  calc ∫⁻ z, ENNReal.ofReal ((∑ b, z b ^ 2) ^ (-s)) ∂gv m
      = ∫⁻ z, (ENNReal.ofReal (1 / Real.Gamma s) * ∫⁻ t in Ioi 0,
          ENNReal.ofReal (t ^ (s - 1) * Real.exp (-((∑ b, z b ^ 2) * t)))) ∂gv m :=
        lintegral_congr_ae ((ae_pos m hm).mono fun z hz => lap s _ hs hz)
    _ = ENNReal.ofReal (1 / Real.Gamma s) * ∫⁻ z, (∫⁻ t in Ioi 0,
          ENNReal.ofReal (t ^ (s - 1) * Real.exp (-((∑ b, z b ^ 2) * t)))) ∂gv m :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (1 / Real.Gamma s) * ∫⁻ t in Ioi 0, (∫⁻ z,
          ENNReal.ofReal (t ^ (s - 1) * Real.exp (-((∑ b, z b ^ 2) * t))) ∂gv m) := by
        rw [lintegral_lintegral_swap]
        exact Measurable.aemeasurable (by fun_prop)
    _ = _ := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        have ht0 : 0 ≤ t := le_of_lt ht
        simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht0 _)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [← lgaussm m t ht0]
        congr 1; funext z; congr 2; ring

lemma integ_C1 (m : ℕ) (hm : 3 ≤ m) :
    ∫ t in Ioi (0:ℝ), (1 + 2 * t) ^ (-(m:ℝ) / 2) = 1 / ((m:ℝ) - 2) := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  set F : ℝ → ℝ := fun t => -(1 / ((m:ℝ) - 2)) * (1 + 2 * t) ^ (1 - (m:ℝ) / 2) with hF
  have hderiv : ∀ x ∈ Ici (0:ℝ), HasDerivAt F ((1 + 2 * x) ^ (-(m:ℝ) / 2)) x := by
    intro x hx
    have hx0 : (0:ℝ) ≤ x := hx
    have h1 : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
    have h2 := (h1.rpow_const (p := 1 - (m:ℝ) / 2) (Or.inl (by positivity))).const_mul
      (-(1 / ((m:ℝ) - 2)))
    refine h2.congr_deriv ?_
    have hm2 : (m:ℝ) - 2 ≠ 0 := by linarith
    have : (1 - (m:ℝ) / 2 - 1) = -(m:ℝ) / 2 := by ring
    rw [this]
    field_simp
    ring
  have hlim : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => 1 + 2 * t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ _ (Filter.Tendsto.const_mul_atTop two_pos
        Filter.tendsto_id)
    have h2 := (tendsto_rpow_neg_atTop (y := (m:ℝ) / 2 - 1) (by linarith)).comp h1
    have h3 := h2.const_mul (-(1 / ((m:ℝ) - 2)))
    rw [mul_zero] at h3
    refine h3.congr fun t => ?_
    simp only [hF, Function.comp]
    congr 2; ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun x hx => Real.rpow_nonneg (by have := Set.mem_Ioi.mp hx; linarith) _) hlim]
  simp [hF]

lemma C1 (m : ℕ) (hm : 3 ≤ m) :
    ∫⁻ z, ENNReal.ofReal ((∑ b, z b ^ 2) ^ (-(1:ℝ))) ∂gv m = ENNReal.ofReal (1 / ((m:ℝ) - 2)) := by
  rw [Phi m (by omega) 1 one_pos, Real.Gamma_one, div_one, ENNReal.ofReal_one, one_mul]
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hI := integ_C1 m hm
  have hint : IntegrableOn (fun t : ℝ => (1 + 2 * t) ^ (-(m:ℝ) / 2)) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [hI]; exact (one_div_pos.mpr (by linarith)).ne')
  rw [← hI, ofReal_integral_eq_lintegral_ofReal hint]
  · refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun t ht => Real.rpow_nonneg (by have := Set.mem_Ioi.mp ht; linarith) _)

lemma C2 (m : ℕ) (hm : 1 ≤ m) :
    ∫⁻ z, ENNReal.ofReal ((∑ b, z b ^ 2) ^ (-((m:ℝ) / 2))) ∂gv m = ⊤ := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs : 0 < (m:ℝ) / 2 := by linarith
  rw [Phi m hm _ hs]
  have hG := Real.Gamma_pos_of_pos hs
  have hinf : ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (t⁻¹) = ⊤ := by
    by_contra hne
    apply not_integrableOn_Ioi_inv (a := (1:ℝ))
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact lt_top_iff_ne_top.mpr hne
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun t ht => inv_nonneg.mpr (by have := Set.mem_Ioi.mp ht; linarith))
  have hc : 0 < (3:ℝ) ^ (-((m:ℝ) / 2)) := Real.rpow_pos_of_pos (by norm_num) _
  have hlow : ENNReal.ofReal ((3:ℝ) ^ (-((m:ℝ) / 2))) * ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (t⁻¹) ≤
      ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ ((m:ℝ) / 2 - 1) * (1 + 2 * t) ^ (-(m:ℝ) / 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
    refine setLIntegral_mono (by fun_prop) (fun t ht => ?_)
    have ht1 : (1:ℝ) < t := ht
    have ht0 : (0:ℝ) < t := by linarith
    rw [← ENNReal.ofReal_mul hc.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (3 * t) ^ (-(m:ℝ) / 2) ≤ (1 + 2 * t) ^ (-(m:ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have e2 : (3 * t) ^ (-(m:ℝ) / 2) = (3:ℝ) ^ (-((m:ℝ) / 2)) * t ^ (-(m:ℝ) / 2) := by
      rw [Real.mul_rpow (by norm_num) ht0.le, neg_div]
    have e3 : t ^ ((m:ℝ) / 2 - 1) * t ^ (-(m:ℝ) / 2) = t⁻¹ := by
      rw [← Real.rpow_add ht0, ← Real.rpow_neg_one]; congr 1; ring
    calc (3:ℝ) ^ (-((m:ℝ) / 2)) * t⁻¹
        = t ^ ((m:ℝ) / 2 - 1) * (3 * t) ^ (-(m:ℝ) / 2) := by rw [e2, ← e3]; ring
      _ ≤ t ^ ((m:ℝ) / 2 - 1) * (1 + 2 * t) ^ (-(m:ℝ) / 2) :=
        mul_le_mul_of_nonneg_left e1 (Real.rpow_nonneg ht0.le _)
  rw [hinf, ENNReal.mul_top (by simpa using hc)] at hlow
  rw [top_le_iff.mp hlow]
  exact ENNReal.mul_top (by simpa using hG)

lemma C3 (m : ℕ) (hm : 2 ≤ m) :
    ∫⁻ z, ENNReal.ofReal ((∑ b, z b ^ 2) ^ (-((1:ℝ) / 2))) ∂gv m < ⊤ := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [Phi m (by omega) _ (by norm_num)]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hmeas : Measurable fun t : ℝ => t ^ ((1:ℝ) / 2 - 1) * (1 + 2 * t) ^ (-(m:ℝ) / 2) := by
    fun_prop
  refine Integrable.lintegral_lt_top ?_
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hg : IntegrableOn (fun t : ℝ => t ^ (-(1:ℝ) / 2)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1
    refine hg.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : (0:ℝ) < t := ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : (1 + 2 * t) ^ (-(m:ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    calc t ^ ((1:ℝ) / 2 - 1) * (1 + 2 * t) ^ (-(m:ℝ) / 2) ≤ t ^ ((1:ℝ) / 2 - 1) * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = t ^ (-(1:ℝ) / 2) := by rw [mul_one]; congr 1; ring
  · have hg : IntegrableOn (fun t : ℝ => t ^ (-(3:ℝ) / 2)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine hg.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht1 : (1:ℝ) < t := ht
    have ht0 : (0:ℝ) < t := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have e1 : (1 + 2 * t) ^ (-(m:ℝ) / 2) ≤ (1 + 2 * t) ^ (-(1:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have e2 : (1 + 2 * t) ^ (-(1:ℝ)) ≤ t ^ (-(1:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by norm_num)
    calc t ^ ((1:ℝ) / 2 - 1) * (1 + 2 * t) ^ (-(m:ℝ) / 2) ≤ t ^ ((1:ℝ) / 2 - 1) * t ^ (-(1:ℝ)) :=
          mul_le_mul_of_nonneg_left (e1.trans e2) (by positivity)
      _ = t ^ (-(3:ℝ) / 2) := by rw [← Real.rpow_add ht0]; congr 1; ring


lemma perm_mp {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] (σ : Equiv.Perm ι) :
    MeasurePreserving (fun x : ι → α => fun i => x (σ i)) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  convert measurePreserving_piCongrLeft (fun _ : ι => μ) σ.symm using 1
  funext x i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

lemma row_mp (k d : ℕ) (σ : Equiv.Perm (Fin k)) :
    MeasurePreserving (fun x : Fin k → Fin d → ℝ => fun l => x (σ l)) (matrixLaw k d)
      (matrixLaw k d) := perm_mp (gv d) σ

lemma col_mp (k d : ℕ) (τ : Equiv.Perm (Fin d)) :
    MeasurePreserving (fun x : Fin k → Fin d → ℝ => fun l c => x l (τ c)) (matrixLaw k d)
      (matrixLaw k d) :=
  measurePreserving_pi (fun _ => gv d) (fun _ => gv d) (fun _ => perm_mp γ τ)

lemma neg_mp : MeasurePreserving (fun t : ℝ => -t) γ γ :=
  ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩

lemma flp_mp (k d : ℕ) (c : Fin d) :
    MeasurePreserving (flp c : (Fin k → Fin d → ℝ) → (Fin k → Fin d → ℝ)) (matrixLaw k d)
      (matrixLaw k d) := by
  have hf : ∀ c' : Fin d, MeasurePreserving (fun t : ℝ => if c' = c then -t else t) γ γ := by
    intro c'
    by_cases h : c' = c
    · simpa [h] using neg_mp
    · simp only [h, if_false]; exact MeasurePreserving.id γ
  exact measurePreserving_pi (fun _ => gv d) (fun _ => gv d)
    (fun _ => measurePreserving_pi (fun _ => γ) (fun _ => γ) hf)

lemma meas_pe {k d : ℕ} (i : Fin d) (j : Fin k) :
    Measurable (pseudoEntry i j : (Fin k → Fin d → ℝ) → ℝ) := by
  have : (pseudoEntry i j : (Fin k → Fin d → ℝ) → ℝ) = fun x => ∑ l, x l i * (Gm x)⁻¹ l j :=
    funext (pe_eq i j)
  rw [this]
  exact Finset.measurable_sum _ fun l _ =>
    (by fun_prop : Measurable fun x : Fin k → Fin d → ℝ => x l i).mul (meas_Ginv l j)

lemma col_sym {k d : ℕ} (F : ℝ → ℝ≥0∞) (hF : Measurable F) (i i' : Fin d) (j : Fin k) :
    ∫⁻ x, F (pseudoEntry i j x) ∂matrixLaw k d = ∫⁻ x, F (pseudoEntry i' j x) ∂matrixLaw k d := by
  have h := (col_mp k d (Equiv.swap i i')).lintegral_comp
    (f := fun x => F (pseudoEntry i j x)) (hF.comp (meas_pe i j))
  rw [← h]
  congr 1; funext x
  simp only [pe_col, Equiv.swap_apply_left]

lemma sum_sym {k d : ℕ} (F : ℝ → ℝ≥0∞) (hF : Measurable F) (i : Fin d) (j : Fin k) :
    (d : ℝ≥0∞) * ∫⁻ x, F (pseudoEntry i j x) ∂matrixLaw k d =
      ∫⁻ x, ∑ i', F (pseudoEntry i' j x) ∂matrixLaw k d := by
  rw [lintegral_finsetSum Finset.univ (f := fun i' x => F (pseudoEntry i' j x))
    (fun i' _ => hF.comp (meas_pe i' j))]
  rw [Finset.sum_congr rfl (fun i' _ => (col_sym F hF i i' j).symm), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma lawT {n d : ℕ} (hn : n < d) (h : ℝ → ℝ≥0∞) (hh : Measurable h) (j : Fin (n+1)) :
    ∫⁻ x, h ((Gm x)⁻¹ j j) ∂matrixLaw (n+1) d = ∫⁻ z, h (1 / ∑ b, z b ^ 2) ∂gv (d - n) := by
  have e := lawT0 hn h hh
  change ∫⁻ x, h ((Gm x)⁻¹ 0 0) ∂matrixLaw (n+1) d = _ at e
  rw [← e]
  have hmp := row_mp (n+1) d (Equiv.swap 0 j)
  rw [← hmp.lintegral_comp (f := fun x => h ((Gm x)⁻¹ 0 0)) (hh.comp (meas_Ginv 0 0))]
  congr 1; funext x
  rw [Ginv_row]; simp

lemma inv_rpow' (a s : ℝ) (ha : 0 ≤ a) : (1 / a) ^ s = a ^ (-s) := by
  rw [Real.div_rpow zero_le_one ha, Real.one_rpow, Real.rpow_neg ha, one_div]

theorem main_aux (n d : ℕ) (hnd : n + 1 < d) (i : Fin d) (j : Fin (n+1)) :
    Measurable (pseudoEntry i j : (Fin (n+1) → Fin d → ℝ) → ℝ) ∧
    (∀ (m : ℝ) (v : ℝ≥0), (matrixLaw (n+1) d).map (pseudoEntry i j) ≠ gaussianReal m v) ∧
    Integrable (pseudoEntry i j) (matrixLaw (n+1) d) ∧
    (∫ R, pseudoEntry i j R ∂matrixLaw (n+1) d) = 0 ∧
    evariance (pseudoEntry i j) (matrixLaw (n+1) d) =
      if d = n + 1 + 1 then ⊤
      else ENNReal.ofReal (1 / ((d : ℝ) * (d - ((n + 1 : ℕ) : ℝ) - 1))) := by
  have hM : 2 ≤ d - n := by omega
  have hmeas := meas_pe (k := n+1) i j
  have hT := fun (h : ℝ → ℝ≥0∞) (hh : Measurable h) => lawT (n := n) (d := d) (by omega) h hh j
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by simp; omega
  have hdt : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  have hdpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  -- second moment
  have hsq : (d:ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (pseudoEntry i j x ^ 2) ∂matrixLaw (n+1) d =
      ∫⁻ z, ENNReal.ofReal ((∑ b, z b ^ 2) ^ (-(1:ℝ))) ∂gv (d - n) := by
    rw [sum_sym (fun t => ENNReal.ofReal (t ^ 2)) (by fun_prop) i j]
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun i' _ => sq_nonneg (pseudoEntry i' j _)),
      sum_sq_pe]
    rw [hT (fun t => ENNReal.ofReal t) ENNReal.measurable_ofReal]
    congr 1; funext z; congr 1; rw [Real.rpow_neg_one, one_div]
  -- integrability
  have hint : Integrable (pseudoEntry i j) (matrixLaw (n+1) d) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    show ∫⁻ a, ‖pseudoEntry i j a‖ₑ ∂matrixLaw (n+1) d < ⊤
    calc ∫⁻ a, ‖pseudoEntry i j a‖ₑ ∂matrixLaw (n+1) d
        ≤ ∫⁻ x, ENNReal.ofReal (√((Gm x)⁻¹ j j)) ∂matrixLaw (n+1) d := by
          refine lintegral_mono fun x => ?_
          rw [Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal (Real.abs_le_sqrt ?_)
          rw [← sum_sq_pe]
          exact Finset.single_le_sum (f := fun i' => pseudoEntry i' j x ^ 2)
            (fun i' _ => sq_nonneg _) (Finset.mem_univ i)
      _ = ∫⁻ z, ENNReal.ofReal (√(1 / ∑ b, z b ^ 2)) ∂gv (d - n) :=
          hT (fun t => ENNReal.ofReal (√t)) (by fun_prop)
      _ = ∫⁻ z, ENNReal.ofReal ((∑ b, z b ^ 2) ^ (-((1:ℝ) / 2))) ∂gv (d - n) := by
          congr 1; funext z; congr 1
          rw [Real.sqrt_eq_rpow, inv_rpow' _ _ (Finset.sum_nonneg fun b _ => sq_nonneg _)]
      _ < ⊤ := C3 _ hM
  -- mean zero
  have hmean : ∫ x, pseudoEntry i j x ∂matrixLaw (n+1) d = 0 := by
    have hmp := flp_mp (n+1) d i
    have h1 : ∫ x, pseudoEntry i j x ∂matrixLaw (n+1) d =
        ∫ x, pseudoEntry i j (flp i x) ∂matrixLaw (n+1) d := by
      conv_lhs => rw [← hmp.map_eq]
      rw [integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable]
    simp_rw [pe_flp, integral_neg] at h1
    linarith
  -- evariance as second moment
  have hev : evariance (pseudoEntry i j) (matrixLaw (n+1) d) =
      ∫⁻ x, ENNReal.ofReal (pseudoEntry i j x ^ 2) ∂matrixLaw (n+1) d := by
    unfold evariance
    rw [hmean]
    congr 1; funext x
    rw [sub_zero, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  refine ⟨hmeas, ?_, hint, hmean, ?_⟩
  · -- non-Gaussian
    intro m v heq
    set M := d - n with hMdef
    have hfin : ∫⁻ x, ENNReal.ofReal (|pseudoEntry i j x| ^ M) ∂matrixLaw (n+1) d < ⊤ := by
      have h1 : Integrable (fun y : ℝ => ‖id y‖ ^ M) (gaussianReal m v) :=
        (memLp_id_gaussianReal' (M : ℝ≥0∞) (by simp)).integrable_norm_pow (by omega)
      have h2 := h1.lintegral_lt_top
      rw [← heq, lintegral_map (by fun_prop) hmeas] at h2
      simpa [Real.norm_eq_abs] using h2
    have hinf : (d:ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (|pseudoEntry i j x| ^ M) ∂matrixLaw (n+1) d
        = ⊤ := by
      rw [sum_sym (fun t => ENNReal.ofReal (|t| ^ M)) (by fun_prop) i j]
      refine top_le_iff.mp ?_
      have hc : 0 < (d:ℝ) ^ (-((M:ℝ) / 2)) := Real.rpow_pos_of_pos hdpos _
      calc (⊤ : ℝ≥0∞)
          = ENNReal.ofReal ((d:ℝ) ^ (-((M:ℝ) / 2))) *
              ∫⁻ z, ENNReal.ofReal ((∑ b, z b ^ 2) ^ (-((M:ℝ) / 2))) ∂gv M := by
            rw [C2 M (by omega), ENNReal.mul_top (by simpa using hc)]
        _ = ENNReal.ofReal ((d:ℝ) ^ (-((M:ℝ) / 2))) *
              ∫⁻ x, ENNReal.ofReal (((Gm x)⁻¹ j j) ^ ((M:ℝ) / 2)) ∂matrixLaw (n+1) d := by
            rw [hT (fun t => ENNReal.ofReal (t ^ ((M:ℝ) / 2))) (by fun_prop)]
            congr 1; congr 1; funext z; congr 1
            rw [inv_rpow' _ _ (Finset.sum_nonneg fun b _ => sq_nonneg _)]
        _ = ∫⁻ x, ENNReal.ofReal ((d:ℝ) ^ (-((M:ℝ) / 2)) * ((Gm x)⁻¹ j j) ^ ((M:ℝ) / 2))
              ∂matrixLaw (n+1) d := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1; funext x
            rw [ENNReal.ofReal_mul hc.le]
        _ ≤ ∫⁻ x, ∑ i', ENNReal.ofReal (|pseudoEntry i' j x| ^ M) ∂matrixLaw (n+1) d := by
            refine lintegral_mono fun x => ?_
            obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ
              (fun i' => pseudoEntry i' j x ^ 2) ⟨i, Finset.mem_univ i⟩
            refine le_trans ?_ (Finset.single_le_sum
              (f := fun i' => ENNReal.ofReal (|pseudoEntry i' j x| ^ M))
              (fun _ _ => by simp) (Finset.mem_univ i0))
            refine ENNReal.ofReal_le_ofReal ?_
            set p := pseudoEntry i0 j x
            have hT0 : 0 ≤ (Gm x)⁻¹ j j := by
              rw [← sum_sq_pe]; exact Finset.sum_nonneg fun i' _ => sq_nonneg _
            have hTle : (Gm x)⁻¹ j j ≤ d * p ^ 2 := by
              rw [← sum_sq_pe]
              calc ∑ i', pseudoEntry i' j x ^ 2 ≤ ∑ _i' : Fin d, p ^ 2 :=
                    Finset.sum_le_sum fun i' _ => hi0 i' (Finset.mem_univ _)
                _ = d * p ^ 2 := by simp
            have hMnn : (0:ℝ) ≤ (M:ℝ) / 2 := by positivity
            calc (d:ℝ) ^ (-((M:ℝ) / 2)) * ((Gm x)⁻¹ j j) ^ ((M:ℝ) / 2)
                ≤ (d:ℝ) ^ (-((M:ℝ) / 2)) * ((d:ℝ) * p ^ 2) ^ ((M:ℝ) / 2) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT0 hTle hMnn) hc.le
              _ = (p ^ 2) ^ ((M:ℝ) / 2) := by
                  rw [Real.mul_rpow hdpos.le (sq_nonneg _), ← mul_assoc, Real.rpow_neg hdpos.le,
                    inv_mul_cancel₀ (Real.rpow_pos_of_pos hdpos _).ne', one_mul]
              _ = |p| ^ M := by
                  rw [← sq_abs, ← Real.rpow_natCast |p| 2, ← Real.rpow_mul (abs_nonneg _),
                    ← Real.rpow_natCast]
                  congr 1; push_cast; ring
    have := ENNReal.mul_lt_top (ENNReal.natCast_lt_top d) hfin
    rw [hinf] at this
    exact lt_irrefl _ this
  · rw [hev]
    split_ifs with hd
    · have hM2 : d - n = 2 := by omega
      rw [hM2] at hsq
      have h2 := C2 2 (by norm_num)
      have e2 : -(((2:ℕ):ℝ) / 2) = -1 := by norm_num
      rw [e2] at h2
      rw [h2] at hsq
      by_contra hne
      have := ENNReal.mul_lt_top (ENNReal.natCast_lt_top d) (lt_top_iff_ne_top.mpr hne)
      rw [hsq] at this
      exact lt_irrefl _ this
    · have hM3 : 3 ≤ d - n := by omega
      rw [C1 _ hM3] at hsq
      rw [ENNReal.eq_div_iff hd0 hdt |>.mpr hsq, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_div_of_pos hdpos]
      congr 1
      have hcast : ((d - n : ℕ) : ℝ) = (d:ℝ) - n := by
        rw [Nat.cast_sub (by omega)]
      rw [hcast]
      push_cast
      have h3 : (d:ℝ) - n - 2 ≠ 0 := by
        have : (n:ℝ) + 3 ≤ d := by exact_mod_cast (show n + 3 ≤ d by omega)
        linarith
      have h4 : (d:ℝ) - (n + 1) - 1 ≠ 0 := by
        have : (n:ℝ) + 3 ≤ d := by exact_mod_cast (show n + 3 ≤ d by omega)
        linarith
      field_simp
      ring

end MoPf

theorem OMA.solution : type_of% @OMA.S_mo_116279.main := by
  intro k d hk hkd
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact ⟨MoPf.ae_det (n+1) d hkd.le, fun i j => MoPf.main_aux n d hkd i j⟩
