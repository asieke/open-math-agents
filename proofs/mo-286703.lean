import OMAStatements.S_mo_286703

/-!
Take the graphs of two diagonal operators on ℓ∞, in the ℓ¹ sum of two
copies of ℓ∞. Their diagonal entries are w(n) = 1/(n+1), and w(n)
interlaced with zeros. A permutation can match arbitrarily many leading
weights exactly. But the space with zeros admits ℓ∞ isometrically. In
the other direction, finitely many coordinate equations force a nonzero
vector on which the diagonal part is small, contradicting isometry.
-/

open OMA.S_mo_286703

namespace GraphNorm
noncomputable section

private abbrev E := SeqSpace

private def w (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private def v (n : ℕ) : ℝ := if n % 2 = 0 then w (n / 2) else 0

private lemma wpos (n : ℕ) : 0 < w n := by unfold w; positivity

private lemma dw (n : ℕ) : ‖w n‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (wpos _)]
  exact div_le_self zero_le_one (by simp)

private lemma dv (n : ℕ) : ‖v n‖ ≤ 1 := by
  unfold v
  split
  · exact dw _
  · simp

private lemma coord (x : E) (n : ℕ) : ‖x n‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by simp) x n

private def mult (a : ℕ → ℝ) (ha : ∀ n, ‖a n‖ ≤ 1) : E →L[ℝ] E :=
  let f : E →ₗ[ℝ] E := {
    toFun := fun x => ⟨fun n => a n * x n, memℓp_infty ⟨‖x‖, by
      rintro _ ⟨n, rfl⟩
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (ha n)).trans
        (coord x n))⟩⟩
    map_add' := fun x y => lp.ext (funext fun n => mul_add (a n) (x n) (y n))
    map_smul' := fun c x => lp.ext (funext fun n => mul_left_comm (a n) c (x n)) }
  f.mkContinuous 1 fun x => lp.norm_le_of_forall_le' _ fun n =>
    (norm_mul_le (a n) (x n)).trans (mul_le_mul (ha n) (coord x n) (norm_nonneg _) zero_le_one)

private lemma mult_apply {a : ℕ → ℝ} {ha : ∀ n, ‖a n‖ ≤ 1} (x : E) (n : ℕ) :
    mult a ha x n = a n * x n := rfl

private def graph (D : E →L[ℝ] E) : Submodule ℝ (WithLp 1 (E × E)) where
  carrier := {p | p.snd = D p.fst}
  zero_mem' := (map_zero D).symm
  add_mem' := by
    intro p q hp hq
    change p.snd + q.snd = D (p.fst + q.fst)
    rw [hp, hq, map_add]
  smul_mem' := by
    intro a p hp
    change a • p.snd = D (a • p.fst)
    rw [hp, map_smul]

private lemma complete (D : E →L[ℝ] E) : CompleteSpace (graph D) :=
  (isClosed_eq (WithLp.continuous_snd 1 E E)
    (D.continuous.comp (WithLp.continuous_fst 1 E E))).completeSpace_coe

private def pack (D : E →L[ℝ] E) : E ≃ₗ[ℝ] graph D where
  toFun x := ⟨WithLp.toLp 1 (x, D x), rfl⟩
  invFun p := p.val.fst
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    change WithLp.toLp 1 (p.val.fst, D p.val.fst) = p.val
    rw [← show p.val.snd = D p.val.fst from p.property]
    rfl
  map_add' x y := by
    apply Subtype.ext
    simp [map_add]
    rfl
  map_smul' c x := by
    apply Subtype.ext
    simp [map_smul]
    rfl

private lemma pack_norm (D : E →L[ℝ] E) (x : E) :
    ‖pack D x‖ = ‖x‖ + ‖D x‖ := WithLp.prod_norm_eq_of_L1 _

private lemma wtail {δ : ℝ} (hδ : 0 < δ) : ∃ k : ℕ, ∀ n, k ≤ n → w n ≤ δ := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨k, fun n hn => le_trans ?_ hk.le⟩
  unfold w
  gcongr

private lemma perm_head (k : ℕ) : ∃ e : Equiv.Perm ℕ, ∀ n < k, e n = 2*n := by
  induction k with
  | zero => exact ⟨Equiv.refl _, by simp⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e.trans (Equiv.swap (e k) (2*k)), ?_⟩
    intro n hn
    rw [Equiv.trans_apply]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl|hn'
    · exact Equiv.swap_apply_left _ _
    · rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne hn'.ne)
           (by rw [he n hn']; omega), he n hn']

private lemma near_weights {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : Equiv.Perm ℕ, ∀ n, ‖v (e n) - w n‖ ≤ δ := by
  obtain ⟨k, hk⟩ := wtail hδ
  obtain ⟨e, he⟩ := perm_head k
  refine ⟨e, fun n => ?_⟩
  by_cases hn : n < k
  · simpa [v, he n hn] using hδ.le
  have h1 := hk n (by omega)
  have h2 := wpos n
  have h3 : 0 ≤ v (e n) ∧ v (e n) ≤ δ := by
    unfold v
    split
    next hc =>
      have hnk : k ≤ e n / 2 := by
        by_contra! h
        have h' : e (e n / 2) = e n := by rw [he _ h]; omega
        have := e.injective h'
        omega
      exact ⟨(wpos _).le, hk _ hnk⟩
    next => exact ⟨le_rfl, hδ.le⟩
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private def shift (e : Equiv.Perm ℕ) : E →ₗ[ℝ] E where
  toFun x := ⟨fun n => x (e.symm n), memℓp_infty ⟨‖x‖, by
    rintro _ ⟨n, rfl⟩
    exact coord x _⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def perm (e : Equiv.Perm ℕ) : E ≃ₗ[ℝ] E where
  toLinearMap := shift e
  invFun := shift e.symm
  left_inv x := lp.ext (funext fun n => congrArg (fun m => x m) (e.symm_apply_apply n))
  right_inv x := lp.ext (funext fun n => congrArg (fun m => x m) (e.apply_symm_apply n))

private lemma perm_apply (e : Equiv.Perm ℕ) (x : E) (n : ℕ) :
    perm e x (e n) = x n := congrArg (fun m => x m) (e.symm_apply_apply n)

private lemma perm_norm (e : Equiv.Perm ℕ) (x : E) : ‖perm e x‖ = ‖x‖ := by
  apply le_antisymm (lp.norm_le_of_forall_le' _ (fun n => coord x (e.symm n)))
  exact lp.norm_le_of_forall_le' _ fun n =>
    (congrArg norm (perm_apply e x n)).symm.le.trans (coord (perm e x) (e n))

private lemma distortion {a b : ℕ → ℝ} {ha : ∀ n, ‖a n‖ ≤ 1} {hb : ∀ n, ‖b n‖ ≤ 1}
    {δ : ℝ} (hd : 0 < δ) {e : Equiv.Perm ℕ} (he : ∀ n, ‖b (e n) - a n‖ ≤ δ) (x : E) :
    ‖pack (mult b hb) (perm e x)‖ ≤ (1 + δ) * ‖pack (mult a ha) x‖ := by
  rw [pack_norm, pack_norm, perm_norm]
  have h : ‖mult b hb (perm e x)‖ ≤ ‖mult a ha x‖ + δ * ‖x‖ := by
    apply lp.norm_le_of_forall_le'
    intro m
    obtain ⟨n, rfl⟩ := e.surjective m
    rw [mult_apply, perm_apply]
    calc
      _ = ‖mult a ha x n + (b (e n) - a n) * x n‖ := by rw [mult_apply]; congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (coord _ _) ((norm_mul_le _ _).trans
        (mul_le_mul (he n) (coord x n) (norm_nonneg _) hd.le)))
  nlinarith [norm_nonneg (mult a ha x)]

private abbrev A := mult w dw
private abbrev B := mult v dv

private def unitVec : E := lp.single (E := fun _ : ℕ => ℝ) ⊤ 0 1

private lemma unit_norm : ‖unitVec‖ = 1 := by
  rw [unitVec, lp.norm_single (by simp), norm_one]

private lemma bm {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : X) (hx : 0 < ‖x‖)
    (h : ∀ δ : ℝ, 0 < δ → ∃ F : X ≃ₗ[ℝ] Y, (∀ y, ‖F y‖ ≤ (1 + δ) * ‖y‖) ∧
      ∀ z, ‖F.symm z‖ ≤ (1 + δ) * ‖z‖) : DistanceOne X Y := by
  constructor
  · intro T
    apply le_of_mul_le_mul_right _ hx
    calc
      1 * ‖x‖ = ‖T.symm (T x)‖ := by simp
      _ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T x‖ := T.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖T.symm.toContinuousLinearMap‖ * (‖T.toContinuousLinearMap‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (T.toContinuousLinearMap.le_opNorm _) T.symm.toContinuousLinearMap.opNorm_nonneg
      _ = _ := by ring
  · intro ε hε
    let δ := min 1 (ε / 4)
    have hd : 0 < δ := by unfold δ; positivity
    have hδ : (1 + δ) * (1 + δ) < 1 + ε := by
      have h1 : δ ≤ 1 := min_le_left _ _
      have h2 : δ ≤ ε / 4 := min_le_right _ _
      nlinarith
    obtain ⟨F, hF, hF'⟩ := h δ hd
    let T : X ≃L[ℝ] Y := {
      toLinearEquiv := F
      continuous_toFun := (F.toLinearMap.mkContinuous _ hF).continuous
      continuous_invFun := (F.symm.toLinearMap.mkContinuous _ hF').continuous }
    refine ⟨T, lt_of_le_of_lt ?_ hδ⟩
    exact mul_le_mul (T.toContinuousLinearMap.opNorm_le_bound (by positivity) hF)
      (T.symm.toContinuousLinearMap.opNorm_le_bound (by positivity) hF') T.symm.toContinuousLinearMap.opNorm_nonneg (by positivity)

private lemma dist_one : DistanceOne (graph A) (graph B) := by
  apply bm (pack A unitVec)
  · rw [pack_norm, unit_norm]
    positivity
  intro δ hd
  obtain ⟨e, he⟩ := near_weights hd
  let F := (pack A).symm.trans ((perm e).trans (pack B))
  have hF (x) : ‖F x‖ ≤ (1 + δ) * ‖x‖ := by
    obtain ⟨x, rfl⟩ := (pack A).surjective x
    simp only [F, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact distortion hd he x
  have he' (n) : ‖w (e.symm n) - v n‖ ≤ δ := by
    rw [norm_sub_rev]; simpa only [e.apply_symm_apply] using he (e.symm n)
  have hF' (x) : ‖F.symm x‖ ≤ (1 + δ) * ‖x‖ := by
    obtain ⟨x, rfl⟩ := (pack B).surjective x
    change ‖pack A ((perm e).symm ((pack B).symm (pack B x)))‖ ≤ _
    rw [LinearEquiv.symm_apply_apply]
    exact distortion hd he' x
  exact ⟨F, hF, hF'⟩

private def oddPart : E →ₗ[ℝ] E where
  toFun x := ⟨fun n => if n % 2 = 0 then 0 else x (n/2), memℓp_infty ⟨‖x‖, by
    rintro _ ⟨n, rfl⟩
    dsimp
    split
    · simp
    · exact coord x _⟩⟩
  map_add' x y := by
    apply lp.ext
    funext n
    simp only [lp.coeFn_add, Pi.add_apply]
    split <;> simp
  map_smul' c x := by
    apply lp.ext
    funext n
    simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
    split <;> simp

private lemma odd_eval (x : E) (n : ℕ) :
    oddPart x n = if n % 2 = 0 then 0 else x (n/2) := rfl

private lemma embed : Nonempty (E →ₗᵢ[ℝ] graph B) := by
  refine ⟨⟨(pack B).toLinearMap.comp oddPart, fun x => ?_⟩⟩
  change ‖pack B (oddPart x)‖ = _
  have hz : B (oddPart x) = 0 := by
    apply lp.ext
    funext n
    rw [mult_apply, odd_eval]
    unfold v
    split <;> simp
  rw [pack_norm, hz, norm_zero, add_zero]
  apply le_antisymm
  · apply lp.norm_le_of_forall_le'
    intro n
    rw [odd_eval]
    split
    · simp
    · exact coord x _
  · apply lp.norm_le_of_forall_le'
    intro n
    have h := coord (oddPart x) (2*n + 1)
    rw [odd_eval, if_neg (by omega), show (2*n+1)/2 = n by omega] at h
    exact h

/-- Inject a finite-dimensional space into the tail, keeping coordinate 0 zero. -/
private def block (k : ℕ) : (Fin (k+1) → ℝ) →ₗ[ℝ] E where
  toFun x := ⟨fun n => if n = 0 then 0 else x ⟨(n-1) % (k+1), Nat.mod_lt _ (by omega)⟩,
    memℓp_infty ⟨‖x‖, by
      rintro _ ⟨n, rfl⟩
      dsimp
      split
      · simp
      · exact norm_le_pi_norm x _⟩⟩
  map_add' x y := by
    apply lp.ext
    funext n
    simp only [lp.coeFn_add, Pi.add_apply]
    split <;> simp
  map_smul' c x := by
    apply lp.ext
    funext n
    simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
    split <;> simp

private lemma block_at {k : ℕ} (x : Fin (k+1) → ℝ) (n : Fin (k+1)) :
    block k x (n.val+1) = x n := by
  change (if n.val + 1 = 0 then 0 else x ⟨(n.val+1-1) % (k+1), _⟩) = _
  simp [Nat.mod_eq_of_lt n.isLt]

private lemma kernel_vector (k : ℕ) (F : E →ₗ[ℝ] E) :
    ∃ y : E, y 0 = 0 ∧ ‖y‖ = 1 ∧ ∀ i < k, F y i = 0 := by
  let Q : (Fin (k+1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) := {
    toFun := fun x i => F (block k x) i
    map_add' := by intros; funext; simp
    map_smul' := by intros; funext; simp }
  have hQ : Q.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  have hu : block k x ≠ 0 := by
    intro h
    apply hne
    funext i
    rw [← block_at x i, h]
    rfl
  refine ⟨‖block k x‖⁻¹ • block k x, ?_, ?_, ?_⟩
  · have hz : block k x 0 = 0 := rfl
    simp [hz]
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  · intro i hi
    have hz : F (block k x) i = 0 := congrFun (LinearMap.mem_ker.mp hx) ⟨i,hi⟩
    simp [hz]

private lemma test {y : E} (h0 : y 0 = 0) (hy : ‖y‖ = 1) :
    ‖unitVec + y‖ ≤ 1 ∧ ‖unitVec - y‖ ≤ 1 := by
  constructor
  · apply lp.norm_le_of_forall_le'
    intro n
    rw [lp.coeFn_add, Pi.add_apply]
    by_cases h : n = 0
    · rw [h, h0, add_zero]
      exact (coord _ _).trans_eq unit_norm
    · rw [unitVec, lp.single_apply_ne _ _ _ h, zero_add]
      exact (coord _ _).trans_eq hy
  · apply lp.norm_le_of_forall_le'
    intro n
    rw [lp.coeFn_sub, Pi.sub_apply]
    by_cases h : n = 0
    · rw [h, h0, sub_zero]
      exact (coord _ _).trans_eq unit_norm
    · rw [unitVec, lp.single_apply_ne _ _ _ h, zero_sub, norm_neg]
      exact (coord _ _).trans_eq hy

private lemma split_estimate (x y : E) : 2 * ‖x‖ ≤ ‖x + y‖ + ‖x - y‖ := by
  have h := norm_add_le (x+y) (x-y)
  rw [show x + y + (x - y) = (2 : ℝ) • x by rw [two_smul]; abel, norm_smul] at h
  simpa using h

private lemma obstruction (F : E →ₗ[ℝ] E)
    (h : ∀ x, ‖F x‖ + ‖A (F x)‖ = ‖x‖) : False := by
  have hc : 0 < ‖A (F unitVec)‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hf : F unitVec = 0 := by
      apply lp.ext
      funext n
      apply (mul_eq_zero.mp (show w n * F unitVec n = 0 from
        congrArg (fun x : E => x n) hz)).resolve_left (wpos n).ne'
    have hv := h unitVec
    rw [unit_norm, hz, hf, norm_zero, add_zero] at hv
    exact zero_ne_one hv
  obtain ⟨k, hk⟩ := wtail (half_pos hc)
  obtain ⟨y, h0, hy, hker⟩ := kernel_vector k F
  obtain ⟨hp, hm⟩ := test h0 hy
  rw [← h, map_add, map_add] at hp
  rw [← h, map_sub, map_sub] at hm
  have h1 := split_estimate (F y) (F unitVec)
  rw [add_comm (F y), norm_sub_rev] at h1
  have h2 := split_estimate (A (F unitVec)) (A (F y))
  have h3 := h y
  rw [hy] at h3
  have h4 : ‖A (F y)‖ ≤ ‖A (F unitVec)‖ / 2 := by
    apply lp.norm_le_of_forall_le'
    intro n
    rw [mult_apply]
    by_cases hn : n < k
    · rw [hker n hn, mul_zero, norm_zero]
      exact (half_pos hc).le
    · have hu : ‖F y‖ ≤ 1 := by linarith [norm_nonneg (A (F y))]
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (wpos _)]
      exact (mul_le_of_le_one_right (wpos _).le ((coord (F y) n).trans hu)).trans
        (hk _ (by omega))
  linarith

private lemma no_embed : ¬ Nonempty (E →ₗᵢ[ℝ] graph A) := by
  rintro ⟨f⟩
  let F := (pack A).symm.toLinearMap.comp f.toLinearMap
  apply obstruction F
  intro x
  rw [← pack_norm]
  change ‖pack A ((pack A).symm (f x))‖ = _
  rw [LinearEquiv.apply_symm_apply, f.norm_map]

end
end GraphNorm

open GraphNorm

theorem OMA.solution : type_of% @OMA.S_mo_286703.main := by
  refine ⟨graph A, graph B, inferInstance, inferInstance, complete A,
    inferInstance, inferInstance, complete B, dist_one, embed, no_embed, ?_⟩
  rintro ⟨e⟩
  obtain ⟨i⟩ := embed
  exact no_embed ⟨e.symm.toLinearIsometry.comp i⟩
