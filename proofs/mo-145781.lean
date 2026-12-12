import OMAStatements.S_mo_145781

/-!
Use the total length W of a sequence of short translations as a
normalization. On the line t ↦ (t/W)x each derivative costs at most
a factor M. This removes the growth constants and point dependence
from the translation operators. Compare their action on delta jets
to exact polynomial translation for the coefficient estimates.
-/
open OMA.S_mo_145781 Filter Set
open scoped ContDiff Topology

namespace SummationMatrix
noncomputable section
variable {M : ℕ → ℝ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma radius_nn (hp : ∀ j, 0 < M j) (k : ℕ) : 0 ≤ radius M k :=
  (div_pos (hp _) (mul_pos (by norm_num) (hp _))).le

private lemma reach_nn (hp : ∀ j, 0 < M j) (k l : ℕ) : 0 ≤ reach M k l :=
  Finset.sum_nonneg fun _ _ => radius_nn hp _

private lemma reach_succ (M : ℕ → ℝ) (k l : ℕ) :
    reach M k (l+1) = reach M (k+1) l + radius M k := by
  simp only [reach, Finset.sum_range_succ', Nat.add_zero, ← add_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show k+i+1 = k+1+i by omega]

private lemma prec_spec (hp : ∀ j, 0 < M j) (n : ℕ) :
    prec M n ≤ n ∧ (prec M n : ℝ) ≤ spanLen M n := by
  let s := (Finset.range (n+1)).filter fun k : ℕ => (k:ℝ) ≤ reach M k (n-k)
  have hz : 0 ∈ s := by simp [s, reach_nn hp]
  obtain ⟨i,hi,he⟩ := s.exists_mem_eq_sup ⟨0,hz⟩ id
  have he' : prec M n = i := he
  unfold spanLen
  rw [he']
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1),
    (Finset.mem_filter.mp hi).2⟩

private lemma prec_top (hp : ∀ j, 0 < M j) (hs : ¬ Summable fun j => M j / M (j+1)) :
    Tendsto (prec M) atTop atTop := by
  have hr : ¬ Summable (radius M) := by
    intro h
    apply hs
    apply (h.mul_left (4:ℝ)).congr
    intro i
    unfold radius
    ring
  apply tendsto_atTop.2
  intro k
  have ht : ¬ Summable (fun n => radius M (k+n)) := by
    simpa only [add_comm k] using (mt (summable_nat_add_iff k).mp hr)
  have ha : Tendsto (reach M k) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => radius_nn hp (k+i))).mp ht
  filter_upwards [eventually_ge_atTop k, (ha.comp (tendsto_sub_atTop_nat k)).eventually
    (eventually_ge_atTop (k : ℝ))] with n hn hl
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn),hl⟩)

private lemma shift_deriv (a : ℕ → F) (n j : ℕ) (hj : j < n) (u : ℝ) :
    HasDerivAt (fun v => shiftJet n v a j) (shiftJet n u a (j+1)) u := by
  let f (i : ℕ) (z : ℝ) := (z ^ i / (i.factorial : ℝ)) • a (j+i)
  let g (i : ℕ) (z : ℝ) := ((i : ℝ) * z ^ (i-1) / (i.factorial : ℝ)) • a (j+i)
  have h (i : ℕ) : HasDerivAt (f i) (g i u) u :=
    ((hasDerivAt_pow i u).div_const _).smul_const _
  have e (i : ℕ) : g (i+1) u =
      (u ^ i / (i.factorial : ℝ)) • a (j+1+i) := by
    unfold g
    rw [Nat.add_sub_cancel, show j+(i+1) = j+1+i by omega, Nat.factorial_succ]
    push_cast
    congr 1
    field_simp
  have hd := HasDerivAt.fun_sum (u := Finset.range (n-j)) (fun i _ => h i)
  have he : (∑ i ∈ Finset.range (n-j), g i u) = shiftJet n u a (j+1) := by
    rw [show n-j = n-(j+1)+1 by omega, Finset.sum_range_succ']
    simp only [e, show g 0 u = 0 by simp [g], add_zero]
    rfl
  rw [he] at hd
  exact hd

private lemma shift_zero (a : ℕ → F) (n j : ℕ) (hj : j < n) :
    shiftJet n 0 a j = a j := by
  rw [shiftJet, show n-j = n-(j+1)+1 by omega, Finset.sum_range_succ']
  simp

private def tol (M : ℕ → ℝ) (k j : ℕ) := (2:ℝ)^j * M j / 2^k

private lemma scale_bound (hp : ∀ j, 0 < M j)
    (hc : ∀ j, M (j+1) * M (j+1) ≤ M j * M (j+2))
    {j k : ℕ} (hj : j ≤ k) :
    tol M k (j+1) * radius M k ≤ tol M (k+1) j := by
  have step (i : ℕ) : M (i+1) / M i ≤ M (i+2) / M (i+1) :=
    (div_le_div_iff₀ (hp _) (hp _)).mpr ((hc i).trans_eq (mul_comm _ _))
  have h := (div_le_div_iff₀ (hp j) (hp k)).mp
    (monotone_nat_of_le_succ step hj)
  unfold tol radius
  rw [pow_succ, pow_succ]
  have hp' := hp (k+1)
  field_simp
  linarith

private lemma step_bound {G : ℕ → ℝ → F} {C W : ℝ} (hC : 0 < C) (hp : ∀ j, 0 < M j)
    (hc : ∀ j, M (j+1) * M (j+1) ≤ M j * M (j+2))
    (hd : ∀ j x, x ∈ Icc 0 W → HasDerivAt (G j) (G (j+1) x) x)
    (hb : ∀ j x, x ∈ Icc 0 W → ‖G j x‖ ≤ C * M j) {a : ℕ → F} {u : ℝ} {k : ℕ}
    (hu : 0 ≤ u) (hw : u + radius M k ≤ W)
    (ha : ∀ j ≤ k+1, ‖a j - G j u‖ ≤ C * tol M (k+1) j) :
    ∀ j ≤ k+1, ∀ h ∈ Icc 0 (radius M k),
      ‖shiftJet (k+1) h a j - G j (u+h)‖ ≤ C * tol M k j := by
  have hs (v) (hv : v ∈ Icc 0 (radius M k)) : u+v ∈ Icc 0 W :=
    ⟨add_nonneg hu hv.1, (add_le_add_right hv.2 u).trans hw⟩
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro h hh
    simp only [shiftJet, Nat.sub_self, Finset.range_zero, Finset.sum_empty, zero_sub, norm_neg]
    refine (hb _ _ (hs _ hh)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    unfold tol
    rw [pow_succ]
    have := hp (k+1)
    field_simp
    linarith
  | of_succ j hj ih =>
    intro h hh
    let e (i : ℕ) (v : ℝ) := shiftJet (k+1) v a i - G i (u+v)
    have hseg (v) (hv : v ∈ segment ℝ 0 h) : v ∈ Icc 0 (radius M k) := by
      rw [segment_eq_Icc hh.1] at hv
      exact ⟨hv.1,hv.2.trans hh.2⟩
    have hder (v) (hv : v ∈ segment ℝ 0 h) : HasDerivAt (e j) (e (j+1) v) v :=
      (shift_deriv _ _ _ hj v).sub ((hd j _ (hs _ (hseg _ hv))).comp_const_add u)
    have hdiff := (convex_segment (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (hder v hv).hasDerivWithinAt) (fun v hv => ih v (hseg _ hv))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hh.1] at hdiff
    have h0 : ‖e j 0‖ ≤ C * tol M (k+1) j := by
      simpa [e, shift_zero _ _ _ hj] using ha j (by omega)
    have ht : 0 ≤ C * tol M k (j+1) := by unfold tol; have := hp (j+1); positivity
    have hstep := hdiff.trans (mul_le_mul_of_nonneg_left hh.2 ht)
    rw [mul_assoc] at hstep
    have hstep' := hstep.trans (mul_le_mul_of_nonneg_left
      (scale_bound hp hc (j := j) (k := k) (by omega)) hC.le)
    refine (norm_le_norm_sub_add (e j h) (e j 0)).trans ((add_le_add hstep' h0).trans ?_)
    unfold tol
    rw [pow_succ]
    exact le_of_eq (by ring)

private lemma walk_bound {G : ℕ → ℝ → F} {C W : ℝ} (hC : 0 < C) (hp : ∀ j, 0 < M j)
    (hc : ∀ j, M (j+1) * M (j+1) ≤ M j * M (j+2))
    (hd : ∀ j x, x ∈ Icc 0 W → HasDerivAt (G j) (G (j+1) x) x)
    (hb : ∀ j x, x ∈ Icc 0 W → ‖G j x‖ ≤ C * M j)
    (k l : ℕ) (ht : reach M k l ≤ W) :
    ∀ j ≤ k, ‖walk M k (fun i => G i 0) l j - G j (reach M k l)‖ ≤ C * tol M k j := by
  induction l generalizing k with
  | zero =>
    intro j _
    simp only [walk, reach, Finset.range_zero, Finset.sum_empty, sub_self, norm_zero]
    unfold tol
    have := hp j
    positivity
  | succ l ih =>
    intro j hj
    rw [reach_succ] at ht ⊢
    exact step_bound hC hp hc hd hb (reach_nn hp _ _) ht
      (ih _ ((le_add_of_nonneg_right (radius_nn hp _)).trans ht))
      j (by omega) _ ⟨radius_nn hp _,le_rfl⟩

/-- The jet at t of t^j/j!. -/
private def ideal (j : ℕ) (t : ℝ) (p : ℕ) :=
  if p ≤ j then t^(j-p) / ((j-p).factorial:ℝ) else 0

private lemma ideal_nn (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (p : ℕ) :
    0 ≤ ideal j t p := by
  unfold ideal
  split <;> positivity

private lemma ideal_zero (j : ℕ) : ideal j 0 = basisJet j := by
  ext p
  rcases lt_trichotomy p j with h | h | h
  · simp [ideal, basisJet, h.ne, zero_pow (by omega : j-p ≠ 0)]
  · simp [ideal, basisJet, h]
  · simp [ideal, basisJet, h.ne', h.not_ge]

private lemma ideal_shift (n j : ℕ) (hn : j < n) (t h : ℝ) (p : ℕ) :
    shiftJet n h (ideal j t) p = ideal j (t+h) p := by
  unfold shiftJet
  by_cases hp : p ≤ j
  · rw [ideal, if_pos hp, add_comm t, add_pow, Finset.sum_div]
    let b i := (h ^ i / (i.factorial:ℝ)) • ideal j t (p+i)
    have cut : ∑ i ∈ Finset.range (j-p+1), b i = ∑ i ∈ Finset.range (n-p), b i := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hi
      rw [Finset.mem_range] at hi
      simp [b, ideal, show ¬p+i ≤ j by omega]
    change (∑ i ∈ Finset.range (n-p), b i) = _
    rw [← cut]
    apply Finset.sum_congr rfl
    intro i hi
    have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    unfold b
    rw [ideal, if_pos (by omega), smul_eq_mul, Nat.cast_choose ℝ hij,
      show j-(p+i) = j-p-i by omega]
    have hj : 0 < ((j-p).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    field_simp
  · rw [show ideal j (t+h) p = 0 by simp [ideal, hp]]
    apply Finset.sum_eq_zero
    intro i _
    simp [ideal, show ¬p+i ≤ j by omega]

private lemma walk_basis (hp : ∀ i, 0 < M i) (k j l : ℕ) :
    (∀ p, 0 ≤ walk M k (basisJet j) l p ∧
        walk M k (basisJet j) l p ≤ ideal j (reach M k l) p) ∧
    (j ≤ k → walk M k (basisJet j) l = ideal j (reach M k l)) := by
  induction l generalizing k with
  | zero =>
    simp only [walk, reach, Finset.range_zero, Finset.sum_empty, ideal_zero]
    exact ⟨fun p => ⟨by unfold basisJet; split <;> norm_num, le_rfl⟩,fun _ => trivial⟩
  | succ l ih =>
    obtain ⟨hb,he⟩ := ih (k+1)
    have hr := radius_nn hp k
    rw [reach_succ, walk]
    constructor
    · intro p
      rw [← ideal_shift (max j k + 1) j (by omega)]
      unfold shiftJet
      constructor
      · exact Finset.sum_nonneg fun i _ =>
          mul_nonneg (by positivity) (hb _).1
      · refine (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hb (p+i)).2
            (show 0 ≤ radius M k ^ i / (i.factorial : ℝ) by positivity)).trans ?_
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        intro i _ _
        exact mul_nonneg (by positivity) (ideal_nn _ (reach_nn hp _ _) _)
    · intro hj
      rw [he (by omega)]
      exact funext (ideal_shift _ _ (by omega) _ _)

private lemma weight_bounds (hp : ∀ i, 0 < M i) (n j : ℕ) :
    0 ≤ weight M n j ∧ weight M n j ≤ 1 / (j.factorial:ℝ) ∧
    (j ≤ prec M n → weight M n j = 1 / (j.factorial:ℝ)) := by
  obtain ⟨hk, hw⟩ := prec_spec hp n
  have hW : 0 ≤ spanLen M n := (Nat.cast_nonneg _).trans hw
  unfold weight
  split
  · obtain ⟨hb, he⟩ := walk_basis hp (prec M n) j (n - prec M n)
    have h : ideal j (spanLen M n) 0 = spanLen M n ^ j / (j.factorial:ℝ) := by simp [ideal]
    have hu := ((hb 0).2.trans_eq h)
    refine ⟨div_nonneg (hb 0).1 (by positivity), ?_, ?_⟩
    · apply (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ spanLen M n ^ j)).trans
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (div_self_le_one _) (by positivity)
    · intro hj
      rw [he hj, ← spanLen, h, div_right_comm]
      congr 1
      apply div_self
      by_cases hz : j = 0
      · simp [hz]
      have hW' : 0 < spanLen M n :=
        lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) hw
      positivity
  · exact ⟨le_rfl,by positivity, by omega⟩

private lemma walk_ext {a b : ℕ → F} (M : ℕ → ℝ) (k l : ℕ)
    (he : ∀ i ≤ k+l, a i = b i) (j : ℕ) (hj : j ≤ k) :
    walk M k a l j = walk M k b l j := by
  induction l generalizing k j with
  | zero => exact he _ hj
  | succ l ih =>
    rw [walk, walk, shiftJet, shiftJet]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [ih (k+1) (fun p hp => he p (by omega)) (j+i) (by omega)]

private lemma walk_linear (M : ℕ → ℝ) (k l : ℕ) (s : Finset ℕ)
    (a : ℕ → ℕ → ℝ) (b : ℕ → F) (j : ℕ) :
    walk M k (fun p => ∑ i ∈ s, a i p • b i) l j =
      ∑ i ∈ s, walk M k (a i) l j • b i := by
  induction l generalizing k j with
  | zero => rfl
  | succ l ih =>
    simp only [walk, shiftJet, ih, Finset.smul_sum, Finset.sum_smul, smul_smul, smul_eq_mul]
    rw [Finset.sum_comm]

private def along (f : E → F) (y : E) (j : ℕ) (t : ℝ) :=
  iteratedFDeriv ℝ j f (t • y) (fun _ => y)

private lemma along_deriv (f : E → F) (y : E) (j : ℕ) (t : ℝ)
    (hf : ContDiffAt ℝ ∞ f (t • y)) :
    HasDerivAt (along f y j) (along f y (j+1) t) t := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) (t • y) :=
    hf.differentiableAt_iteratedFDeriv (by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
  have hy : HasDerivAt (fun s : ℝ => s • y) y t := by
    simpa using (hasDerivAt_id' t).smul_const y
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) F (fun _ => y)
  unfold along
  rw [iteratedFDeriv_succ_apply_left]
  exact L.hasFDerivAt.comp_hasDerivAt t (hd.hasFDerivAt.comp_hasDerivAt t hy)

private lemma readout_eq (hp : ∀ j, 0 < M j) (f : E → F) (n : ℕ) (x : E) :
    readout f M n x =
      walk M (prec M n) (fun j => along f ((spanLen M n)⁻¹ • x) j 0) (n - prec M n) 0 := by
  let b j := ((spanLen M n)^j)⁻¹ • iteratedFDeriv ℝ j f 0 (fun _ => x)
  let s := Finset.range (n+1)
  have h (p : ℕ) (hp' : p ≤ prec M n + (n - prec M n)) :
      along f ((spanLen M n)⁻¹ • x) p 0 = ∑ i ∈ s, basisJet i p • b i := by
    have hp'' : p ∈ s := Finset.mem_range.mpr (by have := (prec_spec hp n).1; omega)
    rw [Finset.sum_eq_single_of_mem p hp'' (by
      intro i _ hi
      simp [basisJet, hi.symm])]
    rw [along, zero_smul, ContinuousMultilinearMap.map_smul_univ _
      (fun _ => (spanLen M n)⁻¹) (fun _ => x)]
    simp [b, basisJet]
  rw [walk_ext M _ _ h _ (Nat.zero_le _), walk_linear]
  apply Finset.sum_congr rfl
  intro i hi
  rw [weight, if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), div_eq_mul_inv, mul_smul]

private lemma approx (hp : ∀ j, 0 < M j)
    (hc : ∀ j, M (j+1) * M (j+1) ≤ M j * M (j+2))
    (f : E → F) (D C R : ℝ) (hD : 0 < D) (hC : 0 < C) (hR : 0 < R)
    (hd : ∀ x, ‖x‖ ≤ D → ContDiffAt ℝ ∞ f x)
    (hb : ∀ j x, ‖x‖ ≤ D → ‖iteratedFDeriv ℝ j f x‖ ≤ C * R^j * M j)
    (n : ℕ) (hn : R*D ≤ (prec M n : ℝ)) (x : E) (hx : ‖x‖ ≤ D) :
    ‖readout f M n x - f x‖ ≤ C * M 0 / 2^(prec M n) := by
  let W := spanLen M n
  let y := W⁻¹ • x
  have hw : R*D ≤ W := hn.trans (prec_spec hp n).2
  have hW : 0 < W := (mul_pos hR hD).trans_le hw
  have hy : W • y = x := smul_inv_smul₀ hW.ne' _
  have hy' : W * ‖y‖ ≤ D := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hW] using
      (show ‖W • y‖ ≤ D by rwa [hy])
  have hxy : R * ‖y‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ hW
    rw [mul_one, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hy' hR.le).trans hw
  have hin (t : ℝ) (ht : t ∈ Icc 0 W) : ‖t • y‖ ≤ D := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans hy'
  have hd' (j t) (ht : t ∈ Icc 0 W) :
      HasDerivAt (along f y j) (along f y (j+1) t) t :=
    along_deriv f y j t (hd _ (hin _ ht))
  have hb' (j t) (ht : t ∈ Icc 0 W) : ‖along f y j t‖ ≤ C * M j := by
    apply ((iteratedFDeriv ℝ j f (t • y)).le_opNorm (fun _ => y)).trans
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply (mul_le_mul_of_nonneg_right (hb j _ (hin _ ht)) (by positivity : 0 ≤ ‖y‖^j)).trans
    rw [show C * R^j * M j * ‖y‖^j = C * M j * (R * ‖y‖)^j by rw [mul_pow]; ring]
    exact mul_le_of_le_one_right (mul_pos hC (hp _)).le
      (pow_le_one₀ (by positivity) hxy)
  have h := walk_bound hC hp hc hd' hb' (prec M n) (n - prec M n) le_rfl 0 (Nat.zero_le _)
  have ht : along f y 0 (reach M (prec M n) (n - prec M n)) = f x := by
    rw [along, iteratedFDeriv_zero_apply]
    exact congrArg f hy
  rw [ht, tol, pow_zero, one_mul, ← mul_div_assoc] at h
  rw [readout_eq hp]
  exact h

end
end SummationMatrix

open SummationMatrix

theorem OMA.solution : type_of% @OMA.S_mo_145781.main := by
  intro M hp hc hs
  have ht := prec_top hp hs
  refine ⟨ht, weight_bounds hp, ?_⟩
  intro E F _ _ _ _ f D C R hD hC hR hd hb
  have h := approx hp hc f D C R hD hC hR hd hb
  refine ⟨h, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have he : Tendsto (fun n => C * M 0 / 2^(prec M n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt
      (show (1:ℝ) < 2 by norm_num)).comp ht)
  have hk : Tendsto (fun n => (prec M n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [hk.eventually (eventually_ge_atTop (R*D)), he.eventually
    (gt_mem_nhds hε)] with n hn hn' x hx
  rw [dist_comm, dist_eq_norm]
  exact (h n hn x (by simpa [Metric.mem_closedBall] using hx)).trans_lt hn'
