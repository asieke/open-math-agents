import OMAStatements.S_mo_455832

open Polynomial

namespace OMA.S_mo_455832

lemma memE {K : Type*} [Field K] (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (c : K) (hc : c ≠ 0) (a : Fin n → K) (ha : Function.Injective a) :
    (C c * ∏ j : Fin n, (X - C (a j))) ∈ E K n G := by
  set p : K[X] := C c * ∏ j : Fin n, (X - C (a j)) with hp
  have hp0 : p ≠ 0 := by
    rw [hp]
    exact mul_ne_zero (by simpa using hc) (Polynomial.monic_prod_of_monic _ _
      (fun j _ => monic_X_sub_C (a j))).ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, natDegree_C_mul hc, natDegree_finsetProd_X_sub_C_eq_card]
    simp
  · rw [hp]
    rw [mul_comm]
    exact (separable_prod_X_sub_C_iff.2 ha).mul_unit (isUnit_C.2 (Ne.isUnit hc))
  · have hmem : ∀ y : p.SplittingField, y ∈ p.rootSet p.SplittingField ↔ ∃ i, y = algebraMap K _ (a i) := by
      intro y
      rw [mem_rootSet]
      constructor
      · rintro ⟨-, hy⟩
        have h2 : aeval y p = algebraMap K _ c * ∏ j, (y - algebraMap K _ (a j)) := by
          simp [hp]
        rw [h2] at hy
        rcases mul_eq_zero.1 hy with h | h
        · exact absurd ((map_eq_zero _).1 h) hc
        · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
          exact ⟨i, (sub_eq_zero.1 hi)⟩
      · rintro ⟨i, rfl⟩
        refine ⟨hp0, ?_⟩
        have h2 : aeval (algebraMap K p.SplittingField (a i)) p = algebraMap K _ c *
            ∏ j, (algebraMap K p.SplittingField (a i) - algebraMap K _ (a j)) := by
          simp [hp]
        rw [h2]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _))
    refine ⟨Equiv.ofBijective (fun i => ⟨algebraMap K _ (a i), (hmem _).2 ⟨i, rfl⟩⟩) ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      apply ha
      apply (algebraMap K p.SplittingField).injective
      simpa using congrArg Subtype.val hij
    · rintro ⟨y, hy⟩
      obtain ⟨i, hi⟩ := (hmem y).1 hy
      exact ⟨i, Subtype.ext hi.symm⟩
    · intro σ
      refine ⟨1, one_mem _, fun i => ?_⟩
      exact σ.commutes (a i)

lemma multisetFin {L : Type*} [Field L] :
    ∀ (n : ℕ) (s : Multiset L), Multiset.card s = n →
      ∃ a : Fin n → L, (s.map (fun r => (X : L[X]) - C r)).prod = ∏ j : Fin n, (X - C (a j)) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    rw [Multiset.card_eq_zero] at hs
    subst hs
    exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    intro s hs
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card s)
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.card_cons] at hs
    obtain ⟨a, ha⟩ := ih t (by omega)
    refine ⟨Fin.cons b a, ?_⟩
    rw [Fin.prod_univ_succ]
    simp [ha]

noncomputable def Pm (K : Type*) [Field K] (n : ℕ) : (MvPolynomial (Fin (n + 1)) K)[X] :=
  C (MvPolynomial.X 0) * ∏ j : Fin n, (X - C (MvPolynomial.X j.succ))

noncomputable def Phi (K : Type*) [Field K] (n : ℕ) (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) K := (Pm K n).coeff i

lemma aeval_Phi {K L : Type*} [Field K] [CommRing L] [Algebra K L] (n : ℕ)
    (x : Fin (n + 1) → L) (i : Fin (n + 1)) :
    MvPolynomial.aeval x (Phi K n i) = (C (x 0) * ∏ j : Fin n, (X - C (x j.succ))).coeff i := by
  have h : (Pm K n).map (MvPolynomial.aeval x : MvPolynomial (Fin (n + 1)) K →ₐ[K] L).toRingHom
      = C (x 0) * ∏ j : Fin n, (X - C (x j.succ)) := by
    simp [Pm, Polynomial.map_mul, Polynomial.map_prod]
  rw [← h, coeff_map]
  rfl

lemma G_zero {K : Type*} [Field K] [Infinite K] (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (F : MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ p ∈ E K n G, MvPolynomial.eval (fun i : Fin (n + 1) => p.coeff (i : ℕ)) F = 0) :
    MvPolynomial.bind₁ (Phi K n) F = 0 := by
  set Gp := MvPolynomial.bind₁ (Phi K n) F with hGp
  set D : MvPolynomial (Fin (n + 1)) K :=
    ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
      (MvPolynomial.X p.1.succ - MvPolynomial.X p.2.succ) with hDdef
  have hD : D ≠ 0 := by
    rw [hDdef]
    refine Finset.prod_ne_zero_iff.2 (fun p hp => sub_ne_zero.2 (fun h => ?_))
    have h1 := (Fin.succ_injective _) (MvPolynomial.X_injective h)
    have h2 := (Finset.mem_filter.1 hp).2
    rw [h1] at h2
    exact lt_irrefl _ h2
  have hH : Gp * MvPolynomial.X 0 * D = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_mul, map_zero]
    by_cases h0 : x 0 = 0
    · simp [h0]
    by_cases hinj : Function.Injective (fun j : Fin n => x j.succ)
    · have hmem := memE n G (x 0) h0 _ hinj
      have h1 := hF _ hmem
      have h2 : MvPolynomial.eval x Gp = 0 := by
        have e : MvPolynomial.eval x Gp = MvPolynomial.aeval x Gp := rfl
        rw [e, hGp, MvPolynomial.aeval_bind₁]
        simp only [aeval_Phi]
        exact h1
      rw [h2]; simp
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hij, hne⟩ := hinj
      have : MvPolynomial.eval x D = 0 := by
        rw [hDdef, map_prod]
        rcases lt_or_gt_of_ne hne with h | h
        · refine Finset.prod_eq_zero (i := (i, j)) (by simp [h]) ?_
          simp [hij]
        · refine Finset.prod_eq_zero (i := (j, i)) (by simp [h]) ?_
          simp [hij]
      rw [this]; simp
  rcases mul_eq_zero.1 hH with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h (MvPolynomial.X_ne_zero _)
  · exact absurd h hD


end OMA.S_mo_455832

open OMA.S_mo_455832

theorem OMA.solution : type_of% @OMA.S_mo_455832.main := by
  intro K _ _ n G F hF
  have hG := G_zero n G F hF
  let L := AlgebraicClosure K
  have : Infinite L := Infinite.of_injective (algebraMap K L) (algebraMap K L).injective
  have key : ∀ v : Fin (n + 1) → L, v (Fin.last n) ≠ 0 →
      MvPolynomial.eval v (MvPolynomial.map (algebraMap K L) F) = 0 := by
    intro v hv
    set q : L[X] := ∑ i : Fin (n + 1), C (v i) * X ^ (i : ℕ) with hq
    have hcoeff : ∀ i : Fin (n + 1), q.coeff i = v i := by
      intro i
      simp [hq, finsetSum_coeff, Fin.val_inj]
    have hdeg : q.natDegree = n := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
        exact (natDegree_C_mul_X_pow_le _ _).trans (by have := i.2; omega)
      · have := hcoeff (Fin.last n)
        rw [Fin.val_last] at this
        rw [this]; exact hv
    have hlc : q.leadingCoeff = v (Fin.last n) := by
      rw [leadingCoeff, hdeg]
      exact hcoeff (Fin.last n)
    have hsp := IsAlgClosed.splits q
    have hcard := splits_iff_card_roots.mp hsp
    obtain ⟨a, ha⟩ := multisetFin n q.roots (by rw [hcard, hdeg])
    have hqe : q = C (v (Fin.last n)) * ∏ j : Fin n, (X - C (a j)) := by
      rw [← ha, ← hlc]
      exact hsp.eq_prod_roots
    set x : Fin (n + 1) → L := Fin.cons (v (Fin.last n)) a with hx
    have h2 : MvPolynomial.aeval x (MvPolynomial.bind₁ (Phi K n) F) = 0 := by rw [hG]; simp
    rw [MvPolynomial.aeval_bind₁] at h2
    simp only [aeval_Phi] at h2
    have h3 : (fun i : Fin (n + 1) =>
        (C (x 0) * ∏ j : Fin n, (X - C (x j.succ))).coeff (i : ℕ)) = v := by
      funext i
      have : (C (x 0) * ∏ j : Fin n, (X - C (x j.succ))) = q := by
        rw [hqe]; simp [hx]
      rw [this]; exact hcoeff i
    rw [h3] at h2
    rw [MvPolynomial.eval_map]
    exact h2
  have hz : MvPolynomial.map (algebraMap K L) F * MvPolynomial.X (Fin.last n) = 0 := by
    apply MvPolynomial.funext
    intro v
    by_cases hv : v (Fin.last n) = 0
    · simp [hv]
    · simp [key v hv]
  have hz2 : MvPolynomial.map (algebraMap K L) F = 0 := by
    rcases mul_eq_zero.1 hz with h | h
    · exact h
    · exact absurd h (MvPolynomial.X_ne_zero _)
  exact MvPolynomial.map_injective _ (algebraMap K L).injective (by rw [hz2]; simp)

