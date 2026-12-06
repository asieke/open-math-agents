import OMAStatements.S_mo_458470

theorem mo458470_perm_entry {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (hM : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) : M i j = M (σ i) (σ j) := by
  have h := congrFun (hM σ (Pi.single (σ j) 1)) i
  have e : (Pi.single (σ j) (1:k) : Fin n → k) ∘ σ = Pi.single j 1 := by
    funext l
    simp only [Function.comp, Pi.single_apply, σ.injective.eq_iff]
  rw [e] at h
  simpa [Matrix.mulVec_single] using h

theorem mo458470_decomp {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k) (e c : k)
    (hM : ∀ i j, M i j = e * (if i = j then 1 else 0) + c) (v : Fin n → k) :
    M.mulVec v = e • v + (c * ∑ j, v j) • (fun _ => (1:k)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, hM, add_mul, Finset.sum_add_distrib, mul_assoc,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_one, ← Finset.mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_458470.main := by
  intro k _ n hn hn0
  have key : ∀ M : Matrix (Fin n) (Fin n) k,
      (∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ) ↔
        ∃ a b : k, M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)) ∧
          ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v := by
    intro M
    constructor
    · intro hM
      have hp := mo458470_perm_entry M hM
      have hrow : ∀ i i' j, i ≠ j → i' ≠ j → M i j = M i' j := by
        intro i i' j h1 h2
        rw [hp (Equiv.swap i i') i j, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm]
      have hcol : ∀ i j j', j ≠ i → j' ≠ i → M i j = M i j' := by
        intro i j j' h1 h2
        rw [hp (Equiv.swap j j') i j, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm]
      have hsym : ∀ i j, M i j = M j i := by
        intro i j
        rw [hp (Equiv.swap i j) i j, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hgen : ∀ i j k l, i ≠ j → k ≠ l → M i j = M k l := by
        intro i j k l hij hkl
        by_cases hil : i = l
        · subst hil
          by_cases hkj : k = j
          · subst hkj; exact hsym _ _
          · rw [hrow i k j hij hkj, hcol k j i (Ne.symm hkj) (Ne.symm hkl)]
        · rw [hcol i j l (Ne.symm hij) (Ne.symm hil), hrow i k l hil hkl]
      let m0 : Fin n := ⟨0, by omega⟩
      let m1 : Fin n := ⟨1, by omega⟩
      have h01 : m0 ≠ m1 := by simp [m0, m1, Fin.ext_iff]
      have hdiag : ∀ i, M i i = M m0 m0 := by
        intro i
        rw [hp (Equiv.swap i m0) i i, Equiv.swap_apply_left]
      have hM' : ∀ i j, M i j = (M m0 m0 - M m0 m1) * (if i = j then 1 else 0) + M m0 m1 := by
        intro i j
        by_cases hij : i = j
        · subst hij; simp [hdiag]
        · simp [hij, hgen i j m0 m1 hij h01]
      refine ⟨(M m0 m0 - M m0 m1) + M m0 m1 * n, M m0 m0 - M m0 m1, ?_, ?_⟩
      · rw [mo458470_decomp M _ _ hM']
        funext i
        simp
      · intro v hv
        rw [mo458470_decomp M _ _ hM', hv]
        simp
    · rintro ⟨a, b, h1, h2⟩ σ v
      have gen : ∀ w : Fin n → k, M.mulVec w =
          b • w + ((a - b) * ((∑ i, w i) / n)) • (fun _ => (1:k)) := by
        intro w
        have hw : w = (w - ((∑ i, w i) / n) • (fun _ => (1:k))) +
            ((∑ i, w i) / n) • (fun _ => (1:k)) := by abel
        have hs : ∑ i, ((w - ((∑ i, w i) / n) • (fun _ => (1:k)) : Fin n → k)) i = 0 := by
          simp [Finset.sum_sub_distrib]
          field_simp
          ring
        conv_lhs => rw [hw]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, h2 _ hs, h1]
        funext i
        simp
        ring
      rw [gen, gen]
      have : ∑ i, (v ∘ σ) i = ∑ i, v i := Equiv.sum_comp σ v
      rw [this]
      funext i
      simp
  refine ⟨key, fun a b => ?_⟩
  let M : Matrix (Fin n) (Fin n) k :=
    fun i j => b * (if i = j then 1 else 0) + (a - b) / n
  have hM : ∀ i j, M i j = b * (if i = j then 1 else 0) + (a - b) / n :=
    fun _ _ => rfl
  have h1 : M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)) := by
    rw [mo458470_decomp M _ _ hM]
    funext i
    simp
    field_simp
    ring
  have h2 : ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v := by
    intro v hv
    rw [mo458470_decomp M _ _ hM, hv]
    simp
  exact ⟨M, (key M).2 ⟨a, b, h1, h2⟩, h1, h2⟩
