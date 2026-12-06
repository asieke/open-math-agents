import OMAStatements.S_mo_269516

open Polynomial OMA.S_mo_269516

lemma oma_aux (J : Ideal (AdjoinRoot P)) (hx : AdjoinRoot.of P X ∈ J)
    (hw : AdjoinRoot.root P ∈ J) (r : AdjoinRoot P) :
    ∃ a : ℂ, r - AdjoinRoot.of P (C a) ∈ J := by
  have hg : ∀ g : ℂ[X], ∃ a : ℂ, AdjoinRoot.of P g - AdjoinRoot.of P (C a) ∈ J := by
    intro g
    induction g using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      refine ⟨a + b, ?_⟩
      have := J.add_mem ha hb
      simpa [map_add, sub_add_sub_comm] using this
    | monomial n a =>
      induction n with
      | zero => exact ⟨a, by simp⟩
      | succ n ih =>
        obtain ⟨b, hb⟩ := ih
        refine ⟨0, ?_⟩
        have h1 := J.mul_mem_right (AdjoinRoot.of P X) hb
        have h2 : AdjoinRoot.of P (C b) * AdjoinRoot.of P X ∈ J := J.mul_mem_left _ hx
        have h3 := J.add_mem h1 h2
        have : AdjoinRoot.of P (monomial (n+1) a) - AdjoinRoot.of P (C 0)
            = (AdjoinRoot.of P (monomial n a) - AdjoinRoot.of P (C b)) * AdjoinRoot.of P X
              + AdjoinRoot.of P (C b) * AdjoinRoot.of P X := by
          rw [← monomial_mul_X]; simp only [map_mul, map_sub, map_zero, C_0]; ring
        rw [this]; exact h3
  induction r using AdjoinRoot.induction_on with
  | ih f =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      refine ⟨a + b, ?_⟩
      have := J.add_mem ha hb
      simpa [map_add, sub_add_sub_comm] using this
    | monomial n g =>
      induction n with
      | zero =>
        obtain ⟨a, ha⟩ := hg g
        refine ⟨a, ?_⟩
        simpa [AdjoinRoot.mk_C] using ha
      | succ n ih =>
        obtain ⟨b, hb⟩ := ih
        refine ⟨0, ?_⟩
        have h1 := J.mul_mem_right (AdjoinRoot.root P) hb
        have h2 : AdjoinRoot.of P (C b) * AdjoinRoot.root P ∈ J := J.mul_mem_left _ hw
        have h3 := J.add_mem h1 h2
        have : AdjoinRoot.mk P (monomial (n+1) g) - AdjoinRoot.of P (C 0)
            = (AdjoinRoot.mk P (monomial n g) - AdjoinRoot.of P (C b)) * AdjoinRoot.root P
              + AdjoinRoot.of P (C b) * AdjoinRoot.root P := by
          rw [← monomial_mul_X]
          have hX : AdjoinRoot.mk P (X : (ℂ[X])[X]) = AdjoinRoot.root P := rfl
          simp only [map_mul, map_sub, map_zero, C_0, hX]; ring
        rw [this]; exact h3

theorem OMA.solution : type_of% @OMA.S_mo_269516.main := by
  have hc : AdjoinRoot.of P (X ^ 2) = AdjoinRoot.of P X ^ 2 := by rw [map_pow]
  have hw2 : AdjoinRoot.root P ^ 2 = AdjoinRoot.of P X ^ 4 + AdjoinRoot.of P X := by
    have h := AdjoinRoot.mk_self (f := P)
    have h2 : AdjoinRoot.mk P P = AdjoinRoot.root P ^ 2 - AdjoinRoot.of P (X ^ 4 + X) := by
      simp [P, AdjoinRoot.mk_C]
    rw [h2, map_add, map_pow] at h
    linear_combination h
  have heq : Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} =
      Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, hc]
      have h1 : AdjoinRoot.root P ∈ Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} :=
        Ideal.subset_span (by simp)
      have h2 : AdjoinRoot.of P X ∈ Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} :=
        Ideal.subset_span (by simp)
      have : AdjoinRoot.of P X ^ 2 ∈ Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
        rw [pow_two]; exact Ideal.mul_mem_left _ _ h2
      exact Ideal.sub_mem _ h1 this
    · rw [Ideal.span_le]
      intro y hy
      have hy' : y = AdjoinRoot.of P X ∨ y = AdjoinRoot.root P := by simpa using hy
      have hxm : AdjoinRoot.of P X ∈ Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} := by
        have : AdjoinRoot.of P X = (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) *
            (AdjoinRoot.root P + AdjoinRoot.of P (X ^ 2)) := by
          rw [hc]; linear_combination (-1 : AdjoinRoot P) * hw2
        rw [this]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      rcases hy' with h | h
      · rw [h]; exact hxm
      · rw [h]
        have e := Ideal.add_mem (Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)})
          (Ideal.mem_span_singleton_self (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)))
          (Ideal.mul_mem_right (AdjoinRoot.of P X) _ hxm)
        have e2 : (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) +
            AdjoinRoot.of P X * AdjoinRoot.of P X = AdjoinRoot.root P := by
          rw [hc]; ring
        rwa [e2] at e
  refine ⟨?_, heq⟩
  have hP : (P).eval₂ (evalRingHom (0 : ℂ)) (0 : ℂ) = 0 := by
    simp only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eval₂_add]
    simp
  let φ : AdjoinRoot P →+* ℂ := AdjoinRoot.lift (evalRingHom (0 : ℂ)) 0 hP
  have hφx : φ (AdjoinRoot.of P X) = 0 := by simp [φ]
  have hφw : φ (AdjoinRoot.root P) = 0 := by simp [φ]
  have hφc : ∀ a : ℂ, φ (AdjoinRoot.of P (C a)) = a := by intro a; simp [φ]
  have hker : RingHom.ker φ = Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
    apply le_antisymm
    · intro r hr
      obtain ⟨a, ha⟩ := oma_aux (Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P})
        (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)) r
      have hr0 : φ r = 0 := hr
      have hJ : Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} ≤ RingHom.ker φ := by
        rw [Ideal.span_le]
        intro y hy
        have hy' : y = AdjoinRoot.of P X ∨ y = AdjoinRoot.root P := by simpa using hy
        rcases hy' with rfl | rfl
        · exact hφx
        · exact hφw
      have := hJ ha
      have h0 : φ (r - AdjoinRoot.of P (C a)) = 0 := this
      rw [map_sub, hr0, hφc] at h0
      have : a = 0 := by simpa using h0
      subst this
      simpa using ha
    · rw [Ideal.span_le]
      intro y hy
      have hy' : y = AdjoinRoot.of P X ∨ y = AdjoinRoot.root P := by simpa using hy
      rcases hy' with rfl | rfl
      · exact hφx
      · exact hφw
  have hprime : (Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)}).IsPrime := by
    rw [heq, ← hker]
    exact RingHom.ker_isPrime φ
  have hne : AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2) ≠ 0 := by
    intro h0
    have h1 : AdjoinRoot.mk P (X - C (X ^ 2)) = 0 := by
      have hX : AdjoinRoot.mk P (X : (ℂ[X])[X]) = AdjoinRoot.root P := rfl
      simpa [hX, AdjoinRoot.mk_C] using h0
    rw [AdjoinRoot.mk_eq_zero] at h1
    have hq : (X - C (X ^ 2) : (ℂ[X])[X]).natDegree = 1 := by
      rw [natDegree_sub_C]; simp
    have hne' : (X - C (X ^ 2) : (ℂ[X])[X]) ≠ 0 := by
      intro h
      rw [h] at hq
      simp at hq
    have hdeg := Polynomial.natDegree_le_of_dvd h1 hne'
    have hP2 : (P).natDegree = 2 := by
      simp only [P]
      rw [natDegree_sub_C]
      simp
    omega
  exact (Ideal.span_singleton_prime hne).mp hprime
