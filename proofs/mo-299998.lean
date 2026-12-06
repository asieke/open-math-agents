import OMAStatements.S_mo_299998

namespace OMAProof299998

noncomputable def vecOf (K : Type) [Field K] (n : ℕ) (x : Σ i : Fin n, (Fin i.val → K)) : Fin n → K :=
  fun j => if h : j.val < x.1.val then x.2 ⟨j.val, h⟩ else if j = x.1 then 1 else 0

lemma vecOf_self (K : Type) [Field K] (n : ℕ) (x : Σ i : Fin n, (Fin i.val → K)) :
    vecOf K n x x.1 = 1 := by
  simp [vecOf]

lemma vecOf_gt (K : Type) [Field K] (n : ℕ) (x : Σ i : Fin n, (Fin i.val → K)) (j : Fin n)
    (hj : x.1.val < j.val) : vecOf K n x j = 0 := by
  have h1 : ¬ j.val < x.1.val := by omega
  have h2 : j ≠ x.1 := by intro h; subst h; omega
  simp [vecOf, h1, h2]

lemma vecOf_ne (K : Type) [Field K] (n : ℕ) (x : Σ i : Fin n, (Fin i.val → K)) :
    vecOf K n x ≠ 0 := by
  intro h
  have := congrFun h x.1
  rw [vecOf_self] at this
  simp at this

noncomputable def toProj (K : Type) [Field K] (n : ℕ) (x : Σ i : Fin n, (Fin i.val → K)) :
    Projectivization K (Fin n → K) :=
  Projectivization.mk K (vecOf K n x) (vecOf_ne K n x)

lemma toProj_inj (K : Type) [Field K] (n : ℕ) : Function.Injective (toProj K n) := by
  intro x y hxy
  rw [toProj, toProj, Projectivization.mk_eq_mk_iff'] at hxy
  obtain ⟨c, hc⟩ := hxy
  have key : x.1 = y.1 := by
    rcases lt_trichotomy x.1.val y.1.val with h | h | h
    · exfalso
      have := congrFun hc y.1
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [vecOf_self, vecOf_gt K n x y.1 h] at this
      simp at this
      subst this
      exact vecOf_ne K n x (by rw [← hc]; simp)
    · exact Fin.ext h
    · exfalso
      have := congrFun hc x.1
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [vecOf_self, vecOf_gt K n y x.1 h] at this
      simp at this
  obtain ⟨i, v⟩ := x
  obtain ⟨i', v'⟩ := y
  simp only at key
  subst key
  have hc1 : c = 1 := by
    have := congrFun hc i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have e := vecOf_self K n ⟨i, v⟩
    have e' := vecOf_self K n ⟨i, v'⟩
    simp only at e e'
    rw [e, e'] at this
    simpa using this
  subst hc1
  simp only [one_smul] at hc
  congr 1
  funext k
  have := congrFun hc ⟨k.val, by omega⟩
  simpa [vecOf] using this.symm

lemma toProj_surj (K : Type) [Field K] (n : ℕ) : Function.Surjective (toProj K n) := by
  intro p
  induction p using Projectivization.ind with
  | h u hu =>
  classical
  have hS : (Finset.univ.filter (fun j => u j ≠ 0)).Nonempty := by
    by_contra h
    apply hu
    funext j
    by_contra hj
    exact h ⟨j, by simpa using hj⟩
  set i := (Finset.univ.filter (fun j => u j ≠ 0)).max' hS with hi
  have hui : u i ≠ 0 := by
    have := Finset.max'_mem _ hS
    simpa using this
  have hgt : ∀ j : Fin n, i.val < j.val → u j = 0 := by
    intro j hj
    by_contra h
    have := Finset.le_max' (Finset.univ.filter (fun j => u j ≠ 0)) j (by simp [h])
    rw [← hi] at this
    exact absurd this (by simpa using hj)
  refine ⟨⟨i, fun k => u ⟨k.val, by omega⟩ / u i⟩, ?_⟩
  rw [toProj, Projectivization.mk_eq_mk_iff']
  refine ⟨(u i)⁻¹, ?_⟩
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, vecOf]
  by_cases h1 : j.val < i.val
  · simp [h1, div_eq_inv_mul]
  · by_cases h2 : j = i
    · subst h2; simp [hui]
    · have : i.val < j.val := by
        have : j.val ≠ i.val := fun h => h2 (Fin.ext h)
        omega
      simp [h1, h2, hgt j this]

end OMAProof299998

theorem OMA.solution : type_of% @OMA.S_mo_299998.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ n
    exact ⟨Equiv.ofBijective _ ⟨OMAProof299998.toProj_inj K n, OMAProof299998.toProj_surj K n⟩⟩
  · intro K _ _ n
    classical
    rw [← Nat.card_congr (Equiv.ofBijective _
      ⟨OMAProof299998.toProj_inj K n, OMAProof299998.toProj_surj K n⟩)]
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp
  · intro n
    simp [Finset.card_powersetCard]
