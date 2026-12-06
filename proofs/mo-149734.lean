import OMAStatements.S_mo_149734

open OMA.S_mo_149734 LaurentPolynomial

namespace OMA.W149734

lemma coeff_T1_mul (a : L) (k : ℤ) : (T 1 * a).coeff k = a.coeff (k - 1) := by
  have h := AddMonoidAlgebra.coeff_single_mul_apply a (1 : ℚ) (1 : ℤ) k
  rw [one_mul] at h
  rw [show (T 1 : L) = AddMonoidAlgebra.single 1 1 from rfl, h]
  congr 1
  ring

lemma coeff_mono (x : ℚ) (n k : ℤ) :
    (AddMonoidAlgebra.single n x : L).coeff k = if n = k then x else 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma coeff_sub' (x y : L) (k : ℤ) : (x - y).coeff k = x.coeff k - y.coeff k := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

lemma exists_incl : ∃ i : Sec 1 →ₗ[L] Sec 2, ∀ a, i a = ![a 0, T 1 * a 0] :=
  ⟨{ toFun := fun a => ![a 0, T 1 * a 0]
     map_add' := by
       intro a b
       funext j
       fin_cases j <;> simp [mul_add]
     map_smul' := by
       intro c a
       funext j
       fin_cases j <;> simp [mul_left_comm] }, fun _ => rfl⟩

lemma exists_quot : ∃ p : Sec 2 →ₗ[L] Sec 1, ∀ b, p b = ![T 1 * b 0 - b 1] :=
  ⟨{ toFun := fun b => ![T 1 * b 0 - b 1]
     map_add' := by
       intro a b
       funext j
       fin_cases j
       simp
       ring
     map_smul' := by
       intro c a
       funext j
       fin_cases j
       simp
       ring }, fun _ => rfl⟩

lemma split (a : L) : ∃ b c : L, (∀ k : ℤ, k < 0 → b.coeff k = 0) ∧
    (∀ k : ℤ, -1 < k → c.coeff k = 0) ∧ a = b + c := by
  refine ⟨.ofCoeff (a.coeff.filter (fun k => 0 ≤ k)),
    .ofCoeff (a.coeff.filter (fun k => ¬ 0 ≤ k)), ?_, ?_, ?_⟩
  · intro k hk
    simp [Finsupp.filter_apply]
    intro h
    omega
  · intro k hk
    simp [Finsupp.filter_apply]
    intro h
    omega
  · apply LaurentPolynomial.ext
    intro k
    simp [Finsupp.filter_apply]
    by_cases h : 0 ≤ k <;> simp [h]

lemma reg_of {r : ℕ} (d : Fin r → ℤ) (m : ℤ) (h : ∀ j, d j + (m - 1) = -1) : reg d m := by
  intro a
  choose b c hb hc habc using fun j => split (a j)
  refine ⟨b, c, ?_, ?_, ?_⟩
  · intro j k hk
    exact hb j k (by simpa using hk)
  · intro j k hk
    have hk' : d j + (m - 1) < k := by simpa using hk
    exact hc j k (by rw [h j] at hk'; exact hk')
  · funext j
    simpa using habc j

lemma ses (i : Sec 1 →ₗ[L] Sec 2) (p : Sec 2 →ₗ[L] Sec 1)
    (hi : ∀ a, i a = ![a 0, T 1 * a 0]) (hp : ∀ b, p b = ![T 1 * b 0 - b 1]) :
    SES ![-2] ![-1, -1] ![0] i p := by
  intro t v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha j k hk
    rw [hi]
    cases v
    · have hk' : k < 0 := by simpa using hk
      fin_cases j
      · exact ha 0 k (by simpa using hk')
      · have := ha 0 (k - 1) (by simp; omega)
        show (T 1 * a 0).coeff k = 0
        rw [coeff_T1_mul]
        exact this
    · fin_cases j
      · have hk' : -1 + t < k := by simpa using hk
        exact ha 0 k (by simp; omega)
      · have hk' : -1 + t < k := by simpa using hk
        have := ha 0 (k - 1) (by simp; omega)
        show (T 1 * a 0).coeff k = 0
        rw [coeff_T1_mul]
        exact this
  · intro b hb j k hk
    rw [hp]
    fin_cases j
    cases v
    · have hk' : k < 0 := by simpa using hk
      have h0 := hb 0 (k - 1) (by simp; omega)
      have h1 := hb 1 k (by simpa using hk')
      show (T 1 * b 0 - b 1).coeff k = 0
      rw [coeff_sub', coeff_T1_mul, h0, h1, sub_zero]
    · have hk' : t < k := by simpa using hk
      have h0 := hb 0 (k - 1) (by simp; omega)
      have h1 := hb 1 k (by simp; omega)
      show (T 1 * b 0 - b 1).coeff k = 0
      rw [coeff_sub', coeff_T1_mul, h0, h1, sub_zero]
  · intro a a' h
    rw [hi, hi] at h
    funext j
    fin_cases j
    simpa using congrFun h 0
  · intro b hb
    constructor
    · intro hpb
      rw [hp] at hpb
      have h0 : T 1 * b 0 - b 1 = 0 := by simpa using congrFun hpb 0
      have h1 : b 1 = T 1 * b 0 := (sub_eq_zero.mp h0).symm
      refine ⟨![b 0], ?_, ?_⟩
      · intro j k hk
        fin_cases j
        cases v
        · have hk' : k < 0 := by simpa using hk
          exact hb 0 k (by simpa using hk')
        · have hk' : -2 + t < k := by simpa using hk
          have := hb 1 (k + 1) (by simp; omega)
          rw [h1, coeff_T1_mul] at this
          simpa using this
      · rw [hi]
        funext j
        fin_cases j <;> simp [h1]
    · rintro ⟨a, ha, rfl⟩
      rw [hi, hp]
      funext j
      fin_cases j
      simp
  · intro c hc
    cases v
    · refine ⟨![0, -c 0], ?_, ?_⟩
      · intro j k hk
        have hk' : k < 0 := by simpa using hk
        fin_cases j
        · simp
        · have := hc 0 k (by simpa using hk')
          simp [this]
      · rw [hp]
        funext j
        fin_cases j
        simp
    · refine ⟨![AddMonoidAlgebra.single (t - 1) ((c 0).coeff t),
          T 1 * AddMonoidAlgebra.single (t - 1) ((c 0).coeff t) - c 0], ?_, ?_⟩
      · intro j k hk
        fin_cases j
        · have hk' : -1 + t < k := by simpa using hk
          have : t - 1 ≠ k := by omega
          show (AddMonoidAlgebra.single (t - 1) ((c 0).coeff t) : L).coeff k = 0
          rw [coeff_mono, if_neg this]
        · have hk' : -1 + t < k := by simpa using hk
          show (T 1 * AddMonoidAlgebra.single (t - 1) ((c 0).coeff t) - c 0).coeff k = 0
          rw [coeff_sub', coeff_T1_mul, coeff_mono]
          by_cases hkt : k = t
          · subst hkt
            rw [if_pos rfl, sub_self]
          · have h1 : t - 1 ≠ k - 1 := by omega
            have h2 := hc 0 k (by simp; omega)
            rw [if_neg h1, h2, sub_zero]
      · rw [hp]
        funext j
        fin_cases j
        simp

end OMA.W149734

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149734.main) := by
  intro h
  obtain ⟨i, hi⟩ := OMA.W149734.exists_incl
  obtain ⟨p, hp⟩ := OMA.W149734.exists_quot
  have hreg := h ![-2] ![-1, -1] ![0] i p 1 (OMA.W149734.ses i p hi hp)
    (OMA.W149734.reg_of _ _ (by intro j; fin_cases j; simp))
    (OMA.W149734.reg_of _ _ (by intro j; fin_cases j <;> simp))
  obtain ⟨b, c, hb, hc, habc⟩ := hreg ![T (-1)]
  have h1 := hb 0 (-1) (by simp)
  have h2 := hc 0 (-1) (by simp)
  have h3 := congrArg (fun a : Sec 1 => (a 0).coeff (-1)) habc
  simp [h1, h2] at h3
