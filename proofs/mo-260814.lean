import OMAStatements.S_mo_260814
import Mathlib

open OMA.S_mo_260814

theorem OMA.solution : type_of% @OMA.S_mo_260814.main := by
  intro p _ k _ _ _ _ _
  have h5 : (5 : k) ≠ 0 := NeZero.ne _
  refine ⟨?_, ?_⟩
  · obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic 5 k)
      (Polynomial.degree_cyclotomic_pos 5 k (by norm_num)).ne'
    have hprim : IsPrimitiveRoot ζ 5 := Polynomial.isRoot_cyclotomic_iff.mp hζ
    refine ⟨ζ, hprim, fun x hx => ⟨?_, fun a ha0 ha5 => ⟨?_, ?_⟩⟩⟩
    · obtain ⟨hx0, -⟩ := hx
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
      exact ⟨i, mul_ne_zero h5 (pow_ne_zero _ hi)⟩
    · obtain ⟨-, hx5⟩ := hx
      rw [← hx5]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ((ζ ^ a) ^ (i : ℕ)) ^ 5 = 1 := by
        rw [← pow_mul, ← pow_mul]
        exact (hprim.pow_eq_one_iff_dvd _).mpr ⟨a * i, by ring⟩
      rw [mul_pow, this, one_mul]
    · rintro ⟨c, hc⟩
      obtain ⟨hx0, hx5⟩ := hx
      have hcop : Nat.Coprime a 5 := by interval_cases a <;> norm_num
      have hpa : IsPrimitiveRoot (ζ ^ a) 5 := hprim.pow_of_coprime a hcop
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
      obtain ⟨i, hij, hi⟩ : ∃ i, i ≠ j ∧ x i ≠ 0 := by
        by_contra h
        push Not at h
        have hs : ∑ i, x i ^ 5 = x j ^ 5 :=
          Finset.sum_eq_single j (fun i _ hi => by rw [h i hi, zero_pow (by norm_num)])
            (by simp)
        rw [hs] at hx5
        exact hj (pow_eq_zero_iff (by norm_num) |>.mp hx5)
      have ei : (ζ ^ a) ^ (i : ℕ) = c := mul_right_cancel₀ hi (hc i)
      have ej : (ζ ^ a) ^ (j : ℕ) = c := mul_right_cancel₀ hj (hc j)
      exact hij (Fin.ext (hpa.pow_inj i.isLt j.isLt (ei.trans ej.symm)))
  · intro U V _ _ _ _ _ pull tr C _ _ δ E _ red β htr hδ hred hβ
    have hU : ∀ u : U, u = 0 := by
      intro u
      have h1 := htr u
      rw [Subsingleton.elim (pull u) 0, map_zero] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left h5
    have hp : ∀ y : C, (p : WittVector p k) • y = 0 → y = 0 := by
      intro y hy
      obtain ⟨u, hu⟩ := (hδ y).mp hy
      rw [← hu, hU u, map_zero]
    have hpm : ∀ (m : ℕ) (y : C), (p : WittVector p k) ^ m • y = 0 → y = 0 := by
      intro m
      induction m with
      | zero => intro y hy; simpa using hy
      | succ m ih =>
        intro y hy
        rw [pow_succ', mul_smul] at hy
        exact ih y (hp _ hy)
    refine ⟨fun r hr y hy => ?_, ?_⟩
    · obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' r hr
      rw [mul_smul] at hy
      have hb := hpm m _ hy
      have : y = ((b⁻¹ : (WittVector p k)ˣ) : WittVector p k) • ((b : WittVector p k) • y) := by
        rw [smul_smul, Units.inv_mul, one_smul]
      rw [this, hb, smul_zero]
    · have hz : ∀ f : (ZMod 5 →+ (@PadicInt 5 ⟨by decide⟩)), f = 0 := by
        intro f
        have h1 : (5 : ℕ) • f 1 = 0 := by
          rw [← map_nsmul]
          have : (5 : ℕ) • (1 : ZMod 5) = 0 := by decide
          rw [this, map_zero]
        have h1' : f 1 = 0 := by
          rw [nsmul_eq_mul] at h1
          exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
        ext x
        rw [← ZMod.natCast_zmod_val x, ← nsmul_one, map_nsmul, h1', nsmul_zero]
        rfl
      have hβinj : ∀ y, β y = 0 → y = 0 := by
        intro y hy
        obtain ⟨f, rfl⟩ := (hred y).mp hy
        rw [hz f, map_zero]
      refine ⟨β (AddMonoidHom.id _), fun h => ?_, ?_⟩
      · have := DFunLike.congr_fun (hβinj _ h) 1
        simp only [AddMonoidHom.id_apply, AddMonoidHom.zero_apply] at this
        exact absurd this (by decide)
      · exact (hβ _).mpr ⟨_, rfl⟩
