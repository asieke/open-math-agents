import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R63

/-! A prime dividing two distinct shifted factors must divide the coefficient
of the squarefree product on the other side of the balance equation. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R63.H2 := by
  intro D u S hprime hbal p hp r hr hrp t ht htp htr
  have hr' : r ∈ S.erase p := Finset.mem_erase.mpr ⟨hrp, hr⟩
  have hdouble : t * t ∣ D * ∏ s ∈ S, s := by
    rw [← hbal, ← Finset.mul_prod_erase S (fun s => 1 + s) hp,
      ← Finset.mul_prod_erase (S.erase p) (fun s => 1 + s) hr']
    apply dvd_mul_of_dvd_right
    exact Nat.mul_dvd_mul htp (dvd_mul_of_dvd_left htr _)
  have mem_of_dvd (A : Finset ℕ) (hA : A ⊆ S) (h : t ∣ ∏ s ∈ A, s) : t ∈ A := by
    obtain ⟨s, hs, hts⟩ := (ht.prime.dvd_finsetProd_iff (fun s : ℕ => s)).mp h
    exact ((Nat.prime_dvd_prime_iff_eq ht (hprime s (hA hs))).mp hts).symm ▸ hs
  by_cases htS : t ∈ S
  · rw [← Finset.mul_prod_erase S (fun s : ℕ => s) htS, mul_left_comm D] at hdouble
    have h := Nat.dvd_of_mul_dvd_mul_left ht.pos hdouble
    apply (ht.dvd_mul.mp h).resolve_right
    intro hprod
    exact Finset.notMem_erase t S (mem_of_dvd _ (Finset.erase_subset _ _) hprod)
  · have h := dvd_trans (dvd_mul_right t t) hdouble
    exact (ht.dvd_mul.mp h).resolve_right fun hprod => htS (mem_of_dvd S (fun _ hs => hs) hprod)
