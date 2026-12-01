import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H2_R1
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H2_R1.H1 := by
  intro s C h
  have hsucc : ∀ n : ℕ, ((s (n + 1) : ℝ) + (C : ℝ)) / (2 : ℝ) ^ (n + 1) ≤
      ((s n : ℝ) + (C : ℝ)) / (2 : ℝ) ^ n := by
    intro n
    have hn : (s (n + 1) : ℝ) ≤ 2 * (s n : ℝ) + (C : ℝ) := by
      exact_mod_cast h n
    have key : ((s (n + 1) : ℝ) + (C : ℝ)) / (2 : ℝ) ^ (n + 1) ≤
        (2 * ((s n : ℝ) + (C : ℝ))) / (2 : ℝ) ^ (n + 1) := by
      gcongr
      linarith
    have heq : (2 * ((s n : ℝ) + (C : ℝ))) / (2 : ℝ) ^ (n + 1) =
        ((s n : ℝ) + (C : ℝ)) / (2 : ℝ) ^ n := by
      rw [pow_succ]
      field_simp
    rwa [heq] at key
  have hanti : Antitone (fun n : ℕ => ((s n : ℝ) + (C : ℝ)) / (2 : ℝ) ^ n) :=
    antitone_nat_of_succ_le hsucc
  have hbdd : BddBelow (Set.range (fun n : ℕ => ((s n : ℝ) + (C : ℝ)) / (2 : ℝ) ^ n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (by positivity) (by positivity)
  have htlim := tendsto_atTop_ciInf hanti hbdd
  have hClim : Tendsto (fun n : ℕ => (C : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hC : Tendsto (fun n : ℕ => (C : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using hpow.const_mul (C : ℝ)
    convert hC using 1
    ext n
    rw [div_pow]
    simp [div_eq_mul_inv]
  have hsub := htlim.sub hClim
  refine ⟨⨅ i, ((s i : ℝ) + (C : ℝ)) / (2 : ℝ) ^ i, ?_⟩
  simpa [add_div] using hsub
