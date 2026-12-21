import OMAStatements.S_mo_476598
import Mathlib

namespace OMA.P_mo_476598

open OMA.S_mo_476598

lemma coeff_eq {g : ℂ → ℂ} {a b : ℕ → ℂ}
    (ha : HasFPowerSeriesOnBall g (.ofScalars ℂ a) 0 1)
    (hb : HasFPowerSeriesOnBall g (.ofScalars ℂ b) 0 1) (n : ℕ) : a n = b n := by
  have h := ha.hasFPowerSeriesAt.eq_formalMultilinearSeries hb.hasFPowerSeriesAt
  have := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n (fun _ => (1 : ℂ))) h
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using this

def Reaches (n : ℕ) : Prop := ∃ k, step^[k] n = 0

lemma reaches_step (n : ℕ) : Reaches (step n) ↔ Reaches n := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      subst hk
      exact ⟨0, by simp [step]⟩
    | succ k => exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩

lemma ball_series (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalars ℂ a).sum
      (.ofScalars ℂ a) 0 1 := by
  have hr : ((1 : NNReal) : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius :=
    (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_bound 1 (fun n => by
      simp [ha n])
  have hr' : (1 : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    simpa using hr
  have h := (FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one hr')
  exact h.mono zero_lt_one hr'

lemma mem_ball_one {x : ℂ} (hx : ‖x‖ < 1) : x ∈ Metric.eball (0 : ℂ) 1 := by
  rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
  have h : ‖x‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, coe_nnnorm]
    simpa using hx
  exact_mod_cast h

end OMA.P_mo_476598

open OMA.S_mo_476598 OMA.P_mo_476598 in
theorem OMA.solution : type_of% @OMA.S_mo_476598.main := by
  constructor
  · intro hall g hg x y hx hy
    obtain ⟨a, ha, hb⟩ := hg y hy
    have hab : ∀ n, a n = a (step n) := coeff_eq ha hb
    have hit : ∀ k m, a m = a (step^[k] m) := by
      intro k
      induction k with
      | zero => intro m; rfl
      | succ k ih =>
        intro m
        rw [Function.iterate_succ_apply]
        exact (hab m).trans (ih _)
    have hconst : ∀ n, a n = a 0 := by
      intro n
      obtain ⟨k, hk⟩ := hall n
      rw [hit k n, hk]
    have h0 : g 0 y = a 0 := by
      have := ha.coeff_zero (fun _ => 0)
      rw [FormalMultilinearSeries.ofScalars_apply_eq] at this
      simpa using this.symm
    have hs := ha.hasSum (mem_ball_one hx)
    simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hs
    have hfun : (fun n => a n * x ^ n) = fun n => a 0 * x ^ n :=
      funext fun n => by rw [hconst n]
    rw [hfun] at hs
    have hg' := (hasSum_geometric_of_norm_lt_one hx).mul_left (a 0)
    rw [hs.unique hg', h0, div_eq_mul_inv]
  · intro hstat
    by_contra hnot
    push Not at hnot
    obtain ⟨n0, hn0⟩ := hnot
    classical
    let a : ℕ → ℂ := fun n => if Reaches n then 0 else 1
    have ha1 : ∀ n, ‖a n‖ ≤ 1 := by
      intro n
      by_cases h : Reaches n <;> simp [a, h]
    have hser := ball_series a ha1
    have hastep : (fun n => a (step n)) = a := by
      funext n
      simp only [a, reaches_step]
    have hst : Stationary (fun x _ => (FormalMultilinearSeries.ofScalars ℂ a).sum x) := by
      intro y _
      refine ⟨a, hser, ?_⟩
      rw [hastep]
      exact hser
    have hall := hstat _ hst
    have hr0 : Reaches 0 := ⟨0, rfl⟩
    have hf00 : (FormalMultilinearSeries.ofScalars ℂ a).sum 0 = 0 := by
      have := hser.coeff_zero (fun _ => 0)
      rw [← this, FormalMultilinearSeries.ofScalars_apply_eq]
      simp [a, hr0]
    have hf0 : ∀ x : ℂ, ‖x‖ < 1 → (FormalMultilinearSeries.ofScalars ℂ a).sum x = 0 := by
      intro x hx
      have h := hall x 0 hx (by simp)
      simpa [hf00] using h
    have hev : (FormalMultilinearSeries.ofScalars ℂ a).sum =ᶠ[nhds 0] (0 : ℂ → ℂ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos)
        (fun x hx => by simpa using hf0 x (by simpa using hx))
    have hz := (hser.hasFPowerSeriesAt.congr hev).eq_zero
    have hc : FormalMultilinearSeries.ofScalars ℂ a n0 = 0 := by rw [hz]; rfl
    rw [FormalMultilinearSeries.ofScalars_eq_zero] at hc
    have hnr : ¬ Reaches n0 := fun ⟨k, hk⟩ => hn0 k hk
    simp [a, hnr] at hc
